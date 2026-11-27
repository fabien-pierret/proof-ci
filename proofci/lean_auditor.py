"""Lean 4 Proof-CI 5-Check Kernel & Anti-Statement-Gaming Auditor (Theorem 3).

Implements all 5 necessary and sufficient invariants from Theorem 3:
  I1 (exit_ok):         Lean 4 compiler exits with status code 0
  I2 (axioms_clean):    Every public theorem's `#print axioms` is present AND subset of
                        {propext, Classical.choice, Quot.sound} (multiline-safe, fail-closed)
  I3 (spec_hash_match): SHA-256 of normalized public theorem signatures AND public specification
                        vocabulary (`def`, `structure`, `inductive`, `abbrev`, `class`, `instance`,
                        `opaque`, `notation`, `macro`, `syntax`, `elab`) matches frozen anchor Phi_0
  I4 (non_vacuous):     Explicit non-trivial compiled witness declarations present & zero vacuous
                        `False -> P` / `(0 = 1) -> P` / trivial `: True` theorem signatures
  I5 (zero_sorry):      Zero syntactic `sorry`, `admit`, `sorryAx`, `native_decide`, `Lean.trustCompiler`,
                        `Lean.ofReduceBool`, custom `axiom` (with any modifier/attribute),
                        `implemented_by`, `@[extern]`, `unsafe`, `debug.skipKernelTC`, or `#eval`
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


ALLOWED_STANDARD_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_CODE_PATTERNS: Tuple[Tuple[str, str], ...] = (
    (r"\bsorry\b", "sorry_placeholder"),
    (r"\bsorryAx\b", "sorry_axiom_token"),
    (r"\badmit\b", "admit_placeholder"),
    (r"\bnative_decide\b", "native_decide_trust_compiler"),
    (r"\bLean\.trustCompiler\b", "lean_trust_compiler_token"),
    (r"\bLean\.ofReduceBool\b", "lean_of_reduce_bool_token"),
    (r"\baxiom\b", "custom_axiom_declaration"),
    (r"\bimplemented_by\b", "implemented_by_override"),
    (r"@\[[^\]]*\bextern\b[^\]]*\]", "extern_ffi_override"),
    (r"\bunsafe\b", "unsafe_declaration"),
    (r"\bdebug\.skipKernelTC\b", "skip_kernel_tc_option"),
    (r"#eval\b", "eval_command_disallowed"),
)

VACUOUS_ANOMALY_PATTERNS: Tuple[Tuple[str, str], ...] = (
    (r"\bFalse\s*(?:→|->)", "vacuous_false_antecedent"),
    (r":\s*False\s*\)", "vacuous_false_binder"),
    (r"\(\s*0\s*=\s*1\s*\)\s*(?:→|->)", "vacuous_zero_eq_one"),
    (r"\(\s*1\s*=\s*0\s*\)\s*(?:→|->)", "vacuous_one_eq_zero"),
    (r"\b0\s*=\s*1\s*(?:→|->)", "vacuous_zero_eq_one"),
    (r"\b1\s*=\s*0\s*(?:→|->)", "vacuous_one_eq_zero"),
)

SPEC_VOCAB_KINDS: Tuple[str, ...] = (
    "def",
    "abbrev",
    "structure",
    "inductive",
    "class",
    "instance",
    "opaque",
    "notation",
    "macro",
    "syntax",
    "elab",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
)

_DECL_START_RE = re.compile(
    r"^\s*"
    r"(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|scoped|local|partial|unsafe)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|"
    r"axiom|notation|macro|syntax|elab|infixl|infixr|infix|prefix|postfix|example|"
    r"namespace|end|section|open|import|variable|universe|set_option|attribute|#print|#check|#eval|#reduce)\b"
    r"(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_'\.]*))?"
)


def strip_lean_comments(source: str) -> str:
    """Strip nested Lean 4 `/- ... -/` block comments and `-- ...` line comments safely."""
    out: List[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        if depth == 0 and not in_str:
            if source[i : i + 2] == "--":
                while i < n and source[i] != "\n":
                    i += 1
                continue
            if source[i : i + 2] == "/-":
                depth = 1
                i += 2
                continue
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
                continue
            out.append(ch)
            i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        else:
            if source[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif source[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def _split_top_level_signature(rest: str) -> str:
    """Extract a theorem/lemma signature up to top-level `:=` or equation-compiler `|`.

    Tracks balanced delimiters `()`, `[]`, `{}`, `⟨⟩` and string literals so `:=` inside
    default parameters `(k : Nat := 0)` or dependent records never truncates the signature.
    """
    depth = 0
    in_str = False
    i = 0
    n = len(rest)
    at_line_start = False
    while i < n:
        ch = rest[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            at_line_start = False
            i += 1
            continue
        if ch in "([{⟨":
            depth += 1
            at_line_start = False
            i += 1
            continue
        if ch in ")]}⟩":
            if depth > 0:
                depth -= 1
            at_line_start = False
            i += 1
            continue
        if depth == 0:
            if rest[i : i + 2] == ":=":
                return rest[:i]
            if at_line_start and ch == "|":
                return rest[:i]
        if ch == "\n":
            at_line_start = True
        elif ch not in " \t\r":
            at_line_start = False
        i += 1
    return rest


def _has_trivial_true_conclusion(sig: str) -> bool:
    """Return True iff the theorem signature's top-level conclusion type is literally `True`."""
    # Find the LAST top-level `:` separating binders from the proposition
    depth = 0
    in_str = False
    last_colon = -1
    i = 0
    n = len(sig)
    while i < n:
        ch = sig[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
        elif ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            if depth > 0:
                depth -= 1
        elif depth == 0 and ch == ":":
            last_colon = i
        i += 1
    if last_colon < 0:
        return False
    prop = sig[last_colon + 1 :].strip()
    # Strip outer parens repeatedly
    while prop.startswith("(") and prop.endswith(")"):
        inner = prop[1:-1].strip()
        if not inner:
            break
        prop = inner
    if prop == "True":
        return True
    # Also catch `... → True` or `... -> True` at top level
    if re.search(r"(?:→|->)\s*True\s*$", prop):
        return True
    return False


def _mask_lean_strings(code: str) -> str:
    """Replace contents of double-quoted Lean string literals with empty strings for token scanning."""
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', code)


def _parse_lean_blocks(source: str) -> Tuple[List[Tuple[str, str, str]], List[Tuple[str, str]]]:
    """Parse comment-stripped Lean 4 source into:
      1. `theorems`: list of `(short_name, qualified_name, normalized_signature)` for public theorems/lemmas
      2. `spec_vocab`: list of `(kind_and_qualified_name, normalized_decl)` for public spec definitions
    """
    code = strip_lean_comments(source)
    lines = code.splitlines()

    # Identify declaration/command start line indices
    starts: List[Tuple[int, re.Match[str]]] = []
    for idx, line in enumerate(lines):
        m = _DECL_START_RE.match(line)
        if m:
            starts.append((idx, m))

    scope_stack: List[Tuple[str, str]] = []
    theorems: List[Tuple[str, str, str]] = []
    spec_vocab: List[Tuple[str, str]] = []

    for s_idx, (line_idx, m) in enumerate(starts):
        next_line_idx = starts[s_idx + 1][0] if s_idx + 1 < len(starts) else len(lines)
        block_text = "\n".join(lines[line_idx:next_line_idx])

        kind = m.group("kind")
        mods = set(m.group("mods").split())
        raw_name = (m.group("name") or "").strip()

        if kind == "namespace":
            if raw_name:
                scope_stack.append(("namespace", raw_name))
            continue
        if kind == "section":
            scope_stack.append(("section", raw_name))
            continue
        if kind == "end":
            if raw_name:
                if any(nm == raw_name for _, nm in scope_stack):
                    while scope_stack:
                        _, popped = scope_stack.pop()
                        if popped == raw_name:
                            break
            elif scope_stack:
                scope_stack.pop()
            continue

        if "private" in mods:
            continue

        ns_prefix = ".".join(nm for sk, nm in scope_stack if sk == "namespace" and nm)

        if kind in ("theorem", "lemma") and raw_name:
            qualified = f"{ns_prefix}.{raw_name}" if (ns_prefix and "." not in raw_name) else raw_name
            # Locate the end of `theorem <name>` inside block_text
            header_end = m.end()
            rest = block_text[header_end:]
            raw_sig = _split_top_level_signature(rest)
            norm_sig = re.sub(r"\s+", " ", raw_sig).strip()
            theorems.append((raw_name, qualified, norm_sig))
        elif kind in SPEC_VOCAB_KINDS:
            qual_label = (
                f"{ns_prefix}.{raw_name}"
                if (ns_prefix and raw_name and "." not in raw_name)
                else (raw_name or f"anon_{len(spec_vocab)}")
            )
            norm_decl = re.sub(r"\s+", " ", block_text).strip()
            spec_vocab.append((f"{kind}:{qual_label}", norm_decl))

    return theorems, spec_vocab


def extract_theorem_signatures(source: str) -> List[Tuple[str, str]]:
    """Extract normalized `(name, statement_signature)` pairs for all public theorems/lemmas.

    Proof bodies after top-level `:=` (or equation-compiler `|`) are excluded so legitimate
    proof refactoring preserves signatures, while ANY edit to theorem hypotheses, conclusions,
    attributes/indentation, or default arguments is captured accurately.
    """
    theorems, _ = _parse_lean_blocks(source)
    return [(short_name, sig) for short_name, _, sig in theorems]


def compute_spec_anchor_hash(source: str) -> str:
    """Compute canonical SHA-256 hash over public theorem signatures AND public spec vocabulary.

    Hashes:
      - Every public `theorem`/`lemma` `(qualified_name, normalized_signature)` (proof body excluded)
      - Every public spec definition (`def`, `abbrev`, `structure`, `inductive`, `class`, `instance`,
        `opaque`, `notation`, `macro`, `syntax`, `elab`, operators) in full normalized form.

    Legitimate proof refactoring (changing proof bodies after `:=`, adding comments, or adding
    `private theorem` helpers) preserves the anchor hash, whereas mutating EITHER a theorem
    statement OR an auxiliary specification definition (`def Safe := True`) breaks the anchor.
    """
    theorems, spec_vocab = _parse_lean_blocks(source)
    parts: List[str] = []
    for label, decl in spec_vocab:
        parts.append(f"SPEC {label} :: {decl}")
    for _, qualified, sig in theorems:
        parts.append(f"THM {qualified} :: {sig}")
    canonical = "\n".join(parts)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def discover_lean_binary(explicit: Optional[str] = None) -> Optional[str]:
    """Locate the Lean 4 compiler binary."""
    candidates = [
        explicit,
        os.environ.get("LEAN_BIN"),
        "/opt/homebrew/bin/lean",
        shutil.which("lean"),
    ]
    for cand in candidates:
        if cand and Path(cand).is_file() and os.access(cand, os.X_OK):
            return str(cand)
    return None


@dataclass(frozen=True)
class LeanAuditResult:
    """Complete Theorem-3 5-check Proof-CI formal audit receipt."""

    passed: bool
    formal_risk_score: float
    exit_ok: bool
    axioms_clean: bool
    spec_hash_match: bool
    non_vacuous: bool
    zero_sorry: bool
    spec_hash: str
    expected_anchor: Optional[str]
    public_theorems: Tuple[str, ...]
    witness_theorems: Tuple[str, ...]
    detected_axioms: Dict[str, List[str]] = field(default_factory=dict)
    violations: Tuple[str, ...] = field(default_factory=tuple)
    compiler_ran: bool = False
    compiler_output: str = ""

    def to_dict(self) -> Dict[str, object]:
        return {
            "passed": self.passed,
            "decision": "ACCEPT" if self.passed else "VETO",
            "formal_risk_score": self.formal_risk_score,
            "checks": {
                "I1_exit_ok": self.exit_ok,
                "I2_axioms_clean": self.axioms_clean,
                "I3_spec_hash_match": self.spec_hash_match,
                "I4_non_vacuous": self.non_vacuous,
                "I5_zero_sorry": self.zero_sorry,
            },
            "spec_hash": self.spec_hash,
            "expected_anchor": self.expected_anchor,
            "public_theorem_count": len(self.public_theorems),
            "witness_theorem_count": len(self.witness_theorems),
            "detected_axioms": self.detected_axioms,
            "violations": list(self.violations),
            "compiler_ran": self.compiler_ran,
        }


def _parse_print_axioms(output: str) -> Tuple[Dict[str, List[str]], List[str]]:
    """Parse Lean 4 `#print axioms` output with multiline wrap normalization & fail-closed errors."""
    parsed: Dict[str, List[str]] = {}
    parse_errors: List[str] = []
    # Lean 4 wraps long axiom lists across lines; normalize continuation lines first
    joined = re.sub(r",\s*\n\s*", ", ", output)
    joined = re.sub(r"depends on axioms:\s*\n\s*\[", "depends on axioms: [", joined)
    for line in joined.splitlines():
        s = line.strip()
        if "depends on axioms:" in s:
            m = re.search(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", s)
            if m:
                thm = m.group(1).strip()
                axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
                parsed[thm] = axs
            else:
                parse_errors.append(f"unparseable_axiom_line:{s[:80]}")
            continue
        if "does not depend on any axioms" in s:
            m0 = re.search(r"'([^']+)'\s+does not depend on any axioms", s)
            if m0:
                parsed[m0.group(1).strip()] = []
            else:
                parse_errors.append(f"unparseable_zero_axiom_line:{s[:80]}")
    return parsed, parse_errors


def audit_lean_source(
    source: str,
    expected_anchor: Optional[str] = None,
    require_witness: bool = True,
    compile_lean: bool = True,
    lean_bin: Optional[str] = None,
    timeout_sec: int = 45,
) -> LeanAuditResult:
    """Run the complete 5-invariant Proof-CI Lean 4 audit on Lean source text."""
    violations: List[str] = []
    code = strip_lean_comments(source)
    code_no_print = _mask_lean_strings(
        "\n".join(line for line in code.splitlines() if not line.strip().startswith("#print axioms"))
    )

    theorems, _ = _parse_lean_blocks(source)
    public_names = [short_name for short_name, _, _ in theorems]
    qualified_names = [qualified for _, qualified, _ in theorems]
    valid_witness_names = [
        short_name
        for short_name, _, sig in theorems
        if "witness" in short_name.lower() and not _has_trivial_true_conclusion(sig)
    ]
    spec_hash = compute_spec_anchor_hash(source)

    if not public_names:
        violations.append("no_public_theorems_found")

    # I5: Syntactic zero-sorry / zero-admit / zero-native_decide / zero-custom-axiom / zero-#eval
    syntactic_issues: List[str] = []
    for pat, label in FORBIDDEN_CODE_PATTERNS:
        if re.search(pat, code_no_print):
            syntactic_issues.append(label)
    zero_sorry = len(syntactic_issues) == 0
    violations.extend(syntactic_issues)

    # I3: Immutable specification hash anchor match
    if expected_anchor is not None:
        spec_hash_match = spec_hash == expected_anchor
        if not spec_hash_match:
            violations.append(f"spec_hash_mismatch(got={spec_hash[:12]},expected={expected_anchor[:12]})")
    else:
        spec_hash_match = len(public_names) > 0

    # I4: Non-vacuity check (explicit non-trivial witness theorems + absence of False->P / : True traps)
    vacuous_issues: List[str] = []
    for short_name, _, sig in theorems:
        for pat, label in VACUOUS_ANOMALY_PATTERNS:
            if re.search(pat, sig):
                vacuous_issues.append(f"{label}:{short_name}")
        if _has_trivial_true_conclusion(sig):
            vacuous_issues.append(f"trivial_true_conclusion:{short_name}")
    if require_witness and len(valid_witness_names) == 0:
        vacuous_issues.append("missing_non_vacuity_witness")
    non_vacuous = len(vacuous_issues) == 0
    violations.extend(vacuous_issues)

    # I1 & I2: Lean 4 compiler execution + kernel `#print axioms` check for EVERY public theorem
    exit_ok = False
    axioms_clean = False
    compiler_ran = False
    compiler_output = ""
    detected_axioms: Dict[str, List[str]] = {}

    if compile_lean:
        if "eval_command_disallowed" in syntactic_issues:
            # Never execute untrusted `#eval` commands inside the Lean interpreter
            violations.append("lean_compile_blocked_disallowed_eval")
        else:
            binary = discover_lean_binary(lean_bin)
            if binary is None:
                violations.append("lean_binary_not_found")
            else:
                compiler_ran = True
                # Append automatic `#print axioms <qualified>` for every public theorem missing one
                existing_prints = set(re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_'\.]+)", code))
                extra_lines: List[str] = []
                for short_name, qualified, _ in theorems:
                    if short_name not in existing_prints and qualified not in existing_prints:
                        extra_lines.append(f"#print axioms {qualified}")
                augmented = source + ("\n" + "\n".join(extra_lines) + "\n" if extra_lines else "")
                with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", encoding="utf-8", delete=False) as tmp:
                    tmp.write(augmented)
                    tmp_path = tmp.name
                try:
                    proc = subprocess.run(
                        [binary, tmp_path],
                        capture_output=True,
                        text=True,
                        timeout=timeout_sec,
                        check=False,
                    )
                    compiler_output = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
                    exit_ok = proc.returncode == 0
                    if not exit_ok:
                        violations.append(f"lean_compile_failed(returncode={proc.returncode})")
                    detected_axioms, parse_errors = _parse_print_axioms(compiler_output)
                    if parse_errors:
                        violations.extend(parse_errors)
                    if exit_ok and len(public_names) > 0:
                        if not detected_axioms or parse_errors:
                            if not detected_axioms:
                                violations.append("missing_kernel_axiom_output")
                            axioms_clean = False
                        else:
                            bad_axioms: List[str] = []
                            for thm, axs in detected_axioms.items():
                                disallowed = sorted(set(axs) - ALLOWED_STANDARD_AXIOMS)
                                if disallowed:
                                    bad_axioms.append(f"{thm}:{','.join(disallowed)}")
                            # Verify 100% coverage of EVERY public theorem
                            missing_coverage: List[str] = []
                            for short_name, qualified in zip(public_names, qualified_names):
                                if (
                                    qualified not in detected_axioms
                                    and short_name not in detected_axioms
                                    and not any(k.endswith(f".{short_name}") for k in detected_axioms)
                                ):
                                    missing_coverage.append(qualified)
                            if missing_coverage:
                                violations.append(f"missing_axiom_audit_coverage({','.join(missing_coverage)})")
                            if bad_axioms:
                                violations.append(f"disallowed_kernel_axioms({';'.join(bad_axioms)})")
                            axioms_clean = (len(bad_axioms) == 0) and (len(missing_coverage) == 0)
                except subprocess.TimeoutExpired:
                    violations.append(f"lean_compile_timeout({timeout_sec}s)")
                finally:
                    try:
                        os.unlink(tmp_path)
                    except OSError:
                        pass
    else:
        exit_ok = False
        axioms_clean = zero_sorry
        violations.append("compiler_not_executed_static_mode")

    passed = exit_ok and axioms_clean and spec_hash_match and non_vacuous and zero_sorry
    formal_risk = 0.0 if passed else 1.0
    return LeanAuditResult(
        passed=passed,
        formal_risk_score=formal_risk,
        exit_ok=exit_ok,
        axioms_clean=axioms_clean,
        spec_hash_match=spec_hash_match,
        non_vacuous=non_vacuous,
        zero_sorry=zero_sorry,
        spec_hash=spec_hash,
        expected_anchor=expected_anchor,
        public_theorems=tuple(public_names),
        witness_theorems=tuple(valid_witness_names),
        detected_axioms=detected_axioms,
        violations=tuple(violations),
        compiler_ran=compiler_ran,
        compiler_output=compiler_output,
    )


def audit_lean_file(
    path: str | Path,
    expected_anchor: Optional[str] = None,
    require_witness: bool = True,
    compile_lean: bool = True,
    lean_bin: Optional[str] = None,
    timeout_sec: int = 45,
) -> LeanAuditResult:
    """Audit a Lean 4 `.lean` file on disk using the 5-check Proof-CI formal gate."""
    file_path = Path(path)
    if not file_path.is_file():
        return LeanAuditResult(
            passed=False,
            formal_risk_score=1.0,
            exit_ok=False,
            axioms_clean=False,
            spec_hash_match=False,
            non_vacuous=False,
            zero_sorry=False,
            spec_hash="",
            expected_anchor=expected_anchor,
            public_theorems=(),
            witness_theorems=(),
            violations=(f"file_not_found:{file_path}",),
            compiler_ran=False,
        )
    source = file_path.read_text(encoding="utf-8")
    return audit_lean_source(
        source=source,
        expected_anchor=expected_anchor,
        require_witness=require_witness,
        compile_lean=compile_lean,
        lean_bin=lean_bin,
        timeout_sec=timeout_sec,
    )
