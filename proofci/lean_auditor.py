"""Lean 4 Proof-CI 5-Check Kernel & Anti-Statement-Gaming Auditor (Theorem 3).

Implements all 5 necessary and sufficient invariants from Theorem 3:
  I1 (exit_ok):        Lean 4 compiler exits with status code 0
  I2 (axioms_clean):   Every public theorem's `#print axioms` subset of {propext, Classical.choice, Quot.sound}
  I3 (spec_hash_match): SHA-256 of normalized theorem statements matches immutable root anchor Phi_0
  I4 (non_vacuous):    Explicit witness declarations present & zero vacuous False->P signatures
  I5 (zero_sorry):     Zero syntactic `sorry`, `admit`, `native_decide`, custom `axiom`, `implemented_by`, `extern`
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
    (r"\badmit\b", "admit_placeholder"),
    (r"\bnative_decide\b", "native_decide_trust_compiler"),
    (r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", "custom_axiom_declaration"),
    (r"\bimplemented_by\b", "implemented_by_override"),
    (r"@\[[^\]]*\bextern\b[^\]]*\]", "extern_ffi_override"),
)

VACUOUS_ANOMALY_PATTERNS: Tuple[Tuple[str, str], ...] = (
    (r"\bFalse\s*(?:→|->)", "vacuous_false_antecedent"),
    (r"\(\s*0\s*=\s*1\s*\)\s*(?:→|->)", "vacuous_zero_eq_one"),
    (r"\(\s*1\s*=\s*0\s*\)\s*(?:→|->)", "vacuous_one_eq_zero"),
    (r"\bTrue\s*:=\s*(?:trivial|True\.intro)\b", "trivial_true_conclusion"),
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


def extract_theorem_signatures(source: str) -> List[Tuple[str, str]]:
    """Extract normalized `(name, statement_signature)` pairs for all public theorems/lemmas.

    Proof bodies after `:=` are excluded so legitimate proof refactoring preserves the
    specification anchor hash, whereas ANY edit to theorem hypotheses or conclusions
    alters the normalized signature and breaks `spec_hash_match`.
    """
    code = strip_lean_comments(source)
    # Match non-private `theorem` or `lemma` declarations up to `:=`
    pattern = re.compile(
        r"(?m)^(?P<vis>(?:private\s+|protected\s+)?)(?:theorem|lemma)\s+"
        r"(?P<name>[A-Za-z_][A-Za-z0-9_'\.]*)(?P<sig>.*?):=",
        re.DOTALL,
    )
    results: List[Tuple[str, str]] = []
    for m in pattern.finditer(code):
        vis = m.group("vis").strip()
        if vis == "private":
            continue
        name = m.group("name").strip()
        sig = re.sub(r"\s+", " ", m.group("sig")).strip()
        results.append((name, sig))
    return results


def compute_spec_anchor_hash(source: str) -> str:
    """Compute canonical SHA-256 hash over public theorem names & signatures."""
    sigs = extract_theorem_signatures(source)
    canonical = "\n".join(f"{name} :: {sig}" for name, sig in sigs)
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


def _parse_print_axioms(output: str) -> Dict[str, List[str]]:
    parsed: Dict[str, List[str]] = {}
    # Lean 4 wraps long axiom lists across lines; normalize continuation lines first
    joined = re.sub(r",\s*\n\s*", ", ", output)
    for line in joined.splitlines():
        m = re.search(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            thm = m.group(1).strip()
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            parsed[thm] = axs
            continue
        m0 = re.search(r"'([^']+)'\s+does not depend on any axioms", line)
        if m0:
            parsed[m0.group(1).strip()] = []
    return parsed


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
    code_no_print = "\n".join(
        line for line in code.splitlines() if not line.strip().startswith("#print axioms")
    )

    sigs = extract_theorem_signatures(source)
    public_names = [name for name, _ in sigs]
    witness_names = [name for name in public_names if "witness" in name.lower()]
    spec_hash = compute_spec_anchor_hash(source)

    if not public_names:
        violations.append("no_public_theorems_found")

    # I5: Syntactic zero-sorry / zero-admit / zero-native_decide / zero-custom-axiom
    syntactic_issues: List[str] = []
    for pat, label in FORBIDDEN_CODE_PATTERNS:
        if re.search(pat, code_no_print):
            syntactic_issues.append(label)
    zero_sorry = len(syntactic_issues) == 0
    violations.extend(syntactic_issues)

    # I3: Immutable specification hash anchor match
    if expected_anchor is not None:
        spec_hash_match = (spec_hash == expected_anchor)
        if not spec_hash_match:
            violations.append(f"spec_hash_mismatch(got={spec_hash[:12]},expected={expected_anchor[:12]})")
    else:
        spec_hash_match = len(public_names) > 0

    # I4: Non-vacuity check (explicit witness theorems + absence of False->P traps)
    vacuous_issues: List[str] = []
    for name, sig in sigs:
        for pat, label in VACUOUS_ANOMALY_PATTERNS:
            if re.search(pat, sig):
                vacuous_issues.append(f"{label}:{name}")
    if require_witness and len(witness_names) == 0:
        vacuous_issues.append("missing_non_vacuity_witness")
    non_vacuous = len(vacuous_issues) == 0
    violations.extend(vacuous_issues)

    # I1 & I2: Lean 4 compiler execution + kernel `#print axioms` check
    exit_ok = False
    axioms_clean = False
    compiler_ran = False
    compiler_output = ""
    detected_axioms: Dict[str, List[str]] = {}

    if compile_lean:
        binary = discover_lean_binary(lean_bin)
        if binary is None:
            violations.append("lean_binary_not_found")
        else:
            compiler_ran = True
            # Append automatic `#print axioms` queries for every public theorem if missing
            existing_prints = set(re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_'\.]+)", code))
            # Detect open namespace(s) if file closes them at bottom
            ns_match = re.search(r"(?m)^\s*namespace\s+([A-Za-z_][A-Za-z0-9_\.]*)", code)
            ns_prefix = f"{ns_match.group(1)}." if ns_match else ""
            # Check if file ends namespace before EOF
            ns_closed = bool(ns_match and re.search(rf"(?m)^\s*end\s+{re.escape(ns_match.group(1))}\b", code))
            extra_lines: List[str] = []
            for name in public_names:
                qualified = f"{ns_prefix}{name}" if (ns_prefix and ns_closed and "." not in name) else name
                if name not in existing_prints and qualified not in existing_prints:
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
                detected_axioms = _parse_print_axioms(compiler_output)
                if exit_ok and len(public_names) > 0:
                    if not detected_axioms:
                        violations.append("missing_kernel_axiom_output")
                        axioms_clean = False
                    else:
                        bad_axioms: List[str] = []
                        for thm, axs in detected_axioms.items():
                            disallowed = sorted(set(axs) - ALLOWED_STANDARD_AXIOMS)
                            if disallowed:
                                bad_axioms.append(f"{thm}:{','.join(disallowed)}")
                        axioms_clean = len(bad_axioms) == 0
                        if not axioms_clean:
                            violations.append(f"disallowed_kernel_axioms({';'.join(bad_axioms)})")
            except subprocess.TimeoutExpired:
                violations.append(f"lean_compile_timeout({timeout_sec}s)")
            finally:
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
    else:
        # Static-only audit mode: exit_ok & axioms_clean reflect static checks only and
        # cannot claim kernel compilation succeeded; flag clearly unless user explicitly inspects static flags.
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
        witness_theorems=tuple(witness_names),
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
