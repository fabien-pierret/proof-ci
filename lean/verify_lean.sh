#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/ProofCICore.lean"
LEAN_BIN="${LEAN_BIN:-/opt/homebrew/bin/lean}"

echo "=== Proof-CI Lean 4 Formal Verification & Axiom Audit ==="
echo "Toolchain: $("${LEAN_BIN}" --version)"
echo "Target:    ${LEAN_FILE}"

# 1. Strip nested Lean comments (string-aware) and check forbidden tokens + extract public theorems
PUBLIC_THMS="$(python3 - "${LEAN_FILE}" <<'PY'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
out = []
i, n, depth, in_str = 0, len(src), 0, False
while i < n:
    ch = src[i]
    if depth == 0 and not in_str:
        if src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i:i+2] == "/-":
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
            out.append(src[i+1])
            i += 2
            continue
        if ch == '"':
            in_str = False
        i += 1
    else:
        if src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if ch == "\n":
                out.append("\n")
            i += 1

code = "".join(out)
# Split inline top-level commands at bracket depth 0 (prevents single-line smuggling)
inline_re = re.compile(
    r"(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|scoped|local|partial|unsafe)\s+)*"
    r"(?P<kw>theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|"
    r"axiom|notation|macro|syntax|elab|infixl|infixr|infix|prefix|postfix|"
    r"variable|include|omit|universe|import|set_option|namespace|section|mutual|end|"
    r"#print|#check|#eval|#reduce)\b"
)
split_out = []
j, mlen, bdepth, in_s, has_code = 0, len(code), 0, False, False
while j < mlen:
    c = code[j]
    if in_s:
        split_out.append(c)
        if c == "\\" and j + 1 < mlen:
            split_out.append(code[j + 1])
            j += 2
            continue
        if c == '"':
            in_s = False
        j += 1
        continue
    if c == '"':
        in_s = True
        has_code = True
        split_out.append(c)
        j += 1
        continue
    if c in "([{⟨":
        bdepth += 1
        has_code = True
        split_out.append(c)
        j += 1
        continue
    if c in ")]}⟩":
        if bdepth > 0:
            bdepth -= 1
        has_code = True
        split_out.append(c)
        j += 1
        continue
    if c == "\n":
        has_code = False
        split_out.append(c)
        j += 1
        continue
    if bdepth == 0 and c not in " \t\r":
        prev_c = code[j - 1] if j > 0 else " "
        if not has_code or not (prev_c.isalnum() or prev_c in "_'."):
            mm = inline_re.match(code, j)
            if mm:
                if has_code:
                    split_out.append("\n")
                split_out.append(mm.group(0))
                j = mm.end()
                has_code = True
                continue
    if c not in " \t\r":
        has_code = True
    split_out.append(c)
    j += 1
code = "".join(split_out)

standalone_print_re = re.compile(r"^\s*#print\s+axioms\s+[A-Za-z_][A-Za-z0-9_'\.]*\s*$")
code_no_print = "\n".join(
    line for line in code.splitlines() if not standalone_print_re.match(line)
)
code_masked = re.sub(r'"(?:\\.|[^"\\])*"', '""', code_no_print)
forbidden = re.findall(
    r"(?:\b(?:sorry|admit|sorryAx|native_decide|axiom|implemented_by|extern|unsafe|Lean\.trustCompiler|Lean\.ofReduceBool|debug\.skipKernelTC|run_cmd|run_meta)\b|#eval\b)",
    code_masked,
)
if forbidden:
    print(f"FAIL: Forbidden Lean tokens detected in executable code: {sorted(set(forbidden))}", file=sys.stderr)
    sys.exit(1)

# Collect all non-private theorem/lemma qualified names (namespace-aware)
decl_re = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:private|protected|noncomputable|scoped|local)\s+)*)(?P<kind>theorem|lemma|namespace|section|mutual|end)\b(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_'\.]*))?"
)
scope = []
pub = []
for line in code_no_print.splitlines():
    m = decl_re.match(line)
    if not m:
        continue
    kind = m.group("kind")
    raw_name = (m.group("name") or "").strip()
    if kind == "namespace" and raw_name:
        scope.append(("namespace", raw_name))
    elif kind == "section":
        scope.append(("section", raw_name))
    elif kind == "mutual":
        scope.append(("mutual", ""))
    elif kind == "end":
        if raw_name and any(nm == raw_name for _, nm in scope):
            while scope:
                _, popped = scope.pop()
                if popped == raw_name:
                    break
        elif scope:
            scope.pop()
    elif kind in ("theorem", "lemma") and raw_name:
        mods = set(m.group("mods").split())
        if "private" not in mods:
            ns = ".".join(nm for sk, nm in scope if sk == "namespace" and nm)
            pub.append(f"{ns}.{raw_name}" if (ns and "." not in raw_name) else raw_name)
if not pub:
    print("FAIL: No public theorems found!", file=sys.stderr)
    sys.exit(1)
print("\n".join(pub))
PY
)"
echo "Syntactic hygiene: PASS (0 sorry, 0 admit, 0 native_decide, 0 custom axiom, 0 unsafe, 0 #eval)"

# 2. Run Lean 4 kernel type-checker and capture #print axioms output
OUTPUT="$("${LEAN_BIN}" "${LEAN_FILE}" 2>&1)"
echo "${OUTPUT}"

# 3. Verify EVERY public theorem appeared in #print axioms (handling multiline wraps) and uses standard axioms ONLY
python3 - "${OUTPUT}" "${PUBLIC_THMS}" <<'PY'
import re, sys

output = sys.argv[1]
public_theorems = [x.strip() for x in sys.argv[2].splitlines() if x.strip()]
allowed = {"propext", "Classical.choice", "Quot.sound"}

# Normalize multiline wraps emitted by Lean 4 for long theorem names / axiom lists
joined = re.sub(r",\s*\n\s*", ", ", output)
joined = re.sub(r"depends on axioms:\s*\n\s*\[", "depends on axioms: [", joined)

parsed = {}
for line in joined.splitlines():
    s = line.strip()
    if "depends on axioms:" in s:
        m = re.search(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", s)
        if not m:
            print(f"FAIL: Unparseable #print axioms line (fail-closed): {s}", file=sys.stderr)
            sys.exit(1)
        thm = m.group(1).strip()
        used = {x.strip() for x in m.group(2).split(",") if x.strip()}
        bad = used - allowed
        if bad:
            print(f"FAIL: Disallowed kernel axioms {bad} in theorem '{thm}': {s}", file=sys.stderr)
            sys.exit(1)
        parsed[thm] = sorted(used)
    elif "does not depend on any axioms" in s:
        m0 = re.search(r"'([^']+)'\s+does not depend on any axioms", s)
        if not m0:
            print(f"FAIL: Unparseable zero-axiom line (fail-closed): {s}", file=sys.stderr)
            sys.exit(1)
        parsed[m0.group(1).strip()] = []

if not parsed:
    print("FAIL: No #print axioms lines captured!", file=sys.stderr)
    sys.exit(1)

# Verify 100% exact qualified coverage of every public theorem (no suffix wildcard)
missing = [thm for thm in public_theorems if thm not in parsed]
if missing:
    print(f"FAIL: Public theorems missing from #print axioms output: {missing}", file=sys.stderr)
    sys.exit(1)

print(f"=== PASS: {len(parsed)}/{len(public_theorems)} public theorems compiled & 100% axiom-checked (0 sorry, standard axioms ONLY) ===")
PY
