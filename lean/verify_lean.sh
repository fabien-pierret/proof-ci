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
code_no_print = "\n".join(
    line for line in code.splitlines() if not line.strip().startswith("#print axioms")
)
forbidden = re.findall(
    r"(?:\b(?:sorry|admit|sorryAx|native_decide|axiom|implemented_by|extern|unsafe|Lean\.trustCompiler|Lean\.ofReduceBool)\b|#eval\b)",
    code_no_print,
)
if forbidden:
    print(f"FAIL: Forbidden Lean tokens detected in executable code: {sorted(set(forbidden))}", file=sys.stderr)
    sys.exit(1)

# Collect all non-private theorem/lemma names (supporting indentation & attributes)
thm_re = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:private|protected|noncomputable|scoped|local)\s+)*)(?:theorem|lemma)\s+(?P<name>[A-Za-z_][A-Za-z0-9_'\.]*)"
)
pub = []
for m in thm_re.finditer(code_no_print):
    mods = set(m.group("mods").split())
    if "private" not in mods:
        pub.append(m.group("name"))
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

# Verify 100% coverage of every public theorem
missing = []
for thm in public_theorems:
    if not any(k == thm or k.endswith(f".{thm}") for k in parsed):
        missing.append(thm)
if missing:
    print(f"FAIL: Public theorems missing from #print axioms output: {missing}", file=sys.stderr)
    sys.exit(1)

print(f"=== PASS: {len(parsed)}/{len(public_theorems)} public theorems compiled & 100% axiom-checked (0 sorry, standard axioms ONLY) ===")
PY
