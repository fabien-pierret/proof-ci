#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_FILE="${SCRIPT_DIR}/ProofCICore.lean"
LEAN_BIN="${LEAN_BIN:-/opt/homebrew/bin/lean}"

echo "=== Proof-CI Lean 4 Formal Verification & Axiom Audit ==="
echo "Toolchain: $("${LEAN_BIN}" --version)"
echo "Target:    ${LEAN_FILE}"

# 1. Strip Lean block/line comments properly and check for forbidden keywords in code
python3 - "${LEAN_FILE}" <<'PY'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
# Strip nested /- ... -/ block comments and -- line comments
out = []
i, n, depth = 0, len(src), 0
while i < n:
    if depth == 0 and src[i:i+2] == "--":
        while i < n and src[i] != "\n":
            i += 1
        continue
    if src[i:i+2] == "/-":
        depth += 1
        i += 2
        continue
    if depth > 0 and src[i:i+2] == "-/":
        depth -= 1
        i += 2
        continue
    if depth == 0:
        out.append(src[i])
    i += 1
code = "".join(out)
# Exclude `#print axioms` lines from the syntactic `axiom` check
code_no_print = "\n".join(
    line for line in code.splitlines() if not line.strip().startswith("#print axioms")
)
forbidden = re.findall(r"\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b", code_no_print)
if forbidden:
    print(f"FAIL: Forbidden Lean tokens detected in executable code: {sorted(set(forbidden))}", file=sys.stderr)
    sys.exit(1)
print("Syntactic hygiene: PASS (0 sorry, 0 admit, 0 native_decide, 0 custom axiom)")
PY

# 2. Run Lean 4 kernel type-checker and capture #print axioms output
OUTPUT="$("${LEAN_BIN}" "${LEAN_FILE}" 2>&1)"
echo "${OUTPUT}"

# 3. Verify EVERY axiom dependency is strictly within {propext, Classical.choice, Quot.sound}
python3 - "${OUTPUT}" <<'PY'
import re, sys
output = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l.strip() for l in output.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
if not lines:
    print("FAIL: No #print axioms lines captured!", file=sys.stderr)
    sys.exit(1)
for l in lines:
    m = re.search(r"depends on axioms: \[(.*)\]", l)
    if m:
        used = {x.strip() for x in m.group(1).split(",") if x.strip()}
        bad = used - allowed
        if bad:
            print(f"FAIL: Disallowed kernel axioms {bad} in line: {l}", file=sys.stderr)
            sys.exit(1)
print(f"=== PASS: {len(lines)} public theorems compiled with 0 sorry & standard kernel axioms ONLY ===")
PY
