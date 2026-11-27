#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${SCRIPT_DIR}"

echo "=== Compiling Proof-CI Preprint with Tectonic ==="
/opt/homebrew/bin/tectonic -X compile main.tex
cp -f main.pdf ProofCI_Preprint_Pierret_2026.pdf

echo "=== Building self-contained arXiv / HAL submission archive ==="
STAGE="$(mktemp -d)"
trap 'rm -rf "${STAGE}"' EXIT
mkdir -p "${STAGE}/figures"
cp main.tex references.bib "${STAGE}/"
cp ../sim/figures/fig*.png "${STAGE}/figures/"
# Rewrite figure paths for flat arXiv/HAL archive layout
python3 - "${STAGE}/main.tex" <<'PY'
import sys
p = sys.argv[1]
txt = open(p, encoding="utf-8").read().replace("../sim/figures/", "figures/")
open(p, "w", encoding="utf-8").write(txt)
PY
tar -czf ProofCI_arXiv_submission.tar.gz -C "${STAGE}" .
ls -lh ProofCI_Preprint_Pierret_2026.pdf ProofCI_arXiv_submission.tar.gz
