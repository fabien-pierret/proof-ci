#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${SCRIPT_DIR}"

STAGE="$(mktemp -d)"
BUILD_TMP="$(mktemp -d)"
trap 'rm -rf "${STAGE}" "${BUILD_TMP}"' EXIT

echo "=== Compiling Proof-CI Preprint with Tectonic (including .bbl export) ==="
/opt/homebrew/bin/tectonic -X compile main.tex -k -o "${BUILD_TMP}"
cp -f "${BUILD_TMP}/main.pdf" main.pdf
cp -f "${BUILD_TMP}/main.pdf" ProofCI_Preprint_Pierret_2026.pdf

echo "=== Building clean self-contained arXiv / HAL submission archive ==="
mkdir -p "${STAGE}/figures"
cp main.tex references.bib "${STAGE}/"
if [ -f "${BUILD_TMP}/main.bbl" ]; then
  cp "${BUILD_TMP}/main.bbl" "${STAGE}/main.bbl"
fi
cp ../sim/figures/fig*.png "${STAGE}/figures/"
# Rewrite figure paths for flat arXiv/HAL archive layout
python3 - "${STAGE}/main.tex" <<'PY'
import sys
p = sys.argv[1]
txt = open(p, encoding="utf-8").read().replace("../sim/figures/", "figures/")
open(p, "w", encoding="utf-8").write(txt)
PY
# Disable macOS AppleDouble (._*) resource-fork files so arXiv AutoTeX compiles cleanly
COPYFILE_DISABLE=1 tar --no-mac-metadata -czf ProofCI_arXiv_submission.tar.gz -C "${STAGE}" .
python3 - <<'PY'
import tarfile
with tarfile.open("ProofCI_arXiv_submission.tar.gz", "r:gz") as tf:
    names = [m.name for m in tf.getmembers()]
bad = [n for n in names if "/._" in n or n.startswith("._")]
assert not bad, f"macOS AppleDouble files leaked into arXiv tarball: {bad}"
assert "./main.tex" in names and "./main.bbl" in names and "./references.bib" in names, f"Missing core files: {names}"
print(f"Verified clean arXiv tarball: {len(names)} entries, 0 AppleDouble files, main.bbl included.")
PY
ls -lh ProofCI_Preprint_Pierret_2026.pdf ProofCI_arXiv_submission.tar.gz
