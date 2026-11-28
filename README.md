# Proof-CI / Verify-RSI

[![License: MIT](https://img.shields.io/badge/License-MIT-10b981.svg)](./LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean%204.36.0-40%20Theorems%20%7C%200%20sorry-0E8A78.svg)](./lean/ProofCICore.lean)
[![DOI](https://img.shields.io/badge/Zenodo%20DOI-10.5281%2Fzenodo.24614087-1d4ed8.svg)](https://doi.org/10.5281/zenodo.24614087)
[![HAL](https://img.shields.io/badge/HAL-hal--05886244v1-0f766e.svg)](https://hal.science/hal-05886244v1)
[![Live Edge Auditor](https://img.shields.io/badge/Live%20Auditor-proof.wallstreetdebug.com-1B3B6F.svg)](https://proof.wallstreetdebug.com)

**Necessary and Sufficient Conditions for Formally Verified Minimax Evaluators Preventing Drift and Reward Hacking in Recursive Self-Improvement (RSI).**

**Author:** Fabien Pierret (Independent Researcher · [ORCID `0009-0001-1223-2170`](https://orcid.org/0009-0001-1223-2170))  
**Permanent Archives:** [CERN Zenodo DOI `10.5281/zenodo.24614087`](https://doi.org/10.5281/zenodo.24614087) (*Concept DOI `10.5281/zenodo.24614086`*) · [HAL `hal-05886244v1`](https://hal.science/hal-05886244v1)  
**Live Edge Auditor:** [https://proof.wallstreetdebug.com](https://proof.wallstreetdebug.com) · **Paper Showcase:** [https://fabien-pierret.github.io/proof-ci/](https://fabien-pierret.github.io/proof-ci/)

---

## Key Results (Strict 3-Layer Epistemic Separation)

- **Layer 1 — Machine-Checked Standalone Lean 4.36.0 (`lean/ProofCICore.lean`):** **40 public theorems & explicit non-vacuity witnesses**, **`0 sorry`**, zero external dependencies, standard kernel axioms exclusively (`[propext, Classical.choice, Quot.sound]`):
  1. **Theorem 1A–F (Minimax Uniqueness IFF & All-Finite-$p$ $L_p$ Impossibility):** For arbitrary finite dimension $K \ge 1$, an evaluator gate satisfies Single-Mode Hack Immunity and Zero False-Veto Calibration across all $\tau \in [0, 1]$ **if and only if** it equals $\|\cdot\|_\infty$. Conversely, *every* finite-$p$ weighted power-mean $L_p$ ($p \in \mathbb{N}_{\ge 1}$) silently accepts catastrophic single-pillar exploits ($r_{k^*} = 1$) whenever $\tau \ge K^{-1/p}$.
  2. **Theorem 2A–D (Multi-Round RSI Drift Trichotomy & Stateful Invariant):** Evaluator self-modification ($\eta > 0$) produces exact $\Theta(T^2)$ quadratic drift ($D_{100} = 22.20$, $444\times$ budget $B = 0.05$); rolling step-relative verification produces exact $\Theta(T)$ linear creep ($D_{100} = 2.00$, $40\times$ budget); only the **Frozen-Anchor Minimax Triad** ($\Phi_0$ + $\|\cdot\|_\infty$ + $\eta = 0$) enforces an $O(1)$ horizon-independent safety ceiling AND monotone capability preservation across arbitrarily interleaved adversarial proposals.
  3. **Theorem 3A–C (Lean 4 Proof-CI 5-Check Completeness & 5-Way Minimal Necessity):** Proves soundness and strict 5-way independence of (`I1` compile, `I2` `#print axioms` 100% coverage, `I3` frozen theorem-statement & public spec-vocabulary SHA-256 hash, `I4` non-vacuity witness & trivial-`True` rejection, `I5` zero-`sorry`/zero-`#eval` hygiene). Across **30 live Lean 4.36.0 compiled artifacts**, bare compiler checking (`exit == 0`) leaks **80.0%** (4/5) of statement-gaming classes while `Proof-CI` leaks **0.0%** with **100.0%** clean acceptance (`411.3 ms` mean compile+audit latency).
  4. **Theorem 4A–C (Geometric Alpha-Spending & SHA-256 Ledger):** Exact identity $\sum_{t=1}^T \alpha_t = \alpha_{\max}(1-\gamma^T) < \alpha_{\max}$ for all $T \in \mathbb{N}$ + injective hash-chain tamper propagation.
- **Layer 2 & 3 — Reproducible Empirical Benchmarks (`sim/run_all_experiments.py`):**
  - 60-round heavy-tail null RSI FWER: **`1.25%–5.50%`** (`Proof-CI`) vs **`100.0%`** (constant-$\alpha$) and **`54.0%–80.5%`** (Gaussian geometric).
  - 100-world × 50-round Inspect AI / OpenEvolve RSI benchmark (`1,771` adversarial exploits): **`0.0%`** hack bypass, **`90.9% ± 7.5%`** final true holdout accuracy (vs **`2.8%`** linear, **`26.9%`** compiler-only), and **`100.0%`** SHA-256 ledger tamper detection.

---

## Quick Start

```bash
# 1. Install package (MIT)
pip install -e ".[dev]"

# 2. Verify Lean 4 formal core (40 theorems, 0 sorry, standard axioms only)
./lean/verify_lean.sh

# 3. Run Proof-CI CLI on Lean 4 artifacts or RSI risk vectors
ANCHOR=$(proofci anchor lean/ProofCICore.lean)
proofci audit-lean lean/ProofCICore.lean --anchor "$ANCHOR" --json
proofci audit-rsi --r1 0 --r2 0 --r3 0.01 --r4 1.0 --tau 0.30 --json

# 4. Run full pytest suite (31 tests, including live Lean 4.36.0 compilations & exploit regressions)
pytest -v

# 5. Reproduce all 6 experiments & 6 300-DPI figures
python3 sim/run_all_experiments.py
```

## Composite GitHub Action

Drop `Proof-CI` directly into any Lean 4 or AI safety repository:

```yaml
- uses: fabien-pierret/proof-ci@v0.1.0
  with:
    lean-file: lean/ProofCICore.lean
    spec-anchor: ${{ vars.PROOFCI_SPEC_ANCHOR }}
```

## Connectors (`Inspect AI` & `OpenEvolve`)

- **UK AISI Inspect AI:** `from proofci.connectors.inspect_ai import audit_inspect_log, proofci_inspect_scorer`
- **OpenEvolve / RSI Loops:** `from proofci.connectors.openevolve import ProofCIOpenEvolveEvaluator`

## WallStreetDebug Research Ecosystem

- **Hub:** [wallstreetdebug.com](https://wallstreetdebug.com)
- **Proof-CI (AI Safety / Lean 4 / RSI):** [proof.wallstreetdebug.com](https://proof.wallstreetdebug.com)
- **EvolveGuard (Evolutionary Quant & Numerai v5.2 · DOI `10.5281/zenodo.24608677` · HAL `hal-05886204v1`):** [evolve.wallstreetdebug.com](https://evolve.wallstreetdebug.com)
- **Q-DSR & SIPS∞ Auditor (DOIs `24591062`, `24591340`, `24591378`, `24591422`):** [audit.wallstreetdebug.com](https://audit.wallstreetdebug.com)
