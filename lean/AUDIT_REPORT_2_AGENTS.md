# Dual-Perspective Independent Formal Audit Record — `lean/ProofCICore.lean`

> **Initial Audit Date:** November 27, 2026 (34 theorems)  
> **Independent Second-Pass Adversarial Review Date:** November 27, 2026 (expanded & sealed at **40 theorems**)  
> **Lean Toolchain:** `leanprover/lean4:v4.36.0` (native Apple Silicon ARM64, zero external dependencies)  
> **Audit Protocol:** Independent adversarial verification covering **Role #1 (*Lean 4 Statement-Gaming & Soundness Auditor*)** and **Role #2 (*Mathematical Fidelity Referee*)** performed by a separate review agent against the initial 34-theorem artifact, `lean/verify_lean.sh`, `proofci/lean_auditor.py`, and `paper_latex/main.tex`. Every finding below was reproduced with concrete counterexamples/exploits, patched, and re-verified to exit code `0`.

---

## 1. Role #1 — Lean 4 Statement-Gaming & Soundness Audit (`PASS`)

| Check | Result | Evidence |
| :--- | :---: | :--- |
| Zero `sorry` / `admit` / `sorryAx` | **PASS** | String- & comment-aware scanner in `verify_lean.sh` & `proofci/lean_auditor.py` + `40/40` `#print axioms` verified clean |
| Zero `native_decide` / `Lean.trustCompiler` / `Lean.ofReduceBool` / custom `axiom` / `unsafe` / `#eval` | **PASS** | All **40/40** public theorems explicitly matched in `#print axioms` (including multiline-wrapped outputs) and depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]` (`theorem_3c` uses zero axioms) |
| Division-by-zero (`x / 0 = 0`) protection | **PASS** | Every non-constant denominator (`q.den`, `tau`, `eta`, `(K : Rat)`) has an explicit strict positivity proof (`q.den_pos`, `htau : 0 < tau`, `heta : 0 < eta`, `hK : 0 < K`) |
| Non-vacuity witnesses for conditional theorems | **PASS** | 12 explicit compiled non-vacuity witnesses (`witness_thm1b`, `witness_thm1c_linear_p1`, `witness_thm1c_quadratic_p2`, `witness_thm1c_cubic_p3`, `witness_thm1d_K5_p2`, `witness_thm1f_K5_minimax_satisfies_iff`, `witness_thm2a_quadratic_at_10`, `witness_thm2b_rolling_exceeds_1`, `witness_thm2c_frozen_anchor_uniform`, `witness_thm2d_adversarial_interleaved`, `witness_thm4b_alpha_budget_005`, `witness_thm4c_tamper_detected`) |

### Findings Raised & Patches Applied (Independent Adversarial Review)
1. **Finding R1 (`verify_lean.sh` Multiline Axiom Skip — Critical):** Lean 4.36.0 wrapped `'ProofCI.theorem_2d_stateful_rsi_safety_and_utility_invariant' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]` across 3 lines, causing the prior single-line regex in `verify_lean.sh` to skip checking `theorem_2d`'s axioms completely.  
   - **Patch Applied:** Normalized multiline wraps in `lean/verify_lean.sh`, added fail-closed error on any unparseable `depends on axioms:` line, and enforced **100% theorem coverage** verifying every public `theorem`/`lemma` in `ProofCICore.lean` appears in `#print axioms`.
2. **Finding R2 (`lean_auditor.py` & Edge Static Pre-Screener — 6 Live Statement-Gaming Bypasses — Critical):** Adversarial red-teaming against live Lean 4.36.0 reproduced 6 bypasses: (a) mutating auxiliary `def Safe := True` without touching theorem signatures (`I3` bypass), (b) dead-code regex `True := trivial` checked against `:=`-stripped signatures (`I4` bypass), (c) indented theorems + `noncomputable axiom` bypassing both `I5` and `I2`, (d) default-argument `:=` inside `(k : Nat := 0)` truncating signatures (`I3`/`I4` bypass), (e) attributed `@[simp] theorem` invisible to extraction, and (f) `#eval IO.println` executing arbitrary code & injecting spoofed axiom lines.  
   - **Patch Applied:** Replaced brittle regex extraction in both `proofci/lean_auditor.py` and `saas_cloudflare/src/math/proofci.ts` with a namespace/section-aware balanced-delimiter parser that hashes both public theorem signatures AND public specification vocabulary (`def`, `structure`, `inductive`, `abbrev`, `class`, `instance`, `opaque`, `notation`, `macro`, `syntax`, `elab`), detects trivial `: True` conclusions directly on parsed types, blocks `#eval` prior to subprocess invocation, and verifies 100% `#print axioms` coverage across all extracted public theorems. Exact byte-for-byte SHA-256 hash parity verified between Python and TypeScript on `lean/ProofCICore.lean`.

---

## 2. Role #2 — Mathematical Fidelity Referee Audit (`PASS`)

### Finding Raised & Patch Applied
- **Finding M1 (Dimension-Free Theorem 1 IFF Fidelity Gap — Major):** `paper_latex/main.tex` Theorem 1 stated parts (1) pointwise gate equivalence and (2) global uniqueness of $\|\cdot\|_\infty$ for general finite dimension $K \ge 1$ (`[0, 1]^K`), while the initial `ProofCICore.lean` only proved parts (1)–(2) for fixed $K = 4$ (`RiskVec4`, `theorem_1a`/`theorem_1b`) and part (3) for general $K$.
  - **Patch Applied:** Added `InUnitCubeK`, `SingleModeHackImmuneK`, `ZeroFalseVetoK`, `minimaxK_le_iff`, `minimaxK_gt_iff`, `minimaxK_in_unit`, `theorem_1e_general_K_pointwise_gate_iff`, `theorem_1f_general_K_minimax_uniqueness_iff`, and concrete witness `witness_thm1f_K5_minimax_satisfies_iff` (bringing `ProofCICore.lean` to **40 public theorems**). All three parts of Theorem 1 are now 100% machine-checked for arbitrary finite dimension $K = k + 1 \ge 1$.

| Claim Boundary | Layer Assignment | Fidelity Status |
| :--- | :--- | :---: |
| Pointwise gate IFF, global uniqueness of `‖·‖_∞`, all-finite-$p$ ($p \in \mathbb{N}_{\ge 1}$) $L_p$ impossibility ($K = 4$ & arbitrary $K \ge 1$) | **Layer 1 (Lean 4 over `ℚ`, ordered-field proofs transferring verbatim to `ℝ`)** | **EXACT MATCH (`1A–1F`)** |
| $\Theta(T^2)$ erosion, $\Theta(T)$ rolling creep, $O(1)$ frozen-anchor ceiling, stateful promote-or-veto invariant | **Layer 1 (Lean 4 exact inductions on `T : Nat`)** | **EXACT MATCH (`2A–2D`)** |
| 5-check formal gate soundness IFF, 5-way minimal necessity, compiler-only 4/5 exploit blindness (abstract $\mathbb{B}^5$ model) | **Layer 1 (Lean 4 decidable finite structure proofs)** | **EXACT MATCH (`3A–3C`)** |
| Exact geometric alpha-spending closed form + strict `< α_max` infinite-horizon invariant + injective hash-chain tamper propagation | **Layer 1 (Lean 4 inductions on `Nat` / `List Nat`)** | **EXACT MATCH (`4A–4C`)** |
| Boole FWER probability bound, Student-$t_\nu$ $\mathrm{Q\text{-}DSR}_\nu^{\mathrm{rsi}}$ tail inversion, PAST-Bench control-episode power, empirical Inspect AI / OpenEvolve simulations | **Layers 2 & 3 (Analytical probability in `paper_latex/main.tex` & reproducible Python simulations in `sim/run_all_experiments.py`)** | **EXPLICITLY DEMARCATED — ZERO OVER-CLAIMING** |

### Final Re-Verification Result
- Command: `./lean/verify_lean.sh`
- Exit Code: **`0`**
- Public Theorems Verified: **`40 / 40`** (`100%` `#print axioms` coverage including multiline-wrapped `theorem_2d`, `0 sorry`, standard kernel axioms ONLY)
