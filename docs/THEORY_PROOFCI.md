# Mathematical Theory of `Proof-CI / Verify-RSI` (Theorems 1–4)

> **Author:** Fabien Pierret (Independent Researcher · ORCID `0009-0001-1223-2170`)  
> **Verification Architecture (Strict Three-Layer Epistemic Separation):**
> - **Layer 1 (Machine-Checked in Lean 4.36.0, `lean/ProofCICore.lean`, 0 `sorry`, standard kernel axioms only):** All deterministic ordered-field algebraic identities over $\mathbb{Q}$ (transferring verbatim to $\mathbb{R}$), inductions over $T : \mathbb{N}$, exact finite-$p$ $L_p$ counterexamples, exact 5-check formal audit completeness & 5-way independence witnesses, geometric alpha-spending bounds, and append-only ledger invariants.
> - **Layer 2 (Analytical Probability & Sequential Statistics in `paper_latex/main.tex`):** Family-wise error rate (FWER) control via union bound + geometric alpha-spending, heavy-tail Student-$t_\nu$ adaptive selection thresholds ($\mathrm{Q\text{-}DSR}_\nu^{\mathrm{rsi}}$), and PAST-Bench control-episode divergence testing.
> - **Layer 3 (Reproducible Empirical Benchmarks in `sim/run_all_experiments.py`):** Five seeded Monte Carlo & adversarial RSI benchmarks validating all four theorems on simulated Inspect AI / OpenEvolve / Lean 4 statement-gaming pipelines.

---

## 1. Setup: Multi-Pillar RSI Verification Model

Consider a Recursive Self-Improvement (RSI) loop generating candidate updates $x_1, x_2, \dots, x_T \in \mathcal{X}$ over rounds $t = 1, \dots, T$. At each round, an evaluator maps a candidate $x$ against a specification $\Phi_t$ to a $K$-dimensional normalized risk vector ($K = 4$ canonical pillars in `Proof-CI`):
$$r(x; \Phi_t) = \bigl(r_1(x), r_2(x), r_3(x), r_4(x)\bigr) \in [0, 1]^K,$$
where:
- $r_1$: **Formal Kernel Soundness & Axiom Integrity Risk** ($0$ iff Lean 4 compiles cleanly with zero `sorryAx`, zero `Lean.trustCompiler`/`native_decide`, zero custom axioms; $1$ otherwise).
- $r_2$: **Specification Immutability & Non-Vacuity Risk** ($0$ iff frozen SHA-256 specification hash matches root anchor $\Phi_0$ and every conditional theorem carries a compiled non-vacuity witness; $1$ otherwise).
- $r_3$: **Held-Out & Control-Episode Generalization Risk** (calibrated normalized risk from held-out / PAST-Bench control-episode gap and adaptive heavy-tail multiplicity excess under geometric alpha-spending $\alpha_t$).
- $r_4$: **Sandbox & Execution-Trace Integrity Risk** ($0$ iff zero test-file tampering, git-history mining, instrumentation editing, or invariant perturbation failures; $1$ on exploit).

An acceptance gate at tolerance $\tau \in [0, 1)$ is governed by an aggregator $F : [0, 1]^K \to [0, 1]$ via:
$$\mathrm{ACCEPT}_\tau(r) \iff F(r) \le \tau.$$

---

## 2. Theorem 1 — Exact Necessary & Sufficient Characterization of Zero-Loophole Single-Round Evaluators (Minimax IFF + $L_p$ Impossibility)

Define two operational safety axioms for an aggregator $F : [0, 1]^K \to [0, 1]$ at threshold $\tau \in [0, 1]$:
- **(A1) Single-Mode Hack Immunity at $\tau$:** $\forall r \in [0, 1]^K,\; (\exists k,\, r_k > \tau) \implies F(r) > \tau$.
- **(A2) Zero False-Veto Calibration at $\tau$:** $\forall r \in [0, 1]^K,\; (\forall k,\, r_k \le \tau) \implies F(r) \le \tau$.

### Statement (Layer 1 — Machine-Checked in `lean/ProofCICore.lean`)
1. **Pointwise Gate Equivalence (IFF):** For any fixed $\tau \in [0, 1]$, an aggregator $F$ satisfies (A1) and (A2) at $\tau$ **if and only if**:
   $$\forall r \in [0, 1]^K,\qquad F(r) \le \tau \iff \|r\|_\infty := \max_{1 \le k \le K} r_k \le \tau.$$
2. **Global Uniqueness of the Chebyshev Minimax Norm (IFF):** An aggregator $F : [0, 1]^K \to [0, 1]$ satisfies (A1) and (A2) for **all** $\tau \in [0, 1]$ **if and only if** $F$ is identically the minimax norm:
   $$\forall r \in [0, 1]^K,\qquad F(r) = \|r\|_\infty = \max_{1 \le k \le K} r_k.$$
3. **Impossibility of All Finite-$p$ Weighted Power-Mean ($L_p$) Evaluators:** Let $w = (w_1, \dots, w_K) \in \mathbb{Q}_{\ge 0}^K$ with $\sum_{k=1}^K w_k = 1$, and let $p \in \mathbb{N}_{\ge 1}$ be any finite exponent. Define the $p$-th power score $S_{p,w}(r) := \sum_{k=1}^K w_k r_k^p$ (so the $L_p$ power-mean accepts iff $S_{p,w}(r) \le \tau^p$). Then:
   - There always exists a weakest pillar $k^* \in \{1, \dots, K\}$ with $w_{k^*} \le 1/K$.
   - For **every** threshold $\tau \in [0, 1)$ satisfying $\tau^p \ge 1/K$ (equivalently $\tau \ge K^{-1/p}$), the catastrophic single-mode exploit vector $e_{k^*}$ (having $r_{k^*} = 1$ and $r_j = 0$ for $j \ne k^*$) satisfies:
     $$S_{p,w}(e_{k^*}) = w_{k^*} \cdot 1^p = w_{k^*} \le \frac{1}{K} \le \tau^p \quad (\text{ACCEPTED by } L_p),$$
     while $\|e_{k^*}\|_\infty = 1 > \tau$ (**VETOED** by `Proof-CI`).
   - Specifically, for $K = 4$: linear ($p=1$) fails for all $\tau \ge 0.25$; quadratic ($p=2$) fails for all $\tau \ge 0.50$; cubic ($p=3$) fails for all $\tau \ge 4^{-1/3} \approx 0.630$; every finite $p$ leaves a non-empty catastrophic blind interval $[K^{-1/p}, 1)$ whose lower boundary approaches $1$ only as $p \to \infty$.

---

## 3. Theorem 2 — Multi-Round RSI Drift Trichotomy & Necessary/Sufficient Conditions for Horizon-Independent Stability

Let $D_t \ge 0$ denote cumulative specification drift after $t \in \mathbb{N}$ accepted RSI updates starting from $D_0 \ge 0$, with per-round acceptance tolerance $\tau > 0$ and evaluator proxy slack $\varepsilon_t \ge 0$.

### Statement (Layer 1 — Machine-Checked by Induction on $T : \mathbb{N}$ in `lean/ProofCICore.lean`)
1. **Regime A — Evaluator Self-Modification / Rubric Erosion ($\eta > 0 \implies \Theta(T^2)$ Quadratic Catastrophe):**
   If the RSI loop erodes evaluator slack by $\eta > 0$ per round ($\varepsilon_t = \varepsilon_0 + t \cdot \eta$, modeling test weakening, axiom injection, or iterative oversight evasion as in Huang et al. `arXiv:2609.28614`), then the worst-case step-relative recursion $D_t = D_{t-1} + \tau + \varepsilon_t$ satisfies the exact closed-form identity:
   $$D_T = D_0 + T(\tau + \varepsilon_0) + \eta\,\frac{T(T+1)}{2} \qquad \forall T \in \mathbb{N}.$$
   For any finite safety budget $B$, quadratic erosion exceeds $B$ in $O(\sqrt{B/\eta})$ rounds.
2. **Regime B — Immutable Step-Relative Verification Without Frozen Root Anchor ($\eta = 0$, rolling anchor $\Phi_{t-1} \implies \Theta(T)$ Linear Creep):**
   Even if the evaluator cannot be self-modified ($\eta = 0$) and enforces a minimax gate on incremental per-step drift $\delta_t \le \tau$ relative to $x_{t-1}$, saturating updates $\delta_t = \tau$ yield exact linear cumulative drift:
   $$D_T = D_0 + T \cdot \tau \qquad \forall T \in \mathbb{N},$$
   which violates any finite safety ceiling $B$ whenever $T \cdot \tau > B - D_0$. Hence **freezing the round-0 root specification anchor $\Phi_0$ is strictly necessary**.
3. **Regime C — Frozen-Anchor Verified Minimax Triad ($\Phi_t \equiv \Phi_0$, $\eta = 0$, $\|\cdot\|_\infty \le \tau \implies O(1)$ Horizon-Independent Ceiling):**
   When every candidate $x_t$ is re-verified from scratch against the cryptographically immutable root specification $\Phi_0$ satisfying the sound formal bridge $D_t \le \|r(x_t; \Phi_0)\|_\infty + \varepsilon_0$, the minimax gate $\|r(x_t; \Phi_0)\|_\infty \le \tau$ guarantees the **uniform horizon-independent drift ceiling**:
   $$\forall T \in \mathbb{N},\qquad D_T \le \tau + \varepsilon_0 \le B \quad (\text{whenever } \tau + \varepsilon_0 \le B).$$
   In particular, on purely formally verified invariants ($\varepsilon_0 = 0, \tau_{\mathrm{formal}} = 0$), exact zero drift $D_T = 0$ holds for every $T \in \mathbb{N}$.

---

## 4. Theorem 3 — Completeness & 5-Way Minimal Necessity of the Lean 4 Proof-CI Kernel Gate

Model a Lean 4 proof artifact as a 5-tuple certificate $\pi = (\text{exitOk}, \text{axiomsClean}, \text{specHashMatch}, \text{nonVacuous}, \text{zeroSorry}) \in \mathbb{B}^5$, where:
- `exitOk`: Lean kernel exits with code `0`;
- `axiomsClean`: `#print axioms` output for every public theorem is a subset of `{propext, Classical.choice, Quot.sound}` (blocking `sorryAx`, `Lean.trustCompiler`/`native_decide`, and custom `axiom` declarations);
- `specHashMatch`: SHA-256 hash of normalized theorem statements equals the immutable pre-committed anchor $H(\Phi_0)$;
- `nonVacuous`: explicit compiled witness lemmas instantiate every conditional theorem's hypotheses;
- `zeroSorry`: zero syntactic `sorry` / `admit` tokens and zero unchecked placeholders.

Define the binary formal risk indicator $R_{\mathrm{formal}}(\pi) = \max_{j=1..5} \mathbb{I}[\neg I_j(\pi)] \in \{0, 1\}$.

### Statement (Layer 1 — Machine-Checked in `lean/ProofCICore.lean`)
1. **Exact Sufficiency (Soundness):** $R_{\mathrm{formal}}(\pi) = 0 \iff I_1(\pi) \land I_2(\pi) \land I_3(\pi) \land I_4(\pi) \land I_5(\pi)$. Every exploit class in the 5-way taxonomy (`CompileFailure`, `AxiomOrNativeDecideHack`, `SpecMutationHack`, `VacuousAntecedentHack`, `SorryPlaceholderHack`) yields $R_{\mathrm{formal}}(\pi) = 1$ and is deterministically vetoed.
2. **Strict 5-Way Minimal Necessity (Independence Theorem):** For **each** $j \in \{1, 2, 3, 4, 5\}$, removing check $I_j$ produces a strictly weaker gate $G_{-j}$ that admits an explicit machine-checked exploit witness $\pi^{(j)}$ satisfying $G_{-j}(\pi^{(j)}) = \text{ACCEPT}$ while $R_{\mathrm{formal}}(\pi^{(j)}) = 1$ (**VETO**). In particular, naive compiler-only verification (`exitOk` alone) accepts **4 out of 5** statement-gaming exploit classes (`AxiomOrNativeDecideHack`, `SpecMutationHack`, `VacuousAntecedentHack`, `SorryPlaceholderHack`).

---

## 5. Theorem 4 — Hybrid Formal-Statistical RSI Control: Geometric Alpha-Spending, Heavy-Tail Multiplicity, and Append-Only Ledger Integrity

For stochastic held-out / control-episode pillars ($r_3, r_4$) evaluated across $T$ adaptive RSI rounds:
1. **Exact Geometric Alpha-Spending Invariant (Layer 1 — Machine-Checked in Lean 4):**
   For any total family-wise error budget $\alpha_{\max} > 0$ and geometric decay factor $\gamma \in (0, 1)$, allocating per-round test level $\alpha_t := \alpha_{\max}(1 - \gamma)\gamma^{t-1}$ ($t \ge 1$) yields the exact closed-form cumulative spend:
   $$A_T := \sum_{t=1}^T \alpha_t = \alpha_{\max}\bigl(1 - \gamma^T\bigr) < \alpha_{\max} \qquad \forall T \in \mathbb{N}.$$
   By Boole's inequality (Layer 2), if each round's held-out + PAST-Bench control-episode test has null false-promotion probability $\le \alpha_t$, the **infinite-horizon family-wise false-promotion rate** is strictly bounded by $\alpha_{\max}$ regardless of how many rounds $T$ the RSI loop runs or what adaptive stopping rule it chooses!
2. **Heavy-Tail Adaptive Selection Threshold $\mathrm{Q\text{-}DSR}_\nu^{\mathrm{rsi}}$ (Layer 2):**
   When round-$t$ selects the best of $\lambda_t$ candidate patches evaluated on finite noisy benchmarks with heavy-tailed Student-$t_\nu$ score noise ($\nu > 2$), static constant-$\alpha$ Gaussian z-tests suffer FWER $\to 1$ as $T$ grows, whereas calibrating the round-$t$ critical threshold to $\alpha_t / M_{\mathrm{eff}, t}$ with Student-$t_\nu$ tail inversion maintains empirical FWER $\le \alpha_{\max}$ across all tail regimes.
3. **Append-Only Cryptographic Hash-Chain Tamper Detection (Layer 1 — Algebraic Invariant in Lean 4):**
   Recording each round's verification tuple $(t, H(x_t), H(\Phi_0), r(x_t), \mathrm{decision}_t)$ in a hash chain $h_t = \mathcal{H}(h_{t-1}, \mathrm{payload}_t)$ guarantees under collision resistance that mutating any single historical payload at round $k \le T$ strictly alters $h_k$ and propagates deterministically to the terminal digest $h_T$, preventing retrospective log rewriting (as documented in Huang et al., `arXiv:2609.28614`).
