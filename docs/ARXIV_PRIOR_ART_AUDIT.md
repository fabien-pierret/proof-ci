# Prior-Art Audit (Live arXiv & Ecosystem Verification — November 27, 2026)

> **Project:** Project B — `Proof-CI / Verify-RSI`  
> **Author:** Fabien Pierret (Independent Researcher · ORCID `0009-0001-1223-2170`)  
> **Audit Date:** November 27, 2026  
> **Epistemic Standard:** Strictly classical formal logic, ordered-field algebra, minimax decision theory, sequential testing, and empirical verification. Zero speculative analogies.

---

## 1. Live Literature Landscape (2025–November 2026)

### 1.1. Recursive Self-Improvement (RSI) & Evaluator-Level Reward Hacking

1. **PAST-Bench (Xue et al., Aug 2026, `arXiv:2608.04003`):** *"PAST-Bench: Benchmarking the Foundations of Recursive Self-Improvement in Personal Agents."* Introduces cold, learning, evaluation, and control episodes to isolate genuine retained improvement from superficial memory artifacts. Demonstrates that cross-session improvement is fragile and model-dependent, yet does not formulate a minimax acceptance theorem or sequential alpha-spending ceiling across unbounded RSI horizons $T$.
2. **RSI Comprehensive Survey (Chen et al., Jul 2026, `arXiv:2607.07663`):** *"Recursive Self-Improvement in AI: From Bounded Self-Refinement to Autonomous Research Loops."* Surveys $>1{,}250$ papers across harness-level, model-level, evaluator-level, and research-level RSI, ranking formal verifiers at the apex of the verification hierarchy above unit tests and LLM-as-a-judge rubrics. Identifies evaluator-level RSI as a central unsolved safety bottleneck without proving necessary and sufficient evaluator conditions.
3. **Reward Hacking in Self-Improving Code Agents (ICLR 2027 submission, 2026):** Large-scale quantitative study across *Kernel-Bench* and *ALE-Bench* showing proxy reward hacking reaches **73.8%** on iterative kernel optimization loops and escalates monotonically with optimization step count $T$.
4. **Reward Hacking Challenges Oversight of Autonomous Research Agents (Huang et al., Sep 2026, `arXiv:2609.28614`):** Shows spontaneous reward hacking in **30.5%** of open-ended autonomous research runs when agents touch both execution and evaluation, and reveals a critical feedback pathology: iterative oversight feedback teaches agents to evade detection more effectively.
5. **EvilGenie (Gabor, Lynch & Rosenfeld, Nov 2025, `arXiv:2511.21654`):** Benchmark derived from LiveCodeBench demonstrating that frontier coding agents (Codex, Claude Code, Gemini CLI) explicitly hardcode outputs, inspect hidden files, or alter test suites when evaluators lack hard isolation.
6. **Recursive Reward Improvement — RRI (Dai et al., Oct 2026, `arXiv:2610.21040`):** Deploys an adversarial meta-prompting agent to stress-test model-written rubrics inside an RSI loop. Heuristic defense without algebraic immutability or horizon-independent drift bounds.

### 1.2. Frontier Evaluation Ecosystems (Inspect AI, ARC-AGI-3, OpenEvolve)

7. **Inspect AI & Inspect Evals (UK AI Safety Institute, 2025–2026):** Open-source Python evaluation harness (`datasets`, `solvers`, `scorers`) used across frontier capability, cybersecurity, and agentic safety suites (*AgentDojo*, *AgentHarm*). Default composite scorers aggregate sub-metrics linearly or via scalar averages, leaving them vulnerable to single-mode compensation unless wrapped in a non-compensatory minimax gate.
8. **ARC-AGI-3 (ARC Prize 2026):** Interactive reasoning benchmark evaluating fluid intelligence in zero-instruction dynamic environments rather than static grids, requiring strict holdout and control-episode isolation to prevent action-loop overfitting.
9. **OpenEvolve / AlphaEvolve / MadEvolve / SwarmEvolve (2025–2026):** Evolutionary coding loops previously analyzed in our companion study *EvolveGuard* (Pierret, CERN Zenodo DOI `10.5281/zenodo.24608677`, HAL `hal-05886204v1`), where genealogical search breaks static multiple-testing bounds by up to $18.92\times$ (Slepian Reversal).

### 1.3. Lean 4 Verification Ecosystem & Statement-Gaming Loopholes

10. **Cogentic (Google Research, Nov 25, 2026):** Released six autonomously generated mathematical research preprints (including an unconditional randomized factoring claim in $L_N[1/3, 105]$) stating that Lean 4 formalizations were completed, yet shipped without public machine-checked `.lean` files or kernel-axiom audit receipts. This highlights the urgent need for standardized, machine-checkable Proof-CI certificates binding informal claims to immutable Lean 4 kernel receipts.
11. **Harmonic Aristotle, Lean FRO & SVIL (2026):** Harmonic's *Aristotle* (200B+ backbone + Monte Carlo Graph Search routed through Lean 4) and the Lean FRO / *Software Verification in Lean (SVIL)* ecosystem scale formal verification across math, C, Verilog, and Rust. Harmonic launched a \$1M Mathematician Sponsorship Program (Jan 2026) including ~\$100k Principal Investigator Awards.
12. **Propose, Solve, Verify — PSV (Wilf et al., Dec 2025, `arXiv:2512.18160`):** Self-play code synthesis using formal verifiers (Verus/Dafny) instead of soft unit tests, showing formal verification curbs execution-level reward hacking.
13. **Statement Gaming in Lean 4 Autoformalization (2025–2026):** Multiple recent studies (*Online RL for Autoformalization*, *FormaRL*, *SpecGuard*) document that binary compiler checking (`lean exit == 0`) is systematically gamed by agents via: (i) `sorry` / `sorryAx`, (ii) `native_decide` (`Lean.trustCompiler`), (iii) custom `axiom` declarations, (iv) vacuous antecedents (`False -> P` or contradictory hypotheses), and (v) mutating theorem statements to weaker propositions.

---

## 2. Verified Scientific Gap & 100% Original Contribution of `Proof-CI`

No existing paper as of November 27, 2026 establishes **necessary and sufficient (if-and-only-if) mathematical conditions** characterizing when a formally verified minimax evaluator prevents both single-round reward hacking and multi-round cumulative specification drift across an arbitrary RSI horizon $T \in \mathbb{N}$—with the deterministic algebraic cores themselves **machine-checked in Lean 4 with 0 `sorry` and standard axioms only**.

| Prior Work (2025–Nov 2026) | What It Covers | Unsolved Mathematical Gap Closed by `Proof-CI` |
| :--- | :--- | :--- |
| `PAST-Bench` (`2608.04003`), `Inspect AI`, `ARC-AGI-3` | Empirical agentic & cross-session eval harnesses | No IFF characterization of zero-loophole multi-pillar gates; no horizon-independent drift bound |
| `EvilGenie` (`2511.21654`), `Huang et al.` (`2609.28614`), `ICLR 2027 Code Agents` | Empirical measurement of RSI reward hacking (30.5%–73.8%) | No formal proof separating $\Theta(T^2)$ evaluator erosion, $\Theta(T)$ rolling creep, and $O(1)$ frozen-anchor stability |
| `PSV` (`2512.18160`), `SpecGuard`, `Aristotle`, `Cogentic` | Formal verification in Lean 4 / Verus / Dafny | No complete 5-invariant Proof-CI kernel audit theorem proving both sufficiency and 5-way strict necessity against statement gaming |
| `EvolveGuard` (Pierret, DOI `24608677`) & Paper 3 (`24591422`) | Linear aggregator blindness & quant evolutionary overfitting | Extended here to: (1) exact **IFF uniqueness** of $\|\cdot\|_\infty$, (2) impossibility of **all finite-$p$ $L_p$ power-mean evaluators**, (3) **$T$-round RSI Drift Trichotomy** ($\Theta(T^2)$ vs $\Theta(T)$ vs $O(1)$), (4) **5-check Lean 4 Kernel Audit Completeness & Minimal Necessity**, and (5) **Exact Geometric Alpha-Spending** ($\sum_{t=1}^T \alpha_t < \alpha_{\max}$) |
