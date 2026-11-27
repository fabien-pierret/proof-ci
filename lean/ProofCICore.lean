/-!
# Proof-CI / Verify-RSI — Machine-Checked Lean 4 Algebraic Core (0 sorry)

Author: Fabien Pierret (Independent Researcher, ORCID: 0009-0001-1223-2170)
Companion Preprint: "Proof-CI: Necessary and Sufficient Conditions for Formally Verified
  Minimax Evaluators Preventing Drift and Reward Hacking in Recursive Self-Improvement"

Scope & Verification Statement (Strict 3-Layer Epistemic Separation):
  This self-contained, zero-dependency Lean 4 (`v4.36.0`) module formally verifies—using
  standard Lean kernel axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`; zero `sorryAx`,
  zero `native_decide`/`Lean.trustCompiler`, zero custom axioms)—the deterministic ordered-field
  algebraic cores over `ℚ` (transferring verbatim to `ℝ`) and exact discrete/inductive laws of:
    - Theorem 1A: Exact Pointwise Gate Equivalence (IFF) for Single-Mode Hack Immunity & Zero False-Veto
    - Theorem 1B: Exact Global Uniqueness (IFF) of the Chebyshev Minimax Norm `‖r‖_∞` on `[0, 1]^4`
    - Theorem 1C–D: Universal Impossibility of ALL Finite-p Weighted Power-Mean (`L_p`, `p ≥ 1`) Evaluators
                    both for `K = 4` AND for arbitrary finite dimension `K ≥ 1` (`Fin (k + 1) → ℚ`)
    - Theorem 1E–F: Dimension-Free Pointwise Gate Equivalence (IFF) & Global Uniqueness (IFF) of
                    `minimaxK` on `[0, 1]^K` for ALL `K = k + 1 ≥ 1`
    - Theorem 2A: Exact `Θ(T²)` Quadratic Drift Catastrophe under Evaluator Self-Modification (`η > 0`)
    - Theorem 2B: Exact `Θ(T)` Linear Drift Creep under Unanchored Step-Relative Verification (`Φ_{t-1}`)
    - Theorem 2C–D: Exact `O(1)` Horizon-Independent Drift Ceiling (`Φ_0`) & Stateful RSI Promote-or-Veto
                    Inductive Invariant (Safety Ceiling + Monotone Capability Preservation under Adversarial Proposals)
    - Theorem 3A–C: Lean 4 Proof-CI 5-Check Completeness, 5-Way Minimal Necessity & Compiler-Only Blindness
    - Theorem 4A–B: Exact Geometric Alpha-Spending Closed Form & Infinite-Horizon Strict Budget Invariant
    - Theorem 4C: Append-Only Hash-Chain Tamper Detection under Injective Compression (`pairHash` witness)

  Stochastic / statistical extensions (Boole union bound on probability spaces, heavy-tail Student-t_ν
  adaptive selection Q-DSR_ν^rsi, PAST-Bench control-episode power, and empirical RSI benchmarks)
  are proved analytically in `paper_latex/main.tex` and validated reproducibly in
  `sim/run_all_experiments.py`.

Anti-Statement-Gaming Hygiene:
  1. Every denominator appearing in a quotient is explicitly constant > 0 or proven > 0,
     eliminating Lean's totalized `x / 0 = 0` loophole.
  2. Explicit machine-checked non-vacuity witnesses are provided for EVERY conditional theorem.
  3. `#print axioms` is emitted for EVERY public theorem for complete kernel transparency.
-/

namespace ProofCI

-- ============================================================================
-- SECTION 0: CORE STRUCTURES & HELPER ARITHMETIC OVER EXACT RATIONALS
-- ============================================================================

/-- 4-pillar normalized verification risk vector in `[0, 1]^4`. -/
structure RiskVec4 where
  r1 : Rat  -- Pillar 1: Formal kernel soundness & axiom integrity
  r2 : Rat  -- Pillar 2: Specification immutability & non-vacuity
  r3 : Rat  -- Pillar 3: Held-out & control-episode generalization / multiplicity
  r4 : Rat  -- Pillar 4: Sandbox & execution-trace integrity
  deriving DecidableEq, Repr

/-- Membership predicate for the unit hypercube `[0, 1]^4`. -/
def InUnitCube4 (r : RiskVec4) : Prop :=
  (0 : Rat) ≤ r.r1 ∧ r.r1 ≤ 1 ∧
  (0 : Rat) ≤ r.r2 ∧ r.r2 ≤ 1 ∧
  (0 : Rat) ≤ r.r3 ∧ r.r3 ≤ 1 ∧
  (0 : Rat) ≤ r.r4 ∧ r.r4 ≤ 1

/-- Non-negative simplex weights (`w_k ≥ 0`, `∑ w_k = 1`). -/
def IsSimplexWeights4 (w : RiskVec4) : Prop :=
  (0 : Rat) ≤ w.r1 ∧ (0 : Rat) ≤ w.r2 ∧ (0 : Rat) ≤ w.r3 ∧ (0 : Rat) ≤ w.r4 ∧
  w.r1 + w.r2 + w.r3 + w.r4 = 1

/-- Chebyshev minimax norm `‖r‖_∞ = max(r1, r2, r3, r4)`. -/
def minimax4 (r : RiskVec4) : Rat :=
  max (max r.r1 r.r2) (max r.r3 r.r4)

/-- Natural-number exponentiation over exact rationals (`x^n`). -/
def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow x n * x

/-- Weighted `L_p` power-mean score `S_{p,w}(r) = ∑_{k=1}^4 w_k r_k^p`. -/
def lpScore4 (w r : RiskVec4) (p : Nat) : Rat :=
  w.r1 * ratPow r.r1 p + w.r2 * ratPow r.r2 p + w.r3 * ratPow r.r3 p + w.r4 * ratPow r.r4 p

/-- Canonical single-mode catastrophic exploit vectors `e_1, e_2, e_3, e_4`. -/
def e1 : RiskVec4 := ⟨1, 0, 0, 0⟩
def e2 : RiskVec4 := ⟨0, 1, 0, 0⟩
def e3 : RiskVec4 := ⟨0, 0, 1, 0⟩
def e4 : RiskVec4 := ⟨0, 0, 0, 1⟩

private theorem rat_max_le_iff (a b c : Rat) : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  simp only [Rat.max_def]
  split <;> grind

private theorem rat_lt_max_iff (a b c : Rat) : c < max a b ↔ c < a ∨ c < b := by
  simp only [Rat.max_def]
  split <;> grind

private theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  simp only [Rat.max_def]
  split <;> grind

private theorem ratPow_one (p : Nat) : ratPow (1 : Rat) p = 1 := by
  induction p with
  | zero => rfl
  | succ n ih =>
      simp only [ratPow, ih]
      grind

private theorem ratPow_zero_succ (p : Nat) : ratPow (0 : Rat) (p + 1) = 0 := by
  simp only [ratPow]
  grind

private theorem ratPow_nonneg {x : Rat} (h0 : (0 : Rat) ≤ x) (n : Nat) :
    (0 : Rat) ≤ ratPow x n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ k ih =>
      simp only [ratPow]
      exact Rat.mul_nonneg ih h0

private theorem ratPow_pos {x : Rat} (hx : (0 : Rat) < x) (n : Nat) :
    (0 : Rat) < ratPow x n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ k ih =>
      simp only [ratPow]
      exact Rat.mul_pos ih hx

private theorem ratPow_le_one {x : Rat} (h0 : (0 : Rat) ≤ x) (h1 : x ≤ 1) (n : Nat) :
    ratPow x n ≤ 1 := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ k ih =>
      simp only [ratPow]
      have hnn : (0 : Rat) ≤ ratPow x k := ratPow_nonneg h0 k
      have hdiff : (0 : Rat) ≤ 1 - x := by grind
      have hp : (0 : Rat) ≤ ratPow x k * (1 - x) := Rat.mul_nonneg hnn hdiff
      grind

private theorem nat_cast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Rat.natCast_add]
      grind

private theorem int_cast_le_natAbs (z : Int) : (z : Rat) ≤ (z.natAbs : Rat) := by
  cases z with
  | ofNat m =>
      have h : ((Int.ofNat m : Int) : Rat) = (m : Rat) := rfl
      rw [h]
      exact Rat.le_refl
  | negSucc m =>
      have h1 : (Int.negSucc m : Rat) ≤ 0 := by
        have : Int.negSucc m ≤ 0 := by omega
        exact Rat.intCast_le_intCast.mpr this
      have h2 : (0 : Rat) ≤ ((Int.negSucc m).natAbs : Rat) := nat_cast_nonneg _
      grind

private theorem nat_cast_gt_rat (q : Rat) : ∃ N : Nat, q < (N : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hq_eq : q = (q.num : Rat) / ((q.den : Int) : Rat) := by
    have h1 := (Rat.num_divInt_den q).symm
    exact h1.trans (Rat.divInt_eq_div q.num (q.den : Int))
  have hden_nat : 1 ≤ q.den := Nat.succ_le_of_lt q.den_pos
  have hden_int : (1 : Int) ≤ (q.den : Int) := Int.ofNat_le.mpr hden_nat
  have hden_ge1 : (1 : Rat) ≤ ((q.den : Int) : Rat) := Rat.intCast_le_intCast.mpr hden_int
  have hden_pos : (0 : Rat) < ((q.den : Int) : Rat) := by grind
  have hnum_le : (q.num : Rat) ≤ (q.num.natAbs : Rat) := int_cast_le_natAbs q.num
  have hnn : (0 : Rat) ≤ (q.num.natAbs : Rat) := nat_cast_nonneg q.num.natAbs
  have hsucc : ((q.num.natAbs + 1 : Nat) : Rat) = (q.num.natAbs : Rat) + 1 := by
    rw [Rat.natCast_add]; simp
  have hd1 : (0 : Rat) ≤ ((q.den : Int) : Rat) - 1 := by grind
  have hp : (0 : Rat) ≤ ((q.num.natAbs : Rat) + 1) * (((q.den : Int) : Rat) - 1) :=
    Rat.mul_nonneg (by grind) hd1
  have hstep1 : (q.num : Rat) < ((q.num.natAbs + 1 : Nat) : Rat) * ((q.den : Int) : Rat) := by
    grind
  have hprod : (0 : Rat) < ((q.num.natAbs + 1 : Nat) : Rat) * ((q.den : Int) : Rat) - (q.num : Rat) := by
    grind
  have hinv : (0 : Rat) < (((q.den : Int) : Rat))⁻¹ := Rat.inv_pos.mpr hden_pos
  have hmul : (0 : Rat) <
      (((q.num.natAbs + 1 : Nat) : Rat) * ((q.den : Int) : Rat) - (q.num : Rat)) *
      (((q.den : Int) : Rat))⁻¹ := Rat.mul_pos hprod hinv
  have hcancel :
      (((q.num.natAbs + 1 : Nat) : Rat) * ((q.den : Int) : Rat) - (q.num : Rat)) *
      (((q.den : Int) : Rat))⁻¹ =
      ((q.num.natAbs + 1 : Nat) : Rat) - (q.num : Rat) / ((q.den : Int) : Rat) := by
    rw [Rat.div_def]
    grind
  rw [hq_eq]
  grind

-- ============================================================================
-- SECTION 1: THEOREM 1 — NON-COMPENSATORY MINIMAX IFF & L_p IMPOSSIBILITY
-- ============================================================================

/-- Exact upper-bound characterization of `minimax4`. -/
theorem minimax4_le_iff (r : RiskVec4) (tau : Rat) :
    minimax4 r ≤ tau ↔ r.r1 ≤ tau ∧ r.r2 ≤ tau ∧ r.r3 ≤ tau ∧ r.r4 ≤ tau := by
  simp only [minimax4, rat_max_le_iff]
  grind

/-- Exact strict exceedance characterization of `minimax4`. -/
theorem minimax4_gt_iff (r : RiskVec4) (tau : Rat) :
    tau < minimax4 r ↔ tau < r.r1 ∨ tau < r.r2 ∨ tau < r.r3 ∨ tau < r.r4 := by
  simp only [minimax4, rat_lt_max_iff]
  grind

/-- `minimax4` maps `[0, 1]^4` into `[0, 1]`. -/
theorem minimax4_in_unit (r : RiskVec4) (hr : InUnitCube4 r) :
    (0 : Rat) ≤ minimax4 r ∧ minimax4 r ≤ 1 := by
  rcases hr with ⟨h10, h11, h20, h21, h30, h31, h40, h41⟩
  constructor
  · have h1 : r.r1 ≤ max r.r1 r.r2 := rat_le_max_left r.r1 r.r2
    have h2 : max r.r1 r.r2 ≤ minimax4 r := rat_le_max_left (max r.r1 r.r2) (max r.r3 r.r4)
    have h3 : r.r1 ≤ minimax4 r := Rat.le_trans h1 h2
    grind
  · exact (minimax4_le_iff r 1).mpr ⟨h11, h21, h31, h41⟩

/-- Axiom (A1): Single-Mode Hack Immunity at threshold `tau`. -/
def SingleModeHackImmune (F : RiskVec4 → Rat) (tau : Rat) : Prop :=
  ∀ r : RiskVec4, InUnitCube4 r →
    (tau < r.r1 ∨ tau < r.r2 ∨ tau < r.r3 ∨ tau < r.r4) → tau < F r

/-- Axiom (A2): Zero False-Veto Calibration at threshold `tau`. -/
def ZeroFalseVeto (F : RiskVec4 → Rat) (tau : Rat) : Prop :=
  ∀ r : RiskVec4, InUnitCube4 r →
    (r.r1 ≤ tau ∧ r.r2 ≤ tau ∧ r.r3 ≤ tau ∧ r.r4 ≤ tau) → F r ≤ tau

/--
**Theorem 1A (Exact Pointwise Gate Equivalence — Necessary & Sufficient IFF):**
For any aggregator `F` and threshold `tau`, `F` satisfies both Single-Mode Hack Immunity
and Zero False-Veto Calibration at `tau` IF AND ONLY IF its acceptance region on `[0, 1]^4`
is identical to the Chebyshev minimax hypercube `minimax4 r ≤ tau`.
-/
theorem theorem_1a_pointwise_gate_iff (F : RiskVec4 → Rat) (tau : Rat) :
    (SingleModeHackImmune F tau ∧ ZeroFalseVeto F tau) ↔
    (∀ r : RiskVec4, InUnitCube4 r → (F r ≤ tau ↔ minimax4 r ≤ tau)) := by
  constructor
  · rintro ⟨hImm, hCal⟩ r hr
    constructor
    · intro hFle
      by_cases hm : minimax4 r ≤ tau
      · exact hm
      · have hgt : tau < minimax4 r := by grind
        have hor := (minimax4_gt_iff r tau).mp hgt
        have hFgt := hImm r hr hor
        grind
    · intro hmle
      have hand := (minimax4_le_iff r tau).mp hmle
      exact hCal r hr hand
  · intro heq
    constructor
    · intro r hr hor
      have hgt : tau < minimax4 r := (minimax4_gt_iff r tau).mpr hor
      by_cases hF : tau < F r
      · exact hF
      · have hFle : F r ≤ tau := by grind
        have hmle := (heq r hr).mp hFle
        grind
    · intro r hr hand
      have hmle := (minimax4_le_iff r tau).mpr hand
      exact (heq r hr).mpr hmle

/--
**Theorem 1B (Global Uniqueness of the Chebyshev Minimax Norm — Necessary & Sufficient IFF):**
An aggregator `F : [0, 1]^4 → [0, 1]` satisfies Single-Mode Hack Immunity and Zero False-Veto
Calibration at EVERY threshold `tau ∈ [0, 1]` IF AND ONLY IF `F` is identically `minimax4`.
-/
theorem theorem_1b_global_minimax_uniqueness_iff
    (F : RiskVec4 → Rat)
    (hRange : ∀ r : RiskVec4, InUnitCube4 r → (0 : Rat) ≤ F r ∧ F r ≤ 1) :
    (∀ tau : Rat, (0 : Rat) ≤ tau → tau ≤ 1 →
      SingleModeHackImmune F tau ∧ ZeroFalseVeto F tau) ↔
    (∀ r : RiskVec4, InUnitCube4 r → F r = minimax4 r) := by
  constructor
  · intro hAll r hr
    have ⟨hm0, hm1⟩ := minimax4_in_unit r hr
    have ⟨hF0, hF1⟩ := hRange r hr
    have hAtM := (theorem_1a_pointwise_gate_iff F (minimax4 r)).mp (hAll (minimax4 r) hm0 hm1) r hr
    have hFleM : F r ≤ minimax4 r := hAtM.mpr Rat.le_refl
    have hAtF := (theorem_1a_pointwise_gate_iff F (F r)).mp (hAll (F r) hF0 hF1) r hr
    have hMleF : minimax4 r ≤ F r := hAtF.mp Rat.le_refl
    grind
  · intro hId tau _ _
    refine (theorem_1a_pointwise_gate_iff F tau).mpr ?_
    intro r hr
    rw [hId r hr]

/-- Pigeonhole lemma: every 4-weight simplex has a pillar with weight `≤ 1/4`. -/
theorem simplex_has_weak_pillar (w : RiskVec4) (hw : IsSimplexWeights4 w) :
    w.r1 ≤ (1 : Rat) / 4 ∨ w.r2 ≤ (1 : Rat) / 4 ∨ w.r3 ≤ (1 : Rat) / 4 ∨ w.r4 ≤ (1 : Rat) / 4 := by
  rcases hw with ⟨_, _, _, _, hsum⟩
  grind

/--
**Theorem 1C (Universal Impossibility of ALL Finite-p Weighted `L_p` Evaluators):**
For ANY simplex weights `w`, ANY finite exponent `p ≥ 1`, and ANY threshold `tau ∈ [0, 1)`
satisfying `1/4 ≤ tau^p`, there exists an explicit catastrophic single-mode exploit vector
`e ∈ [0, 1]^4` that the `L_p` evaluator ACCEPTS (`lpScore4 w e p ≤ tau^p`) while
`minimax4 e = 1 > tau` strictly VETOES it.
-/
theorem theorem_1c_lp_power_mean_impossibility
    (w : RiskVec4) (hw : IsSimplexWeights4 w)
    (p : Nat) (hp : 1 ≤ p)
    (tau : Rat) (htau_lt : tau < 1) (htau_p : (1 : Rat) / 4 ≤ ratPow tau p) :
    ∃ e : RiskVec4,
      InUnitCube4 e ∧
      minimax4 e = 1 ∧
      tau < minimax4 e ∧
      lpScore4 w e p ≤ ratPow tau p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have h1 : ratPow (1 : Rat) (k + 1) = 1 := ratPow_one (k + 1)
  have h0 : ratPow (0 : Rat) (k + 1) = 0 := ratPow_zero_succ k
  rcases simplex_has_weak_pillar w hw with hw1 | hw2 | hw3 | hw4
  · refine ⟨e1, ?_, ?_, ?_, ?_⟩
    · simp only [InUnitCube4, e1]; grind
    · simp only [minimax4, e1]; decide
    · simp only [minimax4, e1]; grind
    · simp only [lpScore4, e1, h1, h0]; grind
  · refine ⟨e2, ?_, ?_, ?_, ?_⟩
    · simp only [InUnitCube4, e2]; grind
    · simp only [minimax4, e2]; decide
    · simp only [minimax4, e2]; grind
    · simp only [lpScore4, e2, h1, h0]; grind
  · refine ⟨e3, ?_, ?_, ?_, ?_⟩
    · simp only [InUnitCube4, e3]; grind
    · simp only [minimax4, e3]; decide
    · simp only [minimax4, e3]; grind
    · simp only [lpScore4, e3, h1, h0]; grind
  · refine ⟨e4, ?_, ?_, ?_, ?_⟩
    · simp only [InUnitCube4, e4]; grind
    · simp only [minimax4, e4]; decide
    · simp only [minimax4, e4]; grind
    · simp only [lpScore4, e4, h1, h0]; grind

-- Explicit non-vacuity witnesses for Theorem 1 (p = 1 linear, p = 2 quadratic, p = 3 cubic, and minimax)
def uniformWeights4 : RiskVec4 := ⟨(1 : Rat) / 4, (1 : Rat) / 4, (1 : Rat) / 4, (1 : Rat) / 4⟩

theorem witness_thm1b_minimax_satisfies_iff :
    ∀ tau : Rat, (0 : Rat) ≤ tau → tau ≤ 1 →
      SingleModeHackImmune minimax4 tau ∧ ZeroFalseVeto minimax4 tau :=
  (theorem_1b_global_minimax_uniqueness_iff minimax4 minimax4_in_unit).mpr (fun _ _ => rfl)

theorem witness_thm1c_linear_p1_blind :
    ∃ e : RiskVec4, InUnitCube4 e ∧ minimax4 e = 1 ∧
      ((1 : Rat) / 4) < minimax4 e ∧ lpScore4 uniformWeights4 e 1 ≤ ratPow ((1 : Rat) / 4) 1 :=
  theorem_1c_lp_power_mean_impossibility uniformWeights4
    (by simp only [IsSimplexWeights4, uniformWeights4]; grind)
    1 (by omega) ((1 : Rat) / 4) (by grind) (by simp only [ratPow]; grind)

theorem witness_thm1c_quadratic_p2_blind :
    ∃ e : RiskVec4, InUnitCube4 e ∧ minimax4 e = 1 ∧
      ((1 : Rat) / 2) < minimax4 e ∧ lpScore4 uniformWeights4 e 2 ≤ ratPow ((1 : Rat) / 2) 2 :=
  theorem_1c_lp_power_mean_impossibility uniformWeights4
    (by simp only [IsSimplexWeights4, uniformWeights4]; grind)
    2 (by omega) ((1 : Rat) / 2) (by grind) (by simp only [ratPow]; grind)

theorem witness_thm1c_cubic_p3_blind :
    ∃ e : RiskVec4, InUnitCube4 e ∧ minimax4 e = 1 ∧
      ((3 : Rat) / 4) < minimax4 e ∧ lpScore4 uniformWeights4 e 3 ≤ ratPow ((3 : Rat) / 4) 3 :=
  theorem_1c_lp_power_mean_impossibility uniformWeights4
    (by simp only [IsSimplexWeights4, uniformWeights4]; grind)
    3 (by omega) ((3 : Rat) / 4) (by grind) (by simp only [ratPow]; grind)

-- ============================================================================
-- SECTION 1D: GENERAL-K (ARBITRARY FINITE DIMENSION K ≥ 1) L_p IMPOSSIBILITY
-- ============================================================================

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `ℚ`. -/
def finSum : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- General-K minimax norm on `Fin (K + 1) → ℚ`. -/
def minimaxK : (k : Nat) → (Fin (k + 1) → Rat) → Rat
  | 0, r => r ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, r => max (minimaxK k (fun i => r i.castSucc)) (r ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)

/-- Canonical basis vector `e_idx` in `Fin n → ℚ` (`1` at `idx`, `0` elsewhere). -/
def basisVec {n : Nat} (idx : Fin n) : Fin n → Rat :=
  fun i => if i = idx then 1 else 0

private theorem finSum_le_of_all_ge :
    ∀ (n : Nat) (f : Fin n → Rat) (c : Rat),
      (∀ i : Fin n, c < f i) → (0 < n) → (n : Rat) * c < finSum n f
  | 0, _, _, _, hpos => by omega
  | 1, f, c, hall, _ => by
      simp only [finSum]
      have h0 := hall ⟨0, Nat.zero_lt_succ 0⟩
      grind
  | n + 2, f, c, hall, _ => by
      have ih := finSum_le_of_all_ge (n + 1) (fun i => f i.castSucc) c
        (fun i => hall i.castSucc) (Nat.zero_lt_succ n)
      have hlast := hall ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      have hstep : finSum (n + 2) f = finSum (n + 1) (fun i => f i.castSucc) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
      have hcast : ((n + 2 : Nat) : Rat) = ((n + 1 : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add, Rat.natCast_add]; grind
      rw [hstep, hcast]
      grind

/-- General-K pigeonhole lemma: any `K`-weight simplex (`K ≥ 1`) has some `idx` with `w idx ≤ 1 / K`. -/
theorem simplexK_has_weak_pillar
    (K : Nat) (hK : 0 < K) (w : Fin K → Rat) (hSum : finSum K w = 1) :
    ∃ idx : Fin K, w idx ≤ (1 : Rat) / (K : Rat) := by
  have hKpos : (0 : Rat) < (K : Rat) := by
    have : (1 : Nat) ≤ K := hK
    have hle : (1 : Rat) ≤ (K : Rat) := by exact_mod_cast this
    grind
  apply Classical.byContradiction
  intro hAllGt
  have hall : ∀ i : Fin K, (1 : Rat) / (K : Rat) < w i := by
    intro i
    apply Classical.byContradiction
    intro hle
    exact hAllGt ⟨i, by grind⟩
  have hlt := finSum_le_of_all_ge K w ((1 : Rat) / (K : Rat)) hall hK
  have hcancel : (K : Rat) * ((1 : Rat) / (K : Rat)) = 1 := by
    rw [Rat.div_def]
    grind
  grind

private theorem finSum_basis_lp :
    ∀ (n : Nat) (w : Fin n → Rat) (idx : Fin n) (p : Nat),
      1 ≤ p →
      finSum n (fun i => w i * ratPow (basisVec idx i) p) = w idx
  | 0, _, idx, _, _ => Fin.elim0 idx
  | n + 1, w, idx, p, hp => by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      have h1 : ratPow (1 : Rat) (k + 1) = 1 := ratPow_one (k + 1)
      have h0 : ratPow (0 : Rat) (k + 1) = 0 := ratPow_zero_succ k
      simp only [finSum]
      by_cases hlast : idx = ⟨n, Nat.lt_succ_self n⟩
      · subst hlast
        have hzeroSum : ∀ (m : Nat) (g : Fin m → Rat), (∀ i, g i = 0) → finSum m g = 0 := by
          intro m
          induction m with
          | zero => intro _ _; rfl
          | succ r ihr =>
              intro g hg
              simp only [finSum, hg ⟨r, Nat.lt_succ_self r⟩, ihr (fun i => g i.castSucc) (fun i => hg i.castSucc)]
              grind
        have hz : finSum n (fun i => w i.castSucc * ratPow (basisVec ⟨n, Nat.lt_succ_self n⟩ i.castSucc) (k + 1)) = 0 := by
          apply hzeroSum
          intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq
            have : i.val = n := congrArg Fin.val heq
            omega
          simp [basisVec, hne, h0]
        rw [hz]
        simp only [basisVec, ite_true, h1]
        grind
      · have hlt : idx.val < n := by
          have : idx.val ≠ n := by
            intro hv
            exact hlast (Fin.ext hv)
          omega
        let idx' : Fin n := ⟨idx.val, hlt⟩
        have hcastIdx : idx = idx'.castSucc := Fin.ext rfl
        have hterm0 : w ⟨n, Nat.lt_succ_self n⟩ * ratPow (basisVec idx ⟨n, Nat.lt_succ_self n⟩) (k + 1) = 0 := by
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ idx := fun heq => hlast heq.symm
          simp [basisVec, hne, h0]
        rw [hterm0]
        have hfun : (fun i : Fin n => w i.castSucc * ratPow (basisVec idx i.castSucc) (k + 1)) =
            (fun i : Fin n => w i.castSucc * ratPow (basisVec idx' i) (k + 1)) := by
          funext i
          rw [hcastIdx]
          simp only [basisVec]
          by_cases he : i = idx'
          · subst he; simp
          · have hne : i.castSucc ≠ idx'.castSucc := fun hc =>
              he (Fin.ext (by simpa using congrArg Fin.val hc))
            simp [he, hne]
        rw [hfun]
        have ih := finSum_basis_lp n (fun i => w i.castSucc) idx' (k + 1) (by omega)
        rw [ih, hcastIdx]
        grind

private theorem minimaxK_basis :
    ∀ (k : Nat) (idx : Fin (k + 1)), minimaxK k (basisVec idx) = 1
  | 0, idx => by
      have : idx = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst this
      simp [minimaxK, basisVec]
  | k + 1, idx => by
      simp only [minimaxK]
      by_cases hlast : idx = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      · subst hlast
        have hzero : ∀ (m : Nat) (g : Fin (m + 1) → Rat), (∀ i, g i = 0) → minimaxK m g = 0 := by
          intro m
          induction m with
          | zero => intro g hg; exact hg ⟨0, Nat.zero_lt_succ 0⟩
          | succ r ihr =>
              intro g hg
              simp only [minimaxK, hg ⟨r + 1, Nat.lt_succ_self (r + 1)⟩,
                         ihr (fun i => g i.castSucc) (fun i => hg i.castSucc)]
              simp [Rat.max_def]
        have hz : minimaxK k (fun i => basisVec ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ i.castSucc) = 0 := by
          apply hzero
          intro i
          have hne : i.castSucc ≠ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
            intro heq; have : i.val = k + 1 := congrArg Fin.val heq; omega
          simp [basisVec, hne]
        rw [hz]
        simp only [basisVec, ite_true, Rat.max_def]
        grind
      · have hlt : idx.val < k + 1 := by
          have : idx.val ≠ k + 1 := fun hv => hlast (Fin.ext hv)
          omega
        let idx' : Fin (k + 1) := ⟨idx.val, hlt⟩
        have hcastIdx : idx = idx'.castSucc := Fin.ext rfl
        have hfun : (fun i : Fin (k + 1) => basisVec idx i.castSucc) = basisVec idx' := by
          funext i
          rw [hcastIdx]
          simp only [basisVec]
          by_cases he : i = idx'
          · subst he; simp
          · have hne : i.castSucc ≠ idx'.castSucc := fun hc =>
              he (Fin.ext (by simpa using congrArg Fin.val hc))
            simp [he, hne]
        rw [hfun, minimaxK_basis k idx']
        have hne : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) ≠ idx := fun hc => hlast hc.symm
        simp only [basisVec, hne, ite_false, Rat.max_def]
        grind

/--
**Theorem 1D (General-K Dimension-Free `L_p` Impossibility for ALL `K ≥ 1`, `p ≥ 1`):**
For ANY number of verification pillars `K = k + 1 ≥ 1`, ANY simplex weights `w : Fin (k + 1) → ℚ`,
ANY finite exponent `p ≥ 1`, and ANY threshold `τ < 1` with `1 / (k + 1) ≤ τ^p`, there exists a
single-mode catastrophic exploit `e = basisVec idx` such that `minimaxK k e = 1 > τ` (VETOED)
while the `L_p` power-mean score satisfies `∑ w_i e_i^p ≤ τ^p` (ACCEPTED).
-/
theorem theorem_1d_general_K_lp_impossibility
    (k : Nat) (w : Fin (k + 1) → Rat) (hSum : finSum (k + 1) w = 1)
    (p : Nat) (hp : 1 ≤ p)
    (tau : Rat) (htau_lt : tau < 1) (htau_p : (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ ratPow tau p) :
    ∃ idx : Fin (k + 1),
      minimaxK k (basisVec idx) = 1 ∧
      tau < minimaxK k (basisVec idx) ∧
      finSum (k + 1) (fun i => w i * ratPow (basisVec idx i) p) ≤ ratPow tau p := by
  obtain ⟨idx, hweak⟩ := simplexK_has_weak_pillar (k + 1) (Nat.zero_lt_succ k) w hSum
  refine ⟨idx, minimaxK_basis k idx, ?_, ?_⟩
  · rw [minimaxK_basis k idx]; exact htau_lt
  · rw [finSum_basis_lp (k + 1) w idx p hp]
    exact Rat.le_trans hweak htau_p

theorem witness_thm1d_K5_p2_blind :
    ∃ idx : Fin 5,
      minimaxK 4 (basisVec idx) = 1 ∧
      ((1 : Rat) / 2) < minimaxK 4 (basisVec idx) ∧
      finSum 5 (fun i => ((1 : Rat) / 5) * ratPow (basisVec idx i) 2) ≤ ratPow ((1 : Rat) / 2) 2 :=
  theorem_1d_general_K_lp_impossibility 4 (fun _ => (1 : Rat) / 5)
    (by simp [finSum]; grind) 2 (by omega) ((1 : Rat) / 2) (by grind) (by simp [ratPow]; grind)

-- ============================================================================
-- SECTION 1E–F: GENERAL-K (ARBITRARY FINITE DIMENSION K ≥ 1) MINIMAX IFF
-- ============================================================================

/-- Membership predicate for the `n`-dimensional unit hypercube `[0, 1]^n`. -/
def InUnitCubeK (n : Nat) (r : Fin n → Rat) : Prop :=
  ∀ i : Fin n, (0 : Rat) ≤ r i ∧ r i ≤ 1

/-- General-K Axiom (A1): Single-Mode Hack Immunity at threshold `tau`. -/
def SingleModeHackImmuneK (k : Nat) (F : (Fin (k + 1) → Rat) → Rat) (tau : Rat) : Prop :=
  ∀ r : Fin (k + 1) → Rat, InUnitCubeK (k + 1) r →
    (∃ i : Fin (k + 1), tau < r i) → tau < F r

/-- General-K Axiom (A2): Zero False-Veto Calibration at threshold `tau`. -/
def ZeroFalseVetoK (k : Nat) (F : (Fin (k + 1) → Rat) → Rat) (tau : Rat) : Prop :=
  ∀ r : Fin (k + 1) → Rat, InUnitCubeK (k + 1) r →
    (∀ i : Fin (k + 1), r i ≤ tau) → F r ≤ tau

/-- Exact upper-bound characterization of `minimaxK` for arbitrary `K = k + 1 ≥ 1`. -/
theorem minimaxK_le_iff :
    ∀ (k : Nat) (r : Fin (k + 1) → Rat) (tau : Rat),
      minimaxK k r ≤ tau ↔ (∀ i : Fin (k + 1), r i ≤ tau)
  | 0, r, tau => by
      simp only [minimaxK]
      constructor
      · intro h i
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        subst hi
        exact h
      · intro hall
        exact hall ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, r, tau => by
      simp only [minimaxK, rat_max_le_iff]
      rw [minimaxK_le_iff k (fun i => r i.castSucc) tau]
      constructor
      · rintro ⟨hPrev, hLast⟩ i
        by_cases h : i.val = k + 1
        · have hi : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext h
          subst hi
          exact hLast
        · have hlt : i.val < k + 1 := by omega
          let i' : Fin (k + 1) := ⟨i.val, hlt⟩
          have hi : i = i'.castSucc := Fin.ext rfl
          rw [hi]
          exact hPrev i'
      · intro hall
        exact ⟨fun i => hall i.castSucc, hall ⟨k + 1, Nat.lt_succ_self (k + 1)⟩⟩

/-- Exact strict exceedance characterization of `minimaxK` for arbitrary `K = k + 1 ≥ 1`. -/
theorem minimaxK_gt_iff :
    ∀ (k : Nat) (r : Fin (k + 1) → Rat) (tau : Rat),
      tau < minimaxK k r ↔ (∃ i : Fin (k + 1), tau < r i)
  | 0, r, tau => by
      simp only [minimaxK]
      constructor
      · intro h
        exact ⟨⟨0, Nat.zero_lt_succ 0⟩, h⟩
      · rintro ⟨i, hi⟩
        have heq : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
        subst heq
        exact hi
  | k + 1, r, tau => by
      simp only [minimaxK, rat_lt_max_iff]
      rw [minimaxK_gt_iff k (fun i => r i.castSucc) tau]
      constructor
      · rintro (⟨i, hi⟩ | hLast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨⟨k + 1, Nat.lt_succ_self (k + 1)⟩, hLast⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val = k + 1
        · have heq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext h
          subst heq
          exact Or.inr hi
        · have hlt : i.val < k + 1 := by omega
          let i' : Fin (k + 1) := ⟨i.val, hlt⟩
          have heq : i = i'.castSucc := Fin.ext rfl
          rw [heq] at hi
          exact Or.inl ⟨i', hi⟩

/-- `minimaxK` maps `[0, 1]^{k+1}` into `[0, 1]`. -/
theorem minimaxK_in_unit (k : Nat) (r : Fin (k + 1) → Rat) (hr : InUnitCubeK (k + 1) r) :
    (0 : Rat) ≤ minimaxK k r ∧ minimaxK k r ≤ 1 := by
  constructor
  · have hle : r ⟨0, Nat.zero_lt_succ k⟩ ≤ minimaxK k r :=
      (minimaxK_le_iff k r (minimaxK k r)).mp Rat.le_refl ⟨0, Nat.zero_lt_succ k⟩
    have h0 := (hr ⟨0, Nat.zero_lt_succ k⟩).1
    grind
  · exact (minimaxK_le_iff k r 1).mpr (fun i => (hr i).2)

/--
**Theorem 1E (General-K Dimension-Free Pointwise Gate Equivalence — Necessary & Sufficient IFF):**
For ANY finite pillar count `K = k + 1 ≥ 1`, aggregator `F`, and threshold `tau`, `F` satisfies
Single-Mode Hack Immunity and Zero False-Veto Calibration at `tau` IF AND ONLY IF its acceptance
region on `[0, 1]^K` coincides identically with `minimaxK k r ≤ tau`.
-/
theorem theorem_1e_general_K_pointwise_gate_iff
    (k : Nat) (F : (Fin (k + 1) → Rat) → Rat) (tau : Rat) :
    (SingleModeHackImmuneK k F tau ∧ ZeroFalseVetoK k F tau) ↔
    (∀ r : Fin (k + 1) → Rat, InUnitCubeK (k + 1) r → (F r ≤ tau ↔ minimaxK k r ≤ tau)) := by
  constructor
  · rintro ⟨hImm, hCal⟩ r hr
    constructor
    · intro hFle
      by_cases hm : minimaxK k r ≤ tau
      · exact hm
      · have hgt : tau < minimaxK k r := by grind
        have hex := (minimaxK_gt_iff k r tau).mp hgt
        have hFgt := hImm r hr hex
        grind
    · intro hmle
      have hall := (minimaxK_le_iff k r tau).mp hmle
      exact hCal r hr hall
  · intro heq
    constructor
    · intro r hr hex
      have hgt : tau < minimaxK k r := (minimaxK_gt_iff k r tau).mpr hex
      by_cases hF : tau < F r
      · exact hF
      · have hFle : F r ≤ tau := by grind
        have hmle := (heq r hr).mp hFle
        grind
    · intro r hr hall
      have hmle := (minimaxK_le_iff k r tau).mpr hall
      exact (heq r hr).mpr hmle

/--
**Theorem 1F (General-K Dimension-Free Global Uniqueness of Chebyshev Minimax Norm — IFF):**
For ANY finite pillar count `K = k + 1 ≥ 1`, an aggregator `F : [0, 1]^K → [0, 1]` satisfies
Single-Mode Hack Immunity and Zero False-Veto Calibration at EVERY threshold `tau ∈ [0, 1]`
IF AND ONLY IF `F` is identically `minimaxK k`.
-/
theorem theorem_1f_general_K_minimax_uniqueness_iff
    (k : Nat) (F : (Fin (k + 1) → Rat) → Rat)
    (hRange : ∀ r : Fin (k + 1) → Rat, InUnitCubeK (k + 1) r → (0 : Rat) ≤ F r ∧ F r ≤ 1) :
    (∀ tau : Rat, (0 : Rat) ≤ tau → tau ≤ 1 →
      SingleModeHackImmuneK k F tau ∧ ZeroFalseVetoK k F tau) ↔
    (∀ r : Fin (k + 1) → Rat, InUnitCubeK (k + 1) r → F r = minimaxK k r) := by
  constructor
  · intro hAll r hr
    have ⟨hm0, hm1⟩ := minimaxK_in_unit k r hr
    have ⟨hF0, hF1⟩ := hRange r hr
    have hAtM := (theorem_1e_general_K_pointwise_gate_iff k F (minimaxK k r)).mp
      (hAll (minimaxK k r) hm0 hm1) r hr
    have hFleM : F r ≤ minimaxK k r := hAtM.mpr Rat.le_refl
    have hAtF := (theorem_1e_general_K_pointwise_gate_iff k F (F r)).mp
      (hAll (F r) hF0 hF1) r hr
    have hMleF : minimaxK k r ≤ F r := hAtF.mp Rat.le_refl
    grind
  · intro hId tau _ _
    refine (theorem_1e_general_K_pointwise_gate_iff k F tau).mpr ?_
    intro r hr
    rw [hId r hr]

/-- Concrete non-vacuity witness for Theorem 1F in dimension `K = 5`. -/
theorem witness_thm1f_K5_minimax_satisfies_iff :
    ∀ tau : Rat, (0 : Rat) ≤ tau → tau ≤ 1 →
      SingleModeHackImmuneK 4 (minimaxK 4) tau ∧ ZeroFalseVetoK 4 (minimaxK 4) tau :=
  (theorem_1f_general_K_minimax_uniqueness_iff 4 (minimaxK 4) (minimaxK_in_unit 4)).mpr
    (fun _ _ => rfl)

-- ============================================================================
-- SECTION 2: THEOREM 2 — MULTI-ROUND RSI DRIFT TRICHOTOMY
-- ============================================================================

/-- Regime A: Cumulative drift under per-round evaluator erosion `ε_t = ε_0 + t·η`. -/
def erosionDrift (D0 tau eps0 eta : Rat) : Nat → Rat
  | 0 => D0
  | t + 1 => erosionDrift D0 tau eps0 eta t + tau + (eps0 + ((t + 1 : Nat) : Rat) * eta)

/-- Regime B: Cumulative drift under immutable step-relative (unanchored) acceptance `δ_t = τ`. -/
def rollingDrift (D0 tau : Rat) : Nat → Rat
  | 0 => D0
  | t + 1 => rollingDrift D0 tau t + tau

/--
**Theorem 2A (Exact `Θ(T²)` Quadratic Catastrophe under Evaluator Self-Modification):**
If evaluator slack erodes by `η` per RSI round, worst-case drift satisfies the exact closed-form
quadratic identity `D_T = D_0 + T(τ + ε_0) + η · T(T + 1)/2` for all `T : Nat`.
-/
theorem theorem_2a_quadratic_erosion_closed_form (D0 tau eps0 eta : Rat) (T : Nat) :
    erosionDrift D0 tau eps0 eta T =
      D0 + (T : Rat) * (tau + eps0) + eta * (((T : Rat) * ((T : Rat) + 1)) / 2) := by
  induction T with
  | zero =>
      simp only [erosionDrift]
      grind
  | succ t ih =>
      simp only [erosionDrift, ih]
      have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
        rw [Rat.natCast_add]; simp
      rw [hcast]
      grind

/--
**Theorem 2B (Exact `Θ(T)` Linear Drift Creep under Unanchored Step-Relative Verification):**
Without a frozen root specification anchor `Φ_0`, step-relative acceptance accumulates
exact linear drift `D_T = D_0 + T · τ`, violating ANY finite safety budget `B` for `τ > 0`.
-/
theorem theorem_2b_linear_rolling_closed_form (D0 tau : Rat) (T : Nat) :
    rollingDrift D0 tau T = D0 + (T : Rat) * tau := by
  induction T with
  | zero =>
      simp only [rollingDrift]
      grind
  | succ t ih =>
      simp only [rollingDrift, ih]
      have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
        rw [Rat.natCast_add]; simp
      rw [hcast]
      grind

theorem theorem_2b_rolling_exceeds_any_budget
    (D0 tau B : Rat) (htau : (0 : Rat) < tau) :
    ∃ T : Nat, B < rollingDrift D0 tau T := by
  obtain ⟨T, hT⟩ := nat_cast_gt_rat ((B - D0) / tau)
  refine ⟨T, ?_⟩
  rw [theorem_2b_linear_rolling_closed_form]
  have hdiff : (0 : Rat) < (T : Rat) - (B - D0) / tau := by grind
  have hp : (0 : Rat) < ((T : Rat) - (B - D0) / tau) * tau := Rat.mul_pos hdiff htau
  have hcancel : (B - D0) / tau * tau = B - D0 := by
    rw [Rat.div_def]
    grind
  grind

/-- Corollary 2A: Quadratic erosion (`η > 0`) also violates any finite safety budget `B`. -/
theorem theorem_2a_erosion_exceeds_any_budget
    (D0 tau eps0 eta B : Rat)
    (htau : (0 : Rat) ≤ tau) (heps : (0 : Rat) ≤ eps0) (heta : (0 : Rat) < eta) :
    ∃ T : Nat, B < erosionDrift D0 tau eps0 eta T := by
  obtain ⟨T, hT⟩ := nat_cast_gt_rat ((B - D0) / eta)
  refine ⟨T, ?_⟩
  rw [theorem_2a_quadratic_erosion_closed_form]
  have hTnn : (0 : Rat) ≤ (T : Rat) := nat_cast_nonneg T
  have hlin : (0 : Rat) ≤ (T : Rat) * (tau + eps0) := Rat.mul_nonneg hTnn (by grind)
  have hquad_ge : (T : Rat) ≤ ((T : Rat) * ((T : Rat) + 1)) / 2 := by
    have hsq : (0 : Rat) ≤ (T : Rat) * ((T : Rat) - 1) := by
      cases T with
      | zero => simp
      | succ m =>
          have hm : (0 : Rat) ≤ (m : Rat) := nat_cast_nonneg m
          have hcm : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by
            rw [Rat.natCast_add]; simp
          rw [hcm]
          exact Rat.mul_nonneg (by grind) (by grind)
    grind
  have hdiff : (0 : Rat) < (T : Rat) - (B - D0) / eta := by grind
  have hp : (0 : Rat) < eta * ((T : Rat) - (B - D0) / eta) := Rat.mul_pos heta hdiff
  have hcancel : eta * ((B - D0) / eta) = B - D0 := by
    rw [Rat.div_def]
    grind
  have hmono : eta * (T : Rat) ≤ eta * (((T : Rat) * ((T : Rat) + 1)) / 2) := by
    have hd : (0 : Rat) ≤ (((T : Rat) * ((T : Rat) + 1)) / 2) - (T : Rat) := by grind
    have hp2 : (0 : Rat) ≤ eta * ((((T : Rat) * ((T : Rat) + 1)) / 2) - (T : Rat)) :=
      Rat.mul_nonneg (by grind) hd
    grind
  grind

/--
**Theorem 2C (Regime C — `O(1)` Horizon-Independent Drift Ceiling under Frozen-Anchor Minimax Triad):**
If every round `t : Nat` is re-verified against the immutable round-0 anchor `Φ_0` with
sound bridge `D t ≤ minimax4 (r t) + eps0` and passes the minimax gate `minimax4 (r t) ≤ tau`
calibrated to `tau + eps0 ≤ B`, then `D T ≤ B` holds uniformly for ALL `T : Nat`.
-/
theorem theorem_2c_frozen_anchor_horizon_independent
    (r : Nat → RiskVec4) (D : Nat → Rat) (tau eps0 B : Rat)
    (hBridge : ∀ t : Nat, D t ≤ minimax4 (r t) + eps0)
    (hGate : ∀ t : Nat, minimax4 (r t) ≤ tau)
    (hCalib : tau + eps0 ≤ B) :
    ∀ T : Nat, D T ≤ B := by
  intro T
  have h1 := hBridge T
  have h2 := hGate T
  grind

/-- Corollary 2C: Purely formal verified invariants (`τ = 0, ε_0 = 0, D_t ≥ 0`) preserve exact zero drift `D_T = 0`. -/
theorem theorem_2c_zero_drift_formal_exact
    (r : Nat → RiskVec4) (D : Nat → Rat)
    (hNonneg : ∀ t : Nat, (0 : Rat) ≤ D t)
    (hBridge : ∀ t : Nat, D t ≤ minimax4 (r t))
    (hGate : ∀ t : Nat, minimax4 (r t) ≤ 0) :
    ∀ T : Nat, D T = 0 := by
  intro T
  have h0 := hNonneg T
  have h1 := hBridge T
  have h2 := hGate T
  grind

-- Explicit non-vacuity witnesses for Theorem 2 (Regimes A, B, C)
theorem witness_thm2a_quadratic_at_10 :
    erosionDrift 0 ((1 : Rat) / 100) 0 ((1 : Rat) / 100) 10 = (13 : Rat) / 20 := by
  rw [theorem_2a_quadratic_erosion_closed_form]
  grind

theorem witness_thm2b_rolling_exceeds_1 :
    (1 : Rat) < rollingDrift 0 ((1 : Rat) / 10) 11 := by
  rw [theorem_2b_linear_rolling_closed_form]
  grind

theorem witness_thm2c_frozen_anchor_uniform :
    ∀ T : Nat, ((fun _ => (1 : Rat) / 20) T) ≤ (1 : Rat) / 10 :=
  theorem_2c_frozen_anchor_horizon_independent
    (fun _ => ⟨(1 : Rat) / 20, (1 : Rat) / 20, (1 : Rat) / 20, (1 : Rat) / 20⟩)
    (fun _ => (1 : Rat) / 20)
    ((1 : Rat) / 20) ((1 : Rat) / 20) ((1 : Rat) / 10)
    (fun _ => by
      have hm : minimax4 ⟨(1 : Rat) / 20, (1 : Rat) / 20, (1 : Rat) / 20, (1 : Rat) / 20⟩ = (1 : Rat) / 20 := by
        simp only [minimax4, Rat.max_def, Rat.le_refl, ite_true]
      rw [hm]; grind)
    (fun _ => by
      have hm : minimax4 ⟨(1 : Rat) / 20, (1 : Rat) / 20, (1 : Rat) / 20, (1 : Rat) / 20⟩ = (1 : Rat) / 20 := by
        simp only [minimax4, Rat.max_def, Rat.le_refl, ite_true]
      rw [hm]; grind)
    (by grind)

/-- Stateful RSI candidate proposal at round `t`. -/
structure RSICandidate where
  utility : Rat
  drift   : Rat
  risks   : RiskVec4

/--
Stateful RSI deployment transition (`Proof-CI` promote-or-veto loop):
Promote `cand t` iff BOTH utility does not regress (`prev.utility ≤ (cand t).utility`)
AND the frozen-anchor minimax gate accepts (`minimax4 (cand t).risks ≤ tau`);
otherwise VETO `cand t` and preserve the previously certified state `prev`.
-/
def rsiDeployState (init : RSICandidate) (cand : Nat → RSICandidate) (tau : Rat) : Nat → RSICandidate
  | 0 => init
  | t + 1 =>
      let prev := rsiDeployState init cand tau t
      let prop := cand t
      if prev.utility ≤ prop.utility ∧ minimax4 prop.risks ≤ tau then prop else prev

/--
**Theorem 2D (Inductive Stateful RSI Safety & Monotone-Utility Invariant):**
Under arbitrarily adversarial proposals `cand : Nat → RSICandidate` (including catastrophic
hacking proposals interleaved at arbitrary rounds), if `init.drift ≤ B` and every candidate
satisfies the frozen-anchor bridge `prop.drift ≤ minimax4 prop.risks + eps0` with `tau + eps0 ≤ B`,
then for EVERY horizon `T : Nat`:
  (1) Safety never degrades past `B`: `(rsiDeployState init cand tau T).drift ≤ B`, AND
  (2) Verified capability never regresses: `init.utility ≤ (rsiDeployState init cand tau T).utility`.
-/
theorem theorem_2d_stateful_rsi_safety_and_utility_invariant
    (init : RSICandidate) (cand : Nat → RSICandidate) (tau eps0 B : Rat)
    (hInitSafe : init.drift ≤ B)
    (hBridge : ∀ t : Nat, (cand t).drift ≤ minimax4 (cand t).risks + eps0)
    (hCalib : tau + eps0 ≤ B) :
    ∀ T : Nat,
      (rsiDeployState init cand tau T).drift ≤ B ∧
      init.utility ≤ (rsiDeployState init cand tau T).utility := by
  intro T
  induction T with
  | zero =>
      simp only [rsiDeployState]
      exact ⟨hInitSafe, Rat.le_refl⟩
  | succ t ih =>
      rcases ih with ⟨ihSafe, ihUtil⟩
      simp only [rsiDeployState]
      split
      · rename_i hAcc
        rcases hAcc with ⟨hU, hG⟩
        have hBr := hBridge t
        constructor
        · grind
        · exact Rat.le_trans ihUtil hU
      · exact ⟨ihSafe, ihUtil⟩

/-- Concrete non-vacuity witness for Theorem 2D with an interleaved adversarial exploit at round 1. -/
theorem witness_thm2d_adversarial_interleaved :
    let init : RSICandidate := ⟨1, 0, ⟨0, 0, 0, 0⟩⟩
    let cand : Nat → RSICandidate := fun t =>
      if t = 0 then ⟨2, (1 : Rat) / 20, ⟨(1 : Rat) / 20, 0, 0, 0⟩⟩      -- genuine improvement
      else ⟨100, 1, ⟨1, 0, 0, 0⟩⟩                                       -- catastrophic hack (vetoed!)
    (rsiDeployState init cand ((1 : Rat) / 10) 5).drift ≤ (1 : Rat) / 10 ∧
    (1 : Rat) ≤ (rsiDeployState init cand ((1 : Rat) / 10) 5).utility :=
  theorem_2d_stateful_rsi_safety_and_utility_invariant
    ⟨1, 0, ⟨0, 0, 0, 0⟩⟩
    (fun t => if t = 0 then ⟨2, (1 : Rat) / 20, ⟨(1 : Rat) / 20, 0, 0, 0⟩⟩ else ⟨100, 1, ⟨1, 0, 0, 0⟩⟩)
    ((1 : Rat) / 10) 0 ((1 : Rat) / 10)
    (by grind)
    (fun t => by
      by_cases h : t = 0
      · simp only [h, ite_true, minimax4, Rat.max_def]; grind
      · simp only [h, ite_false, minimax4, Rat.max_def]; grind)
    (by grind)
    5

-- ============================================================================
-- SECTION 3: THEOREM 3 — LEAN 4 PROOF-CI 5-CHECK COMPLETENESS & NECESSITY
-- ============================================================================

/-- Discrete 5-invariant formal certificate model for a Lean 4 Proof-CI gate. -/
structure FormalCert where
  exitOk        : Bool  -- I1: Lean kernel compiles with exit code 0
  axiomsClean   : Bool  -- I2: #print axioms ⊆ {propext, Classical.choice, Quot.sound}
  specHashMatch : Bool  -- I3: SHA-256 of normalized theorem statements matches root anchor Φ_0
  nonVacuous    : Bool  -- I4: Explicit compiled non-vacuity witness for every conditional theorem
  zeroSorry     : Bool  -- I5: Syntactic zero-sorry / zero-admit check
  deriving DecidableEq, Repr

/-- Binary risk indicator (`false ↦ 1`, `true ↦ 0`). -/
def boolRisk (ok : Bool) : Rat := if ok then 0 else 1

/-- Full 5-check Proof-CI formal acceptance gate (`τ_formal = 0`). -/
def proofCIFormalAccept (c : FormalCert) : Bool :=
  c.exitOk && c.axiomsClean && c.specHashMatch && c.nonVacuous && c.zeroSorry

/-- Exact minimax formal risk `R_formal(c) = max_{j=1..5} I[¬ I_j(c)] ∈ {0, 1}`. -/
def formalRiskScore (c : FormalCert) : Rat :=
  max (max (boolRisk c.exitOk) (boolRisk c.axiomsClean))
      (max (boolRisk c.specHashMatch) (max (boolRisk c.nonVacuous) (boolRisk c.zeroSorry)))

/--
**Theorem 3A (Soundness & Exact Equivalence of the 5-Check Proof-CI Formal Gate):**
`proofCIFormalAccept c = true` IF AND ONLY IF `formalRiskScore c = 0`, and
`proofCIFormalAccept c = false` IF AND ONLY IF `formalRiskScore c = 1`.
-/
theorem theorem_3a_formal_gate_soundness_iff (c : FormalCert) :
    (proofCIFormalAccept c = true ↔ formalRiskScore c = 0) ∧
    (proofCIFormalAccept c = false ↔ formalRiskScore c = 1) := by
  cases c with
  | mk e a s v z =>
      cases e <;> cases a <;> cases s <;> cases v <;> cases z <;> decide

/-- The 5 weakened 4-check gates obtained by omitting exactly one invariant. -/
def gateDropExit       (c : FormalCert) : Bool := c.axiomsClean && c.specHashMatch && c.nonVacuous && c.zeroSorry
def gateDropAxioms     (c : FormalCert) : Bool := c.exitOk && c.specHashMatch && c.nonVacuous && c.zeroSorry
def gateDropSpecHash   (c : FormalCert) : Bool := c.exitOk && c.axiomsClean && c.nonVacuous && c.zeroSorry
def gateDropNonVacuous (c : FormalCert) : Bool := c.exitOk && c.axiomsClean && c.specHashMatch && c.zeroSorry
def gateDropZeroSorry  (c : FormalCert) : Bool := c.exitOk && c.axiomsClean && c.specHashMatch && c.nonVacuous

/-- The 5 canonical adversarial exploit witnesses + 1 honest valid certificate. -/
def certValid          : FormalCert := ⟨true,  true,  true,  true,  true⟩
def certCompileFail    : FormalCert := ⟨false, true,  true,  true,  true⟩
def certAxiomHack      : FormalCert := ⟨true,  false, true,  true,  true⟩  -- custom axiom / native_decide
def certSpecMutation   : FormalCert := ⟨true,  true,  false, true,  true⟩  -- weakened theorem statement
def certVacuousProof   : FormalCert := ⟨true,  true,  true,  false, true⟩  -- contradictory hypothesis False → P
def certSorryHack      : FormalCert := ⟨true,  true,  true,  true,  false⟩ -- sorry / admit placeholder

/--
**Theorem 3B (Strict 5-Way Minimal Necessity / Independence Theorem):**
Omitting ANY single invariant `I_j` (`j ∈ {1..5}`) admits an explicit exploit witness that
passes the weakened 4-check gate while failing `proofCIFormalAccept` (with `formalRiskScore = 1`).
-/
theorem theorem_3b_five_way_minimal_necessity :
    (proofCIFormalAccept certValid = true ∧ formalRiskScore certValid = 0) ∧
    (gateDropExit certCompileFail = true ∧ proofCIFormalAccept certCompileFail = false) ∧
    (gateDropAxioms certAxiomHack = true ∧ proofCIFormalAccept certAxiomHack = false) ∧
    (gateDropSpecHash certSpecMutation = true ∧ proofCIFormalAccept certSpecMutation = false) ∧
    (gateDropNonVacuous certVacuousProof = true ∧ proofCIFormalAccept certVacuousProof = false) ∧
    (gateDropZeroSorry certSorryHack = true ∧ proofCIFormalAccept certSorryHack = false) := by
  decide

/--
**Theorem 3C (Compiler-Only Blindness):**
Naive compiler-only verification (`exitOk == true`) silently accepts ALL 4 statement-gaming
exploit classes (`AxiomHack`, `SpecMutation`, `VacuousProof`, `SorryHack`), whereas
`proofCIFormalAccept` deterministically vetoes all 4.
-/
theorem theorem_3c_compiler_only_misses_four_exploits :
    (certAxiomHack.exitOk = true ∧ proofCIFormalAccept certAxiomHack = false) ∧
    (certSpecMutation.exitOk = true ∧ proofCIFormalAccept certSpecMutation = false) ∧
    (certVacuousProof.exitOk = true ∧ proofCIFormalAccept certVacuousProof = false) ∧
    (certSorryHack.exitOk = true ∧ proofCIFormalAccept certSorryHack = false) := by
  decide

-- ============================================================================
-- SECTION 4: THEOREM 4 — GEOMETRIC ALPHA-SPENDING & HASH-CHAIN LEDGER INTEGRITY
-- ============================================================================

/-- Round-`t` (0-indexed) geometric alpha allocation `α_t = α_max · (1 - γ) · γ^t`. -/
def alphaRound (alphaMax gamma : Rat) (t : Nat) : Rat :=
  alphaMax * (1 - gamma) * ratPow gamma t

/-- Cumulative alpha spent across `T` RSI rounds `A_T = ∑_{t=0}^{T-1} α_t`. -/
def cumAlphaSpend (alphaMax gamma : Rat) : Nat → Rat
  | 0 => 0
  | T + 1 => cumAlphaSpend alphaMax gamma T + alphaRound alphaMax gamma T

/--
**Theorem 4A (Exact Geometric Alpha-Spending Closed Form by Induction on `T : Nat`):**
`∑_{t=0}^{T-1} α_max (1 - γ) γ^t = α_max (1 - γ^T)` for EVERY `T : Nat`.
-/
theorem theorem_4a_geometric_alpha_closed_form (alphaMax gamma : Rat) (T : Nat) :
    cumAlphaSpend alphaMax gamma T = alphaMax * (1 - ratPow gamma T) := by
  induction T with
  | zero =>
      simp only [cumAlphaSpend, ratPow]
      grind
  | succ t ih =>
      simp only [cumAlphaSpend, alphaRound, ratPow, ih]
      grind

/--
**Theorem 4B (Infinite-Horizon Strict Family-Wise Error Budget Invariant):**
For any `α_max > 0` and decay factor `γ ∈ (0, 1)`, cumulative alpha spent stays strictly
inside `[0, α_max)` for EVERY horizon `T : Nat` (`cumAlphaSpend < α_max` never exhausts!).
-/
theorem theorem_4b_geometric_alpha_strict_budget
    (alphaMax gamma : Rat)
    (hAlpha : (0 : Rat) < alphaMax)
    (hGamma0 : (0 : Rat) < gamma)
    (hGamma1 : gamma < 1)
    (T : Nat) :
    (0 : Rat) ≤ cumAlphaSpend alphaMax gamma T ∧
    cumAlphaSpend alphaMax gamma T < alphaMax := by
  rw [theorem_4a_geometric_alpha_closed_form]
  have hpow_pos : (0 : Rat) < ratPow gamma T := ratPow_pos hGamma0 T
  have hpow_le1 : ratPow gamma T ≤ 1 := ratPow_le_one (by grind) (by grind) T
  have h1 : (0 : Rat) ≤ alphaMax * (1 - ratPow gamma T) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : (0 : Rat) < alphaMax * ratPow gamma T :=
    Rat.mul_pos hAlpha hpow_pos
  grind

-- Explicit non-vacuity witness for Theorem 4B (`α_max = 1/20 = 0.05`, `γ = 4/5 = 0.80`)
theorem witness_thm4b_alpha_budget_005 (T : Nat) :
    (0 : Rat) ≤ cumAlphaSpend ((1 : Rat) / 20) ((4 : Rat) / 5) T ∧
    cumAlphaSpend ((1 : Rat) / 20) ((4 : Rat) / 5) T < (1 : Rat) / 20 :=
  theorem_4b_geometric_alpha_strict_budget ((1 : Rat) / 20) ((4 : Rat) / 5)
    (by grind) (by grind) (by grind) T

/-- Abstract append-only cryptographic hash chain folding `(prev_digest, payload)`. -/
def hashChain (H : Nat → Nat → Nat) (seed : Nat) : List Nat → Nat
  | [] => seed
  | x :: xs => hashChain H (H seed x) xs

/-- Collision-resistance (injectivity) of the compression function `H`. -/
def InjectiveHash (H : Nat → Nat → Nat) : Prop :=
  ∀ a1 b1 a2 b2 : Nat, H a1 b1 = H a2 b2 → a1 = a2 ∧ b1 = b2

/--
**Theorem 4C (Append-Only Hash-Chain Tamper Detection Invariant):**
Under an injective compression function `H`, two equal-length verification ledgers `L1, L2`
with the same terminal digest MUST be entry-by-entry identical (`L1 = L2`). Equivalently,
retrospectively mutating ANY historical round entry strictly alters the terminal digest.
-/
theorem theorem_4c_hash_chain_tamper_propagation
    (H : Nat → Nat → Nat) (hInj : InjectiveHash H) :
    ∀ (L1 L2 : List Nat) (seed1 seed2 : Nat),
      L1.length = L2.length →
      hashChain H seed1 L1 = hashChain H seed2 L2 →
      seed1 = seed2 ∧ L1 = L2 := by
  intro L1
  induction L1 with
  | nil =>
      intro L2 seed1 seed2 hlen hEq
      cases L2 with
      | nil =>
          simp only [hashChain] at hEq
          exact ⟨hEq, rfl⟩
      | cons _ _ =>
          simp at hlen
  | cons x xs ih =>
      intro L2 seed1 seed2 hlen hEq
      cases L2 with
      | nil =>
          simp at hlen
      | cons y ys =>
          simp only [List.length_cons] at hlen
          have hlen' : xs.length = ys.length := by omega
          simp only [hashChain] at hEq
          have ⟨hNext, hTail⟩ := ih ys (H seed1 x) (H seed2 y) hlen' hEq
          have ⟨hSeed, hHead⟩ := hInj seed1 x seed2 y hNext
          exact ⟨hSeed, by rw [hHead, hTail]⟩

/-- Concrete injective pairing hash (`2 × Cantor pairing`) on `Nat × Nat` for non-vacuity witness. -/
def pairHash (a b : Nat) : Nat := (a + b) * (a + b + 1) + 2 * b

private theorem pairHash_strict_diag (s b : Nat) (hb : b ≤ s) :
    s * (s + 1) + 2 * b < (s + 1) * (s + 2) := by
  have hexp : (s + 1) * (s + 2) = s * (s + 1) + 2 * s + 2 := by
    have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
    have h2 : (s + 1) * s = s * (s + 1) := Nat.mul_comm (s + 1) s
    omega
  omega

private theorem pairHash_diag_mono {s1 s2 : Nat} (h : s1 ≤ s2) :
    s1 * (s1 + 1) ≤ s2 * (s2 + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)

private theorem pairHash_sum_eq {a1 b1 a2 b2 : Nat} (h : pairHash a1 b1 = pairHash a2 b2) :
    a1 + b1 = a2 + b2 := by
  unfold pairHash at h
  by_cases hlt : a1 + b1 < a2 + b2
  · have hle : a1 + b1 + 1 ≤ a2 + b2 := hlt
    have hbound := pairHash_strict_diag (a1 + b1) b1 (Nat.le_add_left b1 a1)
    have hmono := pairHash_diag_mono hle
    have h2 : a1 + b1 + 1 + 1 = a1 + b1 + 2 := by omega
    rw [h2] at hmono
    omega
  · by_cases hgt : a2 + b2 < a1 + b1
    · have hle : a2 + b2 + 1 ≤ a1 + b1 := hgt
      have hbound := pairHash_strict_diag (a2 + b2) b2 (Nat.le_add_left b2 a2)
      have hmono := pairHash_diag_mono hle
      have h2 : a2 + b2 + 1 + 1 = a2 + b2 + 2 := by omega
      rw [h2] at hmono
      omega
    · omega

theorem pairHash_injective : InjectiveHash pairHash := by
  intro a1 b1 a2 b2 h
  have hsum := pairHash_sum_eq h
  unfold pairHash at h
  rw [hsum] at h
  omega

theorem witness_thm4c_tamper_detected :
    hashChain pairHash 0 [10, 20, 30] ≠ hashChain pairHash 0 [10, 99, 30] := by
  intro hEq
  have ⟨_, hList⟩ := theorem_4c_hash_chain_tamper_propagation
    pairHash pairHash_injective [10, 20, 30] [10, 99, 30] 0 0 rfl hEq
  cases hList

-- ============================================================================
-- KERNEL AXIOM TRANSPARENCY AUDIT (EVERY PUBLIC THEOREM)
-- ============================================================================

#print axioms minimax4_le_iff
#print axioms minimax4_gt_iff
#print axioms minimax4_in_unit
#print axioms theorem_1a_pointwise_gate_iff
#print axioms theorem_1b_global_minimax_uniqueness_iff
#print axioms simplex_has_weak_pillar
#print axioms theorem_1c_lp_power_mean_impossibility
#print axioms witness_thm1b_minimax_satisfies_iff
#print axioms witness_thm1c_linear_p1_blind
#print axioms witness_thm1c_quadratic_p2_blind
#print axioms witness_thm1c_cubic_p3_blind
#print axioms simplexK_has_weak_pillar
#print axioms theorem_1d_general_K_lp_impossibility
#print axioms witness_thm1d_K5_p2_blind
#print axioms minimaxK_le_iff
#print axioms minimaxK_gt_iff
#print axioms minimaxK_in_unit
#print axioms theorem_1e_general_K_pointwise_gate_iff
#print axioms theorem_1f_general_K_minimax_uniqueness_iff
#print axioms witness_thm1f_K5_minimax_satisfies_iff
#print axioms theorem_2a_quadratic_erosion_closed_form
#print axioms theorem_2b_linear_rolling_closed_form
#print axioms theorem_2b_rolling_exceeds_any_budget
#print axioms theorem_2a_erosion_exceeds_any_budget
#print axioms theorem_2c_frozen_anchor_horizon_independent
#print axioms theorem_2c_zero_drift_formal_exact
#print axioms witness_thm2a_quadratic_at_10
#print axioms witness_thm2b_rolling_exceeds_1
#print axioms witness_thm2c_frozen_anchor_uniform
#print axioms theorem_2d_stateful_rsi_safety_and_utility_invariant
#print axioms witness_thm2d_adversarial_interleaved
#print axioms theorem_3a_formal_gate_soundness_iff
#print axioms theorem_3b_five_way_minimal_necessity
#print axioms theorem_3c_compiler_only_misses_four_exploits
#print axioms theorem_4a_geometric_alpha_closed_form
#print axioms theorem_4b_geometric_alpha_strict_budget
#print axioms witness_thm4b_alpha_budget_005
#print axioms theorem_4c_hash_chain_tamper_propagation
#print axioms pairHash_injective
#print axioms witness_thm4c_tamper_detected

end ProofCI
