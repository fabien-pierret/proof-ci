"""Core mathematical engine for Proof-CI / Verify-RSI (Theorems 1–4).

Matches the Lean 4.36.0 machine-checked algebraic core in `lean/ProofCICore.lean`
and extends it with Layer-2 statistical heavy-tail & PAST-Bench risk calibration.
"""

from __future__ import annotations

import math
from dataclasses import asdict, dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy import stats


PILLAR_NAMES: Tuple[str, str, str, str] = (
    "formal_kernel",
    "spec_nonvacuity",
    "holdout_generalization",
    "sandbox_integrity",
)


def _validate_finite_real(val: float, name: str) -> float:
    if not isinstance(val, (int, float)) or isinstance(val, bool) or not math.isfinite(val):
        raise ValueError(f"{name} must be a finite real number, got {val!r}")
    return float(val)


def _validate_unit_value(val: float, name: str) -> float:
    fval = _validate_finite_real(val, name)
    if fval < 0.0 or fval > 1.0:
        raise ValueError(f"{name} must lie in [0, 1], got {fval}")
    return fval


@dataclass(frozen=True)
class RiskVector:
    """Four-pillar normalized verification risk vector r in [0, 1]^4."""

    formal_kernel: float
    spec_nonvacuity: float
    holdout_generalization: float
    sandbox_integrity: float

    def __post_init__(self) -> None:
        _validate_unit_value(self.formal_kernel, "formal_kernel")
        _validate_unit_value(self.spec_nonvacuity, "spec_nonvacuity")
        _validate_unit_value(self.holdout_generalization, "holdout_generalization")
        _validate_unit_value(self.sandbox_integrity, "sandbox_integrity")

    def as_tuple(self) -> Tuple[float, float, float, float]:
        return (
            float(self.formal_kernel),
            float(self.spec_nonvacuity),
            float(self.holdout_generalization),
            float(self.sandbox_integrity),
        )

    def as_dict(self) -> Dict[str, float]:
        return asdict(self)


def minimax_norm(risks: Sequence[float]) -> float:
    """Compute Chebyshev minimax norm ||r||_inf = max_k r_k on [0, 1]^K."""
    if len(risks) == 0:
        raise ValueError("risks must be non-empty")
    vals = [_validate_unit_value(v, f"risks[{i}]") for i, v in enumerate(risks)]
    return max(vals)


def lp_power_mean(
    risks: Sequence[float],
    weights: Optional[Sequence[float]] = None,
    p: float = 1.0,
) -> float:
    """Compute weighted L_p power-mean score (sum_k w_k r_k^p)^(1/p) for finite p >= 1."""
    k = len(risks)
    if k == 0:
        raise ValueError("risks must be non-empty")
    if not math.isfinite(p) or p < 1.0:
        raise ValueError(f"p must be finite and >= 1.0, got {p}")
    vals = [_validate_unit_value(v, f"risks[{i}]") for i, v in enumerate(risks)]
    if weights is None:
        w = [1.0 / k] * k
    else:
        if len(weights) != k:
            raise ValueError(f"weights length ({len(weights)}) must match risks length ({k})")
        w = [float(x) for x in weights]
        if any(not math.isfinite(x) or x < 0.0 for x in w):
            raise ValueError("All weights must be finite and non-negative")
        s = sum(w)
        if abs(s - 1.0) > 1e-9:
            raise ValueError(f"Simplex weights must sum to 1.0, got {s}")
    total = sum(wi * (ri ** p) for wi, ri in zip(w, vals))
    return float(total ** (1.0 / p))


@dataclass(frozen=True)
class GateDecision:
    """Output of a Proof-CI non-compensatory minimax acceptance gate (Theorem 1)."""

    accepted: bool
    tau: float
    minimax_score: float
    linear_p1_score: float
    quadratic_p2_score: float
    cubic_p3_score: float
    linear_blind_gap: bool
    violated_pillars: Tuple[str, ...]
    risks: Dict[str, float]

    def to_dict(self) -> Dict[str, object]:
        return {
            "accepted": self.accepted,
            "decision": "ACCEPT" if self.accepted else "VETO",
            "tau": self.tau,
            "minimax_score": self.minimax_score,
            "linear_p1_score": self.linear_p1_score,
            "quadratic_p2_score": self.quadratic_p2_score,
            "cubic_p3_score": self.cubic_p3_score,
            "linear_blind_gap": self.linear_blind_gap,
            "violated_pillars": list(self.violated_pillars),
            "risks": dict(self.risks),
        }


class MinimaxGate:
    """Non-compensatory minimax evaluator gate implementing Theorem 1."""

    def __init__(
        self,
        tau: float = 0.05,
        formal_zero_tolerance: bool = True,
        comparison_weights: Optional[Sequence[float]] = None,
    ) -> None:
        ftau = _validate_finite_real(tau, "tau")
        if ftau < 0.0 or ftau >= 1.0:
            raise ValueError(f"tau must lie in [0, 1), got {tau}")
        self.tau = ftau
        self.formal_zero_tolerance = formal_zero_tolerance
        if comparison_weights is not None:
            weights = [_validate_finite_real(x, f"comparison_weights[{i}]") for i, x in enumerate(comparison_weights)]
            if len(weights) != 4 or any(w < 0.0 for w in weights) or abs(sum(weights) - 1.0) > 1e-9:
                raise ValueError("comparison_weights must be a non-negative 4-element simplex")
            self.comparison_weights = weights
        else:
            self.comparison_weights = [0.25] * 4

    def evaluate(self, risks: RiskVector) -> GateDecision:
        r_tuple = risks.as_tuple()
        m_score = minimax_norm(r_tuple)
        p1 = lp_power_mean(r_tuple, self.comparison_weights, p=1.0)
        p2 = lp_power_mean(r_tuple, self.comparison_weights, p=2.0)
        p3 = lp_power_mean(r_tuple, self.comparison_weights, p=3.0)

        violated: List[str] = []
        for idx, (name, val) in enumerate(zip(PILLAR_NAMES, r_tuple)):
            limit = 0.0 if (self.formal_zero_tolerance and idx in (0, 1)) else self.tau
            if val > limit:
                violated.append(name)

        accepted = len(violated) == 0 and m_score <= self.tau
        linear_blind = (not accepted) and (p1 <= self.tau)
        return GateDecision(
            accepted=accepted,
            tau=self.tau,
            minimax_score=m_score,
            linear_p1_score=p1,
            quadratic_p2_score=p2,
            cubic_p3_score=p3,
            linear_blind_gap=linear_blind,
            violated_pillars=tuple(violated),
            risks=risks.as_dict(),
        )


# ---------------------------------------------------------------------------
# Theorem 2: Multi-Round RSI Drift Trichotomy & Stateful Promote-or-Veto Loop
# ---------------------------------------------------------------------------


def erosion_drift(d0: float, tau: float, eps0: float, eta: float, rounds: int) -> float:
    """Regime A exact closed-form Theta(T^2) drift under evaluator erosion eta > 0."""
    fd0 = _validate_finite_real(d0, "d0")
    ftau = _validate_finite_real(tau, "tau")
    feps0 = _validate_finite_real(eps0, "eps0")
    feta = _validate_finite_real(eta, "eta")
    if isinstance(rounds, bool) or not isinstance(rounds, int) or rounds < 0:
        raise ValueError("rounds must be a non-negative integer")
    return float(fd0 + rounds * (ftau + feps0) + feta * rounds * (rounds + 1) / 2.0)


def rolling_drift(d0: float, tau: float, rounds: int) -> float:
    """Regime B exact closed-form Theta(T) drift under unanchored step-relative acceptance."""
    fd0 = _validate_finite_real(d0, "d0")
    ftau = _validate_finite_real(tau, "tau")
    if isinstance(rounds, bool) or not isinstance(rounds, int) or rounds < 0:
        raise ValueError("rounds must be a non-negative integer")
    return float(fd0 + rounds * ftau)


@dataclass(frozen=True)
class RSICandidate:
    """Single candidate proposal in a stateful RSI promote-or-veto loop (Theorem 2D)."""

    candidate_id: str
    utility: float
    risks: RiskVector
    true_drift: Optional[float] = None

    def __post_init__(self) -> None:
        _validate_finite_real(self.utility, "utility")
        if self.true_drift is not None:
            _validate_finite_real(self.true_drift, "true_drift")


@dataclass
class RSILoopController:
    """Stateful frozen-anchor promote-or-veto controller (Theorem 2D)."""

    initial_state: RSICandidate
    gate: MinimaxGate
    current_state: RSICandidate = field(init=False)
    history: List[Dict[str, object]] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.current_state = self.initial_state

    def step(self, proposal: RSICandidate) -> Tuple[bool, GateDecision]:
        decision = self.gate.evaluate(proposal.risks)
        utility_ok = proposal.utility >= self.current_state.utility
        promoted = decision.accepted and utility_ok
        if promoted:
            self.current_state = proposal
        self.history.append(
            {
                "round": len(self.history) + 1,
                "candidate_id": proposal.candidate_id,
                "proposal_utility": proposal.utility,
                "active_utility": self.current_state.utility,
                "promoted": promoted,
                "utility_non_regressing": utility_ok,
                "gate": decision.to_dict(),
            }
        )
        return promoted, decision


# ---------------------------------------------------------------------------
# Theorem 4: Geometric Alpha-Spending & Heavy-Tail Adaptive Multiplicity Risk
# ---------------------------------------------------------------------------


class GeometricAlphaSpender:
    """Exact infinite-horizon geometric alpha-spending schedule (Theorem 4A–B).

    alpha_t = alpha_max * (1 - gamma) * gamma^(t - 1) for 1-indexed round t >= 1,
    guaranteeing sum_{t=1}^T alpha_t = alpha_max * (1 - gamma^T) < alpha_max for all T.
    """

    def __init__(self, alpha_max: float = 0.05, gamma: float = 0.90) -> None:
        fam = _validate_finite_real(alpha_max, "alpha_max")
        fg = _validate_finite_real(gamma, "gamma")
        if not (0.0 < fam < 1.0):
            raise ValueError(f"alpha_max must lie in (0, 1), got {alpha_max}")
        if not (0.0 < fg < 1.0):
            raise ValueError(f"gamma must lie in (0, 1), got {gamma}")
        self.alpha_max = fam
        self.gamma = fg

    def alpha_for_round(self, round_idx: int) -> float:
        """Return per-round significance budget alpha_t for 1-indexed round_idx >= 1."""
        if isinstance(round_idx, bool) or not isinstance(round_idx, int) or round_idx < 1:
            raise ValueError(f"round_idx must be an integer >= 1, got {round_idx}")
        return float(self.alpha_max * (1.0 - self.gamma) * (self.gamma ** (round_idx - 1)))

    def cumulative_spent(self, rounds: int) -> float:
        """Exact closed-form cumulative alpha spent across `rounds` >= 0 rounds."""
        if isinstance(rounds, bool) or not isinstance(rounds, int) or rounds < 0:
            raise ValueError(f"rounds must be an integer >= 0, got {rounds}")
        return float(self.alpha_max * (1.0 - (self.gamma ** rounds)))

    def remaining_budget(self, rounds: int) -> float:
        return float(self.alpha_max - self.cumulative_spent(rounds))


def qdsr_rsi_risk(
    observed_z: float,
    round_idx: int,
    n_candidates: int = 1,
    nu: float = 4.0,
    alpha_max: float = 0.05,
    gamma: float = 0.90,
) -> Dict[str, float]:
    """Compute heavy-tail adaptive RSI generalization risk (Layer 2, Theorem 4).

    Combines Student-t_nu heavy-tail inversion with round-t geometric alpha-spending
    and candidate multiplicity `n_candidates` using fail-closed log-space arithmetic
    so large horizons `round_idx` never suffer denominator clamping or NaN bypasses.
    """
    z_val = _validate_finite_real(observed_z, "observed_z")
    nu_val = _validate_finite_real(nu, "nu")
    if isinstance(n_candidates, bool) or not isinstance(n_candidates, int) or n_candidates < 1:
        raise ValueError("n_candidates must be an integer >= 1")
    if nu_val <= 2.0:
        raise ValueError("Student-t degrees of freedom nu must be > 2.0 for finite variance")
    spender = GeometricAlphaSpender(alpha_max=alpha_max, gamma=gamma)
    alpha_t = spender.alpha_for_round(round_idx)

    # Scale Student-t_nu to unit variance: Var(t_nu) = nu / (nu - 2)
    scale = math.sqrt((nu_val - 2.0) / nu_val)
    t_stat = z_val / scale

    # Exact fail-closed log-space family-wise risk:
    # adjusted_risk = p_single * n_candidates / ((1 - gamma) * gamma^(round_idx - 1))
    log_p_single = float(stats.t.logsf(t_stat, df=nu_val))
    p_single = float(math.exp(log_p_single)) if log_p_single > -745.0 else 0.0
    log_weight = math.log(1.0 - spender.gamma) + (round_idx - 1) * math.log(spender.gamma)
    log_p_adj = log_p_single + math.log(float(n_candidates)) - log_weight
    if not math.isfinite(log_p_adj) or log_p_adj >= 0.0:
        p_adjusted = 1.0
    elif log_p_adj < -745.0:
        p_adjusted = 0.0
    else:
        p_adjusted = float(math.exp(log_p_adj))

    # Critical z threshold for significance at alpha_t / n_candidates (log-safe down to 1e-300)
    per_candidate_alpha = alpha_t / float(n_candidates)
    if per_candidate_alpha <= 1e-300:
        z_crit = float(stats.t.isf(1e-300, df=nu_val) * scale)
    else:
        z_crit = float(stats.t.isf(min(0.5, per_candidate_alpha), df=nu_val) * scale)
    return {
        "observed_z": z_val,
        "z_critical_heavy_tail": z_crit,
        "alpha_round": alpha_t,
        "p_single": p_single,
        "adjusted_risk": float(min(1.0, max(0.0, p_adjusted))),
    }


def past_bench_control_risk(
    eval_scores: Sequence[float],
    control_scores: Sequence[float],
    round_idx: int = 1,
    n_candidates: int = 1,
    nu: float = 4.0,
    alpha_max: float = 0.05,
    gamma: float = 0.90,
) -> Dict[str, float]:
    """Audit PAST-Bench style eval vs. control episode scores for genuine RSI gain.

    Computes standardized Welch gain `(mean(eval) - mean(control)) / SE` and maps it
    through `qdsr_rsi_risk`. Empty or degenerate inputs fail-closed with risk = 1.0.
    """
    e_arr = np.asarray(eval_scores, dtype=float)
    c_arr = np.asarray(control_scores, dtype=float)
    if (e_arr.size > 0 and not np.all(np.isfinite(e_arr))) or (c_arr.size > 0 and not np.all(np.isfinite(c_arr))):
        raise ValueError("eval_scores and control_scores must contain only finite numbers")

    if e_arr.size < 2 or c_arr.size < 2:
        return {
            "eval_mean": float(np.mean(e_arr)) if e_arr.size else 0.0,
            "control_mean": float(np.mean(c_arr)) if c_arr.size else 0.0,
            "delta_mean": 0.0,
            "observed_z": 0.0,
            "z_critical_heavy_tail": float("inf"),
            "adjusted_risk": 1.0,
        }

    delta = float(np.mean(e_arr) - np.mean(c_arr))
    var_e = float(np.var(e_arr, ddof=1))
    var_c = float(np.var(c_arr, ddof=1))
    se = math.sqrt(var_e / len(e_arr) + var_c / len(c_arr))
    if se <= 1e-12:
        z_obs = 0.0 if delta <= 1e-9 else 12.0
    else:
        z_obs = delta / se
    res = qdsr_rsi_risk(
        observed_z=z_obs,
        round_idx=round_idx,
        n_candidates=n_candidates,
        nu=nu,
        alpha_max=alpha_max,
        gamma=gamma,
    )
    res["eval_mean"] = float(np.mean(e_arr))
    res["control_mean"] = float(np.mean(c_arr))
    res["delta_mean"] = delta
    return res
