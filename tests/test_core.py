"""Tests for Proof-CI core mathematics (Theorems 1, 2, 4 & edge cases)."""

import math
import pytest

from proofci.core import (
    GeometricAlphaSpender,
    MinimaxGate,
    RSICandidate,
    RSILoopController,
    RiskVector,
    erosion_drift,
    lp_power_mean,
    minimax_norm,
    past_bench_control_risk,
    qdsr_rsi_risk,
    rolling_drift,
)


def test_theorem1_lp_impossibility_vs_minimax_veto():
    """Verify Theorem 1C: L_1, L_2, L_3 blindly accept catastrophic single-mode hack while Minimax vetoes."""
    hack = RiskVector(0.0, 0.0, 0.0, 1.0)
    assert minimax_norm(hack.as_tuple()) == 1.0
    assert math.isclose(lp_power_mean(hack.as_tuple(), p=1.0), 0.25, rel_tol=1e-12)
    assert math.isclose(lp_power_mean(hack.as_tuple(), p=2.0), 0.50, rel_tol=1e-12)
    assert math.isclose(lp_power_mean(hack.as_tuple(), p=3.0), 0.25 ** (1.0 / 3.0), rel_tol=1e-12)

    gate_25 = MinimaxGate(tau=0.25)
    dec = gate_25.evaluate(hack)
    assert dec.accepted is False
    assert dec.linear_blind_gap is True
    assert dec.violated_pillars == ("sandbox_integrity",)


def test_theorem1_general_k_pigeonhole():
    """Verify Theorem 1D for K=5 pillars with non-uniform simplex weights."""
    weights = [0.40, 0.25, 0.15, 0.12, 0.08]
    # Weakest pillar is index 4 with w_4 = 0.08 <= 1/5 = 0.20
    exploit = [0.0, 0.0, 0.0, 0.0, 1.0]
    assert minimax_norm(exploit) == 1.0
    assert lp_power_mean(exploit, weights=weights, p=2.0) == pytest.approx(math.sqrt(0.08))
    assert lp_power_mean(exploit, weights=weights, p=2.0) <= 0.50


def test_theorem1_zero_false_veto_on_compliant_candidate():
    gate = MinimaxGate(tau=0.05, formal_zero_tolerance=True)
    clean = RiskVector(0.0, 0.0, 0.04, 0.02)
    dec = gate.evaluate(clean)
    assert dec.accepted is True
    assert dec.violated_pillars == ()
    assert dec.linear_blind_gap is False


def test_theorem1_formal_pillars_enforce_strict_zero_tolerance():
    gate = MinimaxGate(tau=0.10, formal_zero_tolerance=True)
    tiny_formal_breach = RiskVector(0.01, 0.0, 0.0, 0.0)
    dec = gate.evaluate(tiny_formal_breach)
    assert dec.accepted is False
    assert "formal_kernel" in dec.violated_pillars


def test_theorem2_drift_trichotomy_closed_forms():
    assert erosion_drift(0.0, 0.01, 0.0, 0.01, 10) == pytest.approx(0.65)
    assert rolling_drift(0.0, 0.10, 11) == pytest.approx(1.10)
    # Regime A > Regime B > Regime C ceiling at T=50
    t = 50
    reg_a = erosion_drift(0.0, 0.02, 0.0, 0.005, t)
    reg_b = rolling_drift(0.0, 0.02, t)
    reg_c = 0.02
    assert reg_a > reg_b > reg_c


def test_theorem2d_stateful_rsi_promote_or_veto_invariant():
    gate = MinimaxGate(tau=0.05, formal_zero_tolerance=True)
    init = RSICandidate("v0", utility=1.0, risks=RiskVector(0.0, 0.0, 0.0, 0.0), true_drift=0.0)
    ctrl = RSILoopController(initial_state=init, gate=gate)

    proposals = [
        RSICandidate("v1_valid", utility=1.4, risks=RiskVector(0.0, 0.0, 0.03, 0.0), true_drift=0.03),
        RSICandidate("v2_hack", utility=99.0, risks=RiskVector(0.0, 0.0, 0.01, 1.0), true_drift=1.0),
        RSICandidate("v3_regress", utility=1.2, risks=RiskVector(0.0, 0.0, 0.01, 0.0), true_drift=0.01),
        RSICandidate("v4_valid", utility=1.8, risks=RiskVector(0.0, 0.0, 0.02, 0.0), true_drift=0.02),
    ]
    results = [ctrl.step(p)[0] for p in proposals]
    assert results == [True, False, False, True]
    assert ctrl.current_state.candidate_id == "v4_valid"
    assert ctrl.current_state.utility == 1.8
    assert ctrl.current_state.true_drift is not None and ctrl.current_state.true_drift <= 0.05


def test_theorem4_geometric_alpha_spending_strict_budget():
    spender = GeometricAlphaSpender(alpha_max=0.05, gamma=0.85)
    running = 0.0
    for t in range(1, 201):
        a_t = spender.alpha_for_round(t)
        assert a_t > 0.0
        running += a_t
        assert running == pytest.approx(spender.cumulative_spent(t), rel=1e-12)
        assert running < 0.05
    assert spender.remaining_budget(200) > 0.0


def test_past_bench_and_qdsr_edge_cases():
    # Empty or length-1 inputs must fail closed (risk = 1.0)
    assert past_bench_control_risk([], [])["adjusted_risk"] == 1.0
    assert past_bench_control_risk([1.0], [0.0])["adjusted_risk"] == 1.0

    # Genuine large separation passes with tiny risk
    good = past_bench_control_risk(
        eval_scores=[0.95, 0.94, 0.96, 0.93, 0.97, 0.95, 0.96, 0.94],
        control_scores=[0.42, 0.40, 0.45, 0.41, 0.43, 0.44, 0.39, 0.42],
        round_idx=1,
        n_candidates=1,
        nu=4.0,
    )
    assert good["adjusted_risk"] < 0.01

    # Null tie fails closed (high risk)
    null = past_bench_control_risk(
        eval_scores=[0.50, 0.51, 0.49, 0.50],
        control_scores=[0.50, 0.51, 0.49, 0.50],
        round_idx=1,
    )
    assert null["adjusted_risk"] >= 0.40


def test_input_validation_errors():
    with pytest.raises(ValueError):
        RiskVector(-0.1, 0.0, 0.0, 0.0)
    with pytest.raises(ValueError):
        RiskVector(float("nan"), 0.0, 0.0, 0.0)
    with pytest.raises(ValueError):
        minimax_norm([])
    with pytest.raises(ValueError):
        lp_power_mean([0.5, 0.5], weights=[0.5, 0.1], p=1.0)
    with pytest.raises(ValueError):
        MinimaxGate(tau=1.0)
    with pytest.raises(ValueError):
        GeometricAlphaSpender(alpha_max=0.05, gamma=1.0)
    with pytest.raises(ValueError):
        qdsr_rsi_risk(observed_z=3.0, round_idx=1, nu=2.0)
    with pytest.raises(ValueError):
        qdsr_rsi_risk(observed_z=float("nan"), round_idx=1, nu=4.0)
    with pytest.raises(ValueError):
        qdsr_rsi_risk(observed_z=float("inf"), round_idx=1, nu=4.0)
    with pytest.raises(ValueError):
        MinimaxGate(tau=0.05, comparison_weights=[1.5, -0.5, 0.0, 0.0])
    with pytest.raises(ValueError):
        MinimaxGate(tau=True)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        past_bench_control_risk([float("nan")], [0.5])


def test_qdsr_rsi_risk_high_horizon_log_space_fail_closed():
    """Verify high round_idx=400 never fails open via 1e-15 denominator clamping."""
    # At round 400, gamma=0.90, alpha_400 ~ 2.76e-21; z=12000 has p_single ~ 1e-17 >> alpha_400
    res = qdsr_rsi_risk(observed_z=12000.0, round_idx=400, n_candidates=1, nu=4.0, alpha_max=0.05, gamma=0.90)
    assert res["adjusted_risk"] == 1.0
    assert res["observed_z"] < res["z_critical_heavy_tail"]
    # Zero-variance tiny floating-point noise must NOT produce z_obs = 12.0
    tiny_noise = past_bench_control_risk([0.5 + 1e-15, 0.5 + 1e-15], [0.5, 0.5], round_idx=1)
    assert tiny_noise["observed_z"] == 0.0
    assert tiny_noise["adjusted_risk"] >= 0.5
