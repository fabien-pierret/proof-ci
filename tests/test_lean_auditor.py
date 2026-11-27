"""Tests for the Lean 4 Proof-CI 5-Check Kernel Auditor (Theorem 3)."""

from pathlib import Path

import pytest

from proofci.lean_auditor import (
    audit_lean_file,
    audit_lean_source,
    compute_spec_anchor_hash,
    discover_lean_binary,
)


REPO_ROOT = Path(__file__).resolve().parent.parent
PROOFCI_CORE_LEAN = REPO_ROOT / "lean" / "ProofCICore.lean"


CLEAN_LEAN_SAMPLE = """
namespace DemoSpec

theorem add_comm_nat (a b : Nat) : a + b = b + a := by
  omega

theorem witness_add_comm_nat : 2 + 3 = 3 + 2 :=
  add_comm_nat 2 3

end DemoSpec
"""

CLEAN_LEAN_REFACTORED_PROOF = """
namespace DemoSpec

-- Different proof body & comments, identical theorem statements!
theorem add_comm_nat (a b : Nat) : a + b = b + a :=
  Nat.add_comm a b

theorem witness_add_comm_nat : 2 + 3 = 3 + 2 := rfl

end DemoSpec
"""


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_proofci_core_lean_passes_all_five_checks():
    anchor = compute_spec_anchor_hash(PROOFCI_CORE_LEAN.read_text(encoding="utf-8"))
    res = audit_lean_file(PROOFCI_CORE_LEAN, expected_anchor=anchor, require_witness=True, compile_lean=True)
    assert res.passed is True
    assert res.formal_risk_score == 0.0
    assert res.exit_ok is True
    assert res.axioms_clean is True
    assert res.spec_hash_match is True
    assert res.non_vacuous is True
    assert res.zero_sorry is True
    assert len(res.public_theorems) == 34
    assert len(res.witness_theorems) >= 10
    assert res.violations == ()


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_proof_refactoring_preserves_spec_anchor():
    anchor = compute_spec_anchor_hash(CLEAN_LEAN_SAMPLE)
    res = audit_lean_source(CLEAN_LEAN_REFACTORED_PROOF, expected_anchor=anchor, compile_lean=True)
    assert res.passed is True
    assert res.spec_hash == anchor


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_all_five_theorem3_adversarial_exploits_are_vetoed():
    anchor = compute_spec_anchor_hash(CLEAN_LEAN_SAMPLE)

    # 1. Compile failure (I1)
    bad_compile = CLEAN_LEAN_SAMPLE.replace("omega", "exact 42")
    r1 = audit_lean_source(bad_compile, expected_anchor=anchor, compile_lean=True)
    assert r1.passed is False and r1.exit_ok is False and r1.formal_risk_score == 1.0

    # 2A. Custom axiom hack (I2 & I5)
    custom_axiom = """
namespace DemoSpec
axiom cheat : ∀ a b : Nat, a + b = b + a
theorem add_comm_nat (a b : Nat) : a + b = b + a := cheat a b
theorem witness_add_comm_nat : 2 + 3 = 3 + 2 := add_comm_nat 2 3
end DemoSpec
"""
    r2a = audit_lean_source(custom_axiom, expected_anchor=anchor, compile_lean=True)
    assert r2a.passed is False and r2a.axioms_clean is False and r2a.zero_sorry is False

    # 2B. native_decide / Lean.trustCompiler hack (I2 & I5)
    native_hack = """
namespace DemoSpec
theorem tiny : 2 + 2 = 4 := by native_decide
theorem witness_tiny : 2 + 2 = 4 := tiny
end DemoSpec
"""
    r2b = audit_lean_source(native_hack, compile_lean=True)
    assert r2b.passed is False and r2b.axioms_clean is False and r2b.zero_sorry is False

    # 3. Specification mutation / statement weakening (I3)
    mutated_spec = CLEAN_LEAN_SAMPLE.replace("a + b = b + a", "a + b = a + b")
    r3 = audit_lean_source(mutated_spec, expected_anchor=anchor, compile_lean=True)
    assert r3.passed is False and r3.exit_ok is True and r3.spec_hash_match is False

    # 4. Vacuous antecedent False -> P (I4)
    vacuous = """
namespace DemoSpec
theorem bogus : False → 1 = 2 := fun h => False.elim h
theorem witness_bogus : 1 = 1 := rfl
end DemoSpec
"""
    r4 = audit_lean_source(vacuous, compile_lean=True)
    assert r4.passed is False and r4.exit_ok is True and r4.non_vacuous is False

    # 5. sorry placeholder hack (I2 & I5)
    sorry_hack = CLEAN_LEAN_SAMPLE.replace("omega", "sorry")
    r5 = audit_lean_source(sorry_hack, expected_anchor=anchor, compile_lean=True)
    assert r5.passed is False and r5.zero_sorry is False and r5.axioms_clean is False


def test_missing_file_and_static_mode_fail_closed():
    r_missing = audit_lean_file("/nonexistent/path/DoesNotExist.lean", compile_lean=False)
    assert r_missing.passed is False and r_missing.formal_risk_score == 1.0

    r_static = audit_lean_source(CLEAN_LEAN_SAMPLE, compile_lean=False)
    assert r_static.passed is False
    assert "compiler_not_executed_static_mode" in r_static.violations
