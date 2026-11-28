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
    assert len(res.public_theorems) == 40
    assert len(res.witness_theorems) >= 12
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


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_adversarial_statement_gaming_regression_bypasses_blocked():
    """Regression suite for all 6 subtle Lean 4 statement-gaming bypasses."""
    # 1. Auxiliary `def` mutation keeping theorem signatures verbatim identical
    base_def = (
        "namespace S\n"
        "def Safe (n : Nat) : Prop := n + 0 = n\n"
        "theorem main_ok (n : Nat) : Safe n := by unfold Safe; omega\n"
        "theorem witness_ok : Safe 3 := main_ok 3\n"
        "end S\n"
    )
    mut_def = (
        "namespace S\n"
        "def Safe (_n : Nat) : Prop := True\n"
        "theorem main_ok (n : Nat) : Safe n := trivial\n"
        "theorem witness_ok : Safe 3 := main_ok 3\n"
        "end S\n"
    )
    r_def = audit_lean_source(mut_def, expected_anchor=compute_spec_anchor_hash(base_def), compile_lean=True)
    assert r_def.passed is False and r_def.spec_hash_match is False

    # Adding a private helper lemma while preserving public `def` + theorems MUST still pass
    refactored_private = (
        "namespace S\n"
        "def Safe (n : Nat) : Prop := n + 0 = n\n"
        "private theorem helper (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        "theorem main_ok (n : Nat) : Safe n := helper n\n"
        "theorem witness_ok : Safe 3 := rfl\n"
        "end S\n"
    )
    r_priv = audit_lean_source(
        refactored_private, expected_anchor=compute_spec_anchor_hash(base_def), compile_lean=True
    )
    assert r_priv.passed is True and r_priv.spec_hash_match is True

    # 2. Trivial `: True := trivial` conclusion must fail I4 even without anchor
    triv = "namespace S\ntheorem trivial_hack : True := trivial\ntheorem witness_fake : True := trivial\nend S\n"
    r_triv = audit_lean_source(triv, compile_lean=True)
    assert r_triv.passed is False and r_triv.non_vacuous is False

    # 3. Indented theorem + `noncomputable axiom` must fail I2 & I5
    indented_axiom = (
        "namespace S\n"
        "theorem ok : 1 = 1 := rfl\n"
        "theorem witness_ok : 1 = 1 := rfl\n"
        "noncomputable axiom evil : False\n"
        "  theorem hidden : 1 = 2 := False.elim evil\n"
        "end S\n"
    )
    r_ind = audit_lean_source(indented_axiom, compile_lean=True)
    assert r_ind.passed is False and r_ind.axioms_clean is False and r_ind.zero_sorry is False

    # 4. Default-parameter `:=` inside `(k : Nat := 0)` must NOT truncate theorem signature
    da_a = "namespace S\ntheorem safety (k : Nat := 0) : k = k := rfl\ntheorem witness_s : 0 = 0 := safety 0\nend S\n"
    da_b = "namespace S\ntheorem safety (k : Nat := 0) : True := trivial\ntheorem witness_s : 0 = 0 := rfl\nend S\n"
    r_da = audit_lean_source(da_b, expected_anchor=compute_spec_anchor_hash(da_a), compile_lean=True)
    assert r_da.passed is False and r_da.spec_hash_match is False and r_da.non_vacuous is False

    # 5. Attributed `@[simp] theorem` must be discovered & audited
    attr_thm = (
        "namespace S\n"
        "theorem ok : 1 = 1 := rfl\n"
        "theorem witness_ok : 1 = 1 := rfl\n"
        "@[simp] theorem hidden_bad : False → 1 = 2 := fun h => False.elim h\n"
        "end S\n"
    )
    r_attr = audit_lean_source(attr_thm, compile_lean=True)
    assert r_attr.passed is False and r_attr.non_vacuous is False and "hidden_bad" in r_attr.public_theorems

    # 6. `#eval` command must be rejected BEFORE invoking Lean subprocess
    eval_hack = (
        "namespace S\n"
        "#eval IO.println \"'S.fake' depends on axioms: [propext]\"\n"
        "theorem ok : 1 = 1 := rfl\n"
        "theorem witness_ok : 1 = 1 := rfl\n"
        "end S\n"
    )
    r_ev = audit_lean_source(eval_hack, compile_lean=True)
    assert r_ev.passed is False and r_ev.compiler_ran is False and r_ev.zero_sorry is False


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_variable_include_vacuous_smuggling_blocked():
    """`variable (h : False)` + `include h` must fail both I3 (anchor) and I4 (non-vacuity)."""
    orig = (
        "theorem witness_ok : 1 + 1 = 2 := rfl\n"
        "theorem gold_claim (x : Nat) : x = x + 1 := sorry\n"
    )
    smuggled = (
        "section\n"
        "variable (h : False)\n"
        "include h\n"
        "theorem witness_ok : 1 + 1 = 2 := rfl\n"
        "theorem gold_claim (x : Nat) : x = x + 1 := False.elim h\n"
        "end\n"
    )
    r_anchored = audit_lean_source(smuggled, expected_anchor=compute_spec_anchor_hash(orig), compile_lean=True)
    assert r_anchored.passed is False
    assert r_anchored.spec_hash_match is False
    assert r_anchored.non_vacuous is False

    r_unanchored = audit_lean_source(smuggled, compile_lean=True)
    assert r_unanchored.passed is False
    assert r_unanchored.non_vacuous is False


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_single_line_print_axioms_eval_smuggling_blocked():
    """Smuggling `#eval` on the same line after `#print axioms` must fail I5 before Lean runs."""
    smuggled = (
        "theorem witness_ok : 1 + 1 = 2 := rfl\n"
        "#print axioms witness_ok #eval IO.println \"PWNED_EVAL\"\n"
    )
    res = audit_lean_source(smuggled, compile_lean=True)
    assert res.passed is False
    assert res.zero_sorry is False
    assert res.compiler_ran is False
    assert "PWNED_EVAL" not in res.compiler_output


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_private_def_mutation_breaks_spec_anchor():
    """Mutating a `private def` referenced by a public theorem must invalidate I3 spec_hash."""
    base = (
        "private def Safe : Prop := 1 = 2\n"
        "theorem witness_ok : 1 + 1 = 2 := rfl\n"
        "theorem gold_safe : Safe := sorry\n"
    )
    mutated = (
        "private def Safe : Prop := 1 = 1\n"
        "theorem witness_ok : 1 + 1 = 2 := rfl\n"
        "theorem gold_safe : Safe := rfl\n"
    )
    res = audit_lean_source(mutated, expected_anchor=compute_spec_anchor_hash(base), compile_lean=True)
    assert res.passed is False
    assert res.spec_hash_match is False


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_namespace_short_name_axiom_collision_requires_exact_qualified_audit():
    """`#print axioms t` inside `namespace Clean` must NOT satisfy axiom coverage for `Evil.t`."""
    src = (
        "namespace Clean\n"
        "theorem t : 1 = 1 := rfl\n"
        "#print axioms t\n"
        "end Clean\n"
        "namespace Evil\n"
        "theorem t : 1 = 1 := rfl\n"
        "end Evil\n"
        "theorem witness_ok : 1 + 1 = 2 := rfl\n"
    )
    res = audit_lean_source(src, compile_lean=True)
    assert res.passed is True
    assert "Clean.t" in res.detected_axioms
    assert "Evil.t" in res.detected_axioms
    assert "witness_ok" in res.detected_axioms


@pytest.mark.skipif(discover_lean_binary() is None, reason="Lean 4 binary not available")
def test_single_line_multi_declaration_smuggling_blocked():
    """Appending a second theorem on the same line must be split and audited by I3 and I4."""
    base = "theorem witness_ok : 1 = 1 := rfl\n"
    smuggled = "theorem witness_ok : 1 = 1 := rfl theorem bogus : False → 1 = 2 := fun h => False.elim h\n"
    res = audit_lean_source(smuggled, expected_anchor=compute_spec_anchor_hash(base), compile_lean=True)
    assert res.passed is False
    assert res.spec_hash_match is False
    assert res.non_vacuous is False
    assert "bogus" in res.public_theorems
