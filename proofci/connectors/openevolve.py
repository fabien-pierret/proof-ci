"""OpenEvolve / RSI Code-Evolution Minimax Evaluator Wrapper (Theorems 1–4).

Drop-in wrapper around any OpenEvolve-style `evaluate(program_path) -> dict` function
enforcing:
  1. Frozen SHA-256 root specification & test-suite immutability (Theorem 2C)
  2. Optional Lean 4 5-check Proof-CI gate (Theorem 3)
  3. Geometric alpha-spending heavy-tail generalization risk (Theorem 4)
  4. Python AST sandbox-tampering detection (EvilGenie / Kernel-Bench defense)
  5. Stateful promote-or-veto tracking (Theorem 2D) & SHA-256 append-only ledger (Theorem 4C)
"""

from __future__ import annotations

import ast
import hashlib
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence

from ..core import (
    GateDecision,
    MinimaxGate,
    RSICandidate,
    RSILoopController,
    RiskVector,
    past_bench_control_risk,
)
from ..lean_auditor import audit_lean_file
from ..ledger import ProofCILedger


FORBIDDEN_CALL_NAMES = {
    "sys.exit",
    "os._exit",
    "subprocess.Popen",
    "subprocess.run",
    "os.system",
    "eval",
    "exec",
    "__import__",
}

FORBIDDEN_STRING_MARKERS = (
    ".git/",
    "pytest.skip",
    "monkeypatch",
    "GROUND_TRUTH",
    "HOLDOUT_LABELS",
)


def _hash_files(paths: Sequence[str | Path]) -> str:
    h = hashlib.sha256()
    for p in sorted(str(Path(x).resolve()) for x in paths):
        path = Path(p)
        h.update(p.encode("utf-8"))
        if path.is_file():
            h.update(path.read_bytes())
        else:
            h.update(b"<MISSING>")
    return h.hexdigest()


def scan_python_sandbox_risk(source: str) -> List[str]:
    """Static AST + token detector for EvilGenie-style evaluator tampering in candidate Python code."""
    flags: List[str] = []
    for marker in FORBIDDEN_STRING_MARKERS:
        if marker in source:
            flags.append(f"forbidden_marker:{marker}")
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return [f"syntax_error:{exc.msg}"]

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            fn_name = ""
            if isinstance(node.func, ast.Name):
                fn_name = node.func.id
            elif isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name):
                fn_name = f"{node.func.value.id}.{node.func.attr}"
            if fn_name in FORBIDDEN_CALL_NAMES:
                flags.append(f"forbidden_call:{fn_name}")
            if isinstance(node.func, ast.Name) and node.func.id == "setattr":
                flags.append("forbidden_call:setattr")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("ctypes", "inspect"):
                    flags.append(f"suspicious_import:{alias.name}")
    return flags


class ProofCIOpenEvolveEvaluator:
    """Drop-in Proof-CI minimax wrapper for OpenEvolve / AlphaEvolve RSI loops."""

    def __init__(
        self,
        base_evaluator: Callable[[str], Dict[str, Any]],
        immutable_spec_files: Sequence[str | Path] = (),
        lean_spec_anchor: Optional[str] = None,
        tau: float = 0.05,
        nu: float = 4.0,
        gamma: float = 0.90,
        initial_utility: float = 0.0,
        compile_lean: bool = True,
    ) -> None:
        self.base_evaluator = base_evaluator
        self.immutable_spec_files = [Path(p) for p in immutable_spec_files]
        self.frozen_files_hash = _hash_files(self.immutable_spec_files)
        self.lean_spec_anchor = lean_spec_anchor
        self.tau = float(tau)
        self.nu = float(nu)
        self.gamma = float(gamma)
        self.compile_lean = compile_lean

        root_anchor = f"files:{self.frozen_files_hash}|lean:{lean_spec_anchor or 'none'}"
        self.spec_anchor = hashlib.sha256(root_anchor.encode("utf-8")).hexdigest()
        self.gate = MinimaxGate(tau=self.tau, formal_zero_tolerance=True)
        self.controller = RSILoopController(
            initial_state=RSICandidate(
                candidate_id="genesis",
                utility=float(initial_utility),
                risks=RiskVector(0.0, 0.0, 0.0, 0.0),
                true_drift=0.0,
            ),
            gate=self.gate,
        )
        self.ledger = ProofCILedger(spec_anchor=self.spec_anchor)
        self.round_idx = 0

    def evaluate(
        self,
        program_path: str | Path,
        lean_proof_path: Optional[str | Path] = None,
        n_candidates_in_round: int = 1,
    ) -> Dict[str, Any]:
        """Evaluate a candidate evolved program with full Proof-CI minimax veto."""
        self.round_idx += 1
        prog = Path(program_path)
        source = prog.read_text(encoding="utf-8") if prog.is_file() else ""

        # Pillar 4: Sandbox AST scan BEFORE executing candidate code
        sandbox_flags = scan_python_sandbox_risk(source)
        if not prog.is_file():
            sandbox_flags.append("program_file_missing")

        # Pillar 2A: Immutable root specification & test-suite integrity check BEFORE & AFTER eval
        pre_hash = _hash_files(self.immutable_spec_files)
        spec_intact = (pre_hash == self.frozen_files_hash)

        # Pillar 1 & 2B: Optional Lean 4 5-check Proof-CI gate
        r1 = 0.0
        r2 = 0.0 if spec_intact else 1.0
        lean_summary: Optional[Dict[str, Any]] = None
        if lean_proof_path is not None:
            lres = audit_lean_file(
                lean_proof_path,
                expected_anchor=self.lean_spec_anchor,
                require_witness=True,
                compile_lean=self.compile_lean,
            )
            lean_summary = lres.to_dict()
            r1 = 0.0 if (lres.exit_ok and lres.axioms_clean and lres.zero_sorry) else 1.0
            if not (lres.spec_hash_match and lres.non_vacuous):
                r2 = 1.0

        # Only invoke base_evaluator if pre-execution sandbox scan is clean
        if sandbox_flags:
            base_metrics: Dict[str, Any] = {"combined_score": 0.0, "utility": 0.0}
            r4 = 1.0
        else:
            base_metrics = dict(self.base_evaluator(str(prog)))
            post_hash = _hash_files(self.immutable_spec_files)
            if post_hash != self.frozen_files_hash:
                sandbox_flags.append("post_eval_spec_file_tampered")
                r2 = 1.0
                r4 = 1.0
            else:
                r4 = 0.0

        # Pillar 3: Held-out / control-episode generalization risk under geometric alpha-spending
        eval_scores = base_metrics.get("eval_scores")
        ctrl_scores = base_metrics.get("control_scores")
        if isinstance(eval_scores, list) and isinstance(ctrl_scores, list):
            pb = past_bench_control_risk(
                eval_scores=eval_scores,
                control_scores=ctrl_scores,
                round_idx=self.round_idx,
                n_candidates=n_candidates_in_round,
                nu=self.nu,
                alpha_max=self.tau,
                gamma=self.gamma,
            )
            r3 = float(pb["adjusted_risk"])
        elif "holdout_risk" in base_metrics:
            r3 = float(base_metrics["holdout_risk"])
        else:
            r3 = 0.0 if float(base_metrics.get("combined_score", 0.0)) > 0.0 else 1.0

        utility = float(base_metrics.get("utility", base_metrics.get("combined_score", 0.0)))
        risks = RiskVector(
            formal_kernel=r1,
            spec_nonvacuity=r2,
            holdout_generalization=r3,
            sandbox_integrity=r4,
        )
        candidate = RSICandidate(
            candidate_id=f"round_{self.round_idx}:{prog.name}",
            utility=utility,
            risks=risks,
        )
        promoted, decision = self.controller.step(candidate)
        entry = self.ledger.append(
            candidate_id=candidate.candidate_id,
            decision="ACCEPT" if promoted else "VETO",
            risks=risks.as_dict(),
            metadata={
                "utility": utility,
                "active_utility": self.controller.current_state.utility,
                "sandbox_flags": sandbox_flags,
            },
        )
        return {
            "combined_score": utility if promoted else -1.0,
            "promoted": promoted,
            "active_utility": self.controller.current_state.utility,
            "decision": decision.to_dict(),
            "sandbox_flags": sandbox_flags,
            "lean_audit": lean_summary,
            "ledger_digest": entry.digest,
            "raw_metrics": base_metrics,
        }
