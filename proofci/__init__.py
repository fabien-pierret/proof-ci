"""Proof-CI: Formally Verified Minimax Evaluator & Lean 4 Audit Gate for Safe RSI."""

from .core import (
    GateDecision,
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
from .lean_auditor import (
    ALLOWED_STANDARD_AXIOMS,
    LeanAuditResult,
    audit_lean_file,
    audit_lean_source,
    compute_spec_anchor_hash,
)
from .ledger import LedgerEntry, LedgerVerification, ProofCILedger

__version__ = "0.1.0"

__all__ = [
    "__version__",
    "ALLOWED_STANDARD_AXIOMS",
    "GateDecision",
    "GeometricAlphaSpender",
    "LeanAuditResult",
    "LedgerEntry",
    "LedgerVerification",
    "MinimaxGate",
    "ProofCILedger",
    "RSICandidate",
    "RSILoopController",
    "RiskVector",
    "audit_lean_file",
    "audit_lean_source",
    "compute_spec_anchor_hash",
    "erosion_drift",
    "lp_power_mean",
    "minimax_norm",
    "past_bench_control_risk",
    "qdsr_rsi_risk",
    "rolling_drift",
]
