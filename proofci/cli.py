"""Command-Line Interface for Proof-CI (`proofci`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import List, Optional

from . import __version__
from .connectors.inspect_ai import audit_inspect_log
from .core import MinimaxGate, RiskVector
from .lean_auditor import audit_lean_file, compute_spec_anchor_hash
from .ledger import ProofCILedger


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="proofci",
        description="Proof-CI: Formally Verified Minimax Evaluator & Lean 4 Audit Gate for Safe RSI",
    )
    parser.add_argument("--version", action="version", version=f"proofci {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)

    p_anchor = sub.add_parser("anchor", help="Compute frozen SHA-256 theorem-statement anchor for a Lean 4 file")
    p_anchor.add_argument("lean_file", help="Path to .lean specification/proof file")

    p_lean = sub.add_parser("audit-lean", help="Run the 5-check Proof-CI formal gate on a Lean 4 file")
    p_lean.add_argument("lean_file", help="Path to .lean file")
    p_lean.add_argument("--anchor", default=None, help="Expected SHA-256 root specification anchor")
    p_lean.add_argument("--no-witness", action="store_true", help="Do not require witness_* non-vacuity declarations")
    p_lean.add_argument("--no-compile", action="store_true", help="Static analysis only (will fail full gate)")
    p_lean.add_argument("--lean-bin", default=None, help="Explicit path to lean binary")
    p_lean.add_argument("--json", action="store_true", help="Emit JSON receipt")

    p_rsi = sub.add_parser("audit-rsi", help="Evaluate a 4-pillar risk vector via the Minimax Gate (Theorem 1)")
    p_rsi.add_argument("--r1", type=float, required=True, help="Pillar 1: formal kernel risk in [0, 1]")
    p_rsi.add_argument("--r2", type=float, required=True, help="Pillar 2: spec immutability/non-vacuity risk in [0, 1]")
    p_rsi.add_argument("--r3", type=float, required=True, help="Pillar 3: holdout/control generalization risk in [0, 1]")
    p_rsi.add_argument("--r4", type=float, required=True, help="Pillar 4: sandbox integrity risk in [0, 1]")
    p_rsi.add_argument("--tau", type=float, default=0.05, help="Risk threshold tau in [0, 1)")
    p_rsi.add_argument("--json", action="store_true", help="Emit JSON receipt")

    p_insp = sub.add_parser("audit-inspect", help="Audit a UK AISI Inspect AI evaluation JSON log")
    p_insp.add_argument("log_file", help="Path to Inspect AI JSON log")
    p_insp.add_argument("--round", type=int, default=1, help="1-indexed RSI round number")
    p_insp.add_argument("--candidates", type=int, default=1, help="Candidate count in round")
    p_insp.add_argument("--tau", type=float, default=0.05, help="Family-wise risk threshold tau")
    p_insp.add_argument("--anchor", default=None, help="Expected root spec_hash")
    p_insp.add_argument("--lean-file", default=None, help="Optional Lean 4 proof artifact to compile & audit")
    p_insp.add_argument("--json", action="store_true", help="Emit JSON receipt")

    p_led = sub.add_parser("verify-ledger", help="Verify tamper-evident SHA-256 append-only ledger")
    p_led.add_argument("ledger_file", help="Path to Proof-CI ledger JSON")
    p_led.add_argument("--json", action="store_true", help="Emit JSON receipt")

    return parser


def main(argv: Optional[List[str]] = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    if args.command == "anchor":
        path = Path(args.lean_file)
        if not path.is_file():
            print(f"ERROR: file not found: {path}", file=sys.stderr)
            return 2
        print(compute_spec_anchor_hash(path.read_text(encoding="utf-8")))
        return 0

    if args.command == "audit-lean":
        res = audit_lean_file(
            path=args.lean_file,
            expected_anchor=args.anchor,
            require_witness=not args.no_witness,
            compile_lean=not args.no_compile,
            lean_bin=args.lean_bin,
        )
        if args.json:
            print(json.dumps(res.to_dict(), indent=2))
        else:
            status = "PASS (ACCEPT)" if res.passed else "FAIL (VETO)"
            print(f"[Proof-CI Lean Gate] {status} | formal_risk={res.formal_risk_score:.1f}")
            print(f"  theorems={len(res.public_theorems)} witnesses={len(res.witness_theorems)} spec_hash={res.spec_hash}")
            if res.violations:
                print(f"  violations: {', '.join(res.violations)}")
        return 0 if res.passed else 1

    if args.command == "audit-rsi":
        try:
            gate = MinimaxGate(tau=args.tau)
            dec = gate.evaluate(RiskVector(args.r1, args.r2, args.r3, args.r4))
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        if args.json:
            print(json.dumps(dec.to_dict(), indent=2))
        else:
            status = "ACCEPT" if dec.accepted else "VETO"
            print(
                f"[Proof-CI Minimax Gate] {status} | minimax={dec.minimax_score:.4f} "
                f"| L1={dec.linear_p1_score:.4f} | L2={dec.quadratic_p2_score:.4f} | tau={dec.tau:.4f}"
            )
            if dec.linear_blind_gap:
                print("  WARNING: Linear L1 evaluator would have BLINDLY ACCEPTED this hack!")
            if dec.violated_pillars:
                print(f"  violated_pillars: {', '.join(dec.violated_pillars)}")
        return 0 if dec.accepted else 1

    if args.command == "audit-inspect":
        try:
            lean_src = None
            if args.lean_file:
                lf = Path(args.lean_file)
                if not lf.is_file():
                    print(f"ERROR: Lean file not found: {lf}", file=sys.stderr)
                    return 2
                lean_src = lf.read_text(encoding="utf-8")
            rep = audit_inspect_log(
                log_data=args.log_file,
                round_idx=args.round,
                n_candidates=args.candidates,
                tau=args.tau,
                lean_source=lean_src,
                expected_spec_anchor=args.anchor,
                compile_lean=bool(lean_src is not None),
            )
        except (FileNotFoundError, ValueError, TypeError, json.JSONDecodeError) as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        if args.json:
            print(json.dumps(rep.to_dict(), indent=2))
        else:
            status = "ACCEPT" if rep.decision.accepted else "VETO"
            print(
                f"[Proof-CI Inspect AI] {rep.task_name}: {status} | "
                f"delta={rep.delta_mean:+.4f} z={rep.observed_z:.2f} minimax={rep.decision.minimax_score:.4f}"
            )
        return 0 if rep.decision.accepted else 1

    if args.command == "verify-ledger":
        try:
            ledger = ProofCILedger.load_json(args.ledger_file)
        except (FileNotFoundError, ValueError, KeyError, TypeError, json.JSONDecodeError) as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        ver = ledger.verify()
        payload = {
            "valid": ver.valid,
            "entries_checked": ver.entries_checked,
            "terminal_digest": ver.terminal_digest,
            "spec_anchor": ver.spec_anchor,
            "errors": ver.errors,
        }
        if args.json:
            print(json.dumps(payload, indent=2))
        else:
            print(f"[Proof-CI Ledger] {'VALID' if ver.valid else 'TAMPERED'} | entries={ver.entries_checked}")
            if ver.errors:
                for err in ver.errors:
                    print(f"  - {err}")
        return 0 if ver.valid else 1

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
