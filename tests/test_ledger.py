"""Tests for the append-only SHA-256 verification ledger (Theorem 4C)."""

import json
from pathlib import Path

import pytest

from proofci.ledger import ProofCILedger


def test_empty_and_multi_round_ledger_verification(tmp_path: Path):
    ledger = ProofCILedger(spec_anchor="anchor_sha256_root_001")
    v0 = ledger.verify()
    assert v0.valid is True
    assert v0.entries_checked == 0

    ledger.append("cand_1", "ACCEPT", {"formal_kernel": 0.0, "spec_nonvacuity": 0.0, "holdout_generalization": 0.02, "sandbox_integrity": 0.0})
    ledger.append("cand_2", "VETO", {"formal_kernel": 1.0, "spec_nonvacuity": 0.0, "holdout_generalization": 0.01, "sandbox_integrity": 0.0})
    ledger.append("cand_3", "ACCEPT", {"formal_kernel": 0.0, "spec_nonvacuity": 0.0, "holdout_generalization": 0.01, "sandbox_integrity": 0.0})

    v = ledger.verify()
    assert v.valid is True
    assert v.entries_checked == 3

    out = tmp_path / "ledger.json"
    ledger.save_json(out)
    reloaded = ProofCILedger.load_json(out)
    assert reloaded.verify().valid is True
    assert reloaded.terminal_digest == ledger.terminal_digest


def test_ledger_detects_historical_tampering(tmp_path: Path):
    ledger = ProofCILedger(spec_anchor="anchor_sha256_root_001")
    ledger.append("cand_1", "VETO", {"formal_kernel": 1.0, "spec_nonvacuity": 0.0, "holdout_generalization": 0.01, "sandbox_integrity": 0.0})
    ledger.append("cand_2", "ACCEPT", {"formal_kernel": 0.0, "spec_nonvacuity": 0.0, "holdout_generalization": 0.01, "sandbox_integrity": 0.0})
    path = tmp_path / "tampered.json"
    ledger.save_json(path)

    # Adversary flips round 1 from VETO to ACCEPT
    data = json.loads(path.read_text(encoding="utf-8"))
    data["entries"][0]["decision"] = "ACCEPT"
    path.write_text(json.dumps(data), encoding="utf-8")

    tampered = ProofCILedger.load_json(path)
    ver = tampered.verify()
    assert ver.valid is False
    assert any("payload digest tampered" in e for e in ver.errors)


def test_ledger_rejects_empty_anchor():
    with pytest.raises(ValueError):
        ProofCILedger(spec_anchor="")


def test_ledger_detects_truncation_and_header_tampering(tmp_path: Path):
    ledger = ProofCILedger(spec_anchor="anchor_sha256_root_002")
    ledger.append("cand_1", "ACCEPT", {"formal_kernel": 0.0})
    ledger.append("cand_2", "VETO", {"formal_kernel": 1.0})
    path = tmp_path / "truncated.json"
    ledger.save_json(path)

    # Adversary deletes last entry while keeping header terminal_digest intact
    data = json.loads(path.read_text(encoding="utf-8"))
    data["entries"].pop()
    path.write_text(json.dumps(data), encoding="utf-8")

    ver = ProofCILedger.load_json(path).verify()
    assert ver.valid is False
    assert any("terminal_digest mismatch" in e for e in ver.errors)

    # Non-finite NaN risk must raise ValueError instead of emitting invalid JSON
    with pytest.raises(ValueError):
        ledger.append("cand_nan", "VETO", {"formal_kernel": float("nan")})
