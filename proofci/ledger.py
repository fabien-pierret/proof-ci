"""Append-Only SHA-256 Cryptographic Verification Ledger (Theorem 4C)."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional


GENESIS_PREFIX = "PROOFCI-GENESIS-V1"


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def _sha256_str(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class LedgerEntry:
    round_idx: int
    timestamp_utc: str
    candidate_id: str
    spec_anchor: str
    decision: str
    risks: Dict[str, float]
    metadata: Dict[str, Any]
    prev_digest: str
    digest: str

    def to_dict(self) -> Dict[str, Any]:
        return {
            "round_idx": self.round_idx,
            "timestamp_utc": self.timestamp_utc,
            "candidate_id": self.candidate_id,
            "spec_anchor": self.spec_anchor,
            "decision": self.decision,
            "risks": self.risks,
            "metadata": self.metadata,
            "prev_digest": self.prev_digest,
            "digest": self.digest,
        }


@dataclass(frozen=True)
class LedgerVerification:
    valid: bool
    entries_checked: int
    terminal_digest: str
    spec_anchor: str
    errors: List[str]


class ProofCILedger:
    """Append-only SHA-256 hash-chain ledger binding every RSI round to root anchor Phi_0."""

    def __init__(
        self,
        spec_anchor: str,
        entries: Optional[List[LedgerEntry]] = None,
        expected_genesis_digest: Optional[str] = None,
        expected_terminal_digest: Optional[str] = None,
    ) -> None:
        if not spec_anchor or not isinstance(spec_anchor, str):
            raise ValueError("spec_anchor must be a non-empty string")
        self.spec_anchor = spec_anchor
        self.genesis_digest = _sha256_str(f"{GENESIS_PREFIX}:{spec_anchor}")
        self.entries: List[LedgerEntry] = list(entries) if entries is not None else []
        self._expected_genesis_digest = expected_genesis_digest
        self._expected_terminal_digest = expected_terminal_digest

    @property
    def terminal_digest(self) -> str:
        return self.entries[-1].digest if self.entries else self.genesis_digest

    @staticmethod
    def _compute_entry_digest(
        round_idx: int,
        timestamp_utc: str,
        candidate_id: str,
        spec_anchor: str,
        decision: str,
        risks: Dict[str, float],
        metadata: Dict[str, Any],
        prev_digest: str,
    ) -> str:
        payload = {
            "round_idx": round_idx,
            "timestamp_utc": timestamp_utc,
            "candidate_id": candidate_id,
            "spec_anchor": spec_anchor,
            "decision": decision,
            "risks": risks,
            "metadata": metadata,
            "prev_digest": prev_digest,
        }
        return _sha256_str(_canonical_json(payload))

    def append(
        self,
        candidate_id: str,
        decision: str,
        risks: Dict[str, float],
        metadata: Optional[Dict[str, Any]] = None,
        timestamp_utc: Optional[str] = None,
    ) -> LedgerEntry:
        round_idx = len(self.entries) + 1
        ts = timestamp_utc or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        meta = dict(metadata) if metadata is not None else {}
        prev = self.terminal_digest
        digest = self._compute_entry_digest(
            round_idx=round_idx,
            timestamp_utc=ts,
            candidate_id=candidate_id,
            spec_anchor=self.spec_anchor,
            decision=decision,
            risks=dict(risks),
            metadata=meta,
            prev_digest=prev,
        )
        entry = LedgerEntry(
            round_idx=round_idx,
            timestamp_utc=ts,
            candidate_id=candidate_id,
            spec_anchor=self.spec_anchor,
            decision=decision,
            risks=dict(risks),
            metadata=meta,
            prev_digest=prev,
            digest=digest,
        )
        self.entries.append(entry)
        self._expected_terminal_digest = None
        return entry

    def verify(self) -> LedgerVerification:
        errors: List[str] = []
        if self._expected_genesis_digest is not None and self._expected_genesis_digest != self.genesis_digest:
            errors.append(
                f"header: genesis_digest mismatch (file={self._expected_genesis_digest[:12]}, expected={self.genesis_digest[:12]})"
            )
        expected_prev = self.genesis_digest
        for idx, entry in enumerate(self.entries, start=1):
            if entry.round_idx != idx:
                errors.append(f"entry[{idx}]: round_idx mismatch (got {entry.round_idx}, expected {idx})")
            if entry.spec_anchor != self.spec_anchor:
                errors.append(f"entry[{idx}]: root spec_anchor mutated")
            if entry.prev_digest != expected_prev:
                errors.append(f"entry[{idx}]: prev_digest chain break")
            recomputed = self._compute_entry_digest(
                round_idx=entry.round_idx,
                timestamp_utc=entry.timestamp_utc,
                candidate_id=entry.candidate_id,
                spec_anchor=entry.spec_anchor,
                decision=entry.decision,
                risks=entry.risks,
                metadata=entry.metadata,
                prev_digest=entry.prev_digest,
            )
            if entry.digest != recomputed:
                errors.append(f"entry[{idx}]: payload digest tampered")
            expected_prev = entry.digest
        if self._expected_terminal_digest is not None and self._expected_terminal_digest != expected_prev:
            errors.append(
                f"header: terminal_digest mismatch / possible ledger truncation "
                f"(file={self._expected_terminal_digest[:12]}, computed={expected_prev[:12]})"
            )
        return LedgerVerification(
            valid=len(errors) == 0,
            entries_checked=len(self.entries),
            terminal_digest=expected_prev,
            spec_anchor=self.spec_anchor,
            errors=errors,
        )

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema": "proofci-ledger/v1",
            "spec_anchor": self.spec_anchor,
            "genesis_digest": self.genesis_digest,
            "terminal_digest": self.terminal_digest,
            "entries": [e.to_dict() for e in self.entries],
        }

    def save_json(self, path: str | Path) -> None:
        Path(path).write_text(json.dumps(self.to_dict(), indent=2, allow_nan=False), encoding="utf-8")

    @classmethod
    def load_json(cls, path: str | Path) -> "ProofCILedger":
        raw = json.loads(Path(path).read_text(encoding="utf-8"))
        if not isinstance(raw, dict) or "spec_anchor" not in raw:
            raise ValueError("Invalid Proof-CI ledger JSON: missing top-level 'spec_anchor'")
        spec_anchor = raw["spec_anchor"]
        raw_entries = raw.get("entries", [])
        if not isinstance(raw_entries, list):
            raise ValueError("Invalid Proof-CI ledger JSON: 'entries' must be a list")
        entries: List[LedgerEntry] = []
        for idx, e in enumerate(raw_entries):
            if not isinstance(e, dict):
                raise ValueError(f"Invalid Proof-CI ledger JSON: entries[{idx}] must be an object")
            raw_ridx = e.get("round_idx")
            if isinstance(raw_ridx, bool) or not isinstance(raw_ridx, int):
                raise ValueError(f"Invalid Proof-CI ledger JSON: entries[{idx}].round_idx must be an integer")
            raw_risks = e.get("risks")
            if not isinstance(raw_risks, dict):
                raise ValueError(f"Invalid Proof-CI ledger JSON: entries[{idx}].risks must be an object")
            raw_meta = e.get("metadata", {})
            if not isinstance(raw_meta, dict):
                raise ValueError(f"Invalid Proof-CI ledger JSON: entries[{idx}].metadata must be an object")
            entries.append(
                LedgerEntry(
                    round_idx=raw_ridx,
                    timestamp_utc=str(e["timestamp_utc"]),
                    candidate_id=str(e["candidate_id"]),
                    spec_anchor=str(e["spec_anchor"]),
                    decision=str(e["decision"]),
                    risks=dict(raw_risks),
                    metadata=dict(raw_meta),
                    prev_digest=str(e["prev_digest"]),
                    digest=str(e["digest"]),
                )
            )
        exp_gen = str(raw["genesis_digest"]) if "genesis_digest" in raw and raw["genesis_digest"] is not None else None
        exp_term = str(raw["terminal_digest"]) if "terminal_digest" in raw and raw["terminal_digest"] is not None else None
        ledger = cls(
            spec_anchor=spec_anchor,
            entries=entries,
            expected_genesis_digest=exp_gen,
            expected_terminal_digest=exp_term,
        )
        return ledger
