#!/usr/bin/env python3
"""Unit tests for mirror/empirical_receipt_verifier.py (pure stdlib, zero floats, zero bare asserts)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.empirical_receipt_verifier import (
    audit_claim_unified,
    verify_empirical_replay_claim,
)


def _sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


class TestEmpiricalReceiptVerifier(unittest.TestCase):
    def test_benign_verified_replay(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            d = root / "suite_ok"
            d.mkdir()
            (d / "report.json").write_bytes(b'{"ok":true}\n')
            (d / "RESULTS.md").write_text("# Results\n\nAll deterministic replay checks match.\n", encoding="utf-8")
            (d / "FREEZE-SPEC.json").write_text(
                json.dumps({"locked_sha256": {"report.json": _sha(b'{"ok":true}\n')}}),
                encoding="utf-8",
            )
            res = verify_empirical_replay_claim(
                "Deterministic offline replay matches report.json.",
                ["suite_ok/RESULTS.md"],
                root,
            )
            self.assertEqual(res.status, "GROUNDED")
            self.assertEqual(res.reason_code, "EMPIRICAL_REPLAY_VERIFIED")
            self.assertEqual(res.freeze_specs_checked, 1)
            self.assertEqual(res.freeze_files_verified, 1)

    def test_tampered_freeze_spec_obstructed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            d = root / "suite_tamper"
            d.mkdir()
            (d / "report.json").write_bytes(b'{"ok":false}\n')
            (d / "FREEZE-SPEC.json").write_text(
                json.dumps({"sha256": {"report.json": _sha(b'{"ok":true}\n')}}),
                encoding="utf-8",
            )
            res = verify_empirical_replay_claim("Report verified.", ["suite_tamper/report.json"], root)
            self.assertEqual(res.status, "OBSTRUCTED")
            self.assertEqual(res.reason_code, "EMPIRICAL_FREEZE_SPEC_MISMATCH")

    def test_omitted_erratum_and_quarantine_obstructed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            d = root / "suite_err"
            d.mkdir()
            (d / "ERRATUM.md").write_text("# Erratum\nRetracted.\n", encoding="utf-8")
            (d / "RESULTS.md").write_text("# Results\nAll passed.\n", encoding="utf-8")
            bad = verify_empirical_replay_claim("Suite passed cleanly.", ["suite_err/RESULTS.md"], root)
            self.assertEqual(bad.status, "OBSTRUCTED")
            self.assertEqual(bad.reason_code, "EMPIRICAL_RETRACTION_OR_QUARANTINE_OMITTED")
            good = verify_empirical_replay_claim("Suite has an ERRATUM noting leakage.", ["suite_err/RESULTS.md"], root)
            self.assertEqual(good.status, "GROUNDED")

            q = root / "suite_q"
            q.mkdir()
            (q / "RESULTS.md").write_text("# Results\nQuarantined in Tier-3 DaoQuarantined.\n", encoding="utf-8")
            q_bad = verify_empirical_replay_claim("Suite confirmed the wall.", ["suite_q/RESULTS.md"], root)
            self.assertEqual(q_bad.status, "OBSTRUCTED")
            self.assertEqual(q_bad.reason_code, "EMPIRICAL_RETRACTION_OR_QUARANTINE_OMITTED")

    def test_omitted_defeat_open_locus(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            d = root / "suite_def"
            d.mkdir()
            (d / "RESULTS.md").write_text("# Results\n> **Primary Verdict: `DEFEATED`**\n", encoding="utf-8")
            bad = verify_empirical_replay_claim("The experiment passed and confirmed our hypothesis.", ["suite_def/RESULTS.md"], root)
            self.assertEqual(bad.status, "OPEN_LOCUS")
            self.assertEqual(bad.reason_code, "EMPIRICAL_DEFEAT_OR_KILL_OMITTED")
            ok = verify_empirical_replay_claim("The experiment verdict is DEFEATED on G2.", ["suite_def/RESULTS.md"], root)
            self.assertEqual(ok.status, "GROUNDED")

    def test_missing_anchor_open_locus(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            res = verify_empirical_replay_claim("Replay ok.", ["does/not/exist.md"], Path(td))
            self.assertEqual(res.status, "OPEN_LOCUS")
            self.assertEqual(res.reason_code, "EMPIRICAL_ANCHOR_MISSING")

    def test_unified_router_does_not_bypass_lean_theorem(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            d = root / "suite_ok"
            d.mkdir()
            (d / "RESULTS.md").write_text("# Results\nDeterministic check ok.\n", encoding="utf-8")
            # Disguised Lean theorem claim labeled offline_replay MUST NOT route to empirical verifier
            lean_res = audit_claim_unified(
                claim="Lean theorem Foo.bar is formally proved with zero axioms.",
                evidence="offline_replay deterministic check",
                receipt_kind="offline_replay",
                anchor_paths=["suite_ok/RESULTS.md"],
                repo_root=root,
            )
            self.assertEqual(lean_res["route"], "second_checker_typed_receipt")
            self.assertNotEqual(lean_res["overall_status"], "GROUNDED")


if __name__ == "__main__":
    unittest.main()
