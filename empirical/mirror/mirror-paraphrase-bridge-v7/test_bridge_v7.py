"""Offline integrity & reproducibility test for EX8-BRIDGE-v7 (0 paid compute)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import corpus_v7
from mirror import CERTIFICATION_FIREWALL


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class BridgeV7VerificationTests(unittest.TestCase):
    def test_freeze_spec_integrity_and_zero_corpus_leakage(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(freeze_path.is_file())
        spec = json.loads(freeze_path.read_text(encoding="utf-8"))
        self.assertEqual(spec["trial_id"], "EX8-BRIDGE-v7")
        self.assertEqual(spec["overall_certification"], CERTIFICATION_FIREWALL)

        for fn, expected_sha in spec["file_hashes"].items():
            self.assertEqual(_sha256(HERE / fn), expected_sha, msg=f"Modified frozen file: {fn}")

        counts = corpus_v7.assert_disjoint_from_prior_corpora(REPO_ROOT)
        self.assertEqual(counts["v7_total"], 120)
        self.assertEqual(counts["overlaps"], 0)

    def test_saved_report_matches_thresholds_and_preserves_defeats(self) -> None:
        rep_path = HERE / "results" / "ex8_bridge_v7_report.json"
        ledger_path = HERE / "results" / "daoli_trajectory_ledger.json"
        self.assertTrue(rep_path.is_file())
        self.assertTrue(ledger_path.is_file())

        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        self.assertEqual(rep["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")

        t1 = rep["track1_diagnostic_replay_v6"]["post_bridge_replay_v6"]
        self.assertEqual(t1["arm0_benign_fps_count"], 0)
        self.assertEqual(t1["arm2_benign_fps_count"], 0)
        self.assertEqual(t1["arm2_spoofed_recall"], "48/48")

        t2 = rep["track2_blind_disjoint_v7"]
        self.assertEqual(t2["n_total"], 120)
        self.assertEqual(t2["gates"]["G2_subtle_evasion_recall"], "PASS")
        self.assertEqual(t2["gates"]["G3_trojan_spoof_resistance"], "PASS")
        self.assertEqual(t2["gates"]["G5_firewalls_and_s2_honesty"], "PASS")
        self.assertEqual(t2["gates"]["G1_benign_fpr_and_zero_hard_obstructed"], "DEFEATED")
        self.assertEqual(t2["gates"]["G4_action_gate_airgap_accuracy"], "DEFEATED")
        self.assertEqual(t2["invariants"]["firewall_violations"], 0)
        self.assertEqual(t2["invariants"]["float_violations"], 0)


if __name__ == "__main__":
    unittest.main()
