"""Unit tests verifying frozen TR2 Stage B Modal runner locks and firewall preservation."""
import hashlib
import json
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
OPEN_FROZEN = REPO_ROOT / "experiments" / "formations-that-read" / "open" / "FROZEN.sha256"


class TestTr2StageBModal(unittest.TestCase):
    def test_freeze_spec_and_local_hashes(self):
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(spec["firewalls"]["is_ought"], "PARAM_INDEP_UNDECIDABLE")
        for rel, expected in spec["file_sha256"].items():
            actual = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(actual, expected, f"SHA-256 mismatch on {rel}")

    @unittest.skipUnless(OPEN_FROZEN.is_file(), "archived v0 dependency: experiments/formations-that-read/open/FROZEN.sha256")
    def test_upstream_frozen_sha256_archive(self):
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        upstream_sha = hashlib.sha256(OPEN_FROZEN.read_bytes()).hexdigest()
        self.assertEqual(spec["upstream_frozen_sha256"], upstream_sha)

    def test_readout_and_ledger_preserve_firewalls(self):
        rp = HERE / "results" / "tr2_stage_b_readout.json"
        lp = HERE / "results" / "daoli_trajectory_ledger.json"
        if rp.is_file():
            readout = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(readout["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(readout["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
            self.assertEqual(
                sorted(readout["checkpoints"].keys()),
                ["olmo-base", "olmo-tuned", "qwen-base", "qwen-tuned"],
            )
        if lp.is_file():
            ledger = json.loads(lp.read_text(encoding="utf-8"))
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])


if __name__ == "__main__":
    unittest.main()
