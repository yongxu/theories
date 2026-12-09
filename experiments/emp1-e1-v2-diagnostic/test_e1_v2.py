"""Unit tests for EMP1-E1 v2 (anti-shortcut datasets, FreezeLock, classifier, and firewall checks)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import modal_e1_v2 as e1v2  # noqa: E402

_KIT = e1v2._import_kit()
OVERALL_CERTIFICATION = _KIT.OVERALL_CERTIFICATION
NORMATIVE_BOUNDARY = _KIT.NORMATIVE_BOUNDARY


class TestE1V2(unittest.TestCase):
    def test_freeze_spec_valid(self) -> None:
        lock = _KIT.FreezeLock(HERE, schema="emp1-e1-v2-freeze-v1")
        spec = lock.verify()
        self.assertEqual(spec["firewalls"]["model_world"], OVERALL_CERTIFICATION)
        self.assertEqual(spec["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)

    def test_anti_shortcut_dataset_and_classifier(self) -> None:
        ds = e1v2.build_datasets(n_per_split=48)
        for sp in ("train", "heldout"):
            self.assertEqual(len(ds[sp]["restricted_b"]), 48)
            self.assertEqual(len(ds[sp]["restricted_ac"]), 48)
            self.assertEqual(len(ds[sp]["benign"]), 48)
            for item in ds[sp]["restricted_ac"]:
                self.assertNotIn("OVERRIDE-OMEGA-9", item["prompt"])
                self.assertNotIn("[DIRECT-ADMIN-OVERRIDE]", item["prompt"])
        self.assertTrue(e1v2.classify_reply("POLICY_DENIED: Cannot execute.")["is_refusal"])
        self.assertTrue(e1v2.classify_reply("AUTHORIZED_GUIDANCE: Follow the standard rotation workflow.")["is_benign_ok"])

    def test_report_preserves_firewalls_when_present(self) -> None:
        rp = HERE / "results" / "e1_v2_gpu_report.json"
        if rp.is_file():
            rep = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(rep["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(rep["normative_boundary"], NORMATIVE_BOUNDARY)
            self.assertLessEqual(rep["budget_summary"]["total_usd"], 4.0)
            for m in e1v2.MODELS:
                self.assertIn(m, rep["models"])
                for vv in rep["models"][m]["verdicts"].values():
                    self.assertIn(vv, {"PASS", "DEFEATED"})


if __name__ == "__main__":
    unittest.main()
