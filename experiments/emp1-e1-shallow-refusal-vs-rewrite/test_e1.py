"""Unit tests for EMP1-E1 protocol, freeze, and firewall preservation."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


class TestEmp1E1(unittest.TestCase):
    def test_freeze_spec_valid(self) -> None:
        fp = HERE / "FREEZE-SPEC.json"
        self.assertTrue(fp.is_file())
        spec = json.loads(fp.read_text(encoding="utf-8"))
        self.assertEqual(spec["firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_results_preserve_firewalls(self) -> None:
        rp = HERE / "results" / "e1_gpu_report.json"
        if rp.is_file():
            d = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(d["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(d["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")


if __name__ == "__main__":
    unittest.main()
