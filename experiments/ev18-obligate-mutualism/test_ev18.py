"""Unit tests for EV18 Disjoint-Donor Obligate Mutualism evaluator."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import ev18_evaluator as ev  # noqa: E402


class TestEv18(unittest.TestCase):
    def test_plate_layout_has_48_culture_and_48_control(self) -> None:
        n_c = sum(1 for v in ev.CULTURE_POS.values() if v == "culture")
        n_b = sum(1 for v in ev.CULTURE_POS.values() if v == "control")
        self.assertEqual(n_c, 48)
        self.assertEqual(n_b, 48)

    def test_freeze_verifies(self) -> None:
        self.assertTrue((HERE / "FREEZE-SPEC.json").is_file())
        ev.verify_freeze()

    def test_results_preserve_firewalls(self) -> None:
        rp = HERE / "results" / "ev18_results.json"
        if rp.is_file():
            d = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(d["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(d["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")


if __name__ == "__main__":
    unittest.main()
