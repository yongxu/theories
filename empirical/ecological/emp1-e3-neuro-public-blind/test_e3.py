"""Unit tests for EMP1-E3 protocol, freeze integrity, synthetic smoke run, and firewall locks."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import eval_e3  # noqa: E402


class TestEmp1E3(unittest.TestCase):
    def test_freeze_spec_exists_and_verifies(self) -> None:
        self.assertTrue((HERE / "FREEZE-SPEC.json").is_file())
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        for rel in eval_e3.FROZEN_CODE_FILES:
            self.assertEqual(eval_e3.sha256_file(HERE / rel), spec["file_sha256"][rel])
        if (HERE / "data/e3b_pupil/outcome_epoched_pupil_df.csv").is_file():
            eval_e3.verify_freeze()

    def test_causal_lcne_filter_bounded_and_causal(self) -> None:
        outcomes = [0, 0, 1, 0, 1, 1, 1, 1, 1]
        sessions = [1] * len(outcomes)
        out = eval_e3._causal_lcne_filter(outcomes, sessions)
        self.assertEqual(len(out), len(outcomes))
        for row in out:
            self.assertGreaterEqual(row["u_unexp"], 0.0)
            self.assertLessEqual(row["u_unexp"], 1.0)
            self.assertGreaterEqual(row["u_exp"], 0.0)
            self.assertLessEqual(row["u_exp"], 0.2501)

    def test_synthetic_e3a_model_runs_cleanly(self) -> None:
        acq = [0.1, 0.2, 0.35, 0.45, 0.5]
        ex = [0.4, 0.25, 0.15, 0.08, 0.05]
        fitted = eval_e3._fit_e3a_subject_models(acq, ex)
        preds = eval_e3._predict_e3a_test(fitted)
        self.assertEqual(len(preds["M_DualTrace"]), 8)
        self.assertGreater(preds["M_DualTrace"][0], fitted["ex_late"] - 0.1)

    def test_results_preserve_firewalls(self) -> None:
        res_path = HERE / "results" / "e3_results.json"
        if res_path.is_file():
            data = json.loads(res_path.read_text(encoding="utf-8"))
            self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(data["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")


if __name__ == "__main__":
    unittest.main()
