"""Unit tests for Wave 6 Dao.Analysis (F5/F6/F7/DSRat) ↔ WEN 4.0 Live WASM Bridge."""

from __future__ import annotations

import copy
from fractions import Fraction
from pathlib import Path
import sys
import unittest

_BRIDGE_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _BRIDGE_DIR.parents[1]
if str(_BRIDGE_DIR) not in sys.path:
    sys.path.insert(0, str(_BRIDGE_DIR))

import analysis_wen4_bridge as aw  # noqa: E402
import seed_bridge  # noqa: E402


def _has_float(obj: object) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(x) for x in obj)
    return False


class AnalysisWen4BridgeTests(unittest.TestCase):
    def _wasm_present(self) -> bool:
        try:
            return seed_bridge.resolve_seed_wasm_path(None).is_file()
        except seed_bridge.SeedWasmMissingError:
            return False

    def test_f5_f7_cyclic_quantum_and_wave23_roundtrips(self) -> None:
        wasm_available = self._wasm_present()
        reps = [
            aw.verify_f5_bayes_roundtrip(),
            aw.verify_f7_interval_and_diff_roundtrip(),
            aw.verify_cyclic_feedback_roundtrip(),
            aw.verify_quantum_f6_roundtrip(),
            aw.verify_wave23_seed_ops_roundtrip(),
        ]
        for rep in reps:
            self.assertTrue(rep["ok"])
            self.assertFalse(_has_float(rep))
            self.assertEqual(rep["certification_boundary"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rep["normative_boundary"], "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")
            if wasm_available:
                self.assertEqual(rep["engine_mode"], "LIVE_SEED_WASM")
            else:
                self.assertEqual(rep["engine_mode"], "STATIC_FALLBACK_NO_WASM")

        self.assertEqual(reps[0]["tv_distance"], "1/2")
        self.assertEqual(reps[0]["python_posterior_00"], "3/4")
        self.assertEqual(reps[1]["symbolic_val"], "14")
        self.assertEqual(reps[1]["symbolic_deriv_val"], "18")
        self.assertEqual(reps[2]["fixed_point"], ["9/5", "8/5"])

        # Unstable gain loop g12 * g21 >= 1 must report stable=False
        unstable = aw.verify_cyclic_feedback_roundtrip("1", "1", "1", "1")
        self.assertFalse(unstable["stable"])

    def test_dsrat_farkas_certificate_export_and_1bit_tamper(self) -> None:
        cert = aw.export_dsrat_farkas_certificate(
            "有理互饲界证",
            {"tv_bound": Fraction(1, 2), "fp_x": Fraction(9, 5), "fp_y": "8/5"},
            lean_anchors=[
                "Dao.Analysis.RationalStochasticSlice.corrJointTvToProductEqHalf",
                "Dao.Core.CausalPosetAndFeedback.discreteSmallGainUniformBound",
            ],
        )
        self.assertTrue(cert["ok"])
        self.assertTrue(cert["bracketless_verified"])
        self.assertFalse(_has_float(cert))
        self.assertEqual(aw.verify_dsrat_farkas_certificate(cert)["status"], "DSRAT_CERT_VERIFIED")

        bad = copy.deepcopy(cert)
        bad["rationals"]["tv_bound"]["num"] = 3
        bad_res = aw.verify_dsrat_farkas_certificate(bad)
        self.assertFalse(bad_res["ok"])
        self.assertEqual(bad_res["status"], "DSRAT_CERT_TAMPERED")


if __name__ == "__main__":
    unittest.main()
