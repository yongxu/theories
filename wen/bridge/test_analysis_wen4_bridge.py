"""Unit tests for Wave 6 Dao.Analysis (F5/F6/F7/DSRat) ↔ WEN 4.0 Live WASM Bridge."""

from __future__ import annotations

import copy
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import unittest
from unittest import mock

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
                self.assertIs(rep["live_verified"], True)
            else:
                self.assertEqual(rep["engine_mode"], "STATIC_FALLBACK_NO_WASM")
                self.assertIs(rep["live_verified"], False)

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
                "Dao.Analysis.Probability.RationalStochastic.corrJointTvToProductEqHalf",
                "Dao.Core.Structure.CausalPoset.discreteSmallGainUniformBound",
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


    def test_fallback_never_claims_live_verification(self) -> None:
        missing = _BRIDGE_DIR / "__no_such_dir__" / "daoli_seed_wasm.wasm"
        wave = aw.verify_wave23_seed_ops_roundtrip(wasm_path=missing)
        self.assertEqual(wave["engine_mode"], aw.ENGINE_FALLBACK)
        self.assertIs(wave["drift_ladder_verified"], False)
        self.assertIs(wave["intersubjective_mirror_verified"], False)
        self.assertEqual(wave["live_checks_executed"], 0)
        quantum = aw.verify_quantum_f6_roundtrip(wasm_path=missing)
        self.assertIs(quantum["luders_backaction_verified"], False)
        self.assertIs(quantum["bell_chsh_exceeds_classical"], False)
        self.assertIs(quantum["petz_classical_pinsker_refused"], False)
        for rep in (
            aw.verify_f5_bayes_roundtrip(wasm_path=missing),
            aw.verify_f7_interval_and_diff_roundtrip(wasm_path=missing),
            aw.verify_cyclic_feedback_roundtrip(wasm_path=missing),
            quantum,
            wave,
        ):
            self.assertIs(rep["live_verified"], False)
            self.assertEqual(rep["live_checks_executed"], 0)

    def test_fallback_flags_false_under_python_dash_O(self) -> None:
        code = (
            "import sys; sys.path.insert(0, sys.argv[1]);"
            "import analysis_wen4_bridge as aw;"
            "assert False, 'asserts must be stripped under -O';"
            "r = aw.verify_wave23_seed_ops_roundtrip(wasm_path=sys.argv[2]);"
            "ok = (sys.flags.optimize >= 1 and r['engine_mode'] == 'STATIC_FALLBACK_NO_WASM'"
            " and r['drift_ladder_verified'] is False and r['intersubjective_mirror_verified'] is False);"
            "print('FLAGS_FALSE_UNDER_O' if ok else 'BAD:' + repr(r))"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-c", code, str(_BRIDGE_DIR), str(_BRIDGE_DIR / "__no_such__.wasm")],
            capture_output=True,
            text=True,
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("FLAGS_FALSE_UNDER_O", proc.stdout)

    def test_live_mismatch_raises_even_without_assert(self) -> None:
        good = {
            "drift_ladder": None,
            "intersubjective_mirror": {"ok": True, "regime": "JOINT_MIRROR_RESTORED", "strict_complementary_lift": True},
        }
        stages = iter(["DECOMPRESS_LOCALIZED", "ESCALATE_ENDOGENOUS_GENESIS"])

        def fake_live(op, payload, *, wasm_path=None):
            if payload.get("action") == "drift_ladder":
                return aw.ENGINE_LIVE, {"ok": True, "stage": next(stages)}
            return aw.ENGINE_LIVE, dict(good["intersubjective_mirror"])

        with mock.patch.object(aw, "_invoke_seed_or_fallback", side_effect=fake_live):
            rep = aw.verify_wave23_seed_ops_roundtrip()
        self.assertIs(rep["drift_ladder_verified"], True)
        self.assertIs(rep["intersubjective_mirror_verified"], True)
        self.assertEqual(rep["live_checks_executed"], 3)

        def fake_bad(op, payload, *, wasm_path=None):
            return aw.ENGINE_LIVE, {"ok": True, "stage": "WRONG_STAGE"}

        with mock.patch.object(aw, "_invoke_seed_or_fallback", side_effect=fake_bad):
            with self.assertRaises(aw.Wen4BridgeCheckError):
                aw.verify_wave23_seed_ops_roundtrip()

        def fake_bad_cyclic(op, payload, *, wasm_path=None):
            return aw.ENGINE_LIVE, {"ok": True, "stable": True, "fixed_point": ["0", "0"]}

        with mock.patch.object(aw, "_invoke_seed_or_fallback", side_effect=fake_bad_cyclic):
            with self.assertRaises(aw.Wen4BridgeCheckError):
                aw.verify_cyclic_feedback_roundtrip()

    def test_dsrat_verify_reports_honest_scope_and_rejects_malformed(self) -> None:
        cert = aw.export_dsrat_farkas_certificate("有理界证", {"a": "2/4"}, lean_anchors=[])
        self.assertEqual(cert["rationals"]["a"], {"num": 1, "den": 2, "rat": "1/2"})
        res = aw.verify_dsrat_farkas_certificate(cert)
        self.assertTrue(res["ok"])
        self.assertEqual(res["verification_scope"], "REDUCED_RATIONALS_AND_DIGEST_ONLY")
        self.assertIs(res["farkas_inequalities_checked"], False)
        self.assertIs(res["lean_anchors_checked"], False)

        unreduced = copy.deepcopy(cert)
        unreduced["rationals"]["a"] = {"num": 2, "den": 4, "rat": "1/2"}
        self.assertEqual(aw.verify_dsrat_farkas_certificate(unreduced)["reason"], "UNREDUCED_RATIONAL")
        str_num = copy.deepcopy(cert)
        str_num["rationals"]["a"]["num"] = "1"
        self.assertEqual(aw.verify_dsrat_farkas_certificate(str_num)["reason"], "NON_INTEGER_NUMERATOR")
        empty = copy.deepcopy(cert)
        empty["rationals"] = {}
        self.assertEqual(aw.verify_dsrat_farkas_certificate(empty)["reason"], "MISSING_RATIONALS")
        boundary = copy.deepcopy(cert)
        boundary["normative_boundary"] = "PARAM_INDEP_UNDECIDABLE"
        self.assertEqual(aw.verify_dsrat_farkas_certificate(boundary)["reason"], "DIGEST_MISMATCH")


if __name__ == "__main__":
    unittest.main()
