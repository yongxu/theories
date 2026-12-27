#!/usr/bin/env python3
"""Offline unit tests for wen/scripts/check_xing_nbe_diff_fuzz.py.

Pure Python 3.11+ stdlib only, `python3 -B -O` safe, zero floats, zero bare asserts.
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPT_PATH = REPO_ROOT / "wen" / "scripts" / "check_xing_nbe_diff_fuzz.py"
GEN2_REPORT_PATH = REPO_ROOT / "wen" / "spec" / "xing_gen2_parity_report.json"


def _load_harness():
    spec = importlib.util.spec_from_file_location("check_xing_nbe_diff_fuzz", SCRIPT_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load module spec from {SCRIPT_PATH}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def _contains_float(value: object) -> bool:
    if isinstance(value, float):
        return True
    if isinstance(value, dict):
        return any(_contains_float(v) for v in value.values())
    if isinstance(value, list):
        return any(_contains_float(v) for v in value)
    return False


def _mock_verdicts_matching(mod, suite: dict[str, object], *, with_nbe: bool = False) -> dict[str, object]:
    verdicts = []
    for case in suite["cases"]:
        item: dict[str, object] = {
            "id": case["id"],
            "kind": case["kind"],
            "accepted": case["expected_lean"],
            "reason": "mock_ok",
        }
        if with_nbe:
            div_id = case.get("documented_divergence_id")
            if div_id is not None:
                item["nbe_accepted"] = mod.DIFF_FUZZ_DOCUMENTED_DIVERGENCES[str(div_id)]["expected_nbe"]
            else:
                item["nbe_accepted"] = case["expected_lean"]
            item["nbe_reason"] = "mock_nbe_ok"
        verdicts.append(item)
    return {
        "schema": "xing-nbe-diff-fuzz-lean-verdicts/v1",
        "total": len(verdicts),
        "verdicts": verdicts,
    }


class TestXingNbeDiffFuzz(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_harness()

    def test_vector_generation_determinism(self) -> None:
        s1 = self.mod.generate_vectors(seed=20261227, count=64)
        s2 = self.mod.generate_vectors(seed=20261227, count=64)
        self.assertEqual(json.dumps(s1, sort_keys=True), json.dumps(s2, sort_keys=True))
        self.assertEqual(s1["schema"], "xing-nbe-diff-fuzz/v1")
        self.assertEqual(len(s1["cases"]), 64)
        self.assertFalse(_contains_float(s1))

    def test_seed_diversity(self) -> None:
        s1 = self.mod.generate_vectors(seed=101, count=64)
        s2 = self.mod.generate_vectors(seed=202, count=64)
        self.assertNotEqual(json.dumps(s1["cases"], sort_keys=True), json.dumps(s2["cases"], sort_keys=True))

    def test_all_four_categories_and_boundaries_covered(self) -> None:
        suite = self.mod.generate_vectors(seed=20261227, count=64)
        cats = {c["category"] for c in suite["cases"]}
        self.assertEqual(cats, set(self.mod.CATEGORIES))

        ids = {c["id"] for c in suite["cases"]}
        for k in (1, 4, 11, 12, 13):
            matching = [cid for cid in ids if cid.startswith(f"level_imax_split_k{k}_")]
            self.assertEqual(len(matching), 1, f"missing boundary case for k={k}")

        self.assertIn("pi_eta_lam_vs_neu_nat_match", ids)
        self.assertIn("pi_eta_wrong_dom_bool_vs_nat", ids)
        self.assertIn("let_zeta_term_nat_reduce", ids)
        self.assertIn("hidden_li_const_refuses_unfold", ids)
        self.assertIn("posited_yan_allowed_under_yan", ids)
        self.assertIn("fix_under_yun_accept", ids)
        self.assertIn("fix_under_li_reject", ids)
        self.assertIn("iota_bool_not_false", ids)
        self.assertIn("iota_nat_pred_succ_2", ids)
        self.assertIn("iota_eq_symm_refl", ids)
        self.assertIn("neg_app_prop_to_prop", ids)

    def test_report_schema_and_divergence_classification(self) -> None:
        suite = self.mod.generate_vectors(seed=20261227, count=64)
        mock_lean = _mock_verdicts_matching(self.mod, suite)
        report = self.mod.evaluate_results(suite, mock_lean)

        for key in (
            "schema",
            "seed",
            "total",
            "passed",
            "documented_divergences",
            "unexpected_mismatches",
            "category_counts",
            "cases",
        ):
            self.assertIn(key, report)

        self.assertEqual(report["schema"], "xing-nbe-diff-fuzz/v1")
        self.assertEqual(report["seed"], 20261227)
        self.assertEqual(report["total"], 64)
        self.assertEqual(report["unexpected_mismatches"], 0)
        self.assertGreaterEqual(report["documented_divergences"], 2)
        self.assertEqual(
            report["passed"] + report["documented_divergences"] + report["unexpected_mismatches"],
            report["total"],
        )
        self.assertEqual(set(report["category_counts"].keys()), set(self.mod.CATEGORIES))
        self.assertFalse(_contains_float(report))

    def test_fail_closed_on_mismatched_and_malformed_verdicts(self) -> None:
        suite = self.mod.generate_vectors(seed=20261227, count=16)

        # 1. Flipped verdict -> unexpected_mismatches == 1
        flipped = _mock_verdicts_matching(self.mod, suite)
        flipped["verdicts"][0]["accepted"] = not flipped["verdicts"][0]["accepted"]
        report = self.mod.evaluate_results(suite, flipped)
        self.assertEqual(report["unexpected_mismatches"], 1)

        # 2. Missing verdict -> unexpected_mismatches == 1
        missing = _mock_verdicts_matching(self.mod, suite)
        missing["verdicts"].pop()
        report_missing = self.mod.evaluate_results(suite, missing)
        self.assertEqual(report_missing["unexpected_mismatches"], 1)

        # 3. Extra unknown verdict -> unexpected_mismatches == 1
        extra = _mock_verdicts_matching(self.mod, suite)
        extra["verdicts"].append({"id": "ghost_id", "kind": "check", "accepted": True, "reason": "x"})
        report_extra = self.mod.evaluate_results(suite, extra)
        self.assertEqual(report_extra["unexpected_mismatches"], 1)

        # 4. Duplicate verdict -> unexpected_mismatches == 1
        dup = _mock_verdicts_matching(self.mod, suite)
        dup["verdicts"].append(dict(dup["verdicts"][0]))
        report_dup = self.mod.evaluate_results(suite, dup)
        self.assertEqual(report_dup["unexpected_mismatches"], 1)

        # 5. Malformed schema -> raises ValueError
        bad_schema = {"schema": "wrong/v0", "verdicts": []}
        with self.assertRaises(ValueError):
            self.mod.evaluate_results(suite, bad_schema)

        # 6. Non-bool accepted -> raises ValueError
        bad_bool = _mock_verdicts_matching(self.mod, suite)
        bad_bool["verdicts"][0]["accepted"] = "true"
        with self.assertRaises(ValueError):
            self.mod.evaluate_results(suite, bad_bool)

        # 7. --with-nbe cross-check mismatch -> unexpected_mismatches == 1
        nbe_mismatch = _mock_verdicts_matching(self.mod, suite, with_nbe=True)
        nbe_mismatch["verdicts"][0]["nbe_accepted"] = not nbe_mismatch["verdicts"][0]["accepted"]
        report_nbe = self.mod.evaluate_results(suite, nbe_mismatch, with_nbe=True)
        self.assertEqual(report_nbe["unexpected_mismatches"], 1)

        # 8. --with-nbe pinned divergence drift -> unexpected_mismatches == 1
        nbe_div_drift = _mock_verdicts_matching(self.mod, suite, with_nbe=True)
        div_idx = next(
            i for i, c in enumerate(suite["cases"])
            if c.get("documented_divergence_id") == "DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE"
        )
        nbe_div_drift["verdicts"][div_idx]["nbe_accepted"] = not nbe_div_drift["verdicts"][div_idx]["nbe_accepted"]
        report_div_drift = self.mod.evaluate_results(suite, nbe_div_drift, with_nbe=True)
        self.assertEqual(report_div_drift["unexpected_mismatches"], 1)

    def test_with_nbe_fails_closed_when_module_absent(self) -> None:
        with tempfile.TemporaryDirectory(prefix="nbe_missing_test_") as tmpdir:
            suite = self.mod.generate_vectors(seed=42, count=8)
            with self.assertRaises(FileNotFoundError):
                self.mod.run_lean_diff_fuzz_runner(suite, with_nbe=True, repo_root=Path(tmpdir))

    def test_verify_existing_gen2_parity_report_readonly(self) -> None:
        res = self.mod.verify_existing_parity_report(GEN2_REPORT_PATH)
        self.assertTrue(res["ok"], f"parity report check failed: {res.get('errors')}")
        self.assertEqual(res["schema"], "xing-gen2-parity-report/v1")
        self.assertEqual(res["unexpected_mismatches"], 0)
        self.assertEqual(res["documented_divergences"], 3)

    def test_verify_existing_gen2_parity_report_rejects_drift(self) -> None:
        data = json.loads(GEN2_REPORT_PATH.read_text(encoding="utf-8"))
        data["unexpected_mismatches"] = 1
        with tempfile.TemporaryDirectory(prefix="gen2_drift_test_") as tmpdir:
            bad_path = Path(tmpdir) / "bad_report.json"
            bad_path.write_text(json.dumps(data), encoding="utf-8")
            res = self.mod.verify_existing_parity_report(bad_path)
            self.assertFalse(res["ok"])
            self.assertTrue(any("unexpected_mismatches" in e for e in res["errors"]))

    def test_with_rust_crosscheck_reuses_gen2_parity_helper(self) -> None:
        class _FakeParityMod:
            def __init__(self, mismatches: int) -> None:
                self._mismatches = mismatches

            def run_rust_gen2_probe(self, repo_root: Path):
                return "{}", {"vectors": []}

            def run_lean_gen2_runner(self, raw: str, repo_root: Path):
                return {"verdicts": []}

            def evaluate_parity(self, raw: str, rust_doc: dict, lean_doc: dict):
                return {
                    "schema": "xing-gen2-parity-report/v1",
                    "total_vectors": 28,
                    "parity_agree": 25 if self._mismatches == 0 else 24,
                    "documented_divergences": 3,
                    "unexpected_mismatches": self._mismatches,
                    "mismatch_details": [] if self._mismatches == 0 else [{"id": "v1", "error": "drift"}],
                }

        ok_res = self.mod.run_rust_parity_crosscheck(parity_mod=_FakeParityMod(0))
        self.assertTrue(ok_res["ok"])
        self.assertEqual(ok_res["total_vectors"], 28)
        self.assertEqual(ok_res["unexpected_mismatches"], 0)

        bad_res = self.mod.run_rust_parity_crosscheck(parity_mod=_FakeParityMod(1))
        self.assertFalse(bad_res["ok"])
        self.assertEqual(bad_res["unexpected_mismatches"], 1)

    def test_with_rust_cli_flag_fails_closed_on_missing_helper(self) -> None:
        from unittest import mock

        suite = self.mod.generate_vectors(seed=7, count=8)
        mock_lean = _mock_verdicts_matching(self.mod, suite)
        with mock.patch.object(self.mod, "run_lean_diff_fuzz_runner", return_value=mock_lean):
            with mock.patch.object(
                self.mod, "run_rust_parity_crosscheck", side_effect=FileNotFoundError("missing helper")
            ):
                rc = self.mod.main(["--seed", "7", "--count", "8", "--with-rust"])
                self.assertEqual(rc, 2)


if __name__ == "__main__":
    unittest.main()
