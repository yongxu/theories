#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit tests for Experiment 3 (Parity Order Reduction & Stein Slice Lab)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import py_compile
import tempfile
import unittest

HERE = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


class TestParityOrderReductionLab(unittest.TestCase):
    def test_freeze_spec_sha256_matches_disk(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["protocol_version"], "LAB3-PARITY-ORDER-v1")
        for fname, expected in spec["code_sha256"].items():
            actual = sha256_file(HERE / fname)
            self.assertEqual(actual, expected, f"SHA-256 mismatch for {fname}")

    def test_results_certification_and_verdicts(self) -> None:
        res = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res["protocol_version"], "LAB3-PARITY-ORDER-v1")
        expected_verdicts = {
            "H1_order12_blind": "PASS",
            "H2_stein3_recovers_triple": "PASS",
            "W_SLICE_DILUTION_WALL": "PASS",
            "H3_cot_breaks_e2e_wall": "PASS",
            "H4_midlayer_stein2_recovers_hidden_parity": "PASS",
        }
        self.assertEqual(res["verdicts"], expected_verdicts)

        exp3a_dim = res["exp3a"]["summary"]["by_dim"]
        self.assertEqual(len(res["exp3a"]["records"]), 15 * 4)
        for d in ("6", "12", "24", "48"):
            self.assertEqual(exp3a_dim[d]["stein3_sweep_exact_mean"], 1.0)
            self.assertEqual(exp3a_dim[d]["order2_top3_exact_mean"], 0.0)
        self.assertLess(exp3a_dim["48"]["slice_full_signal_rms_mean"], exp3a_dim["6"]["slice_full_signal_rms_mean"])
        self.assertLessEqual(exp3a_dim["48"]["slice_tight_entry_top2_acc_mean"], 0.35)

        exp3b_sum = res["exp3b"]["summary"]
        self.assertEqual(exp3b_sum["n_seeds"], 12)
        self.assertGreaterEqual(exp3b_sum["cot_y_test_acc_mean"], 0.90)
        self.assertLessEqual(exp3b_sum["e2e_test_acc_mean"], 0.70)
        self.assertEqual(exp3b_sum["midlayer_full_triple_exact_mean"], 1.0)

    def test_tests_entry_consistency(self) -> None:
        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        res = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        freeze_sha = sha256_file(HERE / "FREEZE-SPEC.json")
        self.assertEqual(entry["item"], "WM9")
        self.assertEqual(entry["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(entry["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(entry["verdicts"], res["verdicts"])
        self.assertEqual(entry["results"]["exp3b"]["param_count_cot"], res["exp3b"]["summary"]["param_count_cot"])

    def test_no_home_paths_or_bare_asserts_and_py_compile(self) -> None:
        forbidden_home = "/" + "Users" + "/"
        for fp in sorted(HERE.iterdir()):
            if fp.is_file():
                txt = fp.read_text(encoding="utf-8")
                self.assertNotIn(forbidden_home, txt, f"Home path leak in {fp.name}")
                if fp.suffix == ".py":
                    for line in txt.splitlines():
                        st = line.lstrip()
                        self.assertFalse(
                            st.startswith("assert ") or st.startswith("assert("),
                            f"Bare assert in {fp.name}: {line}",
                        )
        with tempfile.TemporaryDirectory() as tmpdir:
            for py_name in ("run_lab3.py", "test_lab3.py"):
                cfile = Path(tmpdir) / f"{py_name}.pyc"
                py_compile.compile(str(HERE / py_name), cfile=str(cfile), doraise=True)


if __name__ == "__main__":
    unittest.main()
