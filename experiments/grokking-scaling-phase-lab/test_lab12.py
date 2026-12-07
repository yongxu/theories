#!/usr/bin/env python3
"""Pure-stdlib `-B -O -W error`-safe unit tests for WM9 Lab 1 & 2 (grokking-scaling-phase-lab)."""

from __future__ import annotations

import hashlib
import json
import py_compile
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestGrokkingScalingLab(unittest.TestCase):
    def test_freeze_spec_sha256_matches_disk_and_results(self) -> None:
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(spec["protocol_version"], "LAB12-GROKKING-SCALING-v1")
        for fname in ("PROTOCOL.md", "run_lab12.py"):
            expected = spec["code_sha256"][fname]
            actual = _sha256(HERE / fname)
            self.assertEqual(actual, expected, f"SHA-256 mismatch for {fname}")

        res = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(res["freeze_sha256"], spec["code_sha256"])

    def test_results_certification_and_verdicts(self) -> None:
        res = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(res["protocol_version"], "LAB12-GROKKING-SCALING-v1")

        v1 = res["exp1"]["verdicts"]
        self.assertEqual(v1["H1_rms_tracks_grokking"]["verdict"], "PASS")
        self.assertEqual(v1["H2_wc_vs_rms_tightness"]["verdict"], "PASS")
        self.assertEqual(v1["W_ZERO_WD"]["verdict"], "PASS")
        self.assertEqual(v1["W_OVER_WD"]["verdict"], "PASS")
        self.assertEqual(v1["H1_rms_tracks_grokking"]["n_grokked"], 11)
        self.assertEqual(v1["H1_rms_tracks_grokking"]["n_total"], 12)
        self.assertEqual(v1["H2_wc_vs_rms_tightness"]["t_cross_wc_count"], 0)

        v2 = res["exp2"]["verdicts"]
        self.assertEqual(v2["H3_width_scaling_phase"]["verdict"], "PASS")
        self.assertEqual(v2["H4_data_fraction_flip"]["verdict"], "PASS")
        self.assertEqual(v2["H4_data_fraction_flip"]["H4_acc_flip"], "PASS")
        self.assertEqual(v2["H4_data_fraction_flip"]["H4a_gen_beats_matched_wd0_mem"], "PASS")
        self.assertEqual(v2["H4_data_fraction_flip"]["H4b_gen_beats_low_f_wd1_mem"], "DEFEATED")

    def test_tests_entry_consistency(self) -> None:
        entry = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        res = json.loads((HERE / "results.json").read_text(encoding="utf-8"))
        freeze_sha = _sha256(HERE / "FREEZE-SPEC.json")

        self.assertEqual(entry["item"], "WM9")
        self.assertEqual(entry["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(entry["freeze_spec_sha256"], freeze_sha)

        v1 = res["exp1"]["verdicts"]
        v2 = res["exp2"]["verdicts"]
        ev = entry["verdicts"]
        self.assertEqual(ev["H1_rms_tracks_grokking"], v1["H1_rms_tracks_grokking"]["verdict"])
        self.assertEqual(ev["H2_wc_vs_rms_tightness"], v1["H2_wc_vs_rms_tightness"]["verdict"])
        self.assertEqual(ev["W_ZERO_WD"], v1["W_ZERO_WD"]["verdict"])
        self.assertEqual(ev["W_OVER_WD"], v1["W_OVER_WD"]["verdict"])
        self.assertEqual(ev["H3_width_scaling_phase"], v2["H3_width_scaling_phase"]["verdict"])
        self.assertEqual(ev["H4_data_fraction_flip"], v2["H4_data_fraction_flip"]["verdict"])
        self.assertEqual(ev["H4_acc_flip"], v2["H4_data_fraction_flip"]["H4_acc_flip"])
        self.assertEqual(ev["H4a_gen_beats_matched_wd0_mem"], v2["H4_data_fraction_flip"]["H4a_gen_beats_matched_wd0_mem"])
        self.assertEqual(ev["H4b_gen_beats_low_f_wd1_mem"], v2["H4_data_fraction_flip"]["H4b_gen_beats_low_f_wd1_mem"])

    def test_no_home_paths_no_bare_asserts_and_py_compile(self) -> None:
        forbidden_home = "/" + "Users" + "/"
        for fname in (
            "PROTOCOL.md",
            "FREEZE-SPEC.json",
            "run_lab12.py",
            "results.json",
            "RESULTS.md",
            "README.md",
            "TESTS_ENTRY.json",
            "test_lab12.py",
        ):
            txt = (HERE / fname).read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, txt, f"Home path literal leaked in {fname}")

        for py_name in ("run_lab12.py", "test_lab12.py"):
            txt = (HERE / py_name).read_text(encoding="utf-8")
            for line in txt.splitlines():
                st = line.lstrip()
                self.assertFalse(
                    st.startswith("assert ") or st.startswith("assert("),
                    f"Bare assert found in {py_name}: {line}",
                )
            with tempfile.TemporaryDirectory() as tmpdir:
                py_compile.compile(
                    str(HERE / py_name),
                    cfile=str(Path(tmpdir) / f"{py_name}c"),
                    doraise=True,
                )


if __name__ == "__main__":
    unittest.main()
