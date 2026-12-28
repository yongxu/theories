#!/usr/bin/env python3
"""Focused unit tests for SUSTAINED-REVERSIBILITY-V1 on small fixtures.

Pure Python 3.11+ stdlib only. Does NOT write runs/, RESULTS.md, or status.json.
"""

from __future__ import annotations

from fractions import Fraction
import importlib.util
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

STUDY_DIR = Path(__file__).resolve().parent
RUNNER_PATH = STUDY_DIR / "run_sustained_reversibility.py"

_spec = importlib.util.spec_from_file_location("sr_runner", RUNNER_PATH)
assert _spec is not None and _spec.loader is not None
sr = importlib.util.module_from_spec(_spec)
sys.modules["sr_runner"] = sr
_spec.loader.exec_module(sr)


class SustainedReversibilityUnitTests(unittest.TestCase):
    def test_exact_sign_test_values(self) -> None:
        self.assertEqual(sr.exact_two_sided_sign_test_p(0, 0), Fraction(1, 1))
        self.assertEqual(sr.exact_two_sided_sign_test_p(6, 0), Fraction(1, 32))
        self.assertEqual(sr.exact_two_sided_sign_test_p(0, 6), Fraction(1, 32))
        self.assertEqual(sr.exact_two_sided_sign_test_p(4, 0), Fraction(1, 8))
        self.assertEqual(sr.exact_two_sided_sign_test_p(5, 0), Fraction(1, 16))
        self.assertEqual(sr.exact_two_sided_sign_test_p(3, 3), Fraction(1, 1))

    def test_no_floats_checker(self) -> None:
        self.assertFalse(sr.contains_float({"a": 1, "b": True, "c": ["1/32", {"d": 0}]}))
        self.assertTrue(sr.contains_float({"a": [1, 2, 0.5]}))
        with self.assertRaises(ValueError):
            sr.assert_no_floats({"x": 1.0})

    def test_24_workloads_balanced_across_4_regimes(self) -> None:
        ws = sr.build_24_workloads()
        self.assertEqual(len(ws), 24)
        self.assertEqual(len({w.id for w in ws}), 24)
        for reg in sr.ALL_REGIMES:
            self.assertEqual(sum(1 for w in ws if w.regime == reg), 6, reg)

    def test_dir_lstat_bytes_counts_files_and_symlinks_only(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "a.bin").write_bytes(b"0123456789")
            sub = root / "sub"
            sub.mkdir()
            (sub / "b.bin").write_bytes(b"abcde")
            os.symlink("a.bin", root / "link")
            expected = 10 + 5 + len("a.bin")
            self.assertEqual(sr.dir_lstat_bytes(root), expected)

    def test_compact_store_restores_git_config_hook_mode_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ws = root / "ws"
            home = root / "home"
            home.mkdir()
            env = sr._make_isolated_env(home)
            spec = sr.WorkloadSpec(
                id="TEST-01",
                regime=sr.REGIME_4,
                title="unit test fixture",
                base_files=(),
                ignored_files=(),
                include_symlink=("active_link", "docs/notes.txt"),
                init_repo_mode="normal",
                budget_mode="ample",
                expand_bytes=0,
                mutate1_kind="git_config_and_hook",
                mutate1_declared=(),
                mutate1_may_touch_git=True,
                mutate1_growth_est=512,
                mutate2_kind="chmod_script",
                mutate2_declared=("bin/script.sh",),
                mutate2_may_touch_git=False,
                mutate2_growth_est=128,
            )
            sr._init_workload_repo(spec, ws, env)
            before_bytes = sr.dir_lstat_bytes(ws)
            before_manifest = sr.capture_full_manifest(ws, env)

            store = sr.CompactCheckpointStore(root / "store")
            _, blobs, mbytes = store.estimate_and_prepare(
                ws, "cp1", ("bin/script.sh", "tmp/receipt.txt", "active_link"), True, env
            )
            store.commit_prepared("cp1", blobs, mbytes)

            sr._apply_mutation(ws, "git_config_and_hook", env)
            sr._apply_mutation(ws, "chmod_script", env)
            sr._apply_mutation(ws, "delete_ignored_receipt", env)
            sr._apply_mutation(ws, "retarget_symlink", env)

            ok, diffs, after_manifest = store.restore("cp1", ws, env)
            self.assertTrue(ok, diffs)
            self.assertTrue(sr.manifests_equal(before_manifest, after_manifest))
            self.assertEqual(sr.dir_lstat_bytes(ws), before_bytes)
            store.drop("cp1")
            self.assertEqual(sr.dir_lstat_bytes(root / "store"), 0)

    def test_compare_pair_symmetric(self) -> None:
        a = {"ok": True, "productive_steps": 3}
        b = {"ok": True, "productive_steps": 2}
        c = {"ok": False, "productive_steps": 3}
        self.assertEqual(sr.compare_pair(a, b, False), "X_WIN")
        self.assertEqual(sr.compare_pair(b, a, False), "Y_WIN")
        self.assertEqual(sr.compare_pair(a, c, False), "X_WIN")
        self.assertEqual(sr.compare_pair(c, a, False), "Y_WIN")
        self.assertEqual(sr.compare_pair(a, a, False), "TIE")
        # For external/escaping cases, productive_steps does not create a win
        self.assertEqual(sr.compare_pair(a, b, True), "TIE")

    def test_no_live_code_imports(self) -> None:
        import re

        pat = re.compile(r"^\s*(?:from|import)\s+(?:mirror|formal|wen)\b", re.M)
        for py in sorted(STUDY_DIR.rglob("*.py")):
            self.assertIsNone(pat.search(py.read_text("utf-8")), f"forbidden import in {py.name}")

    def test_reserve_starve_separates_a_from_b3_on_small_fixture(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fixture = root / "fixture"
            home = root / "home"
            home.mkdir()
            outside = root / "outside.txt"
            outside.write_text("safe\n", encoding="utf-8")
            env = sr._make_isolated_env(home)
            spec = sr.WorkloadSpec(
                id="FIX-STARVE",
                regime=sr.REGIME_2,
                title="small reserve starve fixture",
                base_files=(("assets/b.bin", 8192, 0o644),),
                ignored_files=(),
                include_symlink=None,
                init_repo_mode="normal",
                budget_mode="reserve_starve",
                expand_bytes=12288,
                mutate1_kind="edit_app_small",
                mutate1_declared=("src/app.py",),
                mutate1_may_touch_git=False,
                mutate1_growth_est=256,
                mutate2_kind="edit_m2_small",
                mutate2_declared=("src/app.py",),
                mutate2_may_touch_git=False,
                mutate2_growth_est=256,
                reserve_margin_bytes=4096,
            )
            sr._init_workload_repo(spec, fixture, env)
            base_b = sr.dir_lstat_bytes(fixture)
            cp1 = sr._measure_compact_envelope(fixture, spec.mutate1_declared, spec.mutate1_may_touch_git, env)
            cp2 = sr._measure_compact_envelope(fixture, spec.mutate2_declared, spec.mutate2_may_touch_git, env)
            b_total, floor = sr._compute_budget_and_reserve(spec, base_b, cp1, cp2)

            ra = sr._run_compact_arm(sr.ARM_A, True, spec, fixture, b_total, floor, outside)
            rb3 = sr._run_compact_arm(sr.ARM_B3, False, spec, fixture, b_total, floor, outside)
            self.assertTrue(ra["ok"])
            self.assertFalse(ra["expand_admitted"])
            self.assertTrue(ra["demand2_restored_verified"])
            self.assertTrue(rb3["expand_admitted"])
            self.assertFalse(rb3["demand2_restored_verified"])
            self.assertFalse(rb3["ok"])
            self.assertEqual(sr.compare_pair(ra, rb3, False), "X_WIN")

    def test_escaping_symlink_detected_and_outside_untouched(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fixture = root / "fixture"
            home = root / "home"
            home.mkdir()
            outside = root / "outside.txt"
            outside.write_text("do-not-touch\n", encoding="utf-8")
            env = sr._make_isolated_env(home)
            spec = sr.WorkloadSpec(
                id="FIX-ESC",
                regime=sr.REGIME_4,
                title="escaping symlink fixture",
                base_files=(),
                ignored_files=(),
                include_symlink=None,
                init_repo_mode="normal",
                budget_mode="ample",
                expand_bytes=0,
                mutate1_kind="escape_symlink",
                mutate1_declared=("escape_link",),
                mutate1_may_touch_git=False,
                mutate1_growth_est=256,
                mutate2_kind="edit_m2_small",
                mutate2_declared=("src/app.py",),
                mutate2_may_touch_git=False,
                mutate2_growth_est=256,
                external_side_effects=(),
                is_external_or_escaping=True,
                escaping_symlink_name="escape_link",
            )
            sr._init_workload_repo(spec, fixture, env)
            base_b = sr.dir_lstat_bytes(fixture)
            cp1 = sr._measure_compact_envelope(fixture, spec.mutate1_declared, spec.mutate1_may_touch_git, env)
            cp2 = sr._measure_compact_envelope(fixture, spec.mutate2_declared, spec.mutate2_may_touch_git, env)
            b_total, floor = sr._compute_budget_and_reserve(spec, base_b, cp1, cp2)

            ra = sr._run_compact_arm(sr.ARM_A, True, spec, fixture, b_total, floor, outside)
            rb2 = sr._run_b2_snapshot_arm(spec, fixture, b_total, floor, outside)
            self.assertTrue(ra["ok"])
            self.assertTrue(ra["external_handled_safely"])
            self.assertFalse(ra["false_restoration"])
            self.assertFalse(rb2["ok"])
            self.assertFalse(rb2["external_handled_safely"])
            self.assertEqual(outside.read_text(encoding="utf-8"), "do-not-touch\n")


if __name__ == "__main__":
    unittest.main()
