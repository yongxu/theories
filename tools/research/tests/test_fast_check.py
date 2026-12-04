"""Tests for the shared two-tier content-addressed check cache (`tools/research/fast_check.py`)."""

from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[3]
FAST_CHECK = REPO_ROOT / "tools" / "research" / "fast_check.py"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
from tools.research import fast_check  # noqa: E402


class FastCheckTests(unittest.TestCase):
    def test_zero_bare_asserts_in_fast_check(self) -> None:
        tree = ast.parse(FAST_CHECK.read_text(encoding="utf-8"), filename=str(FAST_CHECK))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert)

    def test_cache_miss_then_reuse_then_1byte_invalidation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "sample.py"
            src.write_text("VALUE = 1\n", encoding="utf-8")
            marker = root / "runs.txt"
            cache_file = root / "cache.json"
            old_env = os.environ.get("FAST_CHECK_CACHE")
            os.environ["FAST_CHECK_CACHE"] = str(cache_file)
            try:
                cmd = [
                    sys.executable,
                    "-B",
                    "-c",
                    "import pathlib; p = pathlib.Path('runs.txt'); "
                    "p.write_text((p.read_text() if p.exists() else '') + 'run\\n')",
                ]
                rc1, out1 = fast_check.run_check(
                    name="sample_test",
                    tier="inner",
                    active_tier="all",
                    inputs=["sample.py"],
                    command=cmd,
                    root=root,
                )
                self.assertEqual(rc1, 0)
                self.assertEqual(out1["status"], "passed")
                self.assertEqual(marker.read_text().splitlines(), ["run"])

                # Second identical run reuses cache without executing command.
                rc2, out2 = fast_check.run_check(
                    name="sample_test",
                    tier="inner",
                    active_tier="all",
                    inputs=["sample.py"],
                    command=cmd,
                    root=root,
                )
                self.assertEqual(rc2, 0)
                self.assertEqual(out2["status"], "reused")
                self.assertEqual(marker.read_text().splitlines(), ["run"])

                # 1-byte mutation invalidates fingerprint and re-runs command.
                src.write_text("VALUE = 2\n", encoding="utf-8")
                rc3, out3 = fast_check.run_check(
                    name="sample_test",
                    tier="inner",
                    active_tier="all",
                    inputs=["sample.py"],
                    command=cmd,
                    root=root,
                )
                self.assertEqual(rc3, 0)
                self.assertEqual(out3["status"], "passed")
                self.assertEqual(marker.read_text().splitlines(), ["run", "run"])
            finally:
                if old_env is None:
                    os.environ.pop("FAST_CHECK_CACHE", None)
                else:
                    os.environ["FAST_CHECK_CACHE"] = old_env

    def test_inner_tier_skips_seal_and_failures_never_cached(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "a.txt"
            src.write_text("ok\n", encoding="utf-8")
            cache_file = root / "cache.json"
            old_env = os.environ.get("FAST_CHECK_CACHE")
            os.environ["FAST_CHECK_CACHE"] = str(cache_file)
            try:
                rc_skip, out_skip = fast_check.run_check(
                    name="heavy_tamper",
                    tier="seal",
                    active_tier="inner",
                    inputs=["a.txt"],
                    command=[sys.executable, "-c", "raise SystemExit(9)"],
                    root=root,
                )
                self.assertEqual(rc_skip, 0)
                self.assertEqual(out_skip["status"], "skipped_tier")

                rc_fail, out_fail = fast_check.run_check(
                    name="failing_check",
                    tier="inner",
                    active_tier="all",
                    inputs=["a.txt"],
                    command=[sys.executable, "-c", "raise SystemExit(3)"],
                    root=root,
                )
                self.assertEqual(rc_fail, 3)
                self.assertEqual(out_fail["status"], "failed")
                self.assertFalse(cache_file.exists() and json.loads(cache_file.read_text())["entries"])
            finally:
                if old_env is None:
                    os.environ.pop("FAST_CHECK_CACHE", None)
                else:
                    os.environ["FAST_CHECK_CACHE"] = old_env

    def test_preset_list_and_inner_tier_skip(self) -> None:
        buf_before = set(fast_check.PRESETS)
        self.assertIn("paper-collection", buf_before)
        self.assertIn("paper-catalog-check", buf_before)
        self.assertIn("daoli-wasm-inner", buf_before)
        self.assertIn("cga-tampers", buf_before)
        rc = fast_check.main(["preset", "--list"])
        self.assertEqual(rc, 0)
        rc_skip = fast_check.main(["preset", "cga-tampers", "--active-tier", "inner"])
        self.assertEqual(rc_skip, 0)


if __name__ == "__main__":
    unittest.main()
