#!/usr/bin/env python3
"""Pure-stdlib `-B -O`-safe unit tests for Stage 1 Grokking x Pass-Through lab."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import score_and_audit as sa  # noqa: E402


class TestGrokkingLabStdlib(unittest.TestCase):
    def test_sign_test_and_summary_math(self) -> None:
        cmp_res = sa.paired_sign_comparison([1.0] * 10, [0.0] * 10)
        self.assertEqual(cmp_res["wins"], 10)
        self.assertEqual(cmp_res["losses"], 0)
        self.assertLess(cmp_res["one_sided_sign_p"], 0.01)

    def test_no_bare_asserts_home_paths_or_torch_in_stdlib_files(self) -> None:
        forbidden_home = "/" + "Users" + "/"
        for fname in ("score_and_audit.py", "audit_with_daoli.py", "test_grokking_lab.py", "models_and_env.py", "run_grokking_lab.py"):
            fp = HERE / fname
            txt = fp.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, txt, f"Home path literal in {fname}")
            for line in txt.splitlines():
                st = line.lstrip()
                self.assertFalse(st.startswith("assert ") or st.startswith("assert("), f"Bare assert in {fname}: {line}")
        forbidden_torch = "import " + "torch"
        for stdlib_fname in ("score_and_audit.py", "audit_with_daoli.py", "test_grokking_lab.py"):
            txt = (HERE / stdlib_fname).read_text(encoding="utf-8")
            self.assertNotIn(forbidden_torch, txt, f"Unexpected torch import in {stdlib_fname}")

    def test_freeze_integrity_if_present(self) -> None:
        fspec = HERE / "FREEZE-SPEC.json"
        if fspec.is_file():
            spec = json.loads(fspec.read_text(encoding="utf-8"))
            for name, expected in spec["code_sha256"].items():
                actual = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                self.assertEqual(actual, expected, f"Freeze mismatch for {name}")


if __name__ == "__main__":
    unittest.main()
