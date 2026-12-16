"""Stdlib unit tests for EBS-SNOW-CRAB-V1 premise rejection & freeze integrity."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_balance_rejection as vbr  # noqa: E402


class TestSnowCrabV1(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_float_literals(self) -> None:
        for path in (HERE / "verify_balance_rejection.py", Path(__file__)):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.value
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))

    def test_exact_balance_rejection_ratio_and_freeze_check(self) -> None:
        rep = vbr.build_report()
        self.assertEqual(rep["cumulative_harvest_million_lbs"], "123.85")
        self.assertEqual(rep["non_harvest_drop_million_lbs"], "1276.15")
        self.assertEqual(rep["loss_to_harvest_ratio_exact"], "28000/2477")
        ratio = Fraction(rep["loss_to_harvest_ratio_exact"])
        self.assertGreater(ratio, Fraction(11, 1))
        self.assertLess(ratio, Fraction(12, 1))
        self.assertTrue(rep["closed_bay_balance_rejected"])

        chk = vbr.check_all()
        self.assertEqual(chk["status"], "PASS")


if __name__ == "__main__":
    unittest.main()
