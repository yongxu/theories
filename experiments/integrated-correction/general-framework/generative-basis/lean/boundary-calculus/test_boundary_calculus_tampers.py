#!/usr/bin/env python3
"""Negative tamper & boundary-audit contract tests for `BoundaryCalculus` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import boundary_audit  # noqa: E402
import check_boundary_calculus as checker  # noqa: E402


class BoundaryCalculusTamperAndAuditTests(unittest.TestCase):
    def setUp(self) -> None:
        self.core_src = (HERE / "BoundaryCalculusCore.lean").read_text(encoding="utf-8")

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.core_src + "\ntheorem t_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_custom_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.core_src + "\naxiom bad_ax : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text("import Mathlib.Data.Nat.Basic\n" + self.core_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(
                self.core_src + "\ntheorem t_nd : (1 : Nat) = 1 := by native_decide\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.core_src + "\n/- unclosed comment\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_06_compiler_helper_classification_rejects_source_ranged_theorem(self) -> None:
        self.assertFalse(
            checker.is_compiler_helper("BoundaryCalculus.MyType.mk.injEq", "theorem", True, True)
        )
        self.assertFalse(
            checker.is_compiler_helper("BoundaryCalculus.some_theorem", "theorem", False, False)
        )
        self.assertTrue(
            checker.is_compiler_helper("BoundaryCalculus.BoundaryLayer.mk", "ctor", True, True)
        )
        self.assertTrue(
            checker.is_compiler_helper("BoundaryCalculus.BoundaryOp.rec", "recursor", False, True)
        )
        self.assertTrue(
            checker.is_compiler_helper("BoundaryCalculus.WindowState.mk.injEq", "theorem", False, True)
        )

    def test_07_contract_verdicts_catch_all_ten_cases_without_reserve_blindness(self) -> None:
        base = {
            "floor": 2,
            "reserve": 10,
            "action_cost": 1,
            "audit_cost": 1,
            "elapsed": 0,
            "window_deadline": 5,
            "other_survives_exit": True,
            "port_open": True,
            "anchor_kept": True,
            "non_sealing": True,
            "source_sustained": True,
            "partner_honors_low_audit": True,
            "claims_s1_entails_s3": False,
        }
        good_res = boundary_audit.audit_query(base)
        self.assertEqual(good_res["verdict"], "admissible")
        self.assertTrue(good_res["admissible"])
        self.assertFalse(good_res["higher_order_blind_spot_caught"])
        self.assertEqual(good_res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        cases = [
            ("reserve", 3, "rejectReserveCone", False),
            ("elapsed", 5, "rejectWindowMissed", True),
            ("other_survives_exit", False, "rejectPossessiveCapture", True),
            ("port_open", False, "rejectPortSealed", True),
            ("partner_honors_low_audit", False, "rejectPartnerBetrayal", True),
            ("non_sealing", False, "rejectHubrisSealing", True),
            ("anchor_kept", False, "rejectServileWirehead", True),
            ("source_sustained", False, "rejectSourceExhausted", True),
            ("claims_s1_entails_s3", True, "rejectFirewall2Smuggling", True),
        ]
        for field, val, expected_verdict, expected_blind_spot in cases:
            mutated = dict(base)
            mutated[field] = val
            out = boundary_audit.audit_query(mutated)
            self.assertEqual(out["verdict"], expected_verdict)
            self.assertFalse(out["admissible"])
            self.assertEqual(out["higher_order_blind_spot_caught"], expected_blind_spot)

    def test_08_exact_fraction_parsing_and_missing_bool_rejected(self) -> None:
        raw = json.loads(
            '{"floor": 1.5, "reserve": 4.0, "action_cost": 1.25, "audit_cost": 1.25,'
            '"elapsed": 0, "window_deadline": 2, "other_survives_exit": true,'
            '"port_open": true, "anchor_kept": true, "non_sealing": true,'
            '"source_sustained": true, "partner_honors_low_audit": true,'
            '"claims_s1_entails_s3": false}',
            parse_float=Fraction,
        )
        res = boundary_audit.audit_query(raw)
        self.assertEqual(res["verdict"], "admissible")

        bad = dict(raw)
        bad["port_open"] = "yes"
        with self.assertRaises(ValueError):
            boundary_audit.audit_query(bad)


if __name__ == "__main__":
    unittest.main()
