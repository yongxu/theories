#!/usr/bin/env python3
"""Negative tamper & hygiene test suite for `ScopeOrderFormation` (`FPC7`, strictly `-B -O`-safe)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_scope_order_formation as checker  # noqa: E402


class ScopeOrderFormationTamperTests(unittest.TestCase):
    def setUp(self) -> None:
        self.endo_src = (HERE / "ScopeOrderFormation" / "EndogenousOrder.lean").read_text(encoding="utf-8")
        self.widen_src = (HERE / "ScopeOrderFormation" / "WideningAndFirewall.lean").read_text(encoding="utf-8")
        self.cross_src = (HERE / "ScopeOrderFormation" / "CrossTrackPullback.lean").read_text(encoding="utf-8")

    def test_01_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.endo_src + "\ntheorem t_sorry : True := sorry\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.EndogenousOrder")

    def test_02_rejects_custom_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.widen_src + "\naxiom bad_ax : False\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.WideningAndFirewall")

    def test_03_rejects_mathlib_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text("import Mathlib.Data.Nat.Basic\n" + self.endo_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.EndogenousOrder")

    def test_04_rejects_unlisted_import(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text("import OperationalSpace.Base\n" + self.cross_src, encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.CrossTrackPullback")

    def test_05_rejects_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(
                self.endo_src + "\ntheorem t_nd : (1 : Nat) = 1 := by native_decide\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.EndogenousOrder")

    def test_06_rejects_private_or_unsafe_or_partial(self) -> None:
        for snippet in (
            "\nprivate theorem t_priv : True := trivial\n",
            "\nunsafe def t_uns : Nat := 0\n",
            "\npartial def t_part : Nat → Nat | n => t_part n\n",
        ):
            with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
                p = Path(td) / "Tamper.lean"
                p.write_text(self.endo_src + snippet, encoding="utf-8")
                with self.assertRaises(RuntimeError):
                    checker.scan_source(p, "ScopeOrderFormation.EndogenousOrder")

    def test_07_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(self.widen_src + "\n/- unclosed block comment\n", encoding="utf-8")
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.WideningAndFirewall")

    def test_08_nested_block_comment_strips_cleanly_while_live_sorry_caught(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Tamper.lean"
            p.write_text(
                self.endo_src + "\n/- outer /- inner sorry -/ still comment -/\ntheorem live_bad : True := sorry\n",
                encoding="utf-8",
            )
            with self.assertRaises(RuntimeError):
                checker.scan_source(p, "ScopeOrderFormation.EndogenousOrder")

    def test_09_no_standalone_lakefile_and_clean_sources(self) -> None:
        self.assertFalse((HERE / "lakefile.toml").exists())
        for mod_name, rel_src in checker.MODULES:
            checker.scan_source(HERE / rel_src, mod_name)


if __name__ == "__main__":
    unittest.main()
