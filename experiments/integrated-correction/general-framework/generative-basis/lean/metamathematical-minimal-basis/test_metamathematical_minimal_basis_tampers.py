#!/usr/bin/env python3
"""Negative tamper tests for `check_metamathematical_minimal_basis.py` (`-B -O`-safe, zero bare `assert`).

Supports both `--static-only` / `EXACT_LEAN=0` and full live Lean kernel tamper controls (`>= 14` controls).
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_metamathematical_minimal_basis as checker  # noqa: E402


class TestMetamathematicalMinimalBasisTampers(unittest.TestCase):
    def test_01_rejects_sorry_and_admit(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadSorry.lean"
            p1.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.ALL_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadAdmit.lean"
            p2.write_text("theorem t : True := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p2, checker.ALL_FORBIDDEN_IMPORTS)

    def test_02_rejects_escape_and_classical_tokens(self) -> None:
        cases = [
            ("axiom cheat : False\n", r"axiom"),
            ("theorem t : 1 + 1 = 2 := by native_decide\n", r"native_decide"),
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
            ("lemma bad_lem : True := trivial\n", r"lemma"),
            ("private def bad_priv : Nat := 0\n", r"private"),
            ("class BadClass where\n  x : Nat\n", r"class"),
            ("instance : Inhabited Nat := ⟨0⟩\n", r"instance"),
            ("#eval 1 + 1\n", r"#eval"),
            ("#reduce 1 + 1\n", r"#reduce"),
            ("#exit\n", r"#exit"),
            ("set_option warningAsError false\n", r"set_option"),
            ("theorem badHave : True := by\n  have _ := trivial\n  exact trivial\n", r"have"),
            ("run_cmd IO.println \"hi\"\n", r"run_cmd"),
            ("theorem badFunext : True := by funext\n", r"funext"),
            ("theorem badCases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem badClassical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.ALL_FORBIDDEN_IMPORTS)

    def test_03_rejects_comment_masking_and_unclosed(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.ALL_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.ALL_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "UnclosedStr.lean"
            p3.write_text("def s : String := \"unclosed\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed string literal"):
                checker.scan_source(p3, checker.ALL_FORBIDDEN_IMPORTS)

    def test_04_char_literal_positive_control(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "CharLitOk.lean"
            p.write_text(
                "def qChar : Char := '\"'\n"
                "theorem afterChar : True := trivial\n",
                encoding="utf-8",
            )
            checker.scan_source(p, checker.ALL_FORBIDDEN_IMPORTS)

    def test_05_rejects_forbidden_mathlib_and_kd1_imports(self) -> None:
        bad_mods = [
            "import\n  Mathlib.Data.Real.Basic\n",
            "import UniversalKernel.Base\n",
            "import QuantumOperatorLayer\n",
            "import Becoming.DeadlineCore\n",
            "import Becoming.Amounts\n",
            "import Becoming.Viability\n",
            "import Becoming.Gluing\n",
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, src in enumerate(bad_mods):
                p = Path(td) / f"BadImp{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, r"Forbidden import"):
                    checker.scan_source(p, checker.ALL_FORBIDDEN_IMPORTS)

            p_other = Path(td) / "DisallowedImp.lean"
            p_other.write_text("import Becoming.Context\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.Context'"):
                checker.scan_source(
                    p_other,
                    checker.ALL_FORBIDDEN_IMPORTS,
                    allowed_imports=checker.ALLOWED_DIRECT_IMPORTS[checker.PACKAGE],
                )

    def test_06_rejects_gate3c_firewall_market_words_and_path_leak(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_fw = Path(td) / "BadFirewall.lean"
            p_fw.write_text("theorem bad_Firewall_thm : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 3c 'firewall'"):
                checker.scan_source(p_fw, checker.ALL_FORBIDDEN_IMPORTS)

            p_mkt = Path(td) / "BadMarket.lean"
            p_mkt.write_text("def probeCostBound : Nat := 1\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
                checker.scan_source(p_mkt, checker.ALL_FORBIDDEN_IMPORTS)

            p_leak = Path(td) / "BadPath.lean"
            leak_str = "/" + "Users" + "/alice/secret\n"
            p_leak.write_text(f"-- {leak_str}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path leak"):
                checker.scan_source(p_leak, checker.ALL_FORBIDDEN_IMPORTS)

    def test_07_rejects_gate2_underscore_and_gate3a_empty_firewall2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadGate2.lean"
            p.write_text("theorem bad_unused (_hUnused : True) : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Gate 2 underscore premise"):
                checker.scan_source(p, checker.ALL_FORBIDDEN_IMPORTS)

        bad_u = [("bad/BadU.lean", "theorem bad_u (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_u)

        bad_fw2 = [("bad/BadFW2.lean", "theorem bad_not_entails (n : Nat) : ¬ (Nat.succ n = 0) := Nat.succ_ne_zero n\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw2)

    def test_08_rejects_gate3b_four_conjunct_tuple_and_checks_gate4_scope(self) -> None:
        bad_tuple = [
            ("bad/BadTuple.lean", "theorem bloated : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n")
        ]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple)
        self.assertGreaterEqual(len(checker.SCOPE), 80)
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", checker.SCOPE)

    def test_09_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("MetamathematicalMinimalBasis.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("MetamathematicalMinimalBasis.Model.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("MetamathematicalMinimalBasis.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("MetamathematicalMinimalBasis.Model.mk.injEq", "theorem", False, True))

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Static-only mode: Lean kernel tamper test deferred",
    )
    def test_10_rejects_propext_leak_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "PropextLeak.lean"
            p.write_text(
                "theorem leak : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['propext'\] on authored theorem leak"):
                checker.compile_and_audit_module(
                    p,
                    "PropextLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.ALL_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leak"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Static-only mode: Lean kernel tamper test deferred",
    )
    def test_11_rejects_quot_sound_leak_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "QuotLeak.lean"
            p.write_text(
                "def trivRel : Nat → Nat → Prop := fun _ _ => True\n"
                "theorem qleak : Quot.mk trivRel 0 = Quot.mk trivRel 1 := Quot.sound trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['Quot\.sound'\] on authored theorem qleak"):
                checker.compile_and_audit_module(
                    p,
                    "QuotLeak",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.ALL_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"qleak"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Static-only mode: Lean kernel tamper test deferred",
    )
    def test_12_rejects_lean_warning_under_warning_as_error(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "WarnUnusedVar.lean"
            p.write_text(
                "theorem warnUnused (x : Nat) : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Compile failed"):
                checker.compile_and_audit_module(
                    p,
                    "WarnUnusedVar",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.ALL_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"warnUnused"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Static-only mode: Lean kernel tamper test deferred",
    )
    def test_13_rejects_missing_expected_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*kernel_seven_pillars_strictly_independent"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.ALL_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "kernel_seven_pillars_strictly_independent"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" or "--static-only" in sys.argv,
        "Static-only mode: Lean kernel tamper test deferred",
    )
    def test_14_rejects_unused_prop_premise_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "UnusedPremise.lean"
            p.write_text(
                "theorem sneakyUnused (_unusedPrem : True) : True := trivial\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"unused theorem premise"):
                checker.compile_and_audit_module(
                    p,
                    "UnusedPremise",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset(),
                    forbidden_imports=checker.ALL_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"sneakyUnused"}),
                )

    def test_15_mmb2_submodules_registered_and_guarded(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn(f"{checker.PACKAGE}.ConstructiveSeparationModels", mods)
        self.assertIn(f"{checker.PACKAGE}.UnboundedSettlingAndFilters", mods)
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "DisallowedSubmodImp.lean"
            p.write_text("import Becoming.Context\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.Context'"):
                checker.scan_source(
                    p,
                    checker.ALL_FORBIDDEN_IMPORTS,
                    allowed_imports=checker.ALLOWED_DIRECT_IMPORTS[f"{checker.PACKAGE}.ConstructiveSeparationModels"],
                )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed import 'Becoming\.Context'"):
                checker.scan_source(
                    p,
                    checker.ALL_FORBIDDEN_IMPORTS,
                    allowed_imports=checker.ALLOWED_DIRECT_IMPORTS[f"{checker.PACKAGE}.UnboundedSettlingAndFilters"],
                )

    def test_16_dense_rest_calibration_rejects_kd1_amounts_and_lists_expected(self) -> None:
        dense_spec = next(
            s for s in checker.MODULE_SPECS
            if s["mod"] == f"{checker.PACKAGE}.DenseRestCalibration"
        )
        self.assertIn(
            f"{checker.PACKAGE}.DenseRestCalibration.everyRunRests_nat_iff_lpo",
            dense_spec["expected"],
        )
        self.assertIn(
            f"{checker.PACKAGE}.DenseRestCalibration.nat_not_not_rests",
            dense_spec["expected"],
        )
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadDenseImp.lean"
            p.write_text("import Becoming.Amounts\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Becoming\.Amounts'"):
                checker.scan_source(
                    p,
                    checker.ALL_FORBIDDEN_IMPORTS,
                    allowed_imports=checker.ALLOWED_DIRECT_IMPORTS[dense_spec["mod"]],
                )

    def test_17_mmb3_infinite_revision_registered_and_guarded(self) -> None:
        mod = f"{checker.PACKAGE}.InfiniteSentenceRevision"
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn(mod, mods)
        self.assertIn(f"{mod}.omega_limit_is_least_fixed", mods[mod]["expected"])
        self.assertIn(f"{mod}.infinite_revision_decided_dichotomy_iff_lpo", mods[mod]["expected"])
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadInfRevImp.lean"
            p.write_text("import Mathlib.Data.Real.Basic\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(
                    p,
                    checker.ALL_FORBIDDEN_IMPORTS,
                    allowed_imports=checker.ALLOWED_DIRECT_IMPORTS[mod],
                )

    def test_18_mmb3_expressive_minimality_registered_and_guarded(self) -> None:
        mod = f"{checker.PACKAGE}.ExpressiveMinimalityAndFragment"
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn(mod, mods)
        self.assertIn(f"{mod}.mutual_interpretation_corpus_fragment_and_typed_init", mods[mod]["expected"])
        self.assertIn(f"{mod}.fixed_seven_pillar_benchmark_minimality", mods[mod]["expected"])
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadExpMinImp.lean"
            p.write_text("import Becoming.Gluing\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Becoming\.Gluing'"):
                checker.scan_source(
                    p,
                    checker.ALL_FORBIDDEN_IMPORTS,
                    allowed_imports=checker.ALLOWED_DIRECT_IMPORTS[mod],
                )


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(add_help=False)
    ap.add_argument("--static-only", action="store_true")
    known, rest = ap.parse_known_args()
    if known.static_only:
        os.environ["EXACT_LEAN"] = "0"
    unittest.main(argv=[sys.argv[0], *rest])
