#!/usr/bin/env python3
"""Negative tamper tests for `check_pnp_frontier_bridge.py` (`-O`-safe, zero bare `assert`).

Supports `--static-only` (zero Lean invocations) for offline Gate 2/3/4 & lexical audits,
as well as full Lean-kernel axiom & contract tests when Lean slot is active.
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_pnp_frontier_bridge as checker  # noqa: E402

STATIC_ONLY = "--static-only" in sys.argv
if STATIC_ONLY:
    sys.argv = [a for a in sys.argv if a != "--static-only"]


class TestPnPFrontierBridgeTampers(unittest.TestCase):
    def test_01_rejects_sorry_and_axiom_tokens(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadSorry.lean"
            p1.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadAxiom.lean"
            p2.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_escape_tokens_and_gates(self) -> None:
        cases = [
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
            ("set_option warningAsError false in\ntheorem bad : True := trivial\n", r"set_option"),
            ("theorem bad : 1 + 1 = 2 := by native_decide\n", r"native_decide"),
            ("theorem badFirewall : True := trivial\n", r"Gate 3c forbidden 'firewall'"),
            ("def myCostVal : Nat := 0\n", r"Market word 'cost'"),
            ("noncomputable def badPriceVal : Nat := 0\n", r"Market word 'price'"),
            ("theorem bad (_hUnused : True) : True := trivial\n", r"Gate 2 suspicious unused binder"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_line_comment_masking_and_unclosed_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_forbidden_imports_across_layers(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadL1.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadL1Op.lean"
            p2.write_text("import OperationalSpace.Base\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'OperationalSpace\.Base'"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "BadL2.lean"
            p3.write_text("import UniversalKernel\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'UniversalKernel'"):
                checker.scan_source(p3, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_05_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("PnPFrontierBridge.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("PnPFrontierBridge.Coord2D.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("PnPFrontierBridge.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("PnPFrontierBridge.Coord2D.mk.injEq", "theorem", False, True))

    def test_05b_whitebox_tc0_module_registered_and_scanned(self) -> None:
        mods = [spec["mod"] for spec in checker.MODULE_SPECS]
        self.assertIn("PnPFrontierBridge.WhiteBoxTC0FastCAPP", mods)
        self.assertLess(
            mods.index("PnPFrontierBridge.WhiteBoxTC0FastCAPP"),
            mods.index("PnPFrontierBridge"),
        )
        spec = next(s for s in checker.MODULE_SPECS if s["mod"] == "PnPFrontierBridge.WhiteBoxTC0FastCAPP")
        self.assertEqual(spec["layer"], "L2")
        self.assertIn(
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.quantile_mitm_capp_decides_two_thirds_one_third",
            spec["expected"],
        )
        self.assertIn(
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.tc0_sparse_bottom_williams_separation",
            spec["expected"],
        )
        self.assertIn(
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.wall_1b_sharp_phase_dichotomy",
            spec["expected"],
        )
        self.assertIn(
            "PnPFrontierBridge.WhiteBoxTC0FastCAPP.theorem_a4a_linf_approx_lower_bound",
            spec["expected"],
        )
        src_path = checker.LEAN_ROOT / spec["rel"]
        self.assertTrue(src_path.exists())
        checker.scan_source(src_path, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_05d_whitebox_seam_and_depth3_module_registered_and_scanned(self) -> None:
        mods = [spec["mod"] for spec in checker.MODULE_SPECS]
        self.assertIn("PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0", mods)
        self.assertLess(
            mods.index("PnPFrontierBridge.SuperlinearWireTC0FastCAPP"),
            mods.index("PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0"),
        )
        self.assertLess(
            mods.index("PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0"),
            mods.index("PnPFrontierBridge"),
        )
        spec = next(s for s in checker.MODULE_SPECS if s["mod"] == "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0")
        self.assertEqual(spec["layer"], "L2")
        for expected_thm in (
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_low_pkt_is_deobfuscation_exact_eval",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_deobfuscation_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.murray_williams_nqp_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.hoeffding_freezing_internalized_union_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_is_collapse_exact_depth2_equiv",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_recursive_is_collapse_exact_ltf_equiv",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_route1b_two_stage_saving_positive",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.charFunCos_eq_prod_cos",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fourier_smoothing_decides_capp_promise",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1b2_depth3_and_fourier_not_entails_general_tc0",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_not_entails_unconditional_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap1_structured_capp_not_entails_general_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap2_nqp_lower_bound_never_entails_np_lower_bound",
        ):
            self.assertIn(expected_thm, spec["expected"])
        src_path = checker.LEAN_ROOT / spec["rel"]
        self.assertTrue(src_path.exists())
        checker.scan_source(src_path, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_05c_superlinear_wire_tc0_module_registered_and_scanned(self) -> None:
        mods = [spec["mod"] for spec in checker.MODULE_SPECS]
        self.assertIn("PnPFrontierBridge.SuperlinearWireTC0FastCAPP", mods)
        self.assertLess(
            mods.index("PnPFrontierBridge.WhiteBoxTC0FastCAPP"),
            mods.index("PnPFrontierBridge.SuperlinearWireTC0FastCAPP"),
        )
        self.assertLess(
            mods.index("PnPFrontierBridge.SuperlinearWireTC0FastCAPP"),
            mods.index("PnPFrontierBridge"),
        )
        spec = next(s for s in checker.MODULE_SPECS if s["mod"] == "PnPFrontierBridge.SuperlinearWireTC0FastCAPP")
        self.assertEqual(spec["layer"], "L2")
        for expected_thm in (
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.is_collapse_exact_sat_soundness",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.tc0_superlinear_wire_williams_separation",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.route1b_arbitrary_weights_nine_eighths",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.const_rank_matousek_breaks_dense_tensor",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.wall_1b2_is_collapse_forced_singleton",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.wall_1b2_low_rank_forced_full_rank",
            "PnPFrontierBridge.SuperlinearWireTC0FastCAPP.depth2_superlinear_not_entails_general_tc0",
        ):
            self.assertIn(expected_thm, spec["expected"])
        src_path = checker.LEAN_ROOT / spec["rel"]
        self.assertTrue(src_path.exists())
        checker.scan_source(src_path, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_05d_whitebox_seam_and_depth3_module_registered_and_scanned(self) -> None:
        mods = [spec["mod"] for spec in checker.MODULE_SPECS]
        self.assertIn("PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0", mods)
        self.assertLess(
            mods.index("PnPFrontierBridge.SuperlinearWireTC0FastCAPP"),
            mods.index("PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0"),
        )
        self.assertLess(
            mods.index("PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0"),
            mods.index("PnPFrontierBridge"),
        )
        spec = next(s for s in checker.MODULE_SPECS if s["mod"] == "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0")
        self.assertEqual(spec["layer"], "L2")
        for expected_thm in (
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_low_pkt_is_deobfuscation_exact_eval",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_deobfuscation_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.murray_williams_nqp_williams_separation",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.hoeffding_freezing_internalized_union_bound",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_is_collapse_exact_depth2_equiv",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_recursive_is_collapse_exact_ltf_equiv",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.depth3_route1b_two_stage_saving_positive",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.charFunCos_eq_prod_cos",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.fourier_smoothing_decides_capp_promise",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1b2_depth3_and_fourier_not_entails_general_tc0",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.wall_1c_not_entails_unconditional_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap1_structured_capp_not_entails_general_capp",
            "PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0.gap2_nqp_lower_bound_never_entails_np_lower_bound",
        ):
            self.assertIn(expected_thm, spec["expected"])
        src_path = checker.LEAN_ROOT / spec["rel"]
        self.assertTrue(src_path.exists())
        checker.scan_source(src_path, checker.PHASE_FORBIDDEN_IMPORTS)

    @unittest.skipIf(STATIC_ONLY or os.environ.get("EXACT_LEAN") == "0", "Skipped in static-only / EXACT_LEAN=0 mode")
    def test_06_rejects_propext_leak_in_l1_via_kernel(self) -> None:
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
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"leak"}),
                )

    @unittest.skipIf(STATIC_ONLY or os.environ.get("EXACT_LEAN") == "0", "Skipped in static-only / EXACT_LEAN=0 mode")
    def test_07_rejects_missing_expected_theorem_via_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*exponential_hardware_forces_radius_wall"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "exponential_hardware_forces_radius_wall"}),
                )

    @unittest.skipIf(STATIC_ONLY or os.environ.get("EXACT_LEAN") == "0", "Skipped in static-only / EXACT_LEAN=0 mode")
    def test_08_rejects_missing_superlinear_theorem_via_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingSuperlinear.lean"
            p.write_text("theorem stub : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*wall_1b2_low_rank_forced_full_rank"):
                checker.compile_and_audit_module(
                    p,
                    "MissingSuperlinear",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"stub", "wall_1b2_low_rank_forced_full_rank"}),
                )

    @unittest.skipIf(STATIC_ONLY or os.environ.get("EXACT_LEAN") == "0", "Skipped in static-only / EXACT_LEAN=0 mode")
    def test_09_rejects_missing_whitebox_seam_theorem_via_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingSeam.lean"
            p.write_text("theorem stub : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*depth3_is_collapse_exact_depth2_equiv"):
                checker.compile_and_audit_module(
                    p,
                    "MissingSeam",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"stub", "depth3_is_collapse_exact_depth2_equiv"}),
                )


if __name__ == "__main__":
    unittest.main()
