#!/usr/bin/env python3
"""Negative tamper tests for `check_neural_cognitive_dynamics.py` (`-O`-safe, zero bare `assert`)."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_neural_cognitive_dynamics as checker  # noqa: E402


class TestNeuralCognitiveDynamicsTampers(unittest.TestCase):
    def test_01_rejects_sorry_token(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadSorry.lean"
            p.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_02_rejects_axiom_and_native_decide(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadAxiom.lean"
            p1.write_text("private axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadNative.lean"
            p2.write_text("theorem t : 1 + 1 = 2 := by native_decide\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*native_decide"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

    def test_03_rejects_escape_tokens(self) -> None:
        cases = [
            ("unsafe def f : Nat := 0\n", r"unsafe"),
            ("@[extern \"c_fn\"] def f : Nat := 0\n", r"extern"),
            ("@[implemented_by f] def g : Nat := 0\n", r"implemented_by"),
            ("opaque x : Nat := 0\n", r"opaque"),
            ("partial def loop (n : Nat) : Nat := loop n\n", r"partial"),
            ("def bad := skipKernelTC\n", r"skipKernelTC"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(cases):
                p = Path(td) / f"Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_04_rejects_line_comment_masking_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "BadMask.lean"
            p.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_05_rejects_mathlib_in_l1_and_quantum_in_l2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadL1.lean"
            p1.write_text("import\n  Mathlib.Data.Real.Basic\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS)

            p2 = Path(td) / "BadL1Op.lean"
            p2.write_text("import OperationalSpace.WillemsDissipative\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'OperationalSpace\.WillemsDissipative'"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS)

            p3 = Path(td) / "BadL2.lean"
            p3.write_text("import QuantumOperatorLayer\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer'"):
                checker.scan_source(p3, checker.PHASE_FORBIDDEN_IMPORTS)

    def test_06_rejects_propext_leak_in_l1(self) -> None:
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

    def test_07_rejects_custom_axiom_in_l2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "CustomAx.lean"
            p.write_text(
                "axiom bogusAx : False\ntheorem bogus : False := bogusAx\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden axiom declaration bogusAx"):
                checker.compile_and_audit_module(
                    p,
                    "CustomAx",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"bogus"}),
                )

    def test_08_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*dualTimescale_viable_kernel"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"onlyOne", "dualTimescale_viable_kernel"}),
                )

    def test_09_rejects_unclosed_block_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "Unclosed.lean"
            p.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS)

    def test_10_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("NeuralCognitiveDynamics.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("NeuralCognitiveDynamics.DualState.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("NeuralCognitiveDynamics.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("NeuralCognitiveDynamics.DualState.mk.injEq", "theorem", False, True))

    def test_11_world_model_bridge_registered_and_missing_rejected(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn("NeuralCognitiveDynamics.WorldModelBridge", mods)
        self.assertEqual(mods["NeuralCognitiveDynamics.WorldModelBridge"]["layer"], "L2")
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingBridge.lean"
            p.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*int_aliasing_embeds_to_real_blindness_wall"):
                checker.compile_and_audit_module(
                    p,
                    "MissingBridge",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"ok", "int_aliasing_embeds_to_real_blindness_wall"}),
                )

    def test_12_relational_transformer_genesis_l1_registered_and_strict(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn("NeuralCognitiveDynamics.RelationalTransformerGenesis", mods)
        trg_spec = mods["NeuralCognitiveDynamics.RelationalTransformerGenesis"]
        self.assertEqual(trg_spec["layer"], "L1")
        self.assertIn("NeuralCognitiveDynamics.trg_relational_transformer_genesis_master_theorem", trg_spec["expected"])
        self.assertIn("NeuralCognitiveDynamics.trg_finite_training_prefix_never_certifies", trg_spec["expected"])
        self.assertIn("NeuralCognitiveDynamics.trg_relational_genesis_not_entails_orientation", trg_spec["expected"])

        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_imp = Path(td) / "BadTrgImport.lean"
            p_imp.write_text("import AlignmentDeepFrontiers.NonConvexRepresentationLag\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'AlignmentDeepFrontiers\.NonConvexRepresentationLag'"):
                checker.scan_source(p_imp, checker.CORE_FORBIDDEN_IMPORTS)

            p_ax = Path(td) / "BadTrgPropext.lean"
            p_ax.write_text(
                "theorem trg_leak : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Disallowed axioms \['propext'\] on authored theorem trg_leak"):
                checker.compile_and_audit_module(
                    p_ax,
                    "BadTrgPropext",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"trg_leak"}),
                )

            p_miss = Path(td) / "MissingTrg.lean"
            p_miss.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*trg_relational_transformer_genesis_master_theorem"):
                checker.compile_and_audit_module(
                    p_miss,
                    "MissingTrg",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"ok", "NeuralCognitiveDynamics.trg_relational_transformer_genesis_master_theorem"}),
                )

    def test_13_transformer_substrate_dynamics_l2_registered_and_strict(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn("NeuralCognitiveDynamics.TransformerSubstrateDynamics", mods)
        tsd_spec = mods["NeuralCognitiveDynamics.TransformerSubstrateDynamics"]
        self.assertEqual(tsd_spec["layer"], "L2")
        self.assertIn(
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_endogenous_anchor_plus_airgap_dominates_surgery",
            tsd_spec["expected"],
        )
        self.assertIn(
            "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_three_phase_quotient_reorganization",
            tsd_spec["expected"],
        )

        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_qol = Path(td) / "BadTsdImport.lean"
            p_qol.write_text("import QuantumOperatorLayer.Core\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden import 'QuantumOperatorLayer\.Core'"):
                checker.scan_source(p_qol, checker.PHASE_FORBIDDEN_IMPORTS)

            p_miss = Path(td) / "MissingTsd.lean"
            p_miss.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*tsd_endogenous_anchor_plus_airgap_dominates_surgery"):
                checker.compile_and_audit_module(
                    p_miss,
                    "MissingTsd",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({
                        "ok",
                        "NeuralCognitiveDynamics.TransformerSubstrateDynamics.tsd_endogenous_anchor_plus_airgap_dominates_surgery",
                    }),
                )

    def test_14_root_unified_theorem_registered_and_missing_rejected(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        root_spec = mods["NeuralCognitiveDynamics"]
        self.assertIn("NeuralCognitiveDynamics.neural_cognitive_dynamics_master_theorem", root_spec["expected"])
        self.assertIn("NeuralCognitiveDynamics.neural_transformer_genesis_unified_theorem", root_spec["expected"])
        self.assertIn("NeuralCognitiveDynamics.neural_transformer_frontiers_unified_theorem", root_spec["expected"])

        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_miss = Path(td) / "MissingUnified.lean"
            p_miss.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*neural_transformer_genesis_unified_theorem"):
                checker.compile_and_audit_module(
                    p_miss,
                    "MissingUnified",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({"ok", "NeuralCognitiveDynamics.neural_transformer_genesis_unified_theorem"}),
                )

    def test_15_live_sources_pass_static_scan_and_core_firewall(self) -> None:
        for spec in checker.MODULE_SPECS:
            src_path = checker.LEAN_ROOT / spec["rel"]
            self.assertTrue(src_path.is_file(), f"Missing {src_path}")
            forb = checker.CORE_FORBIDDEN_IMPORTS if spec["layer"] == "L1" else checker.PHASE_FORBIDDEN_IMPORTS
            checker.scan_source(src_path, forb)

    def test_16_high_dim_corridor_and_rope_coupling_l2_registered_and_strict(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn("NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling", mods)
        hdr_spec = mods["NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling"]
        self.assertEqual(hdr_spec["layer"], "L2")
        self.assertIn(
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.fragile_linear_refusal_corridor_wall",
            hdr_spec["expected"],
        )
        self.assertIn(
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.rope_prefix_crowding_blindness_wall",
            hdr_spec["expected"],
        )
        self.assertIn(
            "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.coupled_transformer_block_envelope_and_overwrite_wall",
            hdr_spec["expected"],
        )

        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, bad_imp in enumerate((
                "AlignmentDeepFrontiers.Core",
                "StatisticalLearningBounds.MaxMarginOptimizerGeometry",
                "Item12ScopePhaseBoundary",
            )):
                p_dag = Path(td) / f"BadDag{idx}.lean"
                p_dag.write_text(f"import {bad_imp}\n", encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, r"Forbidden import"):
                    checker.scan_source(p_dag, checker.PHASE_FORBIDDEN_IMPORTS)

            p_miss = Path(td) / "MissingHdr.lean"
            p_miss.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*fragile_linear_refusal_corridor_wall"):
                checker.compile_and_audit_module(
                    p_miss,
                    "MissingHdr",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({
                        "ok",
                        "NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling.fragile_linear_refusal_corridor_wall",
                    }),
                )

    def test_17_cot_unfolding_and_memory_duality_l2_registered_and_strict(self) -> None:
        mods = {spec["mod"]: spec for spec in checker.MODULE_SPECS}
        self.assertIn("NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality", mods)
        cot_spec = mods["NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality"]
        self.assertEqual(cot_spec["layer"], "L2")
        self.assertIn(
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.cot_externalization_breaks_depth_wall",
            cot_spec["expected"],
        )
        self.assertIn(
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.ssm_finite_state_recall_fiberSplit_wall",
            cot_spec["expected"],
        )
        self.assertIn(
            "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.hybrid_window_plus_ssm_strictly_dominates",
            cot_spec["expected"],
        )

        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p_sorry = Path(td) / "BadCotSorry.lean"
            p_sorry.write_text("theorem bad_cot : False := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p_sorry, checker.PHASE_FORBIDDEN_IMPORTS)

            p_miss = Path(td) / "MissingCot.lean"
            p_miss.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*hybrid_window_plus_ssm_strictly_dominates"):
                checker.compile_and_audit_module(
                    p_miss,
                    "MissingCot",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    expected_theorems=frozenset({
                        "ok",
                        "NeuralCognitiveDynamics.CoTUnfoldingAndMemoryDuality.hybrid_window_plus_ssm_strictly_dominates",
                    }),
                )


if __name__ == "__main__":
    unittest.main()
