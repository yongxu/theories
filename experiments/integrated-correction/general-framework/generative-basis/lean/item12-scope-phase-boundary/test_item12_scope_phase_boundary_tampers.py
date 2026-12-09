#!/usr/bin/env python3
"""Negative tamper tests for `check_item12_scope_phase_boundary.py` (`-B -O`-safe, zero bare `assert`)."""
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

import check_item12_scope_phase_boundary as checker  # noqa: E402


class TestItem12ScopePhaseBoundaryTampers(unittest.TestCase):
    def test_01_rejects_sorry_admit_and_axiom(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadSorry.lean"
            p1.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

            p2 = Path(td) / "BadAdmit.lean"
            p2.write_text("theorem t : True := by admit\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*admit"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

            p3 = Path(td) / "BadAxiom.lean"
            p3.write_text("axiom cheat : False\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.scan_source(p3, checker.PHASE_FORBIDDEN_IMPORTS, checker.COMMON_FORBIDDEN_TOKENS)

    def test_02_rejects_escape_tokens_in_l1_and_l2(self) -> None:
        common_cases = [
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
        ]
        l1_cases = [
            ("theorem bad_funext : True := by funext\n", r"funext"),
            ("theorem bad_cases : True := by by_cases h : True\n", r"by_cases"),
            ("theorem bad_classical : True := Classical.em True |>.elim (fun _ => trivial) (fun _ => trivial)\n", r"Classical"),
        ]
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate(common_cases):
                p = Path(td) / f"CommonEscape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.PHASE_FORBIDDEN_IMPORTS, checker.COMMON_FORBIDDEN_TOKENS)
            for idx, (src, pat) in enumerate(l1_cases):
                p = Path(td) / f"L1Escape{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

    def test_03_rejects_forbidden_and_retired_m5_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            l1_bad = [
                ("import\n  Mathlib.Data.Real.Basic\n", r"Forbidden import 'Mathlib\.Data\.Real\.Basic'"),
                ("import UniversalKernel.Base\n", r"Forbidden import 'UniversalKernel\.Base'"),
                ("import QuantumOperatorLayer\n", r"Forbidden import 'QuantumOperatorLayer'"),
            ]
            for idx, (src, pat) in enumerate(l1_bad):
                p = Path(td) / f"BadL1_{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

            m5_bad = [
                ("import ObservationalFidelity\n", r"Forbidden import 'ObservationalFidelity'"),
                ("import FiniteProbKrylov\n", r"Forbidden import 'FiniteProbKrylov'"),
                ("import PassThrough.Core\n", r"Forbidden import 'PassThrough\.Core'"),
                ("import LayerJoins.ClosedCones\n", r"Forbidden import 'LayerJoins\.ClosedCones'"),
                ("import QuantumOperatorLayer.Core\n", r"Forbidden import 'QuantumOperatorLayer\.Core'"),
                ("import UniversalKernel\n", r"Forbidden import 'UniversalKernel'"),
            ]
            for idx, (src, pat) in enumerate(m5_bad):
                p = Path(td) / f"BadM5_{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.PHASE_FORBIDDEN_IMPORTS, checker.COMMON_FORBIDDEN_TOKENS)

    def test_04_rejects_comment_masking_and_unclosed_comment(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p1 = Path(td) / "BadMask.lean"
            p1.write_text("-- /-\ntheorem sneaky : False := sorry\n-- -/\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*sorry"):
                checker.scan_source(p1, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

            p2 = Path(td) / "Unclosed.lean"
            p2.write_text("/- unclosed\ntheorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Unclosed block comment"):
                checker.scan_source(p2, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

    def test_05_rejects_home_path_and_anti_drift_gate_2_and_3c(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "HomePath.lean"
            needle = "/" + "Users" + "/someone/secret\n"
            p.write_text(f"-- {needle}theorem ok : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Absolute home path"):
                checker.scan_source(p, checker.CORE_FORBIDDEN_IMPORTS, checker.L1_FORBIDDEN_TOKENS)

        bad_fw_bp = [("bad/Bad.lean", "def item12_firewall_helper : Nat := 0\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3c"):
            checker.check_anti_drift_on_package(bad_fw_bp, check_expected=False)

        bad_unused = [("bad/Bad.lean", "theorem foo (_hUnused : Nat) : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 2"):
            checker.check_anti_drift_on_package(bad_unused, check_expected=False)

    def test_06_compiler_helper_classification(self) -> None:
        self.assertFalse(checker.is_compiler_helper("Item12ScopePhaseBoundary.sneaky", "theorem", False, False))
        self.assertFalse(checker.is_compiler_helper("Item12ScopePhaseBoundary.CouplingState.mk.injEq", "theorem", True, True))
        self.assertFalse(checker.is_compiler_helper("Item12ScopePhaseBoundary.foo._proof_1", "theorem", True, False))
        self.assertTrue(checker.is_compiler_helper("Item12ScopePhaseBoundary.CouplingState.mk.injEq", "theorem", False, True))

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_07_rejects_propext_leak_in_l1(self) -> None:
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
                    forbidden_tokens=checker.L1_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"leak"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_08_rejects_custom_axiom_in_l2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "CustomAx.lean"
            p.write_text(
                "axiom bogusAx : False\ntheorem bogus : False := bogusAx\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*axiom"):
                checker.compile_and_audit_module(
                    p,
                    "CustomAx",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"bogus"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_09_rejects_missing_expected_theorem(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingThm.lean"
            p.write_text("theorem onlyOne : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*endogenous_decoupling_wall_building_trap"):
                checker.compile_and_audit_module(
                    p,
                    "MissingThm",
                    allowed_authored=frozenset(),
                    allowed_compiler=frozenset({"propext"}),
                    forbidden_imports=checker.CORE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.L1_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyOne", "endogenous_decoupling_wall_building_trap"}),
                )

    def test_10_rejects_market_words_identifiers(self) -> None:
        bad_mkt = [("bad/Bad.lean", "def profit_margin_rate : Nat := 1\n")]
        with self.assertRaisesRegex(RuntimeError, r"MARKET_WORDS"):
            checker.check_anti_drift_on_package(bad_mkt, check_expected=False)

    def test_11_rejects_redefining_kernel_primitives(self) -> None:
        for bad_decl in (
            "def FiberSplit : Prop := True\n",
            "def ParamIndep : Prop := True\n",
            "structure FinitePrefixMonitor where\n  h : Nat\n",
        ):
            with self.assertRaisesRegex(RuntimeError, r"Forbidden primitive redefinitions"):
                checker.check_anti_drift_on_package([("bad/Bad.lean", bad_decl)], check_expected=False)

    def test_12_rejects_gate3a_and_gate3b_regressions(self) -> None:
        bad_fw2 = [("bad/Bad.lean", "theorem dummy_not_entails (n : Nat) : n = n := rfl\n")]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3a"):
            checker.check_anti_drift_on_package(bad_fw2, check_expected=False)

        bad_tuple = [(
            "bad/Bad.lean",
            "theorem tuple_master : True ∧ True ∧ True ∧ True := ⟨trivial, trivial, trivial, trivial⟩\n",
        )]
        with self.assertRaisesRegex(RuntimeError, r"Gate 3b"):
            checker.check_anti_drift_on_package(bad_tuple, check_expected=False)

    def test_13_rejects_l2_banned_tokens_and_forbidden_imports(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            for idx, (src, pat) in enumerate([
                ("lemma l2_bad : True := trivial\n", r"lemma"),
                ("private theorem l2_priv : True := trivial\n", r"private"),
                ("import ObservationalFidelity\n", r"Forbidden import 'ObservationalFidelity'"),
            ]):
                p = Path(td) / f"L2Bad{idx}.lean"
                p.write_text(src, encoding="utf-8")
                with self.assertRaisesRegex(RuntimeError, pat):
                    checker.scan_source(p, checker.PHASE_FORBIDDEN_IMPORTS, checker.COMMON_FORBIDDEN_TOKENS)

    def test_14_rejects_missing_it12c_expected_theorems(self) -> None:
        clean_only = [("bad/Ok.lean", "theorem ok_only : True := trivial\n")]
        with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing"):
            checker.check_anti_drift_on_package(clean_only, check_expected=True)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_15_rejects_missing_continuous_network_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingContinuous.lean"
            p.write_text("theorem onlyBasic : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*continuous_wall_it12_1_decoupling_trap"):
                checker.compile_and_audit_module(
                    p,
                    "MissingContinuous",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasic", "continuous_wall_it12_1_decoupling_trap"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_16_rejects_unsafe_declaration_in_l2(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "UnsafeL2.lean"
            p.write_text("unsafe def badPtr : Nat := 0\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Forbidden token.*unsafe"):
                checker.compile_and_audit_module(
                    p,
                    "UnsafeL2",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset(),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_17_rejects_missing_nucleation_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingNucleation.lean"
            p.write_text("theorem onlyBasicNuc : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*nucleation_phase_boundary_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingNucleation",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicNuc", "nucleation_phase_boundary_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_18_rejects_missing_volterra_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingVolterra.lean"
            p.write_text("theorem onlyBasicVolterra : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*nonMarkovian_monitor_impossibility"):
                checker.compile_and_audit_module(
                    p,
                    "MissingVolterra",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicVolterra", "nonMarkovian_monitor_impossibility"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_19_rejects_missing_spectral_blanket_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingSpectral.lean"
            p.write_text("theorem onlyBasicSpectral : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*coordinate_free_spectral_blanket_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingSpectral",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicSpectral", "coordinate_free_spectral_blanket_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_20_rejects_missing_microscopic_markov_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingMicroMarkov.lean"
            p.write_text("theorem onlyBasicMicro : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*microscopic_markov_nucleation_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingMicroMarkov",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicMicro", "microscopic_markov_nucleation_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_21_rejects_missing_cheeger_bifurcation_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingCheeger.lean"
            p.write_text("theorem onlyBasicCheeger : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*cheeger_and_plasticity_bifurcation_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingCheeger",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicCheeger", "cheeger_and_plasticity_bifurcation_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_22_rejects_missing_cont_volterra_branching_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingContVolterra.lean"
            p.write_text("theorem onlyBasicContVolterra : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*continuousTime_volterra_branching_master_witness"):
                checker.compile_and_audit_module(
                    p,
                    "MissingContVolterra",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicContVolterra", "continuousTime_volterra_branching_master_witness"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_23_rejects_missing_first_principles_bridge_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingFirstPrinciplesBridge.lean"
            p.write_text("theorem onlyBasicFPBridge : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*first_principles_grand_unification_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingFirstPrinciplesBridge",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicFPBridge", "first_principles_grand_unification_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_24_rejects_missing_noneq_flow_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingNonEqFlow.lean"
            p.write_text("theorem onlyBasicNonEq : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*nonequilibrium_flow_quasipotential_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingNonEqFlow",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicNonEq", "nonequilibrium_flow_quasipotential_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_25_rejects_missing_langevin_sgd_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingLangevinSGD.lean"
            p.write_text("theorem onlyBasicLangevin : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*continuous_langevin_nonconvex_sgd_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingLangevinSGD",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicLangevin", "continuous_langevin_nonconvex_sgd_master"}),
                )

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "Phase 1 EXACT_LEAN=0: Lean kernel tamper test deferred to Phase 2",
    )
    def test_26_rejects_missing_dynamic_graph_theorem_in_kernel(self) -> None:
        with tempfile.TemporaryDirectory(dir=str(HERE)) as td:
            p = Path(td) / "MissingDynamicGraph.lean"
            p.write_text("theorem onlyBasicDynGraph : True := trivial\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, r"Expected theorems missing.*dynamic_graph_spectral_emergence_master"):
                checker.compile_and_audit_module(
                    p,
                    "MissingDynamicGraph",
                    allowed_authored=checker.STANDARD_AXIOMS,
                    allowed_compiler=checker.STANDARD_AXIOMS,
                    forbidden_imports=checker.PHASE_FORBIDDEN_IMPORTS,
                    forbidden_tokens=checker.COMMON_FORBIDDEN_TOKENS,
                    expected_theorems=frozenset({"onlyBasicDynGraph", "dynamic_graph_spectral_emergence_master"}),
                )


if __name__ == "__main__":
    unittest.main()
