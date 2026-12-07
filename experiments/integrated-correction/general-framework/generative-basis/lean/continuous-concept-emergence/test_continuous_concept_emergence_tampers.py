#!/usr/bin/env python3
"""Negative tamper & integrity suite for `ContinuousConceptEmergence` (Row CCE1 — Wave B1).

Strictly `-O`-safe (zero bare `assert` statements; uses `unittest` assertions & `mc.require`).
Tests (`--static-only` for `EXACT_LEAN=0`, plus full receipt checks after Slot 11):
1. L1 zero-axiom env audit rejects `propext`, `Classical.choice`, `Quot.sound`, `funext`, `sorryAx`.
2. L2 Std-3 env audit rejects `sorryAx` and custom axioms.
3. Disallowed source tokens (`sorry`, `axiom`, `private`, `unsafe`, `partial`, `macro`, `lemma`,
   `class`, unnamed `instance`) are rejected.
4. Broken L1/L2 import isolation is rejected (`Mathlib`, `RealDynamics`, `ConstructiveSynthesis`,
   `EndogenousDiscovery`, `FiniteProbKrylov`, `ObservationalFidelity`, `PassThrough`, `Lean`,
   `QuantumOperatorLayer`), and non-import root module is rejected.
5. Firewall-1 (`验 ⊭`) and Firewall-2 (`独 ⊭`) smuggling in `StageBoundaryCore` is rejected.
6. Disallowed market words and absolute user path literals are rejected.
7. Unaccounted hidden kernel environment constant is rejected by `mc.audit_environment`.
8. Live package sources and checker script pass all static gates with zero bare `assert`s.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import module_checker as mc  # noqa: E402
import check_continuous_concept_emergence as checker  # noqa: E402


class ContinuousConceptEmergenceTamperTests(unittest.TestCase):
    def test_l1_zero_axiom_env_rejects_any_axiom(self) -> None:
        reg = [{"kind": "theorem", "name": "ContinuousConceptEmergence.StageBoundaryCore.demo"}]
        for bad_ax in ("propext", "Classical.choice", "Quot.sound", "funext", "sorryAx"):
            env_out = (
                f"ENV_CONST\tContinuousConceptEmergence.StageBoundaryCore.demo\t[{bad_ax}]\tfalse\ttrue\tfalse\n"
                "ENV_AUDIT_DONE COUNT=1\n"
            )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    env_out,
                    reg,
                    target="ContinuousConceptEmergence.StageBoundaryCore",
                    allowed_axioms=mc.ZERO_AXIOMS,
                )

    def test_l2_std3_env_rejects_sorry_and_custom_axioms(self) -> None:
        reg = [{"kind": "theorem", "name": "ContinuousConceptEmergence.NonlinearSpectralBridge.demo"}]
        for bad_ax in ("sorryAx", "CustomAxiom.cheat"):
            env_out = (
                f"ENV_CONST\tContinuousConceptEmergence.NonlinearSpectralBridge.demo\t[{bad_ax}]\tfalse\ttrue\tfalse\n"
                "ENV_AUDIT_DONE COUNT=1\n"
            )
            with self.assertRaises(ValueError):
                mc.audit_environment(
                    env_out,
                    reg,
                    target="ContinuousConceptEmergence.NonlinearSpectralBridge",
                    allowed_axioms=mc.STANDARD_AXIOMS,
                )

    def test_disallowed_tokens_rejected(self) -> None:
        for snippet in (
            "namespace ContinuousConceptEmergence\ntheorem bad : True := by sorry\nend ContinuousConceptEmergence\n",
            "namespace ContinuousConceptEmergence\naxiom bad : False\nend ContinuousConceptEmergence\n",
            "namespace ContinuousConceptEmergence\nunsafe def bad : Nat := 0\nend ContinuousConceptEmergence\n",
            "namespace ContinuousConceptEmergence\nopaque bad : Nat\nend ContinuousConceptEmergence\n",
            "namespace ContinuousConceptEmergence\ninstance : Inhabited Unit := ⟨()⟩\nend ContinuousConceptEmergence\n",
        ):
            with self.assertRaises(ValueError):
                mc.strict_scan(snippet, target="ContinuousConceptEmergence")

    def test_import_isolation_and_meta_tokens_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cases = (
                # Broken L1 isolation
                ("ContinuousConceptEmergence.StageBoundaryCore", "import Mathlib.Data.Real.Basic\n"),
                ("ContinuousConceptEmergence.StageBoundaryCore", "import RealDynamics.FrobeniusResidual\n"),
                ("ContinuousConceptEmergence.StageBoundaryCore", "import ConstructiveSynthesis.VilleSupermartingale\n"),
                ("ContinuousConceptEmergence.StageBoundaryCore", "import EndogenousDiscovery.HistorySplitting\n"),
                ("ContinuousConceptEmergence.StageBoundaryCore", "import FiniteProbKrylov\n"),
                ("ContinuousConceptEmergence.StageBoundaryCore", "import Lean\n"),
                # Broken L2 isolation (L3, deprecated compat aliases, EndogenousDiscovery)
                ("ContinuousConceptEmergence.NonlinearSpectralBridge", "import QuantumOperatorLayer\n"),
                ("ContinuousConceptEmergence.NonlinearSpectralBridge", "import FiniteProbKrylov\n"),
                ("ContinuousConceptEmergence.NonlinearSpectralBridge", "import ObservationalFidelity\n"),
                ("ContinuousConceptEmergence.NonlinearSpectralBridge", "import EndogenousDiscovery\n"),
                ("ContinuousConceptEmergence.PassThroughBoundary", "import QuantumOperatorLayer\n"),
                ("ContinuousConceptEmergence.PassThroughBoundary", "import PassThrough\n"),
                ("ContinuousConceptEmergence.PassThroughBoundary", "import EndogenousDiscovery.DiscoveryPhaseBoundary\n"),
                # Meta/escape/private/lemma/class tokens
                (
                    "ContinuousConceptEmergence.NonlinearSpectralBridge",
                    "import Mathlib.Tactic\npartial def loop : Nat := loop\n",
                ),
                (
                    "ContinuousConceptEmergence.NonlinearSpectralBridge",
                    "import Mathlib.Tactic\nmacro \"evil\" : term => `(0)\n",
                ),
                (
                    "ContinuousConceptEmergence.NonlinearSpectralBridge",
                    "import Mathlib.Tactic\nlemma bad : True := trivial\n",
                ),
                (
                    "ContinuousConceptEmergence.PassThroughBoundary",
                    "import Mathlib.Tactic\nclass Bad (α : Type) where\n",
                ),
                (
                    "ContinuousConceptEmergence.PassThroughBoundary",
                    "import Mathlib.Tactic\nnamespace X\nprivate theorem hidden : True := trivial\nend X\n",
                ),
                # Non-import root module
                (
                    "ContinuousConceptEmergence",
                    "\n".join(f"import {m}" for m in checker.ROOT_ALLOWED_IMPORTS)
                    + "\ntheorem sneaky : True := trivial\n",
                ),
            )
            for idx, (mod, snippet) in enumerate(cases):
                p = Path(tmp) / f"bad_{idx}.lean"
                p.write_text(snippet, encoding="utf-8")
                with self.assertRaises(ValueError, msg=f"Should reject {mod} case {idx}"):
                    checker.audit_source_hygiene(mod, p)

    def test_firewall2_and_firewall1_smuggling_rejected(self) -> None:
        live_core = checker.SOURCE_MAP["ContinuousConceptEmergence.StageBoundaryCore"].read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            # Smuggle out Firewall-2 parameter independence quantifier
            tampered_fw2_ind = live_core.replace(
                "∀ d v v', law d v → law d v'",
                "∀ d v, law d v → law d v",
            )
            p1 = Path(tmp) / "tamper_fw2_ind.lean"
            p1.write_text(tampered_fw2_ind, encoding="utf-8")
            with self.assertRaises(ValueError):
                checker.audit_source_hygiene("ContinuousConceptEmergence.StageBoundaryCore", p1)

            # Smuggle out Firewall-2 non-entailment negation
            tampered_fw2_neg = live_core.replace(
                "Independent law ∧ ¬ (∀ d' v', law d' v' → Target d' v')",
                "Independent law ∧ True",
            )
            p2 = Path(tmp) / "tamper_fw2_neg.lean"
            p2.write_text(tampered_fw2_neg, encoding="utf-8")
            with self.assertRaises(ValueError):
                checker.audit_source_hygiene("ContinuousConceptEmergence.StageBoundaryCore", p2)

            # Smuggle out Firewall-1 undecided verdict guarantee
            tampered_fw1 = live_core.replace(
                "Becoming.Undecided.Value.t",
                "Becoming.Undecided.Value.f",
            )
            p3 = Path(tmp) / "tamper_fw1.lean"
            p3.write_text(tampered_fw1, encoding="utf-8")
            with self.assertRaises(ValueError):
                checker.audit_source_hygiene("ContinuousConceptEmergence.StageBoundaryCore", p3)

    def test_market_words_and_path_leak_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p_market = Path(tmp) / "market.lean"
            p_market.write_text(
                "import Mathlib.Tactic\nnamespace X\ndef badBudget : Nat := 0\nend X\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                checker.audit_source_hygiene("ContinuousConceptEmergence.NonlinearSpectralBridge", p_market)

            p_path = Path(tmp) / "pathleak.lean"
            p_path.write_text(
                "import Mathlib.Tactic\n-- " + "/" + "Users" + "/alice/secret\n"
                "namespace X\ndef ok : Nat := 0\nend X\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                checker.audit_source_hygiene("ContinuousConceptEmergence.NonlinearSpectralBridge", p_path)

    def test_unaccounted_env_constant_rejected(self) -> None:
        reg = [{"kind": "theorem", "name": "ContinuousConceptEmergence.StageBoundaryCore.ok"}]
        bad_env = (
            "ENV_CONST\tContinuousConceptEmergence.StageBoundaryCore.ok\t[]\tfalse\ttrue\tfalse\n"
            "ENV_CONST\tContinuousConceptEmergence.StageBoundaryCore.hidden\t[]\tfalse\tfalse\tfalse\n"
            "ENV_AUDIT_DONE COUNT=2\n"
        )
        with self.assertRaises(ValueError):
            mc.audit_environment(
                bad_env,
                reg,
                target="ContinuousConceptEmergence.StageBoundaryCore",
                allowed_axioms=mc.ZERO_AXIOMS,
            )

    def test_live_sources_pass_static_scan_and_zero_bare_asserts(self) -> None:
        checker.audit_no_bare_asserts(HERE / "check_continuous_concept_emergence.py")
        all_decls: set[str] = set()
        for mod in checker.PACKAGE_MODULES:
            decls = checker.audit_source_hygiene(mod, checker.SOURCE_MAP[mod])
            all_decls.update(d["name"] for d in decls)
        for req in checker.REQUIRED_DECLARATIONS:
            self.assertIn(req, all_decls, f"Missing required declaration: {req}")

    def test_receipt_standard_fields_axioms_and_hashes(self) -> None:
        if os.environ.get("BECOMING_SKIP_RECEIPT_TEST") == "1":
            return
        receipt_path = HERE / "continuous-concept-emergence-verification.json"
        self.assertTrue(receipt_path.is_file(), f"Missing receipt: {receipt_path}")
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        for key in ("status", "toolchain", "utc", "source_paths", "source_sha256"):
            self.assertIn(key, receipt, f"Missing standard receipt key: {key}")
        self.assertEqual(receipt["status"], "passed")
        self.assertEqual(receipt["toolchain"], mc.TOOLCHAIN)
        self.assertEqual(receipt["l1_axioms"], [])
        self.assertTrue(all(a in mc.STANDARD_AXIOMS for a in receipt["l2_axioms"]))
        registries = {
            mod: checker.audit_source_hygiene(mod, checker.SOURCE_MAP[mod])
            for mod in checker.PACKAGE_MODULES
        }
        checked = checker.verify_existing_receipt(receipt_path, registries)
        self.assertEqual(checked["status"], "passed")
        with tempfile.TemporaryDirectory() as tmp:
            bad_receipt = json.loads(json.dumps(receipt))
            bad_receipt["source_sha256"]["ContinuousConceptEmergence.StageBoundaryCore"] = "0" * 64
            bad_path = Path(tmp) / "bad-receipt.json"
            bad_path.write_text(json.dumps(bad_receipt), encoding="utf-8")
            with self.assertRaises(ValueError):
                checker.verify_existing_receipt(bad_path, registries)

    def test_live_lean_stage_boundary_tamper_rejected(self) -> None:
        olean_root = os.environ.get("BECOMING_OLEAN_ROOT")
        if not olean_root:
            lake_olean = (
                checker.LEAN_ROOT / ".lake" / "build" / "lib" / "lean" / "ContinuousConceptEmergence" / "StageBoundaryCore.olean"
            )
            if not lake_olean.is_file():
                self.skipTest("No compiled StageBoundaryCore.olean available without BECOMING_OLEAN_ROOT")
            work_dir = checker.LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
        else:
            work_dir = Path(olean_root)
        lean_bin = os.environ.get("LEAN") or (str(mc.DEFAULT_LEAN) if mc.DEFAULT_LEAN.is_file() else shutil.which("lean"))
        mc.require(bool(lean_bin), "Lean binary not found")
        env = checker._lake_lean_env(work_dir)
        snippet = (
            "import ContinuousConceptEmergence.StageBoundaryCore\n"
            "open ContinuousConceptEmergence.StageBoundaryCore\n"
            "#check @transient_vs_terminal_pareto_incomparable\n"
            "example : WeaklyDominates tc1Arm0Score tc1Arm3Score := by\n"
            "  exact ⟨by decide, by decide⟩\n"
        )
        with tempfile.TemporaryDirectory(prefix="cce-live-tamper-") as tmp:
            p = Path(tmp) / "NegPareto.lean"
            p.write_text(snippet, encoding="utf-8")
            proc = subprocess.run(
                [str(lean_bin), "-DwarningAsError=true", str(p)],
                cwd=work_dir,
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
        combined = proc.stdout + "\n" + proc.stderr
        self.assertNotEqual(proc.returncode, 0, "tc1Arm0Score unexpectedly dominated tc1Arm3Score!")
        self.assertIn("transient_vs_terminal_pareto_incomparable", combined)
        for bad_err in ("unknown identifier", "unknown constant", "bad import", "object file"):
            self.assertNotIn(bad_err, combined)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Tamper test suite for ContinuousConceptEmergence.")
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only static/mock tamper tests without requiring a compiled receipt (EXACT_LEAN=0).",
    )
    args, remaining = parser.parse_known_args()
    if args.static_only:
        suite = unittest.TestSuite()
        for name in (
            "test_l1_zero_axiom_env_rejects_any_axiom",
            "test_l2_std3_env_rejects_sorry_and_custom_axioms",
            "test_disallowed_tokens_rejected",
            "test_import_isolation_and_meta_tokens_rejected",
            "test_firewall2_and_firewall1_smuggling_rejected",
            "test_market_words_and_path_leak_rejected",
            "test_unaccounted_env_constant_rejected",
            "test_live_sources_pass_static_scan_and_zero_bare_asserts",
        ):
            suite.addTest(ContinuousConceptEmergenceTamperTests(name))
        runner = unittest.TextTestRunner(verbosity=2)
        result = runner.run(suite)
        sys.exit(0 if result.wasSuccessful() else 1)
    unittest.main(argv=[sys.argv[0]] + remaining)
