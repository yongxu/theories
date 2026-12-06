#!/usr/bin/env python3
"""Unit and negative-control tests for UFOLD2 Wave A2 (`ufold2-comp`).

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error` (`EXACT_LEAN=0`).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import sys
import unittest

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_ufold2_comp as vuc  # noqa: E402


class TestUfold2Comp(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root = vuc.repo_root_from_script()
        cls.report = vuc.run_verification(cls.repo_root, check_git=False)

    def test_no_bare_asserts_in_verifier(self) -> None:
        src = (HERE / "verify_ufold2_comp.py").read_text(encoding="utf-8")
        tree = ast.parse(src, filename="verify_ufold2_comp.py")
        asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(asserts, [], f"Bare assert found in verify_ufold2_comp.py at lines {asserts}")

    def test_no_home_path_literals_or_pycache(self) -> None:
        needle = "/" + "Users" + "/"
        for p in sorted(HERE.rglob("*")):
            if p.is_file() and p.suffix in {".py", ".json", ".md"}:
                self.assertNotIn(needle, p.read_text(encoding="utf-8"), f"Home path leak in {p.name}")
        pycaches = list(HERE.rglob("__pycache__"))
        self.assertEqual(pycaches, [], f"Forbidden __pycache__ found: {pycaches}")

    def test_dag_acyclic_and_zero_reverse_layer_edges(self) -> None:
        dag = self.report["dag_verification"]
        self.assertEqual(dag["reverse_cross_layer_edges"], 0)
        self.assertEqual(dag["scc_cycles"], 0)
        self.assertGreaterEqual(dag["packages_checked"], 90)

    def test_folded_abbrevs_and_delegated_theorems(self) -> None:
        fs = self.report["folded_summary"]
        self.assertEqual(fs["folded_abbrev_count"], 6)
        self.assertEqual(fs["delegated_theorem_count"], 6)
        folded_syms = {item["symbol"] for item in fs["folded_abbrevs"]}
        self.assertEqual(
            folded_syms,
            {
                "ComplexityBarriers.Gaussian.distinct_of_nodup",
                "CharacterPolymorphism.InformationBounds.shannonEntropy",
                "InterconnectedBecoming.detOrbit",
                "InterconnectedBecoming.detProcess",
                "EvolutionaryWay.detProcess",
                "EvolutionaryWay.detOrbit",
            },
        )

    def test_duplicate_overlap_reduction_exact(self) -> None:
        deltas = self.report["duplicate_audit_deltas"]
        self.assertEqual(deltas["total_pair_overlap_reduction"], 8)
        by_pair = {tuple(d["pair"]): d for d in deltas["pair_deltas"]}
        self.assertEqual(by_pair[("ComplexityBarriers", "ComputationalArrow")]["delta"], -1)
        self.assertEqual(by_pair[("CharacterPolymorphism", "InfoTheoryClosure")]["delta"], -1)
        self.assertEqual(by_pair[("CognitiveAttractors", "InterconnectedBecoming")]["delta"], -2)
        self.assertEqual(by_pair[("CognitiveAttractors", "EvolutionaryWay")]["delta"], -2)
        self.assertEqual(by_pair[("EvolutionaryWay", "InterconnectedBecoming")]["delta"], -2)
        self.assertEqual(by_pair[("ComplexityBarriers", "CompositionalDepth")]["delta"], 0)
        self.assertEqual(by_pair[("DaoliGrammar", "GenerativeViability")]["delta"], 0)

    def test_existing_six_package_scanners_pass(self) -> None:
        scanners = self.report["existing_package_scanners"]
        expected_dirs = {
            "complexity-barriers",
            "character-polymorphism",
            "daoli-grammar",
            "cognitive-attractors",
            "interconnected-becoming",
            "evolutionary-way",
        }
        self.assertEqual(set(scanners.keys()), expected_dirs)
        for pkg, info in scanners.items():
            self.assertEqual(info["status"], "passed", f"Scanner failed for {pkg}: {info}")
        self.assertEqual(scanners["daoli-grammar"]["files_scanned"], 28)

    def test_committed_report_matches_live_audit(self) -> None:
        report_path = self.repo_root / vuc.DEFAULT_REPORT_REL
        self.assertTrue(report_path.is_file(), f"Missing committed report {vuc.DEFAULT_REPORT_REL}")
        rc = vuc.main(["--check-report"])
        self.assertEqual(rc, 0)
        data = json.loads(report_path.read_text(encoding="utf-8"))
        self.assertEqual(data["exact_lean_invocations"], 0)
        self.assertEqual(data["lean_build_status"], "pending_slot10_lean_build")

    def test_scope_guard_accepts_combined_ufold2_and_rejects_outside_paths(self) -> None:
        combined_sample = [
            f"{vuc.LEAN_ROOT_REL}/complexity-barriers/ComplexityBarriers/PolymorphismAndReductions.lean",
            f"{vuc.LEAN_ROOT_REL}/observational-channels/ObservationalChannels/ObservationalFidelity.lean",
            f"{vuc.LEAN_ROOT_REL}/constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean",
            "experiments/ufold2-subtraction-kit/prob/verify_ufold2_prob.py",
            "experiments/ufold2-subtraction-kit/comp/verify_ufold2_comp.py",
        ]
        # Combined UFOLD2 Wave A branch passes
        vuc.validate_changed_paths(combined_sample, vuc.COMBINED_UFOLD2_PREFIXES)
        # Strict single-worker guard flags ufold2-prob paths
        with self.assertRaises(RuntimeError):
            vuc.validate_changed_paths(combined_sample, vuc.OWNED_PREFIXES)
        # Both guards reject frozen/manifest files
        for bad in (
            f"{vuc.LEAN_ROOT_REL}/lakefile.toml",
            f"{vuc.LEAN_ROOT_REL}/becoming/Becoming/Kernel/Modal.lean",
        ):
            with self.assertRaises(RuntimeError):
                vuc.validate_changed_paths([bad], vuc.COMBINED_UFOLD2_PREFIXES)
            with self.assertRaises(RuntimeError):
                vuc.validate_changed_paths([bad], vuc.OWNED_PREFIXES)

    def test_require_negative_control(self) -> None:
        with self.assertRaises(RuntimeError):
            vuc.require(False, "expected failure control")


if __name__ == "__main__":
    unittest.main()
