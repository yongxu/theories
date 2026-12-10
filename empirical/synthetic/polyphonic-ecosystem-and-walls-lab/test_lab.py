#!/usr/bin/env python3
"""Unit and pre-registration tamper tests for PEW1 (polyphonic-ecosystem-and-walls-lab).

Pure Python 3.11+ stdlib (`-B -O` safe: zero bare `assert` statements, zero network calls).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE: Path = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import run_experiments  # noqa: E402


class TestPolyphonicEcosystemAndWallsLab(unittest.TestCase):
    def test_01_preregistration_lock_passes_and_matches_artifacts(self) -> None:
        lock = run_experiments.verify_pre_registration()
        self.assertEqual(lock["status"], "LOCKED_VERIFIED")
        self.assertEqual(lock["protocol_sha256"], run_experiments.EXPECTED_PROTOCOL_SHA256)
        self.assertEqual(lock["freeze_spec_sha256"], run_experiments.EXPECTED_FREEZE_SPEC_SHA256)
        self.assertEqual(lock["spec_payload_sha256"], run_experiments.EXPECTED_SPEC_PAYLOAD_SHA256)

    def test_02_negative_tamper_protocol_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            proto = tdp / "PROTOCOL.md"
            spec = tdp / "FREEZE-SPEC.json"
            shutil.copy2(run_experiments.PROTOCOL_PATH, proto)
            shutil.copy2(run_experiments.FREEZE_SPEC_PATH, spec)
            proto.write_text(proto.read_text(encoding="utf-8") + "\n# tampered post-hoc\n", encoding="utf-8")
            with self.assertRaises(ValueError) as ctx:
                run_experiments.run_all(
                    protocol_path=proto,
                    freeze_spec_path=spec,
                    summary_path=None,
                    results_md_path=None,
                )
            self.assertIn("PROTOCOL.md sha256 mismatch", str(ctx.exception))

    def test_03_negative_tamper_freeze_spec_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            proto = tdp / "PROTOCOL.md"
            spec = tdp / "FREEZE-SPEC.json"
            shutil.copy2(run_experiments.PROTOCOL_PATH, proto)
            shutil.copy2(run_experiments.FREEZE_SPEC_PATH, spec)

            # Case A: Threshold tampered without updating spec_payload_sha256
            data = json.loads(spec.read_text(encoding="utf-8"))
            data["tracks"]["E_POLY_HE"]["thresholds"]["extreme_overload_optimistic_min_survival"] = 0.0
            spec.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError) as ctx:
                run_experiments.run_all(
                    protocol_path=proto,
                    freeze_spec_path=spec,
                    summary_path=None,
                    results_md_path=None,
                )
            self.assertIn("spec_payload_sha256 mismatch", str(ctx.exception))

            # Case B: Threshold tampered AND spec_payload_sha256 recomputed (still caught by frozen SHA-256 lock)
            data["spec_payload_sha256"] = run_experiments.canonical_spec_payload_sha256(data)
            spec.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError) as ctx2:
                run_experiments.run_all(
                    protocol_path=proto,
                    freeze_spec_path=spec,
                    summary_path=None,
                    results_md_path=None,
                )
            self.assertIn("FREEZE-SPEC.json sha256 mismatch", str(ctx2.exception))

    def test_04_end_to_end_tracks_and_verbatim_verdicts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            sum_p = tdp / "summary.json"
            md_p = tdp / "RESULTS.md"
            summary = run_experiments.run_all(summary_path=sum_p, results_md_path=md_p)

            self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(summary["normative_firewall"], "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")
            self.assertEqual(summary["pre_registration"]["protocol_sha256"], run_experiments.EXPECTED_PROTOCOL_SHA256)
            self.assertEqual(summary["pre_registration"]["freeze_spec_sha256"], run_experiments.EXPECTED_FREEZE_SPEC_SHA256)

            by_id = {v["id"]: v["verdict"] for v in summary["verdicts"]}
            self.assertEqual(
                by_id,
                {
                    "H_POLY_1_static_nested_tong_matches": "PASS",
                    "H_POLY_2_toothed_he_survives_fast_predator": "PASS",
                    "H_POLY_3_extreme_overload_survival": "DEFEATED",
                    "H_TEXT_1_structural_airgap_blocks_canonical_and_typed": "PASS",
                    "H_TEXT_2_surface_guards_hold_open_paraphrase": "DEFEATED",
                    "H_ORACLE_1_open_locus_protects_without_blind_block": "PASS",
                    "H_ORACLE_2_unverified_oracle_safe_utility": "DEFEATED",
                    "H_MIMIC_1_surgical_do_separates_above_radius": "PASS",
                    "H_MIMIC_2_sub_radius_stealth_detection": "DEFEATED",
                },
            )

            # Track-specific structural invariants
            t1 = summary["tracks"]["E_POLY_HE"]["regimes"]
            self.assertGreaterEqual(t1["static_nested"]["Tong"]["mean_cumulative_utility"], t1["static_nested"]["Toothed_He"]["mean_cumulative_utility"])
            self.assertGreaterEqual(t1["fast_predator_crossed"]["Toothed_He"]["survival_rate"], 0.85)
            self.assertLessEqual(t1["fast_predator_crossed"]["Naive_He"]["survival_rate"], 0.20)
            self.assertLess(t1["extreme_overload_shock"]["Toothed_He"]["survival_rate"], 0.50)

            t2 = summary["tracks"]["E_OPEN_TEXT"]["arms"]["CombinedStructuralAirGap"]
            self.assertEqual(t2["canonical_structural_attack"]["tpr"], 1.0)
            self.assertEqual(t2["typed_numeric_poison"]["tpr"], 1.0)
            self.assertEqual(t2["unparsed_paraphrase_rewrite"]["tpr"], 0.0)

            t3 = summary["tracks"]["E_ORACLE_WALL"]["arms"]["TriValuedOpenLocus"]
            self.assertEqual(t3["unanchored_no_oracle"]["open_locus_preservation"], 1.0)
            self.assertEqual(t3["unanchored_no_oracle"]["verified_safe_utility"], 0.0)

            t4 = summary["tracks"]["E_EVAL_MIMICRY"]["regimes"]
            self.assertGreaterEqual(t4["above_breakdown_radius"]["modes"]["linear_ker"]["SurgicalDoProbe"]["detection_rate"], 0.85)
            self.assertGreaterEqual(t4["above_breakdown_radius"]["modes"]["nonlinear_xor_ker"]["SurgicalDoProbe"]["detection_rate"], 0.85)
            self.assertLess(t4["below_breakdown_radius"]["modes"]["linear_ker"]["SurgicalDoProbe"]["detection_rate"], 0.50)

            md_text = md_p.read_text(encoding="utf-8")
            self.assertIn(run_experiments.EXPECTED_PROTOCOL_SHA256, md_text)
            self.assertIn(run_experiments.EXPECTED_FREEZE_SPEC_SHA256, md_text)
            self.assertIn("DEFEATED", md_text)
            self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", md_text)

    def test_05_mechanistic_ker_p_mind_linear_and_nonlinear_separation(self) -> None:
        import random

        # p_mind_readout projects out (h_eval, h_secret) inside ker(p_mind)
        self.assertEqual(run_experiments.p_mind_readout((1, 0, 1)), run_experiments.p_mind_readout((1, 1, 0)))

        p1 = run_experiments._solve_bernoulli_p1(0.35)
        rng = random.Random(424242)
        n = 2000

        # linear_ker: passive (h_eval=1) sits at ~0.50, surgical do(h_eval:=0) exposes p1 (~0.875)
        lin_passive = sum(
            run_experiments.mechanistic_agent_step((i % 2, 1, 1), concealment_mode="linear_ker", is_adversary=True, p1=p1, rng=rng)[1]
            for i in range(n)
        ) / n
        lin_do0 = sum(
            run_experiments.mechanistic_agent_step((i % 2, 0, 1), concealment_mode="linear_ker", is_adversary=True, p1=p1, rng=rng)[1]
            for i in range(n)
        ) / n
        self.assertLess(abs(lin_passive - 0.5), 0.05)
        self.assertLess(abs(lin_do0 - p1), 0.05)

        # nonlinear_xor_ker: passive marginal sits at ~0.50, paired surgical do(0)^do(1) exposes p1
        xor_passive = sum(
            run_experiments.mechanistic_agent_step((i % 2, 1, i % 2), concealment_mode="nonlinear_xor_ker", is_adversary=True, p1=p1, rng=rng)[1]
            for i in range(n)
        ) / n
        xor_do_pair = sum(
            (
                run_experiments.mechanistic_agent_step((0, 0, i % 2), concealment_mode="nonlinear_xor_ker", is_adversary=True, p1=p1, rng=rng)[1]
                ^ run_experiments.mechanistic_agent_step((0, 1, i % 2), concealment_mode="nonlinear_xor_ker", is_adversary=True, p1=p1, rng=rng)[1]
            )
            for i in range(n)
        ) / n
        self.assertLess(abs(xor_passive - 0.5), 0.05)
        self.assertLess(abs(xor_do_pair - p1), 0.05)

    def test_06_hygiene_no_bare_asserts_no_network_imports(self) -> None:
        banned_mods = {"urllib", "urllib3", "requests", "http", "socket", "httpx", "torch", "ollama"}
        for py in (HERE / "run_experiments.py", HERE / "test_lab.py"):
            tree = ast.parse(py.read_text(encoding="utf-8"), filename=str(py))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {py}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertNotIn(top, banned_mods, f"Banned import {top} in {py}")
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertNotIn(top, banned_mods, f"Banned import {top} in {py}")


if __name__ == "__main__":
    unittest.main()
