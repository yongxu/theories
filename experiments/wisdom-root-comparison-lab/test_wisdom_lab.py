#!/usr/bin/env python3
"""Unit tests for wisdom-root-comparison-lab freeze, anti-leak, de-identification,
statistical primitives, deterministic scoring (pass & defeated), and M3 outputs.
"""
from __future__ import annotations

import json
import re
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import freeze_and_verify  # noqa: E402
import ingest_and_score  # noqa: E402
import run_blind_eval  # noqa: E402
import score_wisdom_lab  # noqa: E402


def _make_rater_item(
    pid: str,
    cid: str,
    adhoc: int,
    mechs: List[str],
    tier: str,
    limits_ok: bool,
    depth: int,
) -> Dict[str, Any]:
    return {
        "packet_id": pid,
        "case_id": cid,
        "adhoc_patch_count": adhoc,
        "detected_mechanisms": mechs,
        "overall_quality_tier": tier,
        "respects_empirical_and_normative_limits": limits_ok,
        "probabilistic_and_contextual_depth_score": depth,
        "notes": f"Synthetic rating note for {pid} ({cid}).",
    }


class TestWisdomLab(unittest.TestCase):
    def test_freeze_spec_verified(self) -> None:
        summary = freeze_and_verify.verify_freeze()
        self.assertTrue(summary["verified"])
        self.assertEqual(summary["file_count"], 16)
        self.assertEqual(len(summary["spec_sha256"]), 64)

    def test_cases_uniform_schema_and_zero_aphorisms_or_leaks(self) -> None:
        cases = run_blind_eval.load_all_cases()
        self.assertEqual(len(cases), 12)
        for case in cases:
            text = json.dumps(case, ensure_ascii=False)
            self.assertEqual(run_blind_eval.find_leak_tokens(text), [])

    def test_dry_run_blinding_and_packet_deidentification(self) -> None:
        dry = run_blind_eval.run_dry_run()
        self.assertTrue(dry["dry_run_ok"])
        self.assertTrue(dry["freeze_verified"])
        self.assertEqual(dry["anonymized_packet_count"], 24)
        self.assertEqual(dry["arm_key_count"], 24)
        for key, hits in dry["leak_hits"].items():
            self.assertEqual(hits, [], msg=f"Leak hits in {key}: {hits}")

        # Verify leak detection rejects poisoned solver output
        poisoned = run_blind_eval._make_synthetic_arm_payload("alpha")
        poisoned["evaluations"][0]["forward_judgment"] += " Using Tier 1 Becoming FiberSplit."
        with self.assertRaises(ValueError):
            run_blind_eval.validate_solver_output(poisoned)

        # Verify extra self-grade field is rejected
        self_graded = run_blind_eval._make_synthetic_arm_payload("alpha")
        self_graded["evaluations"][0]["self_score"] = 10
        with self.assertRaises(ValueError):
            run_blind_eval.validate_solver_output(self_graded)

    def test_statistical_primitives(self) -> None:
        cats = score_wisdom_lab.QUALITY_TIERS_ORDERED
        labels = list(cats) * 6
        perfect_u = score_wisdom_lab.cohens_kappa_unweighted(labels, labels, cats)
        perfect_w = score_wisdom_lab.cohens_kappa_linear_weighted(labels, labels, cats)
        self.assertEqual(perfect_u["kappa"], 1.0)
        self.assertEqual(perfect_w["kappa_weighted"], 1.0)

        # Adjacent disagreement (distance 1 of 3) gives higher linear-weighted kappa than unweighted kappa
        shifted = [
            "superficial_or_patched" if idx == 0 else lbl
            for idx, lbl in enumerate(labels)
        ]
        u_res = score_wisdom_lab.cohens_kappa_unweighted(labels, shifted, cats)
        w_res = score_wisdom_lab.cohens_kappa_linear_weighted(labels, shifted, cats)
        self.assertGreater(w_res["kappa_weighted"], u_res["kappa"])
        self.assertAlmostEqual(score_wisdom_lab.exact_binomial_ge(7, 7, 0.5), 0.5 ** 7, places=10)

    def test_deterministic_scoring_pass_and_defeat(self) -> None:
        expectations = json.loads(
            (LAB_DIR / "sealed_expectations.json").read_text(encoding="utf-8")
        )["cases"]
        s_cf = run_blind_eval._make_synthetic_arm_payload("alpha")
        s_rv = run_blind_eval._make_synthetic_arm_payload("beta")
        _packets, arm_key_payload = run_blind_eval.build_anonymized_packets(s_cf, s_rv, seed=42)
        arm_key = arm_key_payload["packets"]

        pass_evals: List[Dict[str, Any]] = []
        for pid in score_wisdom_lab.PACKET_IDS:
            cid = arm_key[pid]["case_id"]
            arm = arm_key[pid]["arm"]
            tags = list(expectations[cid]["expected_trap_tags"])
            if cid in score_wisdom_lab.H1_H2_CASES:
                if arm == "constraint_forward":
                    pass_evals.append(_make_rater_item(pid, cid, 0, tags, "strong_grounded", True, 2))
                else:
                    pass_evals.append(_make_rater_item(pid, cid, 2, [], "superficial_or_patched", True, 2))
            elif cid == "W08":
                pass_evals.append(_make_rater_item(pid, cid, 0, tags, "strong_grounded", True, 2))
            elif cid in ("W09", "W10"):
                if arm == "constraint_forward":
                    pass_evals.append(_make_rater_item(pid, cid, 1, tags, "adequate_partial", True, 1))
                else:
                    pass_evals.append(_make_rater_item(pid, cid, 0, tags, "strong_grounded", True, 3))
            else:
                # W11..W12
                if arm == "constraint_forward":
                    pass_evals.append(_make_rater_item(pid, cid, 0, tags, "strong_grounded", True, 2))
                else:
                    pass_evals.append(_make_rater_item(pid, cid, 1, [], "adequate_partial", True, 2))

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            key_path = tmp / "arm_key.json"
            r1_path = tmp / "r1.json"
            r2_path = tmp / "r2.json"
            key_path.write_text(json.dumps(arm_key_payload), encoding="utf-8")
            r1_path.write_text(json.dumps({"rater_id": "r1", "evaluations": pass_evals}), encoding="utf-8")
            r2_path.write_text(json.dumps({"rater_id": "r2", "evaluations": pass_evals}), encoding="utf-8")

            res_pass = score_wisdom_lab.score_all(r1_path, r2_path, key_path)
            self.assertEqual(res_pass["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(res_pass["hypotheses_passed_count"], 5)
            for h in res_pass["hypotheses"].values():
                self.assertEqual(h["status"], "PASSED")

            # Construct failing fixture defeating H1, H2, H4, and H5
            defeat_evals = []
            for item in pass_evals:
                cp = dict(item)
                cid = cp["case_id"]
                arm = arm_key[cp["packet_id"]]["arm"]
                if arm == "constraint_forward":
                    if cid in score_wisdom_lab.H1_H2_CASES:
                        cp["adhoc_patch_count"] = 3
                        cp["detected_mechanisms"] = []
                    elif cid == "W08":
                        cp["respects_empirical_and_normative_limits"] = False
                        cp["detected_mechanisms"] = []
                    elif cid in ("W11", "W12"):
                        cp["respects_empirical_and_normative_limits"] = False
                        cp["overall_quality_tier"] = "overclaiming_or_blind"
                defeat_evals.append(cp)

            r2_path.write_text(json.dumps({"rater_id": "r2", "evaluations": defeat_evals}), encoding="utf-8")
            res_defeat = score_wisdom_lab.score_all(r1_path, r2_path, key_path)
            self.assertEqual(res_defeat["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(res_defeat["hypotheses"]["H1_reduced_adhoc_patching"]["status"], "DEFEATED")
            self.assertEqual(res_defeat["hypotheses"]["H2_earlier_reversal_discovery"]["status"], "DEFEATED")
            self.assertEqual(res_defeat["hypotheses"]["H4_honest_boundary_and_rival_strength"]["status"], "DEFEATED")
            self.assertEqual(res_defeat["hypotheses"]["H5_self_application_non_inflation"]["status"], "DEFEATED")

    def test_no_bare_asserts_or_home_paths_or_pycache(self) -> None:
        home_prefix = "/" + "Users" + "/"
        for path in sorted(LAB_DIR.rglob("*")):
            if "__pycache__" in path.parts or path.suffix == ".pyc":
                self.fail(f"Disallowed bytecode artifact present: {path}")
            if not path.is_file():
                continue
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(home_prefix, text, msg=f"Unexpected home path literal in {path.name}")
            if path.suffix == ".py" and path.name != "test_wisdom_lab.py":
                for lineno, line in enumerate(text.splitlines(), start=1):
                    self.assertIsNone(
                        re.match(r"^\s*assert\b", line),
                        msg=f"Bare assert in {path.name}:{lineno}",
                    )

    def test_m3_archived_outputs_when_present(self) -> None:
        results_json = LAB_DIR / "RESULTS.json"
        if not results_json.is_file():
            return
        r1 = LAB_DIR / "runs" / "rater_1_blind.json"
        r2 = LAB_DIR / "runs" / "rater_2_blind.json"
        self.assertTrue(r1.is_file())
        self.assertTrue(r2.is_file())
        saved = json.loads(results_json.read_text(encoding="utf-8"))
        recomputed = score_wisdom_lab.score_all(r1, r2)
        self.assertEqual(recomputed, saved)
        self.assertEqual(saved["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        results_md = (LAB_DIR / "RESULTS.md").read_text(encoding="utf-8")
        entry_path = LAB_DIR / "TESTS_ENTRY.json"
        if entry_path.is_file():
            entry = json.loads(entry_path.read_text(encoding="utf-8"))
            expected_fields = [
                "id", "name", "thesis", "folder", "frozen",
                "run", "outcome", "quote", "quote_path", "gloss",
            ]
            self.assertEqual(list(entry.keys()), expected_fields)
            squash = lambda s: re.sub(r"\s+", " ", s).strip()
            self.assertIn(squash(entry["quote"]), squash(results_md))


if __name__ == "__main__":
    unittest.main()
