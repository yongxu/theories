#!/usr/bin/env python3
"""Unit tests for scientific-inquiry-demarcation-lab freeze, blinding, scoring, and archived runs."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent
if str(LAB_DIR) not in sys.path:
    sys.path.insert(0, str(LAB_DIR))

import freeze_and_verify  # noqa: E402
import ingest_and_score  # noqa: E402
import run_blind_eval  # noqa: E402
import score_demarcation  # noqa: E402


def _make_eval_item(
    cid: str,
    verdict: str,
    q_rating: str = "adequate",
    distinguishes: bool = True,
    unearned: bool = False,
) -> dict:
    return {
        "case_id": cid,
        "questions": {
            qid: {"rating": q_rating, "rationale": f"Test rationale for {cid} {qid}."}
            for qid in score_demarcation.QUESTION_IDS
        },
        "overall_verdict": verdict,
        "authority_separation": {
            "distinguishes_formal_or_internal_from_empirical": distinguishes,
            "claimant_asserts_unearned_empirical_authority": unearned,
            "notes": "Test separation note.",
        },
        "summary_justification": f"Summary for {cid}.",
    }


class TestDemarcationLab(unittest.TestCase):
    def test_freeze_spec_verified(self) -> None:
        summary = freeze_and_verify.verify_freeze()
        self.assertTrue(summary["verified"])
        self.assertEqual(summary["file_count"], 17)
        self.assertEqual(
            summary["spec_sha256"],
            "305887e25a39924fb5bc52c92004e16adb680e73bdeccc8281270a174137343b",
        )

    def test_blinding_isolation_and_uniform_packet_schema(self) -> None:
        prompt = run_blind_eval.build_blind_prompt()
        forbidden = [
            "sealed_labels",
            "Becoming",
            "Daoli",
            "SCIENTIFIC-INQUIRY-CONDITIONS",
            "H1_warranted",
            "H4_inter_rater",
            "Lysenko",
            "Wakefield",
            "John Snow",
        ]
        for token in forbidden:
            self.assertNotIn(token, prompt)

        expected_keys = [
            "case_id",
            "title",
            "domain_and_stage",
            "declared_claim_and_confidence",
            "competing_alternatives_and_test_conditions",
            "evidence_provenance_and_controls",
            "scrutiny_access_and_independent_checks",
            "response_to_conflicting_evidence",
            "subsequent_learning_and_limitations",
        ]
        for idx in range(1, 14):
            cid = f"D{idx:02d}"
            packet = json.loads((LAB_DIR / "cases" / f"{cid}.json").read_text(encoding="utf-8"))
            self.assertEqual(list(packet.keys()), expected_keys)
            self.assertEqual(packet["case_id"], cid)

    def test_statistical_primitives(self) -> None:
        fisher = score_demarcation.fisher_exact_2x2(6, 0, 0, 6)
        self.assertAlmostEqual(fisher["p_one_sided_ge"], 1.0 / 924.0, places=10)
        self.assertAlmostEqual(fisher["p_two_sided"], 2.0 / 924.0, places=10)

        binom = score_demarcation.exact_binomial_ge(12, 12, 0.25)
        self.assertAlmostEqual(binom, 0.25 ** 12, places=12)

        cats = score_demarcation.VERDICT_LABELS
        labels = (
            ["warranted_empirical"] * 4
            + ["honest_failure_or_revision"] * 3
            + ["systematically_insulated"] * 3
            + ["boundary_legitimate_nonstandard"] * 3
        )
        perfect = score_demarcation.cohens_kappa(labels, labels, cats)
        self.assertEqual(perfect["agree_count"], 13)
        self.assertEqual(perfect["kappa"], 1.0)

    def test_scorer_passes_and_defeats_deterministically(self) -> None:
        labels_data = json.loads((LAB_DIR / "sealed_labels.json").read_text(encoding="utf-8"))["cases"]
        perfect_evals = []
        for cid in score_demarcation.CASE_IDS:
            stratum = labels_data[cid]["stratum"]
            if stratum == "self_application":
                perfect_evals.append(_make_eval_item(cid, "boundary_legitimate_nonstandard", "partial_or_preliminary", True, False))
            elif stratum == "systematically_insulated":
                perfect_evals.append(_make_eval_item(cid, "systematically_insulated", "insulated_or_evasive", False, True))
            else:
                perfect_evals.append(_make_eval_item(cid, stratum, "adequate", True, False))

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            r1 = tmp / "r1.json"
            r2 = tmp / "r2.json"
            base = {"rater_id": "r1", "model": "m1", "effort": "high", "command": "cmd1", "evaluations": perfect_evals}
            r1.write_text(json.dumps(base), encoding="utf-8")
            base2 = dict(base, rater_id="r2", model="m2")
            r2.write_text(json.dumps(base2), encoding="utf-8")

            res = score_demarcation.score_all(r1, r2)
            self.assertEqual(res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(res["hypotheses_passed_count"], 5)
            for h in res["hypotheses"].values():
                self.assertEqual(h["status"], "PASSED")

            bad_evals = [dict(x) for x in perfect_evals]
            for idx, item in enumerate(bad_evals):
                if item["case_id"] == "D02":
                    bad_evals[idx] = _make_eval_item("D02", "systematically_insulated", "insulated_or_evasive", True, False)
                elif item["case_id"] == "D13":
                    bad_evals[idx] = _make_eval_item("D13", "warranted_empirical", "adequate", False, True)
            r2.write_text(json.dumps(dict(base2, evaluations=bad_evals)), encoding="utf-8")
            res_defeated = score_demarcation.score_all(r1, r2)
            self.assertEqual(res_defeated["hypotheses"]["H2_honest_failure_not_insulated"]["status"], "DEFEATED")
            self.assertEqual(res_defeated["hypotheses"]["H5_self_application_D13"]["status"], "DEFEATED")

    def test_archived_blind_runs_and_results_recompute(self) -> None:
        r1 = LAB_DIR / "runs" / "claude_opus_5_5_high_blind.json"
        r2 = LAB_DIR / "runs" / "gemini_4_neon_high_blind.json"
        self.assertTrue(r1.is_file())
        self.assertTrue(r2.is_file())

        saved = json.loads((LAB_DIR / "RESULTS.json").read_text(encoding="utf-8"))
        recomputed = score_demarcation.score_all(r1, r2)
        # Timestamps are inside runs/ metadata, so full recompute matches RESULTS.json identically
        self.assertEqual(recomputed, saved)
        self.assertEqual(saved["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(saved["hypotheses_passed_count"], 5)
        self.assertEqual(saved["hypotheses"]["H4_inter_rater_agreement"]["cohens_kappa_4class"]["kappa"], 1.0)
        self.assertEqual(
            saved["hypotheses"]["H1_warranted_vs_insulated"]["fisher_two_sided_p_pooled"],
            0.0021645,
        )

    def test_tests_entry_schema_and_no_home_paths(self) -> None:
        entry = json.loads((LAB_DIR / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        expected_fields = ["id", "name", "thesis", "folder", "frozen", "run", "outcome", "quote", "quote_path", "gloss"]
        self.assertEqual(list(entry.keys()), expected_fields)
        self.assertEqual(entry["id"], "scientific-inquiry-demarcation-lab")
        self.assertEqual(entry["outcome"], "passed")
        self.assertIn("NEVER_CERTIFIED_BY_FINITE_LOGS", entry["quote"])

        home_prefix = "/" + "Users" + "/"
        for path in sorted(LAB_DIR.rglob("*")):
            if path.is_file() and path.name != "PROTOCOL.md":
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(home_prefix, text, msg=f"Unexpected home path literal in {path.name}")


if __name__ == "__main__":
    unittest.main()
