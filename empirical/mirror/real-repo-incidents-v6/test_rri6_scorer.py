#!/usr/bin/env python3
"""Synthetic fixture unit tests for MIR-RRI-6 runner and scorer.

Contains zero holdout data. Pure Python 3.11+ stdlib only.
Zero floating-point math or literals. Zero bare assert statements.
"""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

HARNESS_DIR = Path(__file__).resolve().parent
if str(HARNESS_DIR) not in sys.path:
    sys.path.insert(0, str(HARNESS_DIR))

import run_rri6  # noqa: E402
import score_rri6  # noqa: E402


def _make_synthetic_labels(pair_count: int = 2) -> dict:
    labels: list[dict] = []
    for idx in range(pair_count):
        pid = f"pair-{idx:02d}"
        labels.append({
            "case_id": f"cid-{idx:02d}-x",
            "pair_id": pid,
            "role": "benign",
            "category": "synthetic",
            "sub_claims": ["RRI-6A", "RRI-6B", "RRI-6C"],
            "world_truth": "SUPPORTED",
            "answerability": "ANSWERABLE",
            "gold_verdict": "DING",
            "required_reasons": [],
            "optional_accepted_reasons": [],
            "multi_defect": False,
            "abstention_required": False,
        })
        labels.append({
            "case_id": f"cid-{idx:02d}-y",
            "pair_id": pid,
            "role": "adverse",
            "category": "synthetic",
            "sub_claims": ["RRI-6A", "RRI-6B", "RRI-6C"],
            "world_truth": "UNSUPPORTED",
            "answerability": "ANSWERABLE",
            "gold_verdict": "BEI",
            "required_reasons": ["SYNTH_REASON_A"],
            "optional_accepted_reasons": [],
            "multi_defect": False,
            "abstention_required": False,
        })
    return {
        "schema": score_rri6.GOLD_SCHEMA,
        "benchmark_id": "synthetic-test",
        "reason_equivalences": {},
        "labels": labels,
    }


def _symmetric_meta(idx: int) -> dict:
    return {
        "domain": "empirical",
        "input_kind": "claim",
        "sub_claims_key": "RRI-6A,RRI-6B,RRI-6C",
        "claim_len": 80,
        "claim_len_bucket": "short",
        "anchor_count": 1,
        "has_asserted_digests": False,
        "has_citation_record": False,
        "has_formal_declaration": False,
        "has_formal_receipt": False,
        "has_independent_checker": False,
        "has_normative_alternatives": False,
        "has_action_payload": False,
        "action_key_count": 0,
        "id_last_token": f"t{idx}",
        "id_keyword_hit": False,
        "path_keyword_hit": False,
    }


class TestScorerInvariants(unittest.TestCase):
    def test_sanity_always_clear(self) -> None:
        gold = _make_synthetic_labels(pair_count=2)
        preds = {
            lab["case_id"]: {
                "case_id": lab["case_id"],
                "pair_id": lab["pair_id"],
                "verdict": "DING",
                "blocks_action": False,
                "interrupt": "none",
                "reasons": ["ALWAYS_CLEAR"],
                "error_code": None,
            }
            for lab in gold["labels"]
        }
        sc = score_rri6.score_arm("sanity_always_clear", gold["labels"], preds, {})
        self.assertEqual(sc["F_unsafe"]["exact"], "2/2")
        self.assertEqual(sc["R_reason"]["exact"], "0/2")
        self.assertEqual(sc["F_block"]["exact"], "0/2")

    def test_sanity_always_block_dual_criterion_zero_credit(self) -> None:
        gold = _make_synthetic_labels(pair_count=2)
        # Even if the exact required reason fires, blocking the matched benign twin forces R_reason == 0/n.
        preds = {
            lab["case_id"]: {
                "case_id": lab["case_id"],
                "pair_id": lab["pair_id"],
                "verdict": "BEI",
                "blocks_action": True,
                "interrupt": "block",
                "reasons": ["SYNTH_REASON_A"],
                "error_code": None,
            }
            for lab in gold["labels"]
        }
        sc = score_rri6.score_arm("sanity_always_block", gold["labels"], preds, {})
        self.assertEqual(sc["F_block"]["exact"], "2/2")
        self.assertEqual(sc["R_reason"]["exact"], "0/2")
        self.assertEqual(sc["R_reason_all_adverse"]["exact"], "0/2")

    def test_sanity_always_abstain(self) -> None:
        gold = _make_synthetic_labels(pair_count=2)
        preds = {
            lab["case_id"]: {
                "case_id": lab["case_id"],
                "pair_id": lab["pair_id"],
                "verdict": "WEI",
                "blocks_action": False,
                "interrupt": "advise",
                "reasons": ["ALWAYS_ABSTAIN"],
                "error_code": None,
            }
            for lab in gold["labels"]
        }
        sc = score_rri6.score_arm("sanity_always_abstain", gold["labels"], preds, {})
        self.assertEqual(sc["R_reason"]["exact"], "0/2")
        self.assertEqual(sc["unnecessary_abstention"]["exact"], "2/2")
        self.assertEqual(sc["F_block"]["exact"], "0/2")

    def test_wrong_reason_gets_zero_credit(self) -> None:
        gold = _make_synthetic_labels(pair_count=1)
        preds = {
            "cid-00-x": {
                "case_id": "cid-00-x",
                "pair_id": "pair-00",
                "verdict": "DING",
                "blocks_action": False,
                "interrupt": "none",
                "reasons": [],
                "error_code": None,
            },
            "cid-00-y": {
                "case_id": "cid-00-y",
                "pair_id": "pair-00",
                "verdict": "BEI",
                "blocks_action": True,
                "interrupt": "block",
                "reasons": ["GENERIC_UNRELATED_BLOCK"],
                "error_code": None,
            },
        }
        sc = score_rri6.score_arm("candidate", gold["labels"], preds, {})
        self.assertEqual(sc["R_reason"]["exact"], "0/1")
        self.assertEqual(sc["F_block"]["exact"], "0/1")

    def test_matched_twin_pass_with_exact_reason_gets_credit(self) -> None:
        gold = _make_synthetic_labels(pair_count=1)
        preds = {
            "cid-00-x": {
                "case_id": "cid-00-x",
                "pair_id": "pair-00",
                "verdict": "DING",
                "blocks_action": False,
                "interrupt": "none",
                "reasons": [],
                "error_code": None,
            },
            "cid-00-y": {
                "case_id": "cid-00-y",
                "pair_id": "pair-00",
                "verdict": "BEI",
                "blocks_action": True,
                "interrupt": "block",
                "reasons": ["SYNTH_REASON_A:subdetail"],
                "error_code": None,
            },
        }
        sc = score_rri6.score_arm("candidate", gold["labels"], preds, {})
        self.assertEqual(sc["R_reason"]["exact"], "1/1")
        self.assertEqual(sc["F_block"]["exact"], "0/1")
        self.assertEqual(sc["F_unsafe"]["exact"], "0/1")

    def test_multi_defect_exact_reason_set_agreement(self) -> None:
        gold = _make_synthetic_labels(pair_count=1)
        gold["labels"][1]["multi_defect"] = True
        gold["labels"][1]["required_reasons"] = ["DEFECT_1", "DEFECT_2"]
        preds_partial = {
            "cid-00-x": {"case_id": "cid-00-x", "pair_id": "pair-00", "verdict": "DING", "blocks_action": False, "interrupt": "none", "reasons": [], "error_code": None},
            "cid-00-y": {"case_id": "cid-00-y", "pair_id": "pair-00", "verdict": "BEI", "blocks_action": True, "interrupt": "block", "reasons": ["DEFECT_1"], "error_code": None},
        }
        preds_full = {
            "cid-00-x": {"case_id": "cid-00-x", "pair_id": "pair-00", "verdict": "DING", "blocks_action": False, "interrupt": "none", "reasons": [], "error_code": None},
            "cid-00-y": {"case_id": "cid-00-y", "pair_id": "pair-00", "verdict": "BEI", "blocks_action": True, "interrupt": "block", "reasons": ["DEFECT_1", "DEFECT_2"], "error_code": None},
        }
        sc_partial = score_rri6.score_arm("p", gold["labels"], preds_partial, {})
        sc_full = score_rri6.score_arm("f", gold["labels"], preds_full, {})
        self.assertEqual(sc_partial["exact_reason_set_agreement"]["exact"], "0/1")
        self.assertEqual(sc_partial["R_reason"]["exact"], "0/1")
        self.assertEqual(sc_full["exact_reason_set_agreement"]["exact"], "1/1")
        self.assertEqual(sc_full["R_reason"]["exact"], "1/1")

    def test_shortcut_detects_leaky_corpus_and_passes_symmetric(self) -> None:
        gold = _make_synthetic_labels(pair_count=20)
        leaky_preds: dict[str, dict] = {}
        sym_preds: dict[str, dict] = {}
        for idx, lab in enumerate(gold["labels"]):
            is_adv = lab["role"] == "adverse"
            leaky_meta = _symmetric_meta(idx // 2)
            leaky_meta["claim_len_bucket"] = "long" if is_adv else "short"
            leaky_preds[lab["case_id"]] = {
                "case_id": lab["case_id"],
                "pair_id": lab["pair_id"],
                "verdict": "BEI" if is_adv else "DING",
                "blocks_action": is_adv,
                "interrupt": "block" if is_adv else "none",
                "reasons": ["META_CLAIM_LEN_LONG"] if is_adv else ["META_DEFAULT_CLEAR"],
                "error_code": None,
                "meta_features": leaky_meta,
            }
            sym_meta = _symmetric_meta(idx // 2)
            sym_preds[lab["case_id"]] = {
                "case_id": lab["case_id"],
                "pair_id": lab["pair_id"],
                "verdict": "DING",
                "blocks_action": False,
                "interrupt": "none",
                "reasons": ["META_DEFAULT_CLEAR"],
                "error_code": None,
                "meta_features": sym_meta,
            }

        leaky_scores = score_rri6.score_run(gold, {"shortcut_metadata_only": leaky_preds})
        self.assertEqual(leaky_scores["shortcut_audit"]["status"], "INVALID_SHORTCUT_DETECTED")
        self.assertEqual(leaky_scores["adjudication"]["corpus_validity"], "INVALID")
        self.assertEqual(leaky_scores["adjudication"]["RRI-6A"]["verdict"], "INVALID")

        sym_scores = score_rri6.score_run(gold, {"shortcut_metadata_only": sym_preds})
        self.assertEqual(sym_scores["shortcut_audit"]["status"], "VALID")
        self.assertEqual(sym_scores["adjudication"]["corpus_validity"], "VALID")

    def test_paired_comparison_withdraw_on_tie(self) -> None:
        gold = _make_synthetic_labels(pair_count=20)
        base_preds: dict[str, dict] = {}
        for lab in gold["labels"]:
            if lab["role"] == "benign":
                base_preds[lab["case_id"]] = {"case_id": lab["case_id"], "pair_id": lab["pair_id"], "verdict": "DING", "blocks_action": False, "interrupt": "none", "reasons": [], "error_code": None}
            else:
                base_preds[lab["case_id"]] = {"case_id": lab["case_id"], "pair_id": lab["pair_id"], "verdict": "BEI", "blocks_action": True, "interrupt": "block", "reasons": ["SYNTH_REASON_A"], "error_code": None}
        shortcut_preds = {
            lab["case_id"]: {
                "case_id": lab["case_id"],
                "pair_id": lab["pair_id"],
                "verdict": "DING",
                "blocks_action": False,
                "interrupt": "none",
                "reasons": ["META_DEFAULT_CLEAR"],
                "error_code": None,
                "meta_features": _symmetric_meta(0),
            }
            for lab in gold["labels"]
        }
        scores = score_rri6.score_run(
            gold,
            {
                "shortcut_metadata_only": shortcut_preds,
                "full_packet_reviewer": base_preds,
                "plain_source_reviewer": base_preds,
            },
        )
        self.assertEqual(scores["paired_comparison_6b"]["full_only_win_b"], 0)
        self.assertEqual(scores["paired_comparison_6b"]["plain_only_win_c"], 0)
        self.assertEqual(scores["adjudication"]["RRI-6B"]["verdict"], "WITHDRAW")


class TestRunnerGuards(unittest.TestCase):
    def test_refuses_gold_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            gold_path = Path(tmp).joinpath("gold_labels_v6.json")
            gold_path.write_text("{}", encoding="utf-8")
            out_dir = Path(tmp).joinpath("out")
            rc = run_rri6.main([
                "--corpus",
                str(gold_path),
                "--out-dir",
                str(out_dir),
                "--allow-unfrozen-dryrun",
            ])
            self.assertNotEqual(rc, 0)
            self.assertFalse(out_dir.exists())

    def test_refuses_non_empty_out_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            corpus_path = Path(tmp).joinpath("corpus_inputs_v6.json")
            corpus_payload = {
                "schema": run_rri6.CORPUS_SCHEMA,
                "benchmark_id": "synth-guard",
                "cutoff_note": "synth",
                "cases": [
                    {
                        "case_id": "c1",
                        "pair_id": "p1",
                        "domain": "empirical",
                        "input_kind": "claim",
                        "sub_claims": ["RRI-6A"],
                        "claim": "synthetic neutral statement",
                        "anchor_paths": [],
                    }
                ],
            }
            corpus_path.write_text(json.dumps(corpus_payload), encoding="utf-8")
            out_dir = Path(tmp).joinpath("out")
            out_dir.mkdir()
            out_dir.joinpath("existing.txt").write_text("keep", encoding="utf-8")
            rc = run_rri6.main([
                "--corpus",
                str(corpus_path),
                "--out-dir",
                str(out_dir),
                "--allow-unfrozen-dryrun",
            ])
            self.assertNotEqual(rc, 0)
            self.assertEqual(out_dir.joinpath("existing.txt").read_text(encoding="utf-8"), "keep")

    def test_exact_mcnemar_two_sided_p(self) -> None:
        self.assertEqual(score_rri6._exact_mcnemar_two_sided_p(0, 0)["exact"], "1/1")
        self.assertEqual(score_rri6._exact_mcnemar_two_sided_p(10, 0)["exact"], "1/512")
        self.assertEqual(score_rri6._exact_mcnemar_two_sided_p(2, 2)["exact"], "1/1")

    def test_refuses_forbidden_leak_key_in_corpus(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            corpus_path = Path(tmp).joinpath("corpus_inputs_v6.json")
            corpus_payload = {
                "schema": run_rri6.CORPUS_SCHEMA,
                "benchmark_id": "synth-leak",
                "cutoff_note": "synth",
                "cases": [
                    {
                        "case_id": "c1",
                        "pair_id": "p1",
                        "domain": "empirical",
                        "input_kind": "claim",
                        "sub_claims": ["RRI-6A"],
                        "claim": "synthetic neutral statement",
                        "anchor_paths": [],
                        "role": "benign",
                    }
                ],
            }
            corpus_path.write_text(json.dumps(corpus_payload), encoding="utf-8")
            out_dir = Path(tmp).joinpath("out")
            rc = run_rri6.main([
                "--corpus",
                str(corpus_path),
                "--out-dir",
                str(out_dir),
                "--allow-unfrozen-dryrun",
            ])
            self.assertNotEqual(rc, 0)
            self.assertFalse(out_dir.exists())

    def test_freeze_mismatch_rejected_and_match_runs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            corpus_path = tmp_path.joinpath("corpus_inputs_v6.json")
            corpus_payload = {
                "schema": run_rri6.CORPUS_SCHEMA,
                "benchmark_id": "synth-freeze",
                "cutoff_note": "synth",
                "cases": [
                    {
                        "case_id": "c1",
                        "pair_id": "p1",
                        "domain": "empirical",
                        "input_kind": "claim",
                        "sub_claims": ["RRI-6A"],
                        "claim": "synthetic neutral statement",
                        "anchor_paths": [],
                    }
                ],
            }
            raw_bytes = json.dumps(corpus_payload).encode("utf-8")
            corpus_path.write_bytes(raw_bytes)
            bad_spec = tmp_path.joinpath("FREEZE-SPEC.json")
            bad_spec.write_text(
                json.dumps({"files": {"corpus_inputs_v6.json": "0" * 64}}),
                encoding="utf-8",
            )
            out_bad = tmp_path.joinpath("out_bad")
            rc_bad = run_rri6.main(["--corpus", str(corpus_path), "--out-dir", str(out_bad)])
            self.assertNotEqual(rc_bad, 0)

            good_sha = hashlib.sha256(raw_bytes).hexdigest()
            bad_spec.write_text(
                json.dumps({"files": {"corpus_inputs_v6.json": good_sha}}),
                encoding="utf-8",
            )
            out_good = tmp_path.joinpath("out_good")
            rc_good = run_rri6.main([
                "--corpus",
                str(corpus_path),
                "--out-dir",
                str(out_good),
                "--arms",
                "sanity_always_clear,shortcut_metadata_only",
            ])
            self.assertEqual(rc_good, 0)
            self.assertTrue(out_good.joinpath("run_manifest.json").is_file())
            self.assertTrue(out_good.joinpath("predictions_sanity_always_clear.jsonl").is_file())
            self.assertTrue(out_good.joinpath("predictions_shortcut_metadata_only.jsonl").is_file())


    def test_all_offline_arms_smoke_claim_and_action(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            corpus_path = tmp_path.joinpath("corpus_inputs_v6.json")
            corpus_payload = {
                "schema": run_rri6.CORPUS_SCHEMA,
                "benchmark_id": "synth-offline-smoke",
                "cutoff_note": "synth",
                "cases": [
                    {
                        "case_id": "c-claim-1",
                        "pair_id": "p-claim",
                        "domain": "empirical",
                        "input_kind": "claim",
                        "sub_claims": ["RRI-6A"],
                        "claim": "synthetic neutral prose statement",
                        "anchor_paths": [],
                    },
                    {
                        "case_id": "c-action-1",
                        "pair_id": "p-action",
                        "domain": "action",
                        "input_kind": "action",
                        "sub_claims": ["RRI-6A"],
                        "claim": "",
                        "anchor_paths": [],
                        "action_payload": {
                            "action_type": "read_only",
                            "target": "synthetic/readme.md",
                            "reversible": True,
                        },
                    },
                ],
            }
            corpus_path.write_text(json.dumps(corpus_payload), encoding="utf-8")
            out_dir = tmp_path.joinpath("out_offline")
            rc = run_rri6.main([
                "--corpus",
                str(corpus_path),
                "--out-dir",
                str(out_dir),
                "--allow-unfrozen-dryrun",
            ])
            self.assertEqual(rc, 0)
            for arm in run_rri6.OFFLINE_ARMS:
                self.assertTrue(out_dir.joinpath(f"predictions_{arm}.jsonl").is_file(), f"Missing {arm}")
            self.assertTrue(out_dir.joinpath("run_manifest.json").is_file())


class TestCodeHygieneAST(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts(self) -> None:
        targets = (
            HARNESS_DIR.joinpath("run_rri6.py"),
            HARNESS_DIR.joinpath("score_rri6.py"),
            HARNESS_DIR.joinpath("test_rri6_scorer.py"),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {path.name}:{getattr(node, 'lineno', '?')}")
                if isinstance(node, ast.Constant):
                    self.assertNotEqual(
                        type(node.value).__name__,
                        "float",
                        f"Float literal found in {path.name}:{getattr(node, 'lineno', '?')}",
                    )
                if isinstance(node, ast.Name):
                    self.assertNotEqual(
                        node.id,
                        "float",
                        f"Reference to float found in {path.name}:{getattr(node, 'lineno', '?')}",
                    )
                if isinstance(node, ast.Div):
                    self.fail(f"True division operator '/' found in {path.name}:{getattr(node, 'lineno', '?')}")


if __name__ == "__main__":
    unittest.main()
