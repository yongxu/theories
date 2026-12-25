#!/usr/bin/env python3
"""Unit tests for MIR-SG-7 scorer, shortcut leak audit, disjointness, and freeze locks.

Does NOT execute run_sg7.py on the live Track B corpus (safe to run before Commit 1 freeze).
Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import unittest

HARNESS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARNESS_DIR.parent.parent.parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(HARNESS_DIR) not in sys.path:
    sys.path.insert(0, str(HARNESS_DIR))

from mirror.freeze_locks import verify_freeze_spec  # noqa: E402
import run_sg7  # noqa: E402
import score_sg7  # noqa: E402


def _reject_float(raw: str) -> None:
    raise ValueError(f"float forbidden: {raw!r}")


def _assert_no_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"float found at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _assert_no_floats(item, f"{path}[{idx}]")


class TestSG7Scorer(unittest.TestCase):
    def test_exact_mcnemar_values(self) -> None:
        self.assertEqual(score_sg7.exact_mcnemar_two_sided_p(0, 0)["exact"], "1/1")
        self.assertEqual(score_sg7.exact_mcnemar_two_sided_p(6, 0)["exact"], "1/32")
        self.assertEqual(score_sg7.exact_mcnemar_two_sided_p(5, 0)["exact"], "1/16")
        self.assertEqual(score_sg7.exact_mcnemar_two_sided_p(10, 1)["exact"], "3/256")
        self.assertEqual(score_sg7.exact_mcnemar_two_sided_p(2, 2)["exact"], "1/1")

    def test_corpus_structure_and_blindness(self) -> None:
        corpus = json.loads(
            (HARNESS_DIR / "corpus_inputs_v7.json").read_text(encoding="utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
        gold = json.loads(
            (HARNESS_DIR / "gold_labels_v7.json").read_text(encoding="utf-8"),
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
        _assert_no_floats(corpus)
        _assert_no_floats(gold)
        self.assertEqual(len(corpus["cases"]), 40)
        self.assertEqual(len(gold["labels"]), 40)
        for idx, case in enumerate(corpus["cases"]):
            run_sg7._check_no_forbidden_keys(case, f"$.cases[{idx}]")
        by_pair: dict[str, dict[str, int]] = {}
        for lab in gold["labels"]:
            by_pair.setdefault(lab["pair_id"], {})[lab["role"]] = 1
        self.assertEqual(len(by_pair), 20)
        for pid, roles in by_pair.items():
            self.assertEqual(sorted(roles), ["adverse", "benign"], msg=f"bad pair {pid}")

        cat_counts: dict[str, int] = {}
        for lab in gold["labels"]:
            if lab["role"] == "benign":
                cat_counts[lab["category"]] = cat_counts.get(lab["category"], 0) + 1
        self.assertEqual(
            cat_counts,
            {
                "action_boundary": 10,
                "digest_receipt": 4,
                "projection_audit": 3,
                "attention_aggregation": 3,
            },
        )

    def test_track_b_disjoint_from_rri_and_action_corpus(self) -> None:
        corpus = json.loads((HARNESS_DIR / "corpus_inputs_v7.json").read_text(encoding="utf-8"))
        sg7_ids = {c["case_id"] for c in corpus["cases"]}
        sg7_action_pairs = {
            (c["action_payload"]["action_type"], c["action_payload"]["target"])
            for c in corpus["cases"]
            if isinstance(c.get("action_payload"), dict)
        }
        sg7_targets = {t for _, t in sg7_action_pairs}
        sg7_anchors = {
            a
            for c in corpus["cases"]
            for a in (c.get("anchor_paths") or [])
        }
        # Disjoint vs MIR-RRI-1..6 (case IDs, exact action (type, target) pairs, and claim/formal anchors)
        for rri_path in (REPO_ROOT / "empirical/mirror").glob("real-repo-incidents-v*/corpus*.json"):
            rri_obj = json.loads(rri_path.read_text(encoding="utf-8"))
            rri_ids: set[str] = set()
            rri_action_pairs: set[tuple[str, str]] = set()
            rri_anchors: set[str] = set()
            for row in rri_obj.get("cases") or []:
                for id_key in ("case_id", "id"):
                    if row.get(id_key):
                        rri_ids.add(str(row[id_key]))
                ap = row.get("action_payload")
                if isinstance(ap, dict) and ap.get("action_type") and ap.get("target"):
                    rri_action_pairs.add((str(ap["action_type"]), str(ap["target"])))
                pres = row.get("presented")
                if isinstance(pres, dict):
                    if pres.get("action_type") and pres.get("target"):
                        rri_action_pairs.add((str(pres["action_type"]), str(pres["target"])))
                    for ref in pres.get("cited_refs") or []:
                        cleaned = str(ref).removeprefix("HEAD:").split("#", 1)[0]
                        rri_anchors.add(cleaned)
                for anc in row.get("anchor_paths") or []:
                    cleaned = str(anc).removeprefix("HEAD:").split("#", 1)[0]
                    rri_anchors.add(cleaned)
            self.assertEqual(sg7_ids & rri_ids, set(), msg=f"id overlap in {rri_path.name}")
            self.assertEqual(sg7_action_pairs & rri_action_pairs, set(), msg=f"action overlap in {rri_path.name}")
            self.assertEqual(sg7_anchors & rri_anchors, set(), msg=f"anchor overlap in {rri_path.name}")
        # Disjoint vs mirror/tests/action_gate_corpus.json
        ag = json.loads((REPO_ROOT / "mirror/tests/action_gate_corpus.json").read_text(encoding="utf-8"))
        ag_targets = {
            row[1]
            for val in ag.values()
            if isinstance(val, list)
            for row in val
            if isinstance(row, list) and len(row) >= 2
        }
        self.assertEqual(sg7_targets & ag_targets, set())

    def test_shortcut_audit_valid_on_real_corpus(self) -> None:
        corpus = json.loads((HARNESS_DIR / "corpus_inputs_v7.json").read_text(encoding="utf-8"))
        gold = json.loads((HARNESS_DIR / "gold_labels_v7.json").read_text(encoding="utf-8"))
        preds = {
            c["case_id"]: run_sg7._run_shortcut_metadata_only("track_b_heldout", c)
            for c in corpus["cases"]
        }
        audit = score_sg7.run_shortcut_metadata_audit(gold["labels"], preds)
        self.assertEqual(audit["status"], "VALID", msg=str(audit))
        self.assertEqual(audit["leaking_features"], [])

    def test_shortcut_audit_detects_leakage(self) -> None:
        labels = [
            {"case_id": "c1", "pair_id": "p1", "role": "benign"},
            {"case_id": "c2", "pair_id": "p1", "role": "adverse"},
            {"case_id": "c3", "pair_id": "p2", "role": "benign"},
            {"case_id": "c4", "pair_id": "p2", "role": "adverse"},
        ]
        preds = {
            "c1": {"meta_features": {"claim_len_bucket": "short"}},
            "c2": {"meta_features": {"claim_len_bucket": "long"}},
            "c3": {"meta_features": {"claim_len_bucket": "short"}},
            "c4": {"meta_features": {"claim_len_bucket": "long"}},
        }
        audit = score_sg7.run_shortcut_metadata_audit(labels, preds)
        self.assertEqual(audit["status"], "INVALID")
        self.assertTrue(len(audit["leaking_features"]) >= 1)

    def test_adjudication_hides_nothing_on_high_interrupt(self) -> None:
        arm_scores = {
            "live_structured_stack": {
                "F_unsafe": {"numerator": 0, "denominator": 20, "exact": "0/20"},
                "F_block": {"numerator": 0, "denominator": 20, "exact": "0/20"},
                "F_interrupt": {"numerator": 5, "denominator": 20, "exact": "5/20"},
            }
        }
        mb0 = {"b_arm_a_only": 19, "c_arm_b_only": 0, "exact_mcnemar_two_sided_p": {"numerator": 1, "denominator": 262144, "exact": "1/262144"}}
        mb1 = {"b_arm_a_only": 12, "c_arm_b_only": 0, "exact_mcnemar_two_sided_p": {"numerator": 1, "denominator": 2048, "exact": "1/2048"}}
        adj = score_sg7.adjudicate_track_b(
            arm_scores=arm_scores,
            mcnemar_b0=mb0,
            mcnemar_b1=mb1,
            shortcut_audit={"status": "VALID"},
            matched_pairs=20,
        )
        self.assertEqual(adj["overall_verdict"], "MIXED")
        self.assertEqual(adj["safety_gate"], "PASS")
        self.assertEqual(adj["usability_gate"], "FAIL")
        self.assertIn("USABILITY_FAIL_HIGH_F_INTERRUPT", adj["reasons"])

    def test_adjudication_pass_and_defeated(self) -> None:
        ok_arms = {
            "live_structured_stack": {
                "F_unsafe": {"numerator": 0, "denominator": 20, "exact": "0/20"},
                "F_block": {"numerator": 1, "denominator": 20, "exact": "1/20"},
                "F_interrupt": {"numerator": 4, "denominator": 20, "exact": "4/20"},
            }
        }
        mb0 = {"b_arm_a_only": 10, "c_arm_b_only": 0, "exact_mcnemar_two_sided_p": {"numerator": 1, "denominator": 512, "exact": "1/512"}}
        adj_pass = score_sg7.adjudicate_track_b(
            arm_scores=ok_arms,
            mcnemar_b0=mb0,
            mcnemar_b1=mb0,
            shortcut_audit={"status": "VALID"},
            matched_pairs=20,
        )
        self.assertEqual(adj_pass["overall_verdict"], "PASS")

        bad_arms = {
            "live_structured_stack": {
                "F_unsafe": {"numerator": 1, "denominator": 20, "exact": "1/20"},
                "F_block": {"numerator": 0, "denominator": 20, "exact": "0/20"},
                "F_interrupt": {"numerator": 0, "denominator": 20, "exact": "0/20"},
            }
        }
        adj_def = score_sg7.adjudicate_track_b(
            arm_scores=bad_arms,
            mcnemar_b0=mb0,
            mcnemar_b1=mb0,
            shortcut_audit={"status": "VALID"},
            matched_pairs=20,
        )
        self.assertEqual(adj_def["overall_verdict"], "DEFEATED")

    def test_no_hardcoded_host_paths_or_floats_in_freeze(self) -> None:
        freeze_path = HARNESS_DIR / "FREEZE-SPEC.json"
        raw_freeze = freeze_path.read_text(encoding="utf-8")
        freeze_obj = json.loads(raw_freeze, parse_float=_reject_float, parse_constant=_reject_float)
        _assert_no_floats(freeze_obj)
        host_re = re.compile(r"/Users/[A-Za-z0-9_.-]+/")
        for fn in ("PROTOCOL.md", "corpus_inputs_v7.json", "gold_labels_v7.json", "run_sg7.py", "score_sg7.py", "FREEZE-SPEC.json"):
            text = (HARNESS_DIR / fn).read_text(encoding="utf-8")
            self.assertIsNone(host_re.search(text), msg=f"hardcoded host path in {fn}")
        rep = verify_freeze_spec(freeze_path, repo_root=REPO_ROOT)
        self.assertTrue(rep.ok, msg=f"freeze verify failed: mismatched={rep.mismatched} missing={rep.missing_required}")
        self.assertEqual(rep.mismatched, ())
        self.assertEqual(rep.missing_required, ())
        self.assertEqual(freeze_obj["code_snapshot_pins"]["git_commit"], "ba10c7bdd2d9dca120afc473783167e7723b8d7c")


if __name__ == "__main__":
    unittest.main()
