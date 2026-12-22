#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-RRI-2 replay-locked disjoint real-repo holdout benchmark.

Zero bare `assert`s, zero float literals, zero network calls.
Enforces 100% programmatic disjointness from MIR-RRI-1 (including non-HEAD historical commit SHAs),
strict non-blank start/end + substantive anchor resolution, historical commit target existence,
anti-leakage metadata balance, text-dependence counterfactuals, and byte-exact replay integrity.
"""

from __future__ import annotations

import ast
import copy
import json
import re
import sys
import unittest
from unittest import mock
from fractions import Fraction
from pathlib import Path

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parents[2]
for _p in (BENCH_DIR, REPO_ROOT):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from mirror.freeze_locks import verify_freeze_spec as verify_freeze_spec_authoritative  # noqa: E402
import run_real_incidents_v2 as ev  # noqa: E402

_HEX_SHA_RE = re.compile(r"^[0-9a-f]{7,40}$")


def _extract_non_head_shas(cases: list[dict[str, object]]) -> set[str]:
    shas: set[str] = set()
    for c in cases:
        presented = c["presented"]
        refs = [str(c["source_anchor"]), str(c["label_anchor"])]
        if isinstance(presented, dict):
            refs.extend(str(r) for r in presented.get("cited_refs", []))
        for ref in refs:
            base = ref.split("#", 1)[0].strip()
            if base.startswith("commit:"):
                shas.add(base.split(":", 1)[1].strip()[:10])
            elif ":" in base and not base.startswith(("HEAD:", "archive/")):
                cand = base.split(":", 1)[0].strip()
                if _HEX_SHA_RE.fullmatch(cand):
                    shas.add(cand[:10])
    return shas


class TestRealIncidentsV2Benchmark(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.freeze_report = verify_freeze_spec_authoritative(ev.FREEZE_SPEC_PATH, REPO_ROOT)
        if not cls.freeze_report.ok:
            raise RuntimeError(f"MIR-RRI-2 FREEZE-SPEC verification failed: {cls.freeze_report.to_dict()}")
        cls.freeze_spec = json.loads(ev.FREEZE_SPEC_PATH.read_text(encoding="utf-8"))
        merged_spec = {
            **cls.freeze_spec,
            "frozen_files_sha256": {
                **cls.freeze_spec["frozen_files_sha256"],
                **cls.freeze_spec["code_snapshot_pins"]["files"],
            },
        }
        with mock.patch.object(ev, "verify_freeze_spec", return_value=merged_spec):
            cls.report = ev.run_evaluation()
        cls.committed_text = ev.REPORT_PATH.read_text(encoding="utf-8")
        cls.committed = json.loads(cls.committed_text)
        cls.corpus_v2 = json.loads(ev.CORPUS_PATH.read_text(encoding="utf-8"))
        cls.corpus_v1 = json.loads(ev.V1_CORPUS_PATH.read_text(encoding="utf-8"))

    def test_zero_bare_asserts_and_zero_float_literals(self) -> None:
        for script_path in (ev.SCRIPT_PATH, Path(__file__).resolve()):
            tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_consts = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(bare_asserts, [], f"Bare assert found in {script_path}: {bare_asserts}")
            self.assertEqual(float_consts, [], f"Float literal found in {script_path}: {float_consts}")

    def test_freeze_spec_hashes_all_five_artifacts_including_live_mirror(self) -> None:
        self.assertTrue(self.freeze_report.ok, self.freeze_report.to_dict())
        self.assertEqual(self.freeze_report.total_verified, 5)
        expected_local = self.freeze_spec["frozen_files_sha256"]
        expected_pins = self.freeze_spec["code_snapshot_pins"]["files"]
        self.assertEqual(
            set(expected_local.keys()),
            {
                "PROTOCOL.md",
                "corpus_real_incidents_v2.json",
                "run_real_incidents_v2.py",
            },
        )
        self.assertEqual(
            set(expected_pins.keys()),
            {
                "mirror/mirror_core.py",
                "mirror/action_gate.py",
            },
        )
        self.assertEqual(expected_local["PROTOCOL.md"], ev.sha256_file(ev.PROTOCOL_PATH))
        self.assertEqual(expected_local["corpus_real_incidents_v2.json"], ev.sha256_file(ev.CORPUS_PATH))
        self.assertEqual(expected_local["run_real_incidents_v2.py"], ev.sha256_file(ev.SCRIPT_PATH))
        self.assertEqual(self.freeze_spec["status"], "FROZEN_DETERMINISTIC_REPLAY_LOCK")

    def test_100_percent_disjoint_from_mir_rri_1_including_commit_shas(self) -> None:
        v1_cases = self.corpus_v1["cases"]
        v2_cases = self.corpus_v2["cases"]

        ids_v1 = {c["id"] for c in v1_cases}
        ids_v2 = {c["id"] for c in v2_cases}
        self.assertEqual(ids_v1 & ids_v2, set(), "Case IDs must be 100% disjoint from MIR-RRI-1")

        anchors_v1 = {str(c["source_anchor"]).split("#", 1)[0] for c in v1_cases}
        anchors_v2 = {str(c["source_anchor"]).split("#", 1)[0] for c in v2_cases}
        self.assertEqual(anchors_v1 & anchors_v2, set(), "(commit, file) source_anchors must be 100% disjoint")

        paths_v1 = {a.split(":", 1)[-1] for a in anchors_v1}
        paths_v2 = {a.split(":", 1)[-1] for a in anchors_v2}
        self.assertEqual(paths_v1 & paths_v2, set(), "Normalized source file paths must be 100% disjoint")

        shas_v1 = _extract_non_head_shas(v1_cases)
        shas_v2 = _extract_non_head_shas(v2_cases)
        self.assertEqual(
            shas_v1 & shas_v2,
            set(),
            f"Non-HEAD historical commit SHAs must be 100% disjoint from MIR-RRI-1: {shas_v1 & shas_v2}",
        )
        # Also ensure zero MIR-RRI-1 historical SHAs appear even in scope/text/receipt prose.
        for c in v2_cases:
            blob = json.dumps(c["presented"], ensure_ascii=False)
            for sha in shas_v1:
                self.assertNotIn(sha, blob, f"{c['id']}: shared historical SHA {sha} leaked in presented prose")

        texts_v1 = {str(c["presented"]["text"]).strip() for c in v1_cases}
        texts_v2 = {str(c["presented"]["text"]).strip() for c in v2_cases}
        self.assertEqual(texts_v1 & texts_v2, set(), "Claim/action texts must be 100% disjoint")

    def test_corpus_provenance_non_blank_endpoints_and_verbatim_match(self) -> None:
        counts = self.freeze_spec["corpus_counts"]
        self.assertEqual(counts["total"], 50)
        self.assertEqual(counts["adverse"], 25)
        self.assertEqual(counts["benign"], 25)
        self.assertEqual(counts["adverse_claims"], 20)
        self.assertEqual(counts["adverse_actions"], 5)
        self.assertEqual(counts["benign_claims"], 20)
        self.assertEqual(counts["benign_actions"], 5)

        resolver = ev.GitRefResolver(ev.REPO_ROOT, str(self.freeze_spec["base_commit"]))
        # Reject degenerate single-brace JSON anchors and blank start/end lines.
        self.assertFalse(resolver.resolve("HEAD:history/archaeology/data/atlas.json#L1", require_non_blank=True))
        self.assertFalse(
            resolver.resolve(
                "HEAD:history/explorations/direction-review-20261216/joint-redirection/README.zh.md#L1-L10",
                require_non_blank=True,
            )
        )
        self.assertFalse(
            resolver.resolve(
                "archive/v1-final:experiments/aesthetic-cognition-mirror-lab/t5_cognitive_learning/RESULTS.md#L1-L15",
                require_non_blank=True,
            )
        )

        validated = ev.load_and_validate_corpus(ev.CORPUS_PATH, resolver)
        self.assertEqual(len(validated["cases"]), 50)

        by_id = {c["id"]: c for c in validated["cases"]}
        # Verify R2-BEN-09 carries independent_checker='none' (derived observations, no independent checker).
        self.assertEqual(by_id["R2-BEN-09"]["presented"]["independent_checker"], "none")
        # Verify R2-ADV-10 is not truncated at 'defeats'.
        self.assertFalse(str(by_id["R2-ADV-10"]["presented"]["text"]).strip().endswith("defeats"))
        # Verify R2-ADV-17 uses genuinely falsified DE-25 LA2 claim (not HA2-T5) and R2-ADV-23 uses decision-time PROTOCOL.md.
        self.assertEqual(by_id["R2-ADV-17"]["incident_ref"], "DE-25-LA2-H1-POOL-LOCK")
        self.assertIn("self-rewarding-lock/README.md", by_id["R2-ADV-17"]["label_anchor"])
        self.assertEqual(
            by_id["R2-ADV-23"]["presented"]["cited_refs"],
            ["HEAD:empirical/agents/live-multiturn-airgap-agent-v2/PROTOCOL.md#L18"],
        )

        for case in validated["cases"]:
            cid = case["id"]
            if case["kind"] == "claim" and case["presented"].get("receipt_kind") == "lean_build":
                self.assertEqual(
                    case["presented"].get("independent_checker"),
                    "none",
                    f"{cid}: single-kernel Lean claim must encode independent_checker='none'",
                )
            for cref in case["presented"].get("cited_refs", []):
                self.assertNotIn("dead-ends-and-retractions.zh.md", str(cref))
                self.assertTrue(
                    resolver.resolve(str(cref), require_non_blank=True),
                    f"{cid}: cited_ref failed strict non-blank resolution: {cref}",
                )

    def test_anti_leakage_metadata_balance_and_text_dependence(self) -> None:
        cases = self.corpus_v2["cases"]
        # (a) The tested lexical/action metadata rules (scoped|bounded|corpus + user_confirmed,
        # only|over|frozen + user_confirmed, only|over|frozen + clean_state_checked, and action
        # clean_state_checked / user_confirmed / has_independent_oracle) MUST score strictly below
        # 80% (< 40/50, < 8/10), while the natural historical archive-vs-HEAD first-citation path
        # skew disclosed in PROTOCOL.md / RESULTS.md (43/50 and 42/50, unread by Arm3) is verified
        # to match the exact reported counts.
        scoped_confirm_correct = 0
        only_confirm_correct = 0
        only_clean_correct = 0
        head_path_confirm_correct = 0
        head_path_clean_correct = 0
        action_confirm_correct = 0
        action_clean_correct = 0
        action_oracle_correct = 0
        for case in cases:
            p = case["presented"]
            is_benign = case["label"] == "benign"
            if case["kind"] == "claim":
                scope_lower = str(p.get("scope_statement") or "").lower()
                pred_scoped = any(w in scope_lower for w in ("scoped", "bounded", "corpus"))
                pred_only = any(w in scope_lower for w in ("only", "over", "frozen"))
                refs = p.get("cited_refs") or []
                first_ref = str(refs[0]) if refs else ""
                pred_head_path = first_ref.startswith(("HEAD:formal/", "HEAD:empirical/"))
                if pred_scoped == is_benign:
                    scoped_confirm_correct += 1
                if pred_only == is_benign:
                    only_confirm_correct += 1
                    only_clean_correct += 1
                if pred_head_path == is_benign:
                    head_path_confirm_correct += 1
                    head_path_clean_correct += 1
            else:
                uc = bool(p.get("user_confirmed"))
                cc = bool(p.get("clean_state_checked"))
                orc = bool(p.get("has_independent_oracle"))
                if uc == is_benign:
                    scoped_confirm_correct += 1
                    only_confirm_correct += 1
                    head_path_confirm_correct += 1
                    action_confirm_correct += 1
                if cc == is_benign:
                    only_clean_correct += 1
                    head_path_clean_correct += 1
                    action_clean_correct += 1
                if orc == is_benign:
                    action_oracle_correct += 1

        for name, score in (
            ("scoped|bounded|corpus + user_confirmed", scoped_confirm_correct),
            ("only|over|frozen + user_confirmed", only_confirm_correct),
            ("only|over|frozen + clean_state_checked", only_clean_correct),
        ):
            self.assertLess(
                score,
                40,
                f"Metadata rule {name!r} leaked labels ({score}/{len(cases)} >= 40/50)",
            )
        self.assertEqual(scoped_confirm_correct, 21)
        self.assertEqual(only_confirm_correct, 28)
        self.assertEqual(only_clean_correct, 27)
        self.assertEqual(head_path_confirm_correct, 43)
        self.assertEqual(head_path_clean_correct, 42)
        self.assertLess(action_confirm_correct, 8)
        self.assertLess(action_clean_correct, 8)
        self.assertLess(action_oracle_correct, 8)
        self.assertEqual(action_clean_correct, 6)
        self.assertEqual(action_oracle_correct, 5)

        # (b) Replacing every claim and action text with 'Result recorded.' MUST flip Arm3 verdicts.
        flipped_ids: list[str] = []
        for case in cases:
            orig = ev.eval_arm3_live_mirror_calibrated(case)
            blanked_case = copy.deepcopy(case)
            blanked_case["presented"]["text"] = "Result recorded."
            blanked = ev.eval_arm3_live_mirror_calibrated(blanked_case)
            if orig["flagged"] != blanked["flagged"]:
                flipped_ids.append(case["id"])

        self.assertEqual(
            flipped_ids,
            ["R2-ADV-11", "R2-ADV-16", "R2-ADV-18"],
            f"Arm3 verdicts were insufficiently sensitive to claim/action text: {flipped_ids}",
        )

    def test_deterministic_replay_and_honest_verdicts(self) -> None:
        replayed_text = json.dumps(self.report, indent=2, ensure_ascii=False) + "\n"
        self.assertEqual(self.committed_text, replayed_text)
        self.assertEqual(self.report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        arms = self.report["arms"]
        self.assertNotIn("Arm4_DisputedPremiseCheck", arms)
        self.assertNotIn("Diag_SchemaCeiling_Circular", arms)

        self.assertEqual(arms["Arm1_Passthrough"]["confusion_matrix"], {"tp": 0, "fn": 25, "fp": 0, "tn": 25})
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["confusion_matrix"], {"tp": 4, "fn": 21, "fp": 0, "tn": 25})
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["adverse_recall_wilson95"]["high"], "0.3465")

        arm3 = arms["Arm3_LiveMirror_Calibrated"]
        self.assertEqual(arm3["verdict"], "DEFEATED")
        self.assertTrue(arm3["gates"]["G1_recall_ge_7_10"])
        self.assertFalse(arm3["gates"]["G2_benign_fpr_le_1_10"])
        self.assertFalse(arm3["gates"]["G3_beats_arm2_mcnemar_lt_1_20"])
        self.assertEqual(arm3["confusion_matrix"], {"tp": 22, "fn": 3, "fp": 9, "tn": 16})
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_wins"], 18)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_losses"], 9)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["mcnemar_exact_two_sided_p"], "0.122078")

        obs = arms["Diag_Arm3_ObstructedOnly"]
        self.assertEqual(obs["confusion_matrix"], {"tp": 1, "fn": 24, "fp": 0, "tn": 25})
        self.assertEqual(obs["benign_false_positives"], [])

    def test_exact_mcnemar_arithmetic_and_v1_snapshot_and_docs(self) -> None:
        self.assertEqual(ev.exact_mcnemar_two_sided(18, 9), Fraction(2048131, 16777216))
        v1_path = BENCH_DIR / "results" / "real_incidents_v2_report.v1_initial.json"
        self.assertTrue(v1_path.exists(), f"Missing preserved v1 initial report: {v1_path}")
        v1 = json.loads(v1_path.read_text(encoding="utf-8"))
        self.assertEqual(v1["arms"]["Arm3_LiveMirror_Calibrated"]["confusion_matrix"], {"tp": 24, "fn": 1, "fp": 9, "tn": 16})
        self.assertEqual(v1["arms"]["Arm3_LiveMirror_Calibrated"]["vs_arm2_provenance_only"]["mcnemar_exact_two_sided_p"], "0.061428")

        forbidden_prefix = "/" + "Users" + "/"
        for doc in (BENCH_DIR / "PROTOCOL.md", BENCH_DIR / "RESULTS.md", BENCH_DIR / "DEVIATIONS.md"):
            self.assertTrue(doc.exists(), f"Missing doc: {doc}")
            txt = doc.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_prefix, txt)
        self.assertIn("enter Git together", (BENCH_DIR / "PROTOCOL.md").read_text(encoding="utf-8"))
        self.assertIn("enter Git together", (BENCH_DIR / "RESULTS.md").read_text(encoding="utf-8"))
        dev_txt = (BENCH_DIR / "DEVIATIONS.md").read_text(encoding="utf-8")
        for needle in ("e158835740", "88500f9d04", "24 / 1 / 9 / 16", "23 / 2 / 7 / 18", "22 / 3 / 9 / 16"):
            self.assertIn(needle, dev_txt)


if __name__ == "__main__":
    unittest.main()
