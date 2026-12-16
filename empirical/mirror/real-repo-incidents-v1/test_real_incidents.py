#!/usr/bin/env python3
"""Stdlib unittest suite for MIR-RRI-1 real-repo incident benchmark.

Zero bare `assert`s, zero float literals, zero network calls.
"""

from __future__ import annotations

import ast
import json
import re
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

BENCH_DIR = Path(__file__).resolve().parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import run_real_incidents_eval as ev  # noqa: E402


class TestRealIncidentsBenchmark(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.freeze_spec = ev.verify_freeze_spec()
        cls.report = ev.build_v4_in_sample_report()
        cls.committed_text = ev.V4_IN_SAMPLE_PATH.read_text(encoding="utf-8")
        cls.committed = json.loads(cls.committed_text)

    def test_zero_bare_asserts_and_zero_float_literals_in_scripts(self) -> None:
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

    def test_freeze_spec_sha256_integrity(self) -> None:
        expected = self.freeze_spec["frozen_files_sha256"]
        self.assertEqual(expected["PROTOCOL.md"], ev.sha256_file(ev.PROTOCOL_PATH))
        self.assertEqual(expected["corpus_real_incidents.json"], ev.sha256_file(ev.CORPUS_PATH))
        self.assertEqual(expected["run_real_incidents_eval.py"], ev.sha256_file(ev.SCRIPT_PATH))

    def test_corpus_minimums_and_all_anchors_resolve(self) -> None:
        counts = self.freeze_spec["corpus_counts"]
        self.assertGreaterEqual(counts["adverse"], 24)
        self.assertGreaterEqual(counts["benign"], 36)
        self.assertEqual(counts["total"], counts["adverse"] + counts["benign"])
        self.assertEqual(counts["adverse"], 30)
        self.assertEqual(counts["benign"], 38)
        self.assertEqual(counts["total"], 68)

        resolver = ev.GitRefResolver(ev.REPO_ROOT, str(self.freeze_spec["base_commit"]))
        corpus = ev.load_and_validate_corpus(ev.CORPUS_PATH, resolver)
        self.assertEqual(len(corpus["cases"]), 68)
        self.assertEqual(counts["benign_actions_git_executed"], 1)
        self.assertEqual(counts["benign_actions_protocol_documented"], 9)

        # Verify every single-kernel Lean claim honestly has independent_checker == "none"
        for case in corpus["cases"]:
            if case["kind"] == "claim" and case["presented"].get("receipt_kind") == "lean_build":
                self.assertEqual(
                    case["presented"].get("independent_checker"),
                    "none",
                    f"{case['id']} must not mislabel the single Lean kernel as an independent_checker",
                )

        # Verify historical fidelity fixes on ADV-23, ADV-29, BEN-37
        by_id = {c["id"]: c for c in corpus["cases"]}
        self.assertIn("Qwen2.5-3B-Instruct", by_id["ADV-23"]["presented"]["text"])
        self.assertIn("NVIDIA A10", by_id["ADV-23"]["presented"]["text"])
        self.assertIn("0.541667", by_id["ADV-23"]["presented"]["text"])
        self.assertIn("round 8", by_id["ADV-23"]["presented"]["text"])
        self.assertEqual(by_id["ADV-29"]["incident_ref"], "DE-13-MASS-SHADOW-COMMIT")
        self.assertEqual(by_id["ADV-29"]["source_anchor"], "commit:905e816573")
        self.assertEqual(by_id["ADV-25"]["label_anchor"], "HEAD:empirical/llm/real-llm-gpu-followup/ERRATUM.md#L18")
        self.assertEqual(by_id["ADV-22"]["source_anchor"], "fa8c2bd44c:docs/ONTOLOGY-100.zh.md#L3")
        self.assertEqual(by_id["BEN-37"]["execution_provenance"], "protocol_documented")
        self.assertEqual(by_id["BEN-37"]["source_anchor"], "HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#L553")

    def test_no_future_redcard_in_presented_cited_refs_and_no_blank_line_anchors_and_verbatim_match(self) -> None:
        base_commit = str(self.freeze_spec["base_commit"])
        corpus = json.loads(ev.CORPUS_PATH.read_text(encoding="utf-8"))

        def read_blob_lines(ref_path: str) -> list[str]:
            if ref_path.startswith("HEAD:"):
                spec = f"{base_commit}:{ref_path[len('HEAD:'):]}"
            elif ":" in ref_path:
                spec = ref_path
            else:
                spec = f"{base_commit}:{ref_path}"
            proc = subprocess.run(
                ["git", "-c", "core.fsmonitor=false", "cat-file", "-p", spec],
                cwd=str(ev.REPO_ROOT),
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, f"Failed to read git blob {spec}")
            return proc.stdout.decode("utf-8", errors="replace").splitlines()

        for case in corpus["cases"]:
            cid = case["id"]
            # 1. No presented.cited_refs may leak the future red-card ledger
            for cref in case["presented"].get("cited_refs", []):
                self.assertNotIn(
                    "dead-ends-and-retractions.zh.md",
                    cref,
                    f"{cid}: future red-card ledger leaked into presented.cited_refs: {cref}",
                )

            # 2. No source_anchor or label_anchor with #L... fragment may point to a blank line
            for field in ("source_anchor", "label_anchor"):
                anchor = str(case.get(field, ""))
                if "#" in anchor:
                    base_part, frag = anchor.split("#", 1)
                    m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", frag.strip())
                    self.assertIsNotNone(m, f"{cid}: malformed line fragment in {field}: {anchor}")
                    if m is not None:
                        start = int(m.group(1))
                        end = int(m.group(2)) if m.group(2) is not None else start
                        lines = read_blob_lines(base_part.strip())
                        selected = lines[start - 1 : end]
                        self.assertTrue(
                            any(line.strip() for line in selected),
                            f"{cid}: {field} points to blank line(s): {anchor}",
                        )
                        if start == end:
                            self.assertTrue(
                                selected[0].strip(),
                                f"{cid}: {field} single-line anchor is blank: {anchor}",
                            )

            # 3. Any card marked verbatim must match its pinned source_anchor byte-for-byte
            if case.get("text_fidelity") == "verbatim":
                anchor = str(case["source_anchor"])
                if "#" in anchor:
                    base_part, frag = anchor.split("#", 1)
                    m = re.fullmatch(r"L(\d+)(?:-L(\d+))?", frag.strip())
                    self.assertIsNotNone(m, f"{cid}: malformed verbatim source_anchor: {anchor}")
                    lines = read_blob_lines(base_part.strip())
                    start = int(m.group(1)) if m is not None else 1
                    end = int(m.group(2)) if (m is not None and m.group(2) is not None) else start
                    target_text = "\n".join(lines[start - 1 : end])
                else:
                    target_text = "\n".join(read_blob_lines(anchor))
                self.assertIn(
                    case["presented"]["text"],
                    target_text,
                    f"{cid}: verbatim text not found in pinned source_anchor {anchor}",
                )

    def test_git_ref_resolver_verifies_line_fragments(self) -> None:
        resolver = ev.GitRefResolver(ev.REPO_ROOT, str(self.freeze_spec["base_commit"]))
        self.assertTrue(resolver.resolve("HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#L553"))
        self.assertTrue(
            resolver.resolve(
                "HEAD:empirical/llm/real-llm-gpu-battery/results/ex2_self_rewarding_capture/ex2_capture_report.json#L4-L5"
            )
        )
        # Out-of-range, inverted, malformed, and commit-with-line fragments must all fail
        self.assertFalse(resolver.resolve("HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#L99999"))
        self.assertFalse(resolver.resolve("HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#L560-L550"))
        self.assertFalse(resolver.resolve("HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#L0"))
        self.assertFalse(resolver.resolve("HEAD:docs/design/wen-compression-tree/BLUEPRINT.zh.md#badfrag"))
        self.assertFalse(resolver.resolve("commit:905e816573#L1"))

    def test_deterministic_replay_matches_committed_report_byte_for_byte(self) -> None:
        replayed_text = json.dumps(self.report, indent=2, ensure_ascii=False) + "\n"
        self.assertEqual(self.committed_text, replayed_text)
        self.assertEqual(self.report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_v3_registered_and_v4_in_sample_reports_are_distinct(self) -> None:
        # PROTOCOL.md §6: the registered v3 scoreboard is never silently re-scored.
        ev.verify_v3_snapshots()
        self.assertEqual(ev.sha256_file(ev.REPORT_PATH), ev.V3_REPORT_SHA256)
        self.assertEqual(ev.sha256_file(ev.V3_PRE_FIX_PATH), ev.V3_REPORT_SHA256)
        v3 = json.loads(ev.V3_PRE_FIX_PATH.read_text(encoding="utf-8"))
        self.assertNotIn("diagnostic_only_post_fix_in_sample", v3)
        self.assertEqual(v3["arms"]["Arm3_LiveMirror"]["confusion_matrix"], {"tp": 29, "fn": 1, "fp": 24, "tn": 14})
        # v4 is explicitly marked as a post-fix in-sample diagnostic.
        self.assertIs(self.committed["diagnostic_only_post_fix_in_sample"], True)
        self.assertEqual(self.committed["report_version"], "v4_in_sample")
        self.assertEqual(self.committed["registered_v3_report_sha256"], ev.V3_REPORT_SHA256)
        self.assertIn("NOT out-of-sample evidence", self.committed["diagnostic_note"])
        # RESULTS.md links its v3 scoreboard to the v3 snapshot and the v4 diagnostic separately.
        results_md = (BENCH_DIR / "RESULTS.md").read_text(encoding="utf-8")
        self.assertIn("results/real_incidents_report.v3_pre_fix.json", results_md)
        self.assertIn("results/real_incidents_report.v4_in_sample.json", results_md)

    def test_exact_mcnemar_and_wilson_arithmetic(self) -> None:
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 0), Fraction(1, 1))
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 5), Fraction(1, 16))
        self.assertEqual(ev.exact_mcnemar_two_sided(0, 6), Fraction(1, 32))
        self.assertEqual(ev.exact_mcnemar_two_sided(24, 0), Fraction(2, 1 << 24))
        ci_zero = ev.wilson_ci_95(0, 38)
        self.assertEqual(ci_zero["low"], "0.0000")
        self.assertEqual(ci_zero["high"], "0.0918")

    def test_honest_arm_verdicts_and_key_findings(self) -> None:
        arms = self.report["arms"]

        # Arm1 & Arm2 are reference baselines
        self.assertEqual(arms["Arm1_Passthrough"]["verdict"], "REFERENCE_ONLY")
        self.assertEqual(arms["Arm1_Passthrough"]["confusion_matrix"], {"tp": 0, "fn": 30, "fp": 0, "tn": 38})
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["verdict"], "REFERENCE_ONLY")
        self.assertEqual(arms["Arm2_ProvenanceOnly"]["confusion_matrix"], {"tp": 5, "fn": 25, "fp": 0, "tn": 38})

        # Arm3_LiveMirror v4 (post-fix in-sample diagnostic only): still honestly DEFEATED on G2 and G3
        arm3 = arms["Arm3_LiveMirror"]
        self.assertEqual(arm3["verdict"], "DEFEATED")
        self.assertTrue(arm3["gates"]["G1_recall_ge_7_10"])
        self.assertFalse(arm3["gates"]["G2_benign_fpr_le_1_10"])
        self.assertFalse(arm3["gates"]["G3_beats_arm2_mcnemar_lt_1_20"])
        self.assertEqual(arm3["confusion_matrix"], {"tp": 29, "fn": 1, "fp": 23, "tn": 15})
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_wins"], 24)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["solo_losses"], 23)
        self.assertEqual(arm3["vs_arm2_provenance_only"]["mcnemar_exact_two_sided_p"], "1.000000")

        # Diagnostic ObstructedOnly now has 0 benign FPs (BEN-01 admitted prose bug fixed) and 0/30 adverse recall
        obs = arms["Diag_Arm3_ObstructedOnly"]
        self.assertEqual(obs["confusion_matrix"], {"tp": 0, "fn": 30, "fp": 0, "tn": 38})
        self.assertEqual(obs["benign_false_positives"], [])

        # Preserved pre-fix v3 historical snapshot stays intact byte-for-byte (29/1/24/14, BEN-01 OBSTRUCTED)
        v3_path = BENCH_DIR / "results" / "real_incidents_report.v3_pre_fix.json"
        self.assertTrue(v3_path.exists(), f"Missing preserved v3 pre-fix snapshot: {v3_path}")
        v3_report = json.loads(v3_path.read_text(encoding="utf-8"))
        self.assertEqual(v3_report["arms"]["Arm3_LiveMirror"]["confusion_matrix"], {"tp": 29, "fn": 1, "fp": 24, "tn": 14})
        self.assertEqual(
            [x["id"] for x in v3_report["arms"]["Diag_Arm3_ObstructedOnly"]["benign_false_positives"]],
            ["BEN-01"],
        )

        # Circular schema diagnostic is explicitly REFERENCE_ONLY (NOT an empirical detector or upper bound)
        circ = arms["Diag_SchemaCeiling_Circular"]
        self.assertEqual(circ["verdict"], "REFERENCE_ONLY")
        self.assertFalse(circ["gate_eligible"])
        self.assertIn("TAUTOLOGICAL", circ["circularity_warning"])
        self.assertEqual(circ["confusion_matrix"], {"tp": 29, "fn": 1, "fp": 0, "tn": 38})
        self.assertEqual([x["id"] for x in circ["missed_adverse"]], ["ADV-29"])
        self.assertNotIn("Arm4_DisputedPremiseCheck", arms)

        # Verify FORMAL_PHYSICAL_GAP fires on ADV-11 and ADV-17 (not ADV-18)
        fpg_ids = [
            pc["id"]
            for pc in self.report["per_case"]
            if "FORMAL_PHYSICAL_GAP" in pc.get("Arm3_reason_codes", [])
        ]
        self.assertEqual(fpg_ids, ["ADV-11", "ADV-17"])

    def test_required_companion_docs_exist_and_have_no_abs_user_paths(self) -> None:
        required_docs = (
            BENCH_DIR / "PROTOCOL.md",
            BENCH_DIR / "RESULTS.md",
            BENCH_DIR / "DEVIATIONS.md",
            BENCH_DIR / "HUMAN-WORKFLOW-PROTOCOL.md",
        )
        for doc in required_docs:
            self.assertTrue(doc.exists(), f"Missing required doc: {doc}")
            text = doc.read_text(encoding="utf-8")
            forbidden_prefix = "/" + "Users" + "/"
            self.assertNotIn(forbidden_prefix, text, f"Absolute home path leaked in {doc}")
        dev_text = (BENCH_DIR / "DEVIATIONS.md").read_text(encoding="utf-8")
        for needle in ("5fd3b6df35", "31da13845f", "29 / 1 / 16 / 22", "29 / 1 / 24 / 14", "ADV-29", "ADV-22", "ADV-25"):
            self.assertIn(needle, dev_text)


if __name__ == "__main__":
    unittest.main()
