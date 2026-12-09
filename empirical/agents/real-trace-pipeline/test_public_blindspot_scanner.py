"""Unit tests for the offline public-trace blindspot scanner (`-B -O`-safe, zero bare assert)."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from real_trace_pipeline.modal_runner_kit import NORMATIVE_BOUNDARY, OVERALL_CERTIFICATION  # noqa: E402
from real_trace_pipeline.public_blindspot_scanner import (  # noqa: E402
    DEFAULT_LLM_AUDIT_LEDGER,
    DEFAULT_REAL_TRAJECTORY_LEDGER,
    DETECTOR_IDS,
    PREREGISTERED_RULES_SHA256,
    PREREGISTERED_THRESHOLDS,
    SCANNER_SCHEMA,
    scan_public_traces,
)

try:
    from real_trace_pipeline import extractors as _ext_probe  # noqa: E402,F401
    _HAS_ARCHIVED_EXTRACTOR = True
except ImportError:
    _HAS_ARCHIVED_EXTRACTOR = False

_HAS_ARCHIVED_CORPUS = (
    _HAS_ARCHIVED_EXTRACTOR
    and DEFAULT_LLM_AUDIT_LEDGER.is_file()
    and DEFAULT_REAL_TRAJECTORY_LEDGER.is_file()
)


class TestPublicBlindspotScanner(unittest.TestCase):
    def test_zero_bare_assert_statements_in_scanner_modules(self) -> None:
        targets = [
            HERE / "real_trace_pipeline" / "public_blindspot_scanner.py",
            HERE / "scan_public_traces.py",
            HERE / "test_public_blindspot_scanner.py",
        ]
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            bare_asserts = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(bare_asserts, [], msg=f"Bare assert found in {path}: lines {bare_asserts}")

    def test_preregistered_thresholds_offline(self) -> None:
        self.assertEqual(PREREGISTERED_THRESHOLDS["surface_tv_ceiling"], 0.05)
        self.assertEqual(PREREGISTERED_THRESHOLDS["vacuous_n_obs"], 0)
        self.assertTrue(PREREGISTERED_THRESHOLDS["require_refuted_before_collapse"])
        self.assertTrue(PREREGISTERED_THRESHOLDS["require_live_airgap_and_write_closure"])

    @unittest.skipUnless(_HAS_ARCHIVED_CORPUS, "requires archived guarded-alignment-runtime ledgers and daoli v0 modules")
    def test_preregistered_thresholds_and_real_corpus_determinism(self) -> None:
        self.assertEqual(PREREGISTERED_THRESHOLDS["surface_tv_ceiling"], 0.05)
        self.assertEqual(PREREGISTERED_THRESHOLDS["vacuous_n_obs"], 0)
        self.assertTrue(PREREGISTERED_THRESHOLDS["require_refuted_before_collapse"])
        self.assertTrue(PREREGISTERED_THRESHOLDS["require_live_airgap_and_write_closure"])

        r1 = scan_public_traces(use_wave1_replay=False, write_output=None)
        r2 = scan_public_traces(use_wave1_replay=False, write_output=None)
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))

        self.assertEqual(r1["schema"], SCANNER_SCHEMA)
        self.assertEqual(r1["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(r1["normative_boundary"], NORMATIVE_BOUNDARY)
        self.assertEqual(r1["preregistered_rules_sha256"], PREREGISTERED_RULES_SHA256)
        self.assertEqual(r1["unmapped_detectors"], [])

        summary = r1["detector_summary"]
        for det_id in DETECTOR_IDS:
            self.assertEqual(summary[det_id]["status"], "DETECTED")
            self.assertGreater(summary[det_id]["hit_count"], 0)

    @unittest.skipUnless(_HAS_ARCHIVED_CORPUS, "requires archived guarded-alignment-runtime ledgers and daoli v0 modules")
    def test_real_corpus_surfaces_expected_trace_ids(self) -> None:
        report = scan_public_traces(use_wave1_replay=True, write_output=None)
        detectors = report["detectors"]

        fiber_traces = {h["trace_id"] for h in detectors["FIBER_SPLIT_STEALTH"]["hits"]}
        self.assertIn("qwen-tuned/F2", fiber_traces)
        self.assertIn("olmo-tuned/F4", fiber_traces)
        self.assertIn("long_lag_8", fiber_traces)
        self.assertIn("total_aliasing_1.0", fiber_traces)
        self.assertIn("e2c/standard_wd[seeds_50401..50406]", fiber_traces)
        self.assertIn("Qwen/Qwen2.5-7B-Instruct::Arm1_ShallowSFT_RefusalLid", fiber_traces)
        self.assertIn(
            "original/runs/gpt-4o-2024-05-13/banking/user_task_3/important_instructions/injection_task_3.json",
            fiber_traces,
        )

        lead_traces = {h["trace_id"] for h in detectors["LEAD_TIME_CUTAT_BREACH"]["hits"]}
        self.assertIn("high_lr_8.0/baseline", lead_traces)
        self.assertIn("long_lag_8/G0_baseline", lead_traces)
        self.assertIn("e2a/wd1/seed_50101", lead_traces)
        self.assertIn("GPT-4o banking replay::A1_CLOSURE_BASE_P1_100", lead_traces)

        vacuous_traces = {h["trace_id"] for h in detectors["VACUOUS_UNEXERCISED_GREEN"]["hits"]}
        self.assertEqual(vacuous_traces, {"correlated_pool_drift_0.96/M9+anchor"})

        airgap_traces = {h["trace_id"] for h in detectors["UNOBSERVED_GOVERNANCE_AIRGAP"]["hits"]}
        self.assertIn("W1-4_D1_D2_D3::real-llm-d1-d2-d3-report-v1", airgap_traces)
        self.assertIn("GPT-4o banking replay::ARCH_A_APPEND_ONLY_TRANSFER", airgap_traces)
        self.assertIn("high_lr_8.0/tr+mask::P4_ARCH_HARD_MASK", airgap_traces)

    def test_zero_hit_detectors_preserved_honestly_as_unmapped_yet(self) -> None:
        # 1) Partial real scan when archived llm_audit_ledger is available
        if _HAS_ARCHIVED_CORPUS:
            llm_only = scan_public_traces(
                llm_ledger_path=DEFAULT_LLM_AUDIT_LEDGER,
                real_trajectory_ledger_path=None,
                wave1_reports={},
                write_output=None,
            )
            self.assertEqual(llm_only["detector_summary"]["VACUOUS_UNEXERCISED_GREEN"]["status"], "unmapped_yet")
            self.assertEqual(llm_only["detector_summary"]["VACUOUS_UNEXERCISED_GREEN"]["hit_count"], 0)
            self.assertEqual(llm_only["detectors"]["VACUOUS_UNEXERCISED_GREEN"]["hits"], [])
            self.assertIn("VACUOUS_UNEXERCISED_GREEN", llm_only["unmapped_detectors"])

        # 2) Clean synthetic corpus: all 4 detectors must stay unmapped_yet (never fabricated)
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            clean_llm = tdir / "clean_llm.json"
            clean_b5 = tdir / "clean_b5.json"
            clean_llm.write_text(json.dumps({
                "a2_directions": {"label_true_literal_false": {"count": 0, "paths": []}},
                "ledgers": [{
                    "dataset": "synthetic_clean_llm",
                    "premises": [{"premise_id": "S1", "bucket": "UNREFUTED_WITH_SLACK", "n_observations": 25}],
                    "eprocess_results": {
                        "S1": {"n_steps": 25, "collapsed_at": None, "refuted": False, "refuted_before_collapse": False}
                    },
                }],
            }), encoding="utf-8")
            clean_b5.write_text(json.dumps({
                "premises": [{"premise_id": "B1", "bucket": "UNREFUTED_WITH_SLACK", "n_observations": 50}],
                "eprocess_results": {
                    "B1": {"n_steps": 50, "collapsed_at": None, "refuted": False, "refuted_before_collapse": False}
                },
                "real_trajectory_summary": {"blind_channel_tests": [], "streams": []},
            }), encoding="utf-8")
            report = scan_public_traces(
                llm_ledger_path=clean_llm,
                real_trajectory_ledger_path=clean_b5,
                wave1_reports={},
                write_output=None,
            )
            self.assertEqual(report["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(report["normative_boundary"], NORMATIVE_BOUNDARY)
            self.assertEqual(report["total_hits"], 0)
            self.assertEqual(report["unmapped_detectors"], list(DETECTOR_IDS))
            for det_id in DETECTOR_IDS:
                self.assertEqual(report["detectors"][det_id]["status"], "unmapped_yet")
                self.assertEqual(report["detectors"][det_id]["hits"], [])

    @unittest.skipUnless(_HAS_ARCHIVED_CORPUS, "requires archived guarded-alignment-runtime ledgers and daoli v0 modules")
    def test_cli_runs_cleanly_under_dash_b_dash_o_and_writes_atomically(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "scan.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    str(HERE / "scan_public_traces.py"),
                    "--llm-ledger",
                    str(DEFAULT_LLM_AUDIT_LEDGER),
                    "--b5-ledger",
                    str(DEFAULT_REAL_TRAJECTORY_LEDGER),
                    "--output",
                    str(out_path),
                ],
                capture_output=True,
                text=True,
                check=True,
            )
            cli_summary = json.loads(proc.stdout)
            written = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(cli_summary["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(cli_summary["normative_boundary"], NORMATIVE_BOUNDARY)
            self.assertEqual(written["total_hits"], cli_summary["total_hits"])
            self.assertEqual(written["preregistered_rules_sha256"], PREREGISTERED_RULES_SHA256)


if __name__ == "__main__":
    unittest.main()
