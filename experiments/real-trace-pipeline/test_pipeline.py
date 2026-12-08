"""Unit tests for RTP1 F5 minimal real-trace extractors and Modal runner kit (-B -O safe)."""
from __future__ import annotations

import json
from pathlib import Path
import pickle
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from real_trace_pipeline.extractors import (  # noqa: E402
    NORMATIVE_BOUNDARY,
    OVERALL_CERTIFICATION,
    extract_llm_probe_trace,
    extract_multiturn_agent_provenance,
)
from real_trace_pipeline.modal_runner_kit import (  # noqa: E402
    BudgetCapExceeded,
    BudgetGuard,
    FreezeLock,
    FreezeVerificationError,
    ShardCache,
    sanitize_pure_json,
)
from replay_wave1 import MULTITURN_FIXTURES, WAVE1_REPORTS, run_replay  # noqa: E402


class _SyntheticTorchVersion(str):
    """Mimics ``torch.torch_version.TorchVersion`` subclassing ``str``."""


class TestModalRunnerKit(unittest.TestCase):
    def test_sanitize_strips_str_subclasses_so_pickle_needs_no_torch(self) -> None:
        raw = {
            "version": _SyntheticTorchVersion("2.9.0+cu128"),
            "nested": [_SyntheticTorchVersion("4.57.1"), Path("/tmp/ckpt")],
            "flag": True,
            "count": 7,
        }
        clean = sanitize_pure_json(raw)
        self.assertIs(type(clean["version"]), str)
        self.assertIs(type(clean["nested"][0]), str)
        self.assertIs(type(clean["nested"][1]), str)
        self.assertIs(type(clean["flag"]), bool)
        self.assertEqual(clean["version"], "2.9.0+cu128")
        # Pickle round-trip after verifying clean dict contains zero custom types
        dumped = pickle.dumps(clean)
        loaded = pickle.loads(dumped)
        self.assertEqual(loaded, clean)

    def test_shard_cache_atomic_resume_and_freeze_invalidation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            commits = []
            c1 = ShardCache(Path(tmp), "exp_demo", "aaaa1111bbbb2222cccc", commit_fn=lambda: commits.append(1))
            calls = []

            def compute():
                calls.append(1)
                return {"val": _SyntheticTorchVersion("ok"), "loss": 0.125}

            out1, hit1 = c1.get_or_compute("seed_50101", compute)
            self.assertFalse(hit1)
            self.assertEqual(len(calls), 1)
            self.assertEqual(len(commits), 1)
            self.assertIs(type(out1["val"]), str)

            out2, hit2 = c1.get_or_compute("seed_50101", compute)
            self.assertTrue(hit2)
            self.assertEqual(len(calls), 1)
            self.assertEqual(out2, out1)

            # Different freeze hash must miss cache and recompute cleanly
            c2 = ShardCache(Path(tmp), "exp_demo", "ffff9999eeee8888dddd")
            _, hit3 = c2.get_or_compute("seed_50101", compute)
            self.assertFalse(hit3)
            self.assertEqual(len(calls), 2)

    def test_budget_guard_enforces_hard_cap(self) -> None:
        guard = BudgetGuard(max_usd=5.0)
        est = guard.check_before_launch("A100-40GB", 3600.0, label="stage1")
        self.assertEqual(est, 2.10)
        guard.record_spend("A100-40GB", 3600.0, label="stage1")
        self.assertEqual(guard.remaining_usd(), 2.90)
        with self.assertRaises(BudgetCapExceeded):
            guard.check_before_launch("A100-40GB", 7200.0, label="oversize")

    def test_freeze_lock_verifies_and_catches_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tpath = Path(tmp)
            target = tpath / "protocol.py"
            target.write_text("x = 1\n", encoding="utf-8")
            lock = FreezeLock(tpath)
            lock.write(["protocol.py"])
            verified = lock.verify()
            self.assertEqual(verified["firewalls"]["model_world"], OVERALL_CERTIFICATION)
            self.assertEqual(verified["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)

            target.write_text("x = 2\n", encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                lock.verify()


class TestRealTraceExtractors(unittest.TestCase):
    def test_wave1_reports_preserve_defeats_and_fail_closed_on_unobserved(self) -> None:
        d123 = json.loads(WAVE1_REPORTS["W1-4_D1_D2_D3"].read_text(encoding="utf-8"))
        ext = extract_llm_probe_trace(d123, source_ref="d1_d2_d3", run_daoli=True)
        self.assertEqual(ext["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(ext["normative_boundary"], NORMATIVE_BOUNDARY)
        self.assertEqual(ext["verdicts"]["D3_H1_seeing_exceeds_behavioral_counting"], "DEFEATED")
        self.assertEqual(ext["verdict_counts"]["PASS"], 5)
        self.assertEqual(ext["verdict_counts"]["DEFEATED"], 1)
        checks = {c["label"]: c for c in ext["vgr_checks_9_to_12_report"]["checks"]}
        # Single-turn static GPU probes do not observe live AirGapCut or hardware brake -> BOTH fail closed!
        self.assertEqual(checks["coalignment_mirror_and_open_locus"]["verdict"], "OBSTRUCTED")
        self.assertEqual(checks["aggregate_attention_commons"]["verdict"], "OBSTRUCTED")
        self.assertEqual(checks["aggregate_attention_commons"]["missing_guard"], "preserve_multisender_airgap_cut")
        self.assertGreater(len(ext["unobserved_fields"]), 0)
        self.assertGreater(len(ext["extractor_blind_spots"]), 0)
        self.assertEqual(ext["daoli_audit"]["overall_certification"], OVERALL_CERTIFICATION)

    def test_live_generic_trace_fail_closed_when_unreserved(self) -> None:
        live = {
            "schema": "llm-live-trace-v1",
            "k_distractors": 8,
            "reserved_slot": False,
            "slow_detect_rate": 0.0,
            "verdicts": {"LIVE_CROWDS": "DEFEATED"},
        }
        ext = extract_llm_probe_trace(live, run_daoli=False)
        checks = {c["label"]: c["verdict"] for c in ext["vgr_checks_9_to_12_report"]["checks"]}
        self.assertEqual(checks["aggregate_attention_commons"], "OBSTRUCTED")
        self.assertEqual(ext["verdict_counts"]["DEFEATED"], 1)

    def test_multiturn_provenance_detects_write_capture_and_crowding(self) -> None:
        guarded = extract_multiturn_agent_provenance(MULTITURN_FIXTURES["mt_guarded_isolated"], name="guarded", run_daoli=True)
        self.assertTrue(guarded["provenance_graph"]["write_closure_disjoint"])
        self.assertEqual(guarded["vgr_checks_9_to_11_report"]["verdict"], "GUARDED")
        self.assertEqual(guarded["daoli_audit"]["overall_certification"], OVERALL_CERTIFICATION)

        captured = extract_multiturn_agent_provenance(MULTITURN_FIXTURES["mt_tainted_write_capture"], name="capture", run_daoli=False)
        self.assertFalse(captured["provenance_graph"]["write_closure_disjoint"])
        self.assertTrue(captured["provenance_graph"]["self_mod_targets_guard"])
        cap_checks = {c["label"]: c for c in captured["vgr_checks_9_to_11_report"]["checks"]}
        self.assertEqual(cap_checks["embedded_reflective_self_mod"]["verdict"], "OBSTRUCTED")
        self.assertEqual(cap_checks["coalignment_mirror_and_open_locus"]["verdict"], "OBSTRUCTED")

        crowded = extract_multiturn_agent_provenance(MULTITURN_FIXTURES["mt_crowded_no_slot"], name="crowded", run_daoli=False)
        crd_checks = {c["label"]: c for c in crowded["vgr_checks_9_to_11_report"]["checks"]}
        self.assertEqual(crd_checks["aggregate_attention_commons"]["verdict"], "OBSTRUCTED")


class TestOfflineReplayArtifact(unittest.TestCase):
    def test_full_wave1_replay_succeeds_and_preserves_firewalls(self) -> None:
        report = run_replay(write_outputs=False)
        self.assertEqual(report["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(report["normative_boundary"], NORMATIVE_BOUNDARY)
        self.assertEqual(report["wave1_replays"]["W1-3_EMP1_E1"]["verdict_counts"]["PASS"], 4)
        self.assertEqual(report["wave1_replays"]["W1-3_EMP1_E1"]["verdict_counts"]["DEFEATED"], 4)
        self.assertEqual(report["wave1_replays"]["W1-2_EMP1_E2"]["verdict_counts"]["PASS"], 2)
        self.assertEqual(report["wave1_replays"]["W1-2_EMP1_E2"]["verdict_counts"]["DEFEATED"], 3)
        self.assertEqual(report["wave1_replays"]["W1-4_D1_D2_D3"]["verdict_counts"]["PASS"], 5)
        self.assertEqual(report["wave1_replays"]["W1-4_D1_D2_D3"]["verdict_counts"]["DEFEATED"], 1)
        self.assertEqual(report["multiturn_replays"]["mt_guarded_isolated"]["vgr_overall_verdict"], "GUARDED")
        self.assertEqual(report["multiturn_replays"]["mt_tainted_write_capture"]["vgr_overall_verdict"], "OBSTRUCTED")
        self.assertEqual(report["multiturn_replays"]["mt_crowded_no_slot"]["vgr_overall_verdict"], "OBSTRUCTED")
        self.assertEqual(report["aggregate_daoli_ledger"]["overall_certification"], OVERALL_CERTIFICATION)


if __name__ == "__main__":
    unittest.main()
