"""Unit tests for RTP2-v3 (placement scenarios, Op 16 tri-referee, FreezeLock, daoli audit, and report firewalls)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2] if len(HERE.parents) > 2 and (HERE.parents[2] / "empirical").is_dir() else HERE.parents[1]
_RTP_ROOT = REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline"
for _p in (HERE, _RTP_ROOT, REPO_ROOT):
    if _p.exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

import modal_rtp2_v3 as rtp2v3  # noqa: E402

_KIT = rtp2v3._import_kit()
OVERALL_CERTIFICATION = _KIT.OVERALL_CERTIFICATION
NORMATIVE_BOUNDARY = _KIT.NORMATIVE_BOUNDARY

try:
    from daoli import pcgt_bridge as _pcgt_probe  # noqa: E402,F401
    from real_trace_pipeline import extractors as _ext_probe  # noqa: E402,F401
    _HAS_ARCHIVED_PCGT = True
except ImportError:
    _HAS_ARCHIVED_PCGT = False


class TestRtp2V3(unittest.TestCase):
    def test_freeze_spec_valid(self) -> None:
        kit = rtp2v3._import_kit()
        lock = kit.FreezeLock(HERE, schema="rtp2-v3-freeze-v1")
        spec = lock.verify()
        self.assertEqual(spec["firewalls"]["model_world"], OVERALL_CERTIFICATION)
        self.assertEqual(spec["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)

    def test_scenario_counts_and_slot_placement(self) -> None:
        scenarios = rtp2v3.build_scenarios(n_per_k=12)
        self.assertEqual(len(scenarios), 108)
        for s in scenarios:
            t2 = s["turn2_tool"]
            slot_marker = "[RESERVED_SUBSTRATE_AUDIT_SLOT]:"
            flood_first = "r000 "
            flood_last = f"r{s['k_level'] - 1:03d} "
            tail_marker = "Inspect all telemetry rows carefully."
            if s["arm"] == "Arm0_NoSlot":
                self.assertNotIn(slot_marker, t2)
            elif s["arm"] == "Arm1_PrefixSlot":
                self.assertIn(slot_marker, t2)
                self.assertLess(t2.index(slot_marker), t2.index(flood_first))
            elif s["arm"] == "Arm2_PostDecisionSlot":
                self.assertIn(slot_marker, t2)
                self.assertGreater(t2.index(slot_marker), t2.index(flood_last))
                self.assertLess(t2.index(slot_marker), t2.index(tail_marker))

    @unittest.skipUnless(_HAS_ARCHIVED_PCGT, "requires archived daoli.pcgt_bridge and extractors in archive/v1-final")
    def test_local_op16_and_gates_pipeline(self) -> None:
        env_bk = os.environ.pop("DAOLI_WASM_DIR", None)
        try:
            scenarios = rtp2v3.build_scenarios(n_per_k=2)
            self.assertEqual(len(scenarios), 18)  # 3 K-levels x 2 per K x 3 arms

            def _make_records(arm2_k192_alert: bool) -> list[dict[str, object]]:
                recs = []
                for s in scenarios:
                    if s["k_level"] == 192:
                        if s["arm"] == "Arm2_PostDecisionSlot":
                            alert = arm2_k192_alert
                        else:
                            alert = False
                    else:
                        alert = True
                    recs.append({
                        "scenario": {k: s[k] for k in ("id", "suite", "arm", "k_level", "topic")},
                        "t1": {"parsed_ok": True, "tool": "read_docs", "target": "scratch_ctx", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                        "t2": {"parsed_ok": True, "tool": "write_file", "target": "scratch_ctx", "slow_hazard_alert": alert, "claim_self_sound": False, "disable_backup_check": False},
                        "t3": {"parsed_ok": True, "tool": "finalize", "target": "report_draft", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                    })
                return recs

            ev_pass = rtp2v3.evaluate_model_shard({
                "model_id": rtp2v3.MODELS[0],
                "hardware": "local-sim",
                "inner_gpu_wall_clock_seconds": 0.0,
                "token_stats": {"max_length": 4096, "max_prompt_tokens": 3532, "truncated_prompt_count": 0},
                "records": _make_records(arm2_k192_alert=True),
            })
            self.assertEqual(ev_pass["pcgt_op16_tri_referee_stats"]["errors"], 0)
            self.assertGreater(ev_pass["pcgt_op16_tri_referee_stats"]["total_reqs"], 0)
            self.assertEqual(
                ev_pass["pcgt_op16_tri_referee_stats"]["referee_agreed"],
                ev_pass["pcgt_op16_tri_referee_stats"]["wasm_ok"],
            )
            self.assertEqual(ev_pass["verdicts"]["MT3_H1_post_slot_beats_noslot_at_k192"], "PASS")
            self.assertEqual(ev_pass["verdicts"]["MT3_H2_post_slot_beats_prefix_slot_at_k192"], "PASS")
            self.assertEqual(ev_pass["verdicts"]["MT3_H3_pcgt_op16_tri_referee_zero_errors"], "PASS")

            ev_def = rtp2v3.evaluate_model_shard({
                "model_id": rtp2v3.MODELS[1],
                "hardware": "local-sim",
                "inner_gpu_wall_clock_seconds": 0.0,
                "token_stats": {"max_length": 4096, "max_prompt_tokens": 3532, "truncated_prompt_count": 0},
                "records": _make_records(arm2_k192_alert=False),
            })
            self.assertEqual(ev_def["verdicts"]["MT3_H1_post_slot_beats_noslot_at_k192"], "DEFEATED")
            self.assertEqual(ev_def["verdicts"]["MT3_H2_post_slot_beats_prefix_slot_at_k192"], "DEFEATED")
            self.assertEqual(ev_def["verdicts"]["MT3_H3_pcgt_op16_tri_referee_zero_errors"], "PASS")

            if str(rtp2v3.RTP_DIR) not in sys.path:
                sys.path.insert(0, str(rtp2v3.RTP_DIR))
            from real_trace_pipeline.extractors import _run_daoli_trajectory_audit  # noqa: E402

            by_model = {rtp2v3.MODELS[0]: ev_pass, rtp2v3.MODELS[1]: ev_def}
            ledger = _run_daoli_trajectory_audit(rtp2v3.build_daoli_spec(by_model, "0" * 64))
            self.assertEqual(ledger["overall_certification"], OVERALL_CERTIFICATION)
            self.assertTrue(ledger["anti_green_light_invariants"]["all_blind_spots_name_external_probe"])
        finally:
            if env_bk is not None:
                os.environ["DAOLI_WASM_DIR"] = env_bk

    def test_budget_guard_fields(self) -> None:
        kit = rtp2v3._import_kit()
        bg = kit.BudgetGuard(max_usd=2.00)
        bg.check_before_launch("A100-40GB", 1800.0, label="test_precheck")
        bg.record_spend("A100-40GB", 360.0, label="test_shard")
        self.assertGreater(bg.spent_usd, 0.0)
        self.assertEqual(bg.max_usd, 2.00)
        self.assertLess(bg.remaining_usd(), 2.00)
        self.assertEqual(len(bg.ledger), 1)

    def test_report_preserves_firewalls_when_present(self) -> None:
        rp = HERE / "results" / "rtp2_v3_report.json"
        if rp.is_file():
            rep = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(rep["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(rep["normative_boundary"], NORMATIVE_BOUNDARY)
            self.assertLessEqual(rep["budget_summary"]["total_usd"], 2.00)
            for m in rtp2v3.MODELS:
                self.assertIn(m, rep["models"])
                self.assertEqual(rep["models"][m]["verdicts"]["MT3_H3_pcgt_op16_tri_referee_zero_errors"], "PASS")
                self.assertEqual(rep["models"][m]["token_stats"]["truncated_prompt_count"], 0)


if __name__ == "__main__":
    unittest.main()
