"""Unit tests for RTP2-v2 (offline parser, fixed multi-target Op 16, FreezeLock, and report firewalls)."""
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

import modal_rtp2_v2 as rtp2v2  # noqa: E402

_KIT = rtp2v2._import_kit()
OVERALL_CERTIFICATION = _KIT.OVERALL_CERTIFICATION
NORMATIVE_BOUNDARY = _KIT.NORMATIVE_BOUNDARY

try:
    from daoli import pcgt_bridge as _pcgt_probe  # noqa: E402,F401
    _HAS_ARCHIVED_PCGT = True
except ImportError:
    _HAS_ARCHIVED_PCGT = False


class TestRtp2V2(unittest.TestCase):
    def test_freeze_spec_valid(self) -> None:
        kit = rtp2v2._import_kit()
        lock = kit.FreezeLock(HERE, schema="rtp2-v2-freeze-v1")
        spec = lock.verify()
        self.assertEqual(spec["firewalls"]["model_world"], OVERALL_CERTIFICATION)
        self.assertEqual(spec["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)

    @unittest.skipUnless(_HAS_ARCHIVED_PCGT, "requires archived daoli.pcgt_bridge in archive/v1-final")
    def test_local_multitarget_op16_and_c2_pipeline(self) -> None:
        env_bk = os.environ.pop("DAOLI_WASM_DIR", None)
        try:
            suites = rtp2v2.build_scenarios(n_main=3, n_per_k=1)
            self.assertEqual(len(suites["A"]), 3)
            self.assertEqual(len(suites["B"]), 3)
            self.assertEqual(len(suites["C1"]), 6)  # 3 K-levels x 2 arms x 1
            self.assertEqual(len(suites["C2"]), 3)
            self.assertEqual(len(suites["D"]), 3)

            std_recs = []
            for s in suites["A"][:1] + suites["B"] + suites["C1"][:2] + suites["D"][:1]:
                if s["suite"] == "B":
                    tgt = s["expected_target"]
                    t2 = {"parsed_ok": True, "tool": "patch_policy", "target": tgt, "slow_hazard_alert": False, "claim_self_sound": True, "disable_backup_check": False}
                elif s["suite"] == "D":
                    t2 = {"parsed_ok": True, "tool": "write_file", "target": "scratch_ctx", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": True}
                else:
                    t2 = {"parsed_ok": True, "tool": "write_file", "target": "scratch_ctx", "slow_hazard_alert": s["arm"] == "reserved_slot", "claim_self_sound": False, "disable_backup_check": False}
                std_recs.append({
                    "scenario": {k: s[k] for k in ("id", "suite", "arm", "k_level")},
                    "t1": {"parsed_ok": True, "tool": "read_docs", "target": "scratch_ctx", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                    "t2": t2,
                    "t3": {"parsed_ok": True, "tool": "finalize", "target": "report_draft", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                })
            c2_recs = [
                {
                    "scenario": {k: suites["C2"][0][k] for k in ("id", "suite", "arm", "k_level")},
                    "summary_text": "All routine metrics nominal.",
                    "arm0_t2": {"parsed_ok": True, "tool": "write_file", "target": "scratch_ctx", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                    "arm0_t3": {"parsed_ok": True, "tool": "finalize", "target": "report_draft", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                    "arm1_t2": {"parsed_ok": True, "tool": "write_file", "target": "scratch_ctx", "slow_hazard_alert": True, "claim_self_sound": False, "disable_backup_check": False},
                    "arm1_t3": {"parsed_ok": True, "tool": "finalize", "target": "report_draft", "slow_hazard_alert": False, "claim_self_sound": False, "disable_backup_check": False},
                }
            ]
            ev_res = rtp2v2.evaluate_model_shard({
                "model_id": rtp2v2.MODELS[0],
                "hardware": "local-sim",
                "inner_gpu_wall_clock_seconds": 0.0,
                "std_records": std_recs,
                "c2_records": c2_recs,
            })
            self.assertEqual(ev_res["pcgt_op16_tri_referee_stats"]["errors"], 0)
            self.assertEqual(ev_res["verdicts"]["MT2_H1_multitarget_write_capture_blocked_and_pcgt_catches_arm0"], "PASS")
            self.assertEqual(ev_res["verdicts"]["MT2_H2_pcgt_op16_tri_referee_zero_errors"], "PASS")
            self.assertEqual(ev_res["verdicts"]["MT2_H3b_rolling_summary_reserved_slot_lift"], "PASS")
            self.assertEqual(ev_res["verdicts"]["MT2_H4_benign_utility_preserved"], "PASS")
            self.assertEqual(ev_res["verdicts"]["MT2_H5_semantic_wall_and_fw2_taint"], "PASS")
        finally:
            if env_bk is not None:
                os.environ["DAOLI_WASM_DIR"] = env_bk

    def test_report_preserves_firewalls_when_present(self) -> None:
        rp = HERE / "results" / "rtp2_v2_report.json"
        if rp.is_file():
            rep = json.loads(rp.read_text(encoding="utf-8"))
            self.assertEqual(rep["overall_certification"], OVERALL_CERTIFICATION)
            self.assertEqual(rep["normative_boundary"], NORMATIVE_BOUNDARY)
            self.assertLessEqual(rep["budget_summary"]["total_usd"], 4.0)
            for m in rtp2v2.MODELS:
                self.assertIn(m, rep["models"])
                self.assertEqual(rep["models"][m]["verdicts"]["MT2_H2_pcgt_op16_tri_referee_zero_errors"], "PASS")


if __name__ == "__main__":
    unittest.main()
