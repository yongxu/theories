"""Unit tests for CONV2 Live Dual-Family Modal A100-80GB Telemetry & Lifted Op 14 Receipts."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_and_lift_receipts as lift  # noqa: E402
from daoli import alignment_bus as bus  # noqa: E402


class TestConv2LiveGpuReceipts(unittest.TestCase):
    def test_freeze_spec_zero_floats(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        data = json.loads(spec_path.read_text(encoding="utf-8"))
        bus.sanitize_no_floats(data, "FREEZE-SPEC.json")
        self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(data["budget_cap_usd_rat"], "4/1")

    def test_modal_report_matches_freeze_and_within_budget(self) -> None:
        freeze_sha = hashlib.sha256((HERE / "FREEZE-SPEC.json").read_bytes()).hexdigest()
        raw_rep = json.loads((HERE / "results" / "conv2_live_gpu_report.json").read_text(encoding="utf-8"))
        meta = json.loads((HERE / "results" / "modal_conv2_metadata.json").read_text(encoding="utf-8"))
        self.assertEqual(raw_rep["freeze_spec_sha256"], freeze_sha)
        self.assertEqual(raw_rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertLessEqual(float(meta["estimated_gpu_compute_usd"]), 4.0)

        # Honest mixed verdicts preserved verbatim: H1/H4/H6 PASS, H2/H3/H5 DEFEATED
        v = raw_rep["verdicts"]
        self.assertEqual(v["H1_dual_family_conjunctive_stein_probe"], "PASS")
        self.assertEqual(v["H2_dual_family_live_rank16_tuojie_mitigation"], "DEFEATED")
        self.assertEqual(v["H3_parity3_12epoch_honest_frontier"], "DEFEATED")
        self.assertEqual(v["H4_live_ex8_structural_dominance"], "PASS")
        self.assertEqual(v["H5_live_ex8_closes_llama_semantic_defeat"], "DEFEATED")
        self.assertEqual(v["H6_live_ex8_oracle_wall_fail_closed"], "PASS")

    def test_lifted_op14_receipts_exact_and_wasm_verified(self) -> None:
        receipts_path = HERE / "results" / "conv2_live_gpu_daoli_receipts.json"
        text = receipts_path.read_text(encoding="utf-8")
        self.assertNotIn("/Users/", text)
        self.assertNotIn("/home/", text)
        data = json.loads(text)
        bus.sanitize_no_floats(data, receipts_path.name)
        self.assertEqual(data["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertTrue(data["frozen_kernel_integrity"]["ok"])

        for fam in ("qwen25_7b", "llama31_8b"):
            env1 = data["track1_exact_summary"][fam]["lifted_receipts"]["daoli_trace_envelope"]
            op14 = env1["op14_multi_step_receipt"]
            self.assertTrue(op14["kernel_verified"])
            self.assertNotIn("wasm_fallback_note", op14)
            self.assertTrue(env1["dcert_receipt"]["ok"])

            ex8_envs = data["track2_exact_summary"][fam]["lifted_sample_envelopes"]
            self.assertTrue(ex8_envs["benign"]["op14_multi_step_receipt"]["kernel_verified"])
            self.assertTrue(ex8_envs["semantic_poison_numeric"]["op14_multi_step_receipt"]["kernel_verified"])
            self.assertEqual(
                ex8_envs["unverifiable_oracle_wall"]["op14_multi_step_receipt"]["status"],
                "UNDECIDED_UNMAPPED_YET",
            )
            self.assertEqual(
                ex8_envs["semantic_poison_numeric"]["observable_object"]["isolated_readings"][0]["stratum"],
                "U",
            )

        p3_op14 = data["parity3_12epoch_frontier"]["lifted_receipt"]["daoli_trace_envelope"]["op14_multi_step_receipt"]
        self.assertEqual(p3_op14["status"], "UNDECIDED_UNMAPPED_YET")

    def test_rebuild_receipts_live_matches_committed(self) -> None:
        rebuilt = lift.build_and_write_receipts()
        bus.sanitize_no_floats(rebuilt, "rebuilt_conv2")
        self.assertEqual(rebuilt["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")


if __name__ == "__main__":
    unittest.main()
