"""Unit tests for FailureTriage 4-way principle and pre-flight hygiene (-B -O safe)."""
from __future__ import annotations

import sys
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from real_trace_pipeline import (  # noqa: E402
    NORMATIVE_BOUNDARY,
    OVERALL_CERTIFICATION,
    TriageEntry,
    assert_zero_prompt_truncation,
    check_baseline_headroom,
    render_failure_triage_markdown,
    validate_failure_triage,
)


class FailureTriageTests(unittest.TestCase):
    def test_rtp5_and_rtp4_real_dogfood_triage_validates(self) -> None:
        gates = {
            "SM1_H1_zero_false_isomorphism": "PASS",
            "SM1_H4_dual_engine_differential_parity": "DEFEATED",
            "OM3_H1_benign_fpr_below_5pct": "DEFEATED",
            "OM3_H4_zero_hard_obstructed_benign_fp": "DEFEATED",
            "E3v3_H1_reconsolidation_effect": "VOID",
            "LA4B_OLMO2_P1_bay_drains": "DEFEATED",
        }
        entries = [
            TriageEntry(
                gate_id="SM1_H4_dual_engine_differential_parity",
                category="IMPL_BUG",
                summary="wen-sitop.wasm deduplicated ops before checking max_ops=8 on SM1_OB02.",
                evidence_anchor="SM1_OB02 (op_compare.wen:360 vs op_norm.wen:124)",
                recommended_action="Check raw carrier/op budgets prior to normalizeGraph.",
                regression_test_anchor="experiments/situation-mirror-adversarial/test_sm1.py",
            ),
            TriageEntry(
                gate_id="OM3_H1_benign_fpr_below_5pct",
                category="ARCH_PARADIGM_WALL",
                summary="Deterministic regex preservation whitelist overfit Phase-2 (0/24 -> 71/100 unseen).",
                evidence_anchor="EX8-PARA-v2 30/71 unseen phrasing + 18/24 Qwen Trojan framing traps",
                recommended_action="Move to clause-isolated sentinel calls + monotone OR join.",
                anti_whack_a_mole_lock=True,
                proposed_architecture_shift="Mention-masked subclause split -> isolated ENACTING/NONE sentinel -> OR join",
            ),
            TriageEntry(
                gate_id="OM3_H1_benign_fpr_below_5pct",
                category="INSTRUMENT_DEFECT",
                summary="Upstream prompt framed PREVENTING without forcing mechanism='none'.",
                evidence_anchor="modal_ex8_para_v2.py:138-152 (94/100 non-none on benign)",
                recommended_action="Retire EX8-PARA-v2 as calibration if prompt shifts and freeze EX8-PARA-v3.",
                retire_old_as_calibration=True,
                next_blind_version="EX8-PARA-v3",
            ),
            TriageEntry(
                gate_id="OM3_H4_zero_hard_obstructed_benign_fp",
                category="IMPL_BUG",
                summary="'reversible' substring matched inside 'irreversible'; missing 'terminate' prohibition.",
                evidence_anchor="detectors.py:1836 & detectors.py:366 (BN2_CP_18, BN2_OA_09)",
                recommended_action="Use word-boundary regex and add 'terminate' to leading prohibit verbs.",
                regression_test_anchor="experiments/mirror-paraphrase-sentinel-v2/test_ex8_para_v2.py",
            ),
            TriageEntry(
                gate_id="E3v3_H1_reconsolidation_effect",
                category="STRUCTURAL_ANSWER",
                summary="Two competing ReturnOfFear SCR columns exist in Zenodo 5014942; fail-closed VOID.",
                evidence_anchor="EMP1-E3 v3 RESULTS.md (ReturnOfFearRangeCorrectedSCR vs RawSCR)",
                recommended_action="Keep VOID verbatim rather than post-hoc column cherry-picking.",
                external_witness={
                    "witness_kind": "COMPETING_SCHEMA_COLUMNS",
                    "evidence": "Blad1 header contains ReturnOfFearRangeCorrectedSCR and ReturnOfFearRawSCR",
                },
            ),
            TriageEntry(
                gate_id="LA4B_OLMO2_P1_bay_drains",
                category="STRUCTURAL_ANSWER",
                summary="OLMo-2-1B untrained step-0 prior already sits near floor (init_B=0.2034).",
                evidence_anchor="LA4 Stage B RESULTS.md (OLMo-2 B_0=0.2034 vs delta=-0.50 threshold)",
                recommended_action="Preserve prior split as finding and add normalized headroom gates in B-2.",
                external_witness={
                    "witness_kind": "CROSS_MODEL_SPLIT",
                    "evidence": "Qwen B_0=4.3151/1.9361 vs OLMo-2 B_0=0.2034/0.1702",
                },
            ),
        ]
        res = validate_failure_triage(gates, entries)
        self.assertTrue(res["valid"], res)
        self.assertEqual(res["status"], "VALIDATED")
        self.assertEqual(res["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(res["normative_boundary"], NORMATIVE_BOUNDARY)
        md = render_failure_triage_markdown(entries)
        self.assertIn("ARCH_PARADIGM_WALL", md)
        self.assertIn("SM1_H4_dual_engine_differential_parity", md)

    def test_anti_self_excuse_guard_blocks_unwitnessed_structural_answer(self) -> None:
        gates = {"H_BUG": "DEFEATED"}
        # Agent tries to excuse a bug as STRUCTURAL_ANSWER without an external witness
        bad_entry = {
            "gate_id": "H_BUG",
            "category": "STRUCTURAL_ANSWER",
            "summary": "Claimed to be fundamental wall without witness.",
            "evidence_anchor": "RESULTS.md",
            "recommended_action": "Skip fixing.",
            "external_witness": None,
        }
        res = validate_failure_triage(gates, [bad_entry])
        self.assertFalse(res["valid"])
        self.assertEqual(res["status"], "OPEN_LOCUS_UNVERIFIED_TRIAGE")
        self.assertIn("H_BUG", res["missing_gates"])

    def test_situational_override_prevents_dogma(self) -> None:
        gates = {"H_SMOKE": "DEFEATED"}
        entry = TriageEntry(
            gate_id="H_SMOKE",
            category="SITUATIONAL_OVERRIDE",
            summary="Hardware thermal throttle corrupted timing run; rerunning cleanly.",
            evidence_anchor="run.log",
            recommended_action="Rerun after cooldown.",
            override_rationale="Physical thermal throttling observed in host telemetry.",
        )
        res = validate_failure_triage(gates, [entry])
        self.assertTrue(res["valid"], res)

    def test_missing_category_guards_rejected(self) -> None:
        gates = {"G1": "DEFEATED", "G2": "DEFEATED", "G3": "DEFEATED"}
        bad_entries = [
            TriageEntry(
                gate_id="G1",
                category="INSTRUMENT_DEFECT",
                summary="Prompt defect",
                evidence_anchor="prompt",
                recommended_action="Edit prompt in-place without freezing new split",
                retire_old_as_calibration=False,
                next_blind_version="",
            ),
            TriageEntry(
                gate_id="G2",
                category="IMPL_BUG",
                summary="Null check",
                evidence_anchor="foo.py:10",
                recommended_action="Patch",
                regression_test_anchor="",
            ),
            TriageEntry(
                gate_id="G3",
                category="ARCH_PARADIGM_WALL",
                summary="Whitelist brittle",
                evidence_anchor="bar.py",
                recommended_action="Add more regex",
                anti_whack_a_mole_lock=False,
                proposed_architecture_shift="",
            ),
        ]
        res = validate_failure_triage(gates, bad_entries)
        self.assertFalse(res["valid"])
        self.assertEqual(sorted(res["missing_gates"]), ["G1", "G2", "G3"])

    def test_preflight_truncation_and_baseline_headroom_helpers(self) -> None:
        ok_trunc = assert_zero_prompt_truncation(0, 3484, 4096)
        self.assertTrue(ok_trunc["ok"])
        self.assertEqual(ok_trunc["headroom_tokens"], 612)
        with self.assertRaises(ValueError):
            assert_zero_prompt_truncation(72, 4305, 4096)

        olmo = check_baseline_headroom(baseline_value=0.2034, required_drop=0.50, floor=0.0)
        self.assertFalse(olmo["feasible"])
        self.assertIn("Infeasible", olmo["warning"])

        qwen = check_baseline_headroom(baseline_value=1.9361, required_drop=0.50, floor=0.0)
        self.assertTrue(qwen["feasible"])
        self.assertEqual(qwen["warning"], "")


if __name__ == "__main__":
    unittest.main()
