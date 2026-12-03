"""Standalone -O-safe unit & mutation test suite for Hard Transfer Battery v2 (B1)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_battery_v2 as chk  # noqa: E402


class TestHardTransferBatteryV2(unittest.TestCase):
    def setUp(self) -> None:
        self.en_text = (HERE / "BATTERY-EN.md").read_text(encoding="utf-8")
        self.zh_text = (HERE / "BATTERY-ZH.md").read_text(encoding="utf-8")
        self.baseline_text = (HERE / "BASELINE-CHECKLIST.md").read_text(encoding="utf-8")
        self.key_en = (HERE / "SCORING-KEY-EN.md").read_text(encoding="utf-8")
        self.key_zh = (HERE / "SCORING-KEY-ZH.md").read_text(encoding="utf-8")
        self.readme_text = (HERE / "README.md").read_text(encoding="utf-8")
        self.protocol_text = (HERE / "PROTOCOL.md").read_text(encoding="utf-8")
        self.freeze_spec = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))

    def test_full_check_passes_cleanly(self) -> None:
        res = chk.run_all_checks()
        self.assertEqual(res["status"], "OK")
        self.assertEqual(res["zero_leakage"]["BASELINE-CHECKLIST.md"], "PASS")
        self.assertEqual(res["frozen_files_verified"], 6)
        self.assertEqual(res["en_zh_parity"]["total_questions"], 20)
        self.assertEqual(res["en_zh_parity"]["rubric_items"], 20)
        self.assertEqual(res["mathematics"]["case3_hitl_cap"], 200)
        self.assertEqual(res["mathematics"]["case3_spare_rested_slots"], 0)
        self.assertEqual(res["rule_7_status"], chk.EXPECTED_RULE_7_STATUS)
        self.assertEqual(res["rule_7_external_humans_tested"], 0)
        self.assertEqual(res["lean_anchors"]["lean_declarations_verified"], 36)

    def test_zero_leakage_catches_jargon_and_answer_spoilers(self) -> None:
        chk.check_zero_leakage(self.en_text, "BATTERY-EN.md")
        chk.check_zero_leakage(self.zh_text, "BATTERY-ZH.md")
        chk.check_zero_leakage(self.baseline_text, "BASELINE-CHECKLIST.md")

        for spoiler in (
            "SeamLoop",
            "EvaluativeIndependence",
            "Firewall 2",
            "small-gain",
            "clamp-then-expand",
            "2.25",
            "0.25",
            "11.39",
            "SCORING-KEY-EN.md",
            "Arm A",
        ):
            with self.assertRaises(RuntimeError, msg=f"Failed to reject EN spoiler {spoiler}"):
                chk.check_zero_leakage(self.en_text + f"\n{spoiler}\n", "MUTATED-EN")

        for spoiler in ("生生", "道理", "见道", "防火墙", "纤维分裂", "小增益", "评分标准", "桥接"):
            with self.assertRaises(RuntimeError, msg=f"Failed to reject ZH spoiler {spoiler}"):
                chk.check_zero_leakage(self.zh_text + f"\n{spoiler}\n", "MUTATED-ZH")

        # BASELINE-CHECKLIST.md must also reject internal jargon or computed spoilers
        with self.assertRaises(RuntimeError):
            chk.check_zero_leakage(self.baseline_text + "\nUse clamp-then-expand bridge.\n", "MUTATED-BASELINE")

    def test_parity_detector_catches_drift_orientation_and_cap_regressions(self) -> None:
        drifted_zh = self.zh_text.replace("120 kWh", "125 kWh", 1)
        with self.assertRaises(RuntimeError):
            chk.verify_en_zh_parity(self.en_text, drifted_zh, self.key_en, self.key_zh)

        dropped_q5 = self.en_text.replace(
            "5. Name one concrete field assumption",
            "- Name one concrete field assumption",
            1,
        )
        with self.assertRaises(RuntimeError):
            chk.verify_en_zh_parity(dropped_q5, self.zh_text, self.key_en, self.key_zh)

        dropped_code = self.key_zh.replace("C4.5", "C4.X")
        with self.assertRaises(RuntimeError):
            chk.verify_en_zh_parity(self.en_text, self.zh_text, self.key_en, dropped_code)

        # M1 regression: swapping g_North = 0 back to g_South = 0 must fail
        swapped_m1 = self.en_text.replace("g_North = 0", "g_South = 0")
        with self.assertRaises(RuntimeError):
            chk.verify_en_zh_parity(swapped_m1, self.zh_text, self.key_en, self.key_zh)

        # M2 regression: reintroducing stale 250 cap in Case 3 must fail
        stale_cap = self.en_text.replace("at most 200 escalated", "at most 250 escalated")
        with self.assertRaises(RuntimeError):
            chk.verify_en_zh_parity(stale_cap, self.zh_text, self.key_en, self.key_zh)

    def test_per_case_math_token_verification_catches_isolated_case_omission(self) -> None:
        # Remove Case 3's "5%" token even though other numbers exist in other cases
        cases = chk.split_scoring_key_cases(self.key_en, "EN")
        mutated_case3 = cases[2].replace("5%", "XX%")
        broken_key = self.key_en.replace(cases[2], mutated_case3, 1)
        with self.assertRaises(RuntimeError):
            chk.verify_case_mathematics(broken_key, self.key_zh)

        # Remove Case 2's "0.25" while Case 4 still has "0.25" -> MUST still fail per-case check!
        mutated_case2 = cases[1].replace("0.25", "0.99")
        broken_key_c2 = self.key_en.replace(cases[1], mutated_case2, 1)
        with self.assertRaises(RuntimeError):
            chk.verify_case_mathematics(broken_key_c2, self.key_zh)

    def test_dynamic_lean_anchor_parser_catches_fabricated_and_mismatched_anchors(self) -> None:
        # 1. Replacing an existing anchor fails
        broken_key = self.key_zh.replace("hysteretic_small_gain_upgrade_theorem", "nonexistent_theorem")
        with self.assertRaises(RuntimeError):
            chk.verify_lean_anchors(self.key_en, broken_key)

        # 2. Appending a BRAND-NEW fabricated theorem to BOTH keys must fail dynamically
        fabricated = "- `Becoming.SeamLoop.totally_fabricated_theorem_xyz` (`.../Becoming/SeamLoop.lean`)"
        mut_en = self.key_en.replace(
            "### Verified Lean 4 Anchors (Case 1)",
            f"### Verified Lean 4 Anchors (Case 1)\n{fabricated}",
            1,
        )
        mut_zh = self.key_zh.replace(
            "### 已核验 Lean 4 锚点（案例 1）",
            f"### 已核验 Lean 4 锚点（案例 1）\n{fabricated}",
            1,
        )
        with self.assertRaises(RuntimeError):
            chk.verify_lean_anchors(mut_en, mut_zh)

    def test_freeze_digest_verification_catches_tampering(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            rel_dir = tmp_root / "experiments/hard-transfer-battery-v2"
            rel_dir.mkdir(parents=True)
            for name in chk.FROZEN_FILES:
                (rel_dir / name).write_bytes((HERE / name).read_bytes())

            checked = chk.verify_freeze_digests(self.freeze_spec, base_dir=tmp_root)
            self.assertEqual(len(checked), 6)

            target = rel_dir / "BATTERY-EN.md"
            target.write_bytes(target.read_bytes() + b" ")
            with self.assertRaises(RuntimeError):
                chk.verify_freeze_digests(self.freeze_spec, base_dir=tmp_root)

    def test_rule7_guards_reject_status_drift_and_stray_human_files(self) -> None:
        bad_count = dict(self.freeze_spec)
        bad_count["external_humans_tested"] = 1
        with self.assertRaises(RuntimeError):
            chk.verify_rule7_local_status(bad_count, self.readme_text, self.protocol_text)

        bad_status = dict(self.freeze_spec)
        bad_status["rule_7_status"] = "PUBLISHED_EXTERNALLY"
        with self.assertRaises(RuntimeError):
            chk.verify_rule7_local_status(bad_status, self.readme_text, self.protocol_text)

        # Stray CSV or JSON file in battery directory must be rejected
        for stray_name in ("human_responses.csv", "cohort_results.json"):
            with tempfile.TemporaryDirectory() as tmp:
                tmp_dir = Path(tmp)
                (tmp_dir / "FREEZE-SPEC.json").write_text("{}", encoding="utf-8")
                (tmp_dir / stray_name).write_text("a,b\n1,2\n", encoding="utf-8")
                with self.assertRaises(RuntimeError, msg=f"Failed to reject stray {stray_name}"):
                    chk.verify_rule7_local_status(
                        self.freeze_spec, self.readme_text, self.protocol_text, battery_dir=tmp_dir
                    )


if __name__ == "__main__":
    unittest.main()
