"""Unit, CLI subprocess, AST hygiene, and receipt inspection tests for mirror.m0_draft_bridge."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from mirror.m0_draft_bridge import (
    SCHEMA_VERSION,
    draft_m0_quad,
    inspect_receipt_json,
    loads_strict_no_float,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
BRIDGE_PATH = Path(REPO_ROOT, "mirror", "wen", "m0_draft_bridge.py")
TEST_PATH = Path(__file__).resolve()
REAL_RECEIPT_PATH = Path(
    REPO_ROOT,
    "empirical",
    "ecological",
    "ebs-snow-crab-v1",
    "results",
    "balance_rejection_report.json",
)


def _contains_float(obj: object) -> bool:
    if isinstance(obj, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float(item) for item in obj)
    return type(obj).__name__ == "float"


class M0DraftBridgeTests(unittest.TestCase):
    def test_ast_zero_bare_asserts_zero_floats_zero_true_div(self) -> None:
        for path in (BRIDGE_PATH, TEST_PATH):
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_literals = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == "float"
            ]
            float_names = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == "float"
            ]
            div_nodes = [
                n
                for n in ast.walk(tree)
                if isinstance(n, (ast.Div, ast.FloorDiv))
            ]
            self.assertEqual(assert_nodes, [], f"Bare assert found in {path}")
            self.assertEqual(float_literals, [], f"Float literal found in {path}")
            self.assertEqual(float_names, [], f"float identifier found in {path}")
            self.assertEqual(div_nodes, [], f"Division operator found in {path}")

    def test_free_prose_incomplete_draft_never_guesses_missing_keys(self) -> None:
        prose = "  Closed bay balance fails under 2018-2021 harvest observations.  "
        draft = draft_m0_quad(prose)
        self.assertEqual(draft["schema"], SCHEMA_VERSION)
        self.assertTrue(draft["untrusted_source"])
        self.assertIsNone(draft["cover"])
        self.assertEqual(
            draft["token"],
            "Closed bay balance fails under 2018-2021 harvest observations.",
        )
        self.assertIsNone(draft["prior0"])
        self.assertIsNone(draft["alt"])
        self.assertEqual(draft["missing_keys"], ["cover", "prior0", "alt"])
        self.assertFalse(draft["ready_for_s1"])
        self.assertFalse(_contains_float(draft))

    def test_empty_and_whitespace_input_marks_token_missing(self) -> None:
        for empty in ("", "   \n\t\r\n  "):
            draft = draft_m0_quad(empty)
            self.assertEqual(draft["schema"], SCHEMA_VERSION)
            self.assertTrue(draft["untrusted_source"])
            self.assertIsNone(draft["cover"])
            self.assertIsNone(draft["token"])
            self.assertIsNone(draft["prior0"])
            self.assertIsNone(draft["alt"])
            self.assertEqual(draft["missing_keys"], ["cover", "token", "prior0", "alt"])
            self.assertFalse(draft["ready_for_s1"])

    def test_partial_labeled_input_keeps_missing_keys_null(self) -> None:
        raw = "Cover: EBS snow crab bay\nPrior0: S_{t+1} >= S_t - H_t\n"
        draft = draft_m0_quad(raw)
        self.assertTrue(draft["untrusted_source"])
        self.assertEqual(draft["cover"], "EBS snow crab bay")
        self.assertIsNone(draft["token"])
        self.assertEqual(draft["prior0"], "S_{t+1} >= S_t - H_t")
        self.assertIsNone(draft["alt"])
        self.assertEqual(draft["missing_keys"], ["token", "alt"])
        self.assertFalse(draft["ready_for_s1"])

    def test_complete_english_four_key_draft(self) -> None:
        raw = (
            "Cover: EBS snow crab closed bay 2018-2021\n"
            "Token: Harvest alone cannot explain the 1400M lbs collapse\n"
            "Prior0: Closed bay balance S_{t+1} >= S_t - H_t\n"
            "Alt: Unharvested mortality or emigration accounts for 25523/20M lbs\n"
        )
        draft = draft_m0_quad(raw)
        self.assertEqual(draft["schema"], SCHEMA_VERSION)
        self.assertTrue(draft["untrusted_source"])
        self.assertEqual(draft["cover"], "EBS snow crab closed bay 2018-2021")
        self.assertEqual(
            draft["token"],
            "Harvest alone cannot explain the 1400M lbs collapse",
        )
        self.assertEqual(draft["prior0"], "Closed bay balance S_{t+1} >= S_t - H_t")
        self.assertEqual(
            draft["alt"],
            "Unharvested mortality or emigration accounts for 25523/20M lbs",
        )
        self.assertEqual(draft["missing_keys"], [])
        self.assertTrue(draft["ready_for_s1"])
        self.assertFalse(_contains_float(draft))

    def test_claim_alias_and_multiline_continuation(self) -> None:
        raw = (
            "cover: MAIN\n"
            "Claim: Line one of claim\n"
            "  line two of claim\n"
            "prior0: P0\n"
            "alt: A1\n"
        )
        draft = draft_m0_quad(raw)
        self.assertTrue(draft["ready_for_s1"])
        self.assertTrue(draft["untrusted_source"])
        self.assertEqual(draft["token"], "Line one of claim\nline two of claim")

    def test_complete_chinese_four_key_draft(self) -> None:
        raw = (
            "境: 白令海雪蟹封闭海湾 2018-2021\n"
            "言：单凭捕捞量无法解释总量骤降\n"
            "前设: 封闭海湾平衡 S_{t+1} >= S_t - H_t\n"
            "异解：非捕捞死亡或迁出占 25523/20 百万磅\n"
        )
        draft = draft_m0_quad(raw)
        self.assertEqual(draft["schema"], SCHEMA_VERSION)
        self.assertTrue(draft["untrusted_source"])
        self.assertEqual(draft["cover"], "白令海雪蟹封闭海湾 2018-2021")
        self.assertEqual(draft["token"], "单凭捕捞量无法解释总量骤降")
        self.assertEqual(draft["prior0"], "封闭海湾平衡 S_{t+1} >= S_t - H_t")
        self.assertEqual(draft["alt"], "非捕捞死亡或迁出占 25523/20 百万磅")
        self.assertEqual(draft["missing_keys"], [])
        self.assertTrue(draft["ready_for_s1"])

    def test_real_balance_rejection_receipt_preserves_exact_rationals(self) -> None:
        self.assertTrue(REAL_RECEIPT_PATH.is_file(), f"Missing {REAL_RECEIPT_PATH}")
        inspected = inspect_receipt_json(REAL_RECEIPT_PATH)
        self.assertTrue(inspected["float_free"])
        self.assertEqual(inspected["schema"], "EBS-SNOW-CRAB-V1-BALANCE-REJECTION")
        self.assertEqual(
            inspected["exact_rationals"],
            {
                "cumulative_harvest_exact": "2477/20",
                "loss_to_harvest_ratio_exact": "28000/2477",
                "non_harvest_drop_exact": "25523/20",
                "non_harvest_share_exact": "25523/28000",
            },
        )
        self.assertEqual(
            inspected["receipt"]["loss_to_harvest_ratio_exact"],
            "28000/2477",
        )
        self.assertFalse(_contains_float(inspected))

    def test_float_containing_json_raises_value_error(self) -> None:
        for bad_json in (
            '{"loss_to_harvest_ratio": 11.3040}',
            '{"nested": {"value": 0.0}}',
            '{"sci": 1e-3}',
            '{"bad_const": NaN}',
            '{"bad_exact": "28000/0"}',
        ):
            with tempfile.TemporaryDirectory() as tmpdir:
                bad_path = Path(tmpdir, "bad_receipt.json")
                bad_path.write_text(bad_json, encoding="utf-8")
                with self.assertRaises(ValueError):
                    inspect_receipt_json(bad_path)

        with self.assertRaises(ValueError):
            loads_strict_no_float('{"arr": [1, 2.5]}')

    def test_cli_subprocess_text_stdin_file_and_strict(self) -> None:
        # 1. --text with incomplete free prose exits 0 cleanly and outputs valid JSON
        proc_incomplete = subprocess.run(
            [
                sys.executable,
                "-B",
                str(BRIDGE_PATH),
                "--text",
                "Only prose claim without cover or priors",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_incomplete.returncode, 0, proc_incomplete.stderr)
        parsed_incomplete = json.loads(proc_incomplete.stdout)
        self.assertEqual(parsed_incomplete["schema"], SCHEMA_VERSION)
        self.assertTrue(parsed_incomplete["untrusted_source"])
        self.assertIsNone(parsed_incomplete["cover"])
        self.assertIsNone(parsed_incomplete["prior0"])
        self.assertIsNone(parsed_incomplete["alt"])
        self.assertEqual(parsed_incomplete["missing_keys"], ["cover", "prior0", "alt"])
        self.assertFalse(parsed_incomplete["ready_for_s1"])

        # 2. --text with --strict on incomplete draft prints JSON then exits non-zero
        proc_strict_fail = subprocess.run(
            [
                sys.executable,
                "-B",
                str(BRIDGE_PATH),
                "--text",
                "Only prose claim",
                "--strict",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(proc_strict_fail.returncode, 0)
        parsed_strict_fail = json.loads(proc_strict_fail.stdout)
        self.assertFalse(parsed_strict_fail["ready_for_s1"])
        self.assertEqual(parsed_strict_fail["missing_keys"], ["cover", "prior0", "alt"])

        # 3. Stdin '-' with complete Chinese 4-key draft + --strict exits 0
        zh_input = (
            "境: 测试境\n"
            "言: 测试言\n"
            "前设: 测试前设\n"
            "异解: 测试异解\n"
        )
        proc_stdin = subprocess.run(
            [sys.executable, "-B", str(BRIDGE_PATH), "-", "--strict"],
            cwd=str(REPO_ROOT),
            input=zh_input,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_stdin.returncode, 0, proc_stdin.stderr)
        parsed_stdin = json.loads(proc_stdin.stdout)
        self.assertTrue(parsed_stdin["ready_for_s1"])
        self.assertTrue(parsed_stdin["untrusted_source"])
        self.assertEqual(parsed_stdin["missing_keys"], [])
        self.assertEqual(parsed_stdin["cover"], "测试境")

        # 4. --file input and --inspect-receipt CLI smoke
        with tempfile.TemporaryDirectory() as tmpdir:
            draft_file = Path(tmpdir, "draft.txt")
            draft_file.write_text(
                "Cover: C\nToken: T\nPrior0: P\nAlt: A\n",
                encoding="utf-8",
            )
            proc_file = subprocess.run(
                [sys.executable, "-B", str(BRIDGE_PATH), "--file", str(draft_file)],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_file.returncode, 0, proc_file.stderr)
            self.assertTrue(json.loads(proc_file.stdout)["ready_for_s1"])

        proc_receipt = subprocess.run(
            [
                sys.executable,
                "-B",
                str(BRIDGE_PATH),
                "--inspect-receipt",
                str(REAL_RECEIPT_PATH),
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_receipt.returncode, 0, proc_receipt.stderr)
        receipt_out = json.loads(proc_receipt.stdout)
        self.assertEqual(
            receipt_out["exact_rationals"]["loss_to_harvest_ratio_exact"],
            "28000/2477",
        )


if __name__ == "__main__":
    unittest.main()
