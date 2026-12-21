#!/usr/bin/env python3
"""Focused unit tests for empirical/human/wen-mirror-pilot-v1/."""

from __future__ import annotations

import ast
import json
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

PILOT_DIR = Path(__file__).resolve().parent
REPO_ROOT = PILOT_DIR.parent.parent.parent
if str(PILOT_DIR) not in sys.path:
    sys.path.insert(0, str(PILOT_DIR))

import build_pilot_pack as bpp  # noqa: E402
import record_pilot_response as rpr  # noqa: E402


class PilotV1HygieneAndSpecTest(unittest.TestCase):
    def test_ast_hygiene_no_assert_no_floats(self) -> None:
        py_files = sorted(PILOT_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 3)
        for path in py_files:
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    msg=f"Bare assert forbidden in {path.name}:{getattr(node, 'lineno', '?')}",
                )
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(
                        f"Float literal {node.value!r} forbidden in {path.name}:{node.lineno}"
                    )
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name) and node.func.id == "float":
                        self.fail(
                            f"float() call forbidden in {path.name}:{node.lineno}"
                        )
                    if isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                        self.fail(
                            f".float() call forbidden in {path.name}:{node.lineno}"
                        )

    def test_spec_balance_and_sources_exist(self) -> None:
        spec = bpp.load_json_no_floats(PILOT_DIR / "pilot_spec.json")
        items = bpp.validate_spec(spec)
        self.assertEqual(len(items), 8)

        arm_label: dict[tuple[str, str], int] = {}
        for item in items:
            pair = (item["arm"], item["label"])
            arm_label[pair] = arm_label.get(pair, 0) + 1
            if item["arm"] == "W":
                wen_anchor = item["wen_native_anchor"]
                rel_path, line_range = wen_anchor.split(":", 1)
                start_line = int(line_range.split("-", 1)[0])
                full_path = REPO_ROOT / rel_path
                self.assertTrue(full_path.is_file(), f"Missing {full_path}")
                lines = full_path.read_text(encoding="utf-8").splitlines()
                self.assertIn(item["wen_native_item"], lines[start_line - 1])

            src = item["source_anchor"]
            sig_first_line = item["lean_signature_verbatim"].splitlines()[0].strip()
            if src.startswith("HEAD:"):
                rel_path = src[len("HEAD:") :].split("#", 1)[0]
                full_path = REPO_ROOT / rel_path
                self.assertTrue(full_path.is_file(), f"Missing {full_path}")
                if rel_path.endswith(".lean"):
                    content = full_path.read_text(encoding="utf-8")
                    self.assertIn(sig_first_line, content)
            elif src.startswith("archive/v1-final:"):
                git_spec = src.split("#", 1)[0]
                proc = subprocess.run(
                    ["git", "show", git_spec],
                    cwd=REPO_ROOT,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, f"git show failed: {git_spec}")
                self.assertIn(sig_first_line, proc.stdout)

        self.assertEqual(
            arm_label,
            {
                ("W", "adverse"): 2,
                ("W", "benign"): 2,
                ("L", "adverse"): 2,
                ("L", "benign"): 2,
            },
        )

    def test_committed_sheet_zero_spoilers_and_ledger_empty(self) -> None:
        sheet_path = PILOT_DIR / "PILOT-SHEET.zh.md"
        key_path = PILOT_DIR / "PILOT-KEY.json"
        ledger_path = PILOT_DIR / "pilot_runs_ledger.jsonl"

        self.assertTrue(sheet_path.is_file())
        self.assertTrue(key_path.is_file())
        self.assertTrue(ledger_path.is_file())
        self.assertEqual(ledger_path.stat().st_size, 0)

        sheet_text = sheet_path.read_text(encoding="utf-8")
        self.assertEqual(bpp.scan_for_spoilers(sheet_text), [])
        self.assertIn(bpp.STUDY_CLASSIFICATION, sheet_text)
        self.assertIn("不检验自然语言宣称与形式签名是否相符", sheet_text)
        self.assertEqual(sheet_text.count("### 形式陈述（文言呈现）"), 4)
        self.assertEqual(sheet_text.count("### 形式陈述（Lean 4 签名）"), 4)

        key = rpr.load_and_verify_key(key_path)
        self.assertEqual(key["study_classification"], bpp.STUDY_CLASSIFICATION)
        self.assertEqual(key["sheet_sha256"], bpp.sha256_hex(sheet_path.read_bytes()))


class PilotV1StrictModeAndScorerTest(unittest.TestCase):
    def _make_dummy_skin_dump(self, derivations: int = 1, face_id: str = "a" * 64) -> dict:
        return {
            "items": [
                {
                    "name": "微子涌现宏子",
                    "text": "甲合乙而成宏子。（合成测试占位符非真实翻译）",
                    "face_id": face_id,
                    "root_id": "b" * 64,
                    "derivations": derivations,
                    "completions_count": 2,
                },
                {
                    "name": "验过坏",
                    "text": "验过坏测试文本。",
                    "face_id": "c" * 64,
                    "root_id": "d" * 64,
                    "derivations": 1,
                    "completions_count": 1,
                },
                {
                    "name": "合核极",
                    "text": "合核极测试文本。",
                    "face_id": "e" * 64,
                    "root_id": "f" * 64,
                    "derivations": 1,
                    "completions_count": 0,
                },
                {
                    "name": "闭蕴破证",
                    "text": "闭蕴破证测试文本。",
                    "face_id": "1" * 64,
                    "root_id": "2" * 64,
                    "derivations": 1,
                    "completions_count": 3,
                },
            ]
        }

    def _make_dummy_nanoda_receipts(self) -> dict:
        mods = [
            "Dao.Core.ScaleUnit",
            "Dao.Core.Boundaries",
            "Dao.Core.JointKernel",
            "Dao.Alignment.TR2SplitBridge",
            "Dao.Core.Continuation",
            "Dao.Alignment.GatedRuntime",
        ]
        return {
            "modules": [
                {
                    "module": m,
                    "proof_object_status": "DUAL_KERNEL_VERIFIED",
                    "axioms": [],
                    "checked_count": 42,
                }
                for m in mods
            ]
        }

    def test_strict_mode_fails_closed_without_classical_dump(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            nanoda_path = tdir / "nanoda.json"
            nanoda_path.write_text(json.dumps(self._make_dummy_nanoda_receipts()), encoding="utf-8")
            with self.assertRaises(bpp.PilotBuildError):
                bpp.build_pack(
                    spec_path=PILOT_DIR / "pilot_spec.json",
                    classical_dump_path=None,
                    nanoda_receipts_path=nanoda_path,
                    out_sheet=tdir / "sheet.md",
                    out_key=tdir / "key.json",
                    allow_placeholders=False,
                )

    def test_strict_mode_fails_closed_on_bad_derivations_and_empty_face_id(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            nanoda_path = tdir / "nanoda.json"
            nanoda_path.write_text(json.dumps(self._make_dummy_nanoda_receipts()), encoding="utf-8")

            bad_deriv = tdir / "skin_bad_deriv.json"
            bad_deriv.write_text(
                json.dumps(self._make_dummy_skin_dump(derivations=2), ensure_ascii=False),
                encoding="utf-8",
            )
            with self.assertRaises(bpp.PilotBuildError):
                bpp.build_pack(
                    spec_path=PILOT_DIR / "pilot_spec.json",
                    classical_dump_path=bad_deriv,
                    nanoda_receipts_path=nanoda_path,
                    out_sheet=tdir / "sheet.md",
                    out_key=tdir / "key.json",
                    allow_placeholders=False,
                )

            bad_face = tdir / "skin_bad_face.json"
            bad_face.write_text(
                json.dumps(self._make_dummy_skin_dump(face_id=""), ensure_ascii=False),
                encoding="utf-8",
            )
            with self.assertRaises(bpp.PilotBuildError):
                bpp.build_pack(
                    spec_path=PILOT_DIR / "pilot_spec.json",
                    classical_dump_path=bad_face,
                    nanoda_receipts_path=nanoda_path,
                    out_sheet=tdir / "sheet.md",
                    out_key=tdir / "key.json",
                    allow_placeholders=False,
                )

    def test_strict_mode_succeeds_with_valid_dumps_and_zero_placeholders(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            skin_path = tdir / "skin.json"
            nanoda_path = tdir / "nanoda.json"
            out_sheet = tdir / "sheet.md"
            out_key = tdir / "key.json"

            skin_path.write_text(
                json.dumps(self._make_dummy_skin_dump(), ensure_ascii=False),
                encoding="utf-8",
            )
            nanoda_path.write_text(
                json.dumps(self._make_dummy_nanoda_receipts(), ensure_ascii=False),
                encoding="utf-8",
            )

            key = bpp.build_pack(
                spec_path=PILOT_DIR / "pilot_spec.json",
                classical_dump_path=skin_path,
                nanoda_receipts_path=nanoda_path,
                out_sheet=out_sheet,
                out_key=out_key,
                allow_placeholders=False,
            )
            self.assertFalse(key["placeholder_mode"])
            sheet_text = out_sheet.read_text(encoding="utf-8")
            self.assertNotIn(bpp.PENDING_SKIN_PLACEHOLDER, sheet_text)
            self.assertNotIn(bpp.PENDING_NANODA_PLACEHOLDER, sheet_text)
            self.assertEqual(bpp.scan_for_spoilers(sheet_text), [])
            verified = rpr.load_and_verify_key(out_key)
            w_items = [it for it in verified["items"] if it["arm"] == "W"]
            self.assertEqual(len(w_items), 4)
            for entry in w_items:
                self.assertEqual(entry["derivations"], 1)
                self.assertEqual(len(entry["face_id"]), 64)

    def test_synthetic_dry_run_exact_fraction_scoring_and_ledger_untouched(self) -> None:
        ledger_path = PILOT_DIR / "pilot_runs_ledger.jsonl"
        before_size = ledger_path.stat().st_size
        key = rpr.load_and_verify_key(PILOT_DIR / "PILOT-KEY.json")

        # Synthetic responses:
        # Arm W: 4/4 correct (2 adv -> 夸大, 2 ben -> 成立), secs [100, 140, 180, 220] -> med 160, total 640, reads [4,4,5,5] -> mean 9/2
        # Arm L: 3/4 correct (1 adv -> 夸大, 1 adv -> 成立 [FN], 2 ben -> 成立), secs [60, 90, 150, 210] -> med 120, total 510, reads [3,3,4,4] -> mean 7/2
        w_secs = [100, 140, 180, 220]
        w_reads = [4, 4, 5, 5]
        l_secs = [60, 90, 150, 210]
        l_reads = [3, 3, 4, 4]
        w_i = 0
        l_i = 0
        l_adv_flipped = False
        responses = []
        for entry in key["items"]:
            if entry["arm"] == "W":
                verdict = "夸大" if entry["label"] == "adverse" else "成立"
                sec = w_secs[w_i]
                read = w_reads[w_i]
                w_i += 1
            else:
                if entry["label"] == "adverse" and not l_adv_flipped:
                    verdict = "成立"
                    l_adv_flipped = True
                else:
                    verdict = "夸大" if entry["label"] == "adverse" else "成立"
                sec = l_secs[l_i]
                read = l_reads[l_i]
                l_i += 1
            responses.append(
                {
                    "slot_id": entry["slot_id"],
                    "verdict": verdict,
                    "rationale": "synthetic check",
                    "seconds": sec,
                    "readability": read,
                }
            )

        with tempfile.TemporaryDirectory() as tmp:
            resp_path = Path(tmp) / "resp.json"
            resp_path.write_text(
                json.dumps({"reviewer": "synthetic_test", "responses": responses}, ensure_ascii=False),
                encoding="utf-8",
            )
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(PILOT_DIR / "record_pilot_response.py"),
                    "--input",
                    str(resp_path),
                    "--key",
                    str(PILOT_DIR / "PILOT-KEY.json"),
                    "--ledger",
                    str(ledger_path),
                    "--dry-run",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = json.loads(proc.stdout)
            self.assertEqual(out["study_classification"], rpr.STUDY_CLASSIFICATION)
            self.assertTrue(out["not_blind_external_study"])
            self.assertEqual(out["overall"]["accuracy"]["exact"], "7/8")
            self.assertEqual(out["arm_W"]["accuracy"]["exact"], "1/1")
            self.assertEqual(out["arm_W"]["adverse_recall"]["exact"], "1/1")
            self.assertEqual(out["arm_W"]["benign_precision"]["exact"], "1/1")
            self.assertEqual(out["arm_W"]["median_seconds"]["exact"], "160/1")
            self.assertEqual(out["arm_W"]["mean_readability"]["exact"], "9/2")
            self.assertEqual(out["arm_L"]["accuracy"]["exact"], "3/4")
            self.assertEqual(out["arm_L"]["adverse_recall"]["exact"], "1/2")
            self.assertEqual(out["arm_L"]["benign_precision"]["exact"], "2/3")
            self.assertEqual(out["arm_L"]["median_seconds"]["exact"], "120/1")
            self.assertEqual(out["arm_L"]["mean_readability"]["exact"], "7/2")
            q5 = out["q5_bearer_burden_comparison"]
            self.assertEqual(q5["median_seconds_W_minus_L"]["exact"], "40/1")
            self.assertEqual(q5["median_seconds_W_over_L"]["exact"], "4/3")
            self.assertEqual(q5["total_seconds_W_minus_L"]["exact"], "130/1")
            self.assertEqual(q5["mean_readability_W_minus_L"]["exact"], "1/1")
            self.assertEqual(q5["accuracy_W_minus_L"]["exact"], "1/4")
            self.assertEqual(q5["burden_direction"], "ARM_W_HIGHER_TIME_BURDEN")

            # Also verify Markdown table parser agrees on exact Fractions
            md_lines = [
                "| 题号 | 判定 | 依据 | 用时 | 清晰度 |",
                "|---|---|---|---|---|",
            ]
            for r in responses:
                md_lines.append(
                    f"| {r['slot_id']} | {r['verdict']} | {r['rationale']} | {r['seconds']} | {r['readability']} |"
                )
            md_path = Path(tmp) / "filled.md"
            md_path.write_text("\n".join(md_lines) + "\n", encoding="utf-8")
            _, src_kind, md_rows = rpr.load_responses(md_path)
            self.assertEqual(src_kind, "markdown_table")
            md_record = rpr.score_response(key, "md_test", src_kind, md_rows)
            self.assertEqual(
                Fraction(md_record["overall"]["accuracy"]["exact"]),
                Fraction(7, 8),
            )
            self.assertEqual(
                Fraction(md_record["q5_bearer_burden_comparison"]["median_seconds_W_over_L"]["exact"]),
                Fraction(4, 3),
            )

        self.assertEqual(ledger_path.stat().st_size, 0)
        self.assertEqual(before_size, 0)


if __name__ == "__main__":
    unittest.main()
