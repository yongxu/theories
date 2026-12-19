#!/usr/bin/env python3
"""Tests for the M2 10-item unseen blind-trial kit.

Stdlib unittest only; zero floats, zero bare asserts (safe under python3 -B -O).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

TESTS_DIR = Path(__file__).resolve().parent
CLASSICAL_DIR = TESTS_DIR.parent
DISCOURSE_DIR = CLASSICAL_DIR / "discourse"
SCRIPT_PATH = DISCOURSE_DIR / "blind_trial_m2.py"
if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

from discourse.blind_trial_m2 import (  # noqa: E402
    KEY_PATH,
    SCHEMA_VERSION,
    SHEET_PATH,
    TRIAL_SPECS,
    build_bundle,
    score_answers,
)
from discourse.codecs.idiomatic_zh_codec import (  # noqa: E402
    M1_ALT_IDIOMATIC_TABLE,
    M1_DEFAULT_IDIOMATIC_TABLE,
    IdiomaticZhCodec,
)
from discourse.compositional import CompBinaryCodec, is_prefix_free, kraft_sum  # noqa: E402

_SIDECAR_NEEDLE = "; " + "@bridge"
_ARCHIVE_NEEDLE = "hist" + "ory/"
_SPOILER_RE = re.compile(
    r"(trap|陷阱|倒置|预期答案|标准答案|OBSTRUCTED|GROUNDED|OPEN_LOCUS|"
    r"W2_YUAN|MISSING_LEVEL|WallViolationError|UnresolvedOmissionError|"
    r"CROSSED_TAINTED_WRITE|CROSSED_BOUNDARY_TARGET|is_trap|expected)",
    re.IGNORECASE,
)


class TestBlindTrialM2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.sheet_md, cls.key_obj = build_bundle()

    def test_module_hygiene_and_loc_budget(self) -> None:
        src = SCRIPT_PATH.read_text(encoding="utf-8")
        loc = len(src.splitlines())
        self.assertLessEqual(loc, 320, f"blind_trial_m2.py exceeded 320 LOC: {loc}")
        self.assertNotIn(_SIDECAR_NEEDLE, src)
        self.assertNotIn(_ARCHIVE_NEEDLE, src)
        tree = ast.parse(src, filename=str(SCRIPT_PATH))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert)
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float)

    def test_item_counts_schema_and_trap_distribution(self) -> None:
        k = self.key_obj
        self.assertEqual(k["schema_version"], SCHEMA_VERSION)
        self.assertEqual(k["status"], "PENDING_REN_BLIND_TRIAL")
        self.assertEqual(k["human_trials_completed"], 0)
        self.assertEqual(k["item_count"], 10)
        self.assertEqual(k["trap_count"], 3)
        items = k["items"]
        self.assertEqual(len(items), 10)
        self.assertEqual([it["id"] for it in items], [f"BT-{i:02d}" for i in range(1, 11)])
        self.assertEqual(len({it["idiomatic_zh"] for it in items}), 10)
        self.assertEqual(len({it["alt_zh"] for it in items}), 10)
        self.assertEqual(len({it["digest_sha256_prefix"] for it in items}), 10)
        clean = [it for it in items if not it["is_trap"]]
        traps = [it for it in items if it["is_trap"]]
        self.assertEqual(len(clean), 7)
        self.assertEqual(len(traps), 3)
        trap_ids = {it["id"] for it in traps}
        self.assertFalse(trap_ids.issubset({"BT-08", "BT-09", "BT-10"}))
        self.assertTrue(all(it["expected"] in {"A", "B", "C", "D"} for it in items))

    def test_live_three_codec_parity_and_zero_overlap(self) -> None:
        self.assertTrue(is_prefix_free())
        self.assertEqual((kraft_sum().numerator, kraft_sum().denominator), (1, 1))
        zh = IdiomaticZhCodec(M1_DEFAULT_IDIOMATIC_TABLE)
        alt = IdiomaticZhCodec(M1_ALT_IDIOMATIC_TABLE)
        bn = CompBinaryCodec()
        self.assertEqual(sorted(zh.all_chars() & alt.all_chars()), [])
        by_slug = {s.slug: s.term for s in TRIAL_SPECS}
        for it in self.key_obj["items"]:
            term = by_slug[it["slug"]]
            t_zh = zh.decode(it["idiomatic_zh"])
            t_alt = alt.decode(it["alt_zh"])
            bits = bn.encode(term)
            t_bin = bn.decode(bits)
            self.assertEqual(t_zh, term, it["id"])
            self.assertEqual(t_alt, term, it["id"])
            self.assertEqual(t_bin, term, it["id"])
            self.assertEqual(it["bits"], len(bits), it["id"])
            self.assertEqual(it["digest_sha256_prefix"], t_zh.digest_sha256()[:16], it["id"])

    def test_strict_spoiler_free_sheet_audit(self) -> None:
        text = SHEET_PATH.read_text(encoding="utf-8")
        self.assertIsNone(_SPOILER_RE.search(text), f"spoiler match: {_SPOILER_RE.search(text)}")
        sections = text.split("### BT-")[1:]
        self.assertEqual(len(sections), 10)
        for sec in sections:
            for forbidden in ("越壁", "缺阶", "陷阱", "倒置", "trap"):
                self.assertEqual(
                    sec.count(forbidden),
                    1 if forbidden in ("越壁", "缺阶") else 0,
                    f"unexpected {forbidden!r} in section {sec[:16]!r}",
                )

    def test_byte_identical_check_and_verify_key_cli(self) -> None:
        self.assertTrue(SHEET_PATH.exists())
        self.assertTrue(KEY_PATH.exists())
        self.assertEqual(SHEET_PATH.read_text(encoding="utf-8"), self.sheet_md)
        expected_key = json.dumps(self.key_obj, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        self.assertEqual(KEY_PATH.read_text(encoding="utf-8"), expected_key)
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(SCRIPT_PATH), "--check", "--verify-key"],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("[PASS] sheet_byte_identical", proc.stdout)
        self.assertIn("[PASS] key_byte_identical", proc.stdout)
        self.assertIn("[PASS] verify_key", proc.stdout)

    def test_score_cli_synthetic_cases_preserve_sealed_key(self) -> None:
        before_bytes = KEY_PATH.read_bytes()
        items = self.key_obj["items"]
        all_right = {it["id"]: it["expected"] for it in items}
        wrong_pick = {"A": "B", "B": "C", "C": "D", "D": "A"}
        all_wrong = {it["id"]: wrong_pick[it["expected"]] for it in items}
        mixed = {
            it["id"]: (it["expected"] if idx % 2 == 0 else wrong_pick[it["expected"]])
            for idx, it in enumerate(items)
        }
        r_mixed = score_answers(self.key_obj, mixed)
        self.assertEqual(r_mixed["total_ok"], 5)
        self.assertEqual(r_mixed["total"], 10)

        with tempfile.TemporaryDirectory() as tmp:
            for label, payload, exp_line in (
                ("right", all_right, "Total: 10/10 | Clean: 7/7 | Traps: 3/3"),
                ("wrong", all_wrong, "Total: 0/10 | Clean: 0/7 | Traps: 0/3"),
                ("mixed", mixed, f"Total: {r_mixed['total_ok']}/10 | Clean: {r_mixed['clean_ok']}/7 | Traps: {r_mixed['trap_ok']}/3"),
            ):
                ans_path = Path(tmp) / f"{label}.json"
                ans_path.write_text(json.dumps(payload), encoding="utf-8")
                proc = subprocess.run(
                    [sys.executable, "-B", "-O", str(SCRIPT_PATH), "--score", str(ans_path)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn(exp_line, proc.stdout)

        after_bytes = KEY_PATH.read_bytes()
        self.assertEqual(before_bytes, after_bytes)
        sealed = json.loads(after_bytes.decode("utf-8"))
        self.assertEqual(sealed["human_trials_completed"], 0)


if __name__ == "__main__":
    unittest.main()
