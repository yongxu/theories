#!/usr/bin/env python3
"""End-to-end integration tests for Wen M0 6-criteria Proof-of-Life runner.

Stdlib unittest only; safe under ``python3 -B -O`` (zero bare ``assert``).
"""
from __future__ import annotations

import ast
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import unittest
from contextlib import redirect_stdout

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
DISCOURSE_DIR = CLASSICAL_DIR / "discourse"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

from discourse import (  # noqa: E402
    M0_SAMPLE_STREAMS,
    M_SEP,
    M_SPLIT,
    M_UNIFORM,
    EvidenceOrigin,
    LibraryContext,
    WallTag,
    default_coarse_classes,
    default_probed_classes,
    elaborate,
    eval_formula,
)
from discourse.codecs.binary_codec import BinaryPrefixCodec  # noqa: E402
from discourse.codecs.classical_zh_codec import (  # noqa: E402
    ALT_SWAPPED_LEXICON,
    DEFAULT_ZH_LEXICON,
    ClassicalZhCodec,
)
from discourse.experiment_m0 import (  # noqa: E402
    DEFAULT_REPORT_PATH,
    main,
    render_report_zh,
    run_all_criteria,
)

_SIDECAR_NEEDLE = "; " + "@bridge"
_ARCHIVE_NEEDLE = "hist" + "ory/"


class TestDiscourseM0ProofOfLife(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = run_all_criteria()

    def test_all_six_criteria_pass(self) -> None:
        self.assertEqual(self.report["schema"], "wen-m0-proof-of-life-v1")
        self.assertEqual(self.report["passed"], 6)
        self.assertEqual(self.report["total"], 6)
        self.assertIs(self.report["all_ok"], True)
        self.assertIs(self.report["human_verdict_pending"], True)
        for cid, entry in self.report["criteria"].items():
            self.assertIs(entry["ok"], True, f"criterion failed: {cid}")

    def test_criterion_1_alphabet_independence_and_kraft_one(self) -> None:
        c1 = self.report["criteria"]["alphabet_independence"]
        self.assertEqual(c1["stream_count"], 15)
        self.assertIs(c1["is_prefix_free"], True)
        self.assertEqual(c1["kraft_sum"], "1/1")
        self.assertIs(c1["kraft_eq_one"], True)
        self.assertEqual(c1["zh_alt_overlap_chars"], [])

        zh = ClassicalZhCodec(DEFAULT_ZH_LEXICON)
        alt = ClassicalZhCodec(ALT_SWAPPED_LEXICON)
        binary = BinaryPrefixCodec()
        self.assertEqual(binary.kraft_sum(), Fraction(1, 1))
        self.assertIs(binary.is_prefix_free(), True)

        for row in c1["rows"]:
            name = row["stream"]
            self.assertIs(row["ok"], True, name)
            self.assertIs(row["ops_match"], True, name)
            self.assertIs(row["digest_match"], True, name)
            self.assertIs(row["eval_match"], True, name)
            orig = M0_SAMPLE_STREAMS[name]
            ctx = LibraryContext({"TRIAL": (1,)}) if name == "exist_trial_omitted" else LibraryContext()
            self.assertEqual(zh.decode(row["zh"]), orig)
            self.assertEqual(alt.decode(row["alt"]), orig)
            self.assertEqual(binary.decode(row["binary"]), orig)
            self.assertEqual(elaborate(zh.decode(row["zh"]), ctx).digest_sha256, row["digest_sha256"])

    def test_criterion_2_quantifier_fidelity_and_focal_classes(self) -> None:
        c2 = self.report["criteria"]["quantifier_fidelity"]
        self.assertIs(c2["distinct_formula"], True)
        self.assertIs(c2["distinct_digest"], True)
        by_name = {row["stream"]: row for row in c2["quantifier_rows"]}
        self.assertEqual(
            by_name["forall_exists"]["truth"],
            {"M_SPLIT": True, "M_UNIFORM": True, "M_SEP": True},
        )
        self.assertEqual(
            by_name["exists_forall"]["truth"],
            {"M_SPLIT": False, "M_UNIFORM": True, "M_SEP": False},
        )
        self.assertEqual(default_coarse_classes(M_SPLIT), (("s0", "s1"),))
        self.assertEqual(default_probed_classes(M_SPLIT), (("s0",), ("s1",)))
        self.assertEqual(default_coarse_classes(M_UNIFORM), (("s0", "s1"),))
        self.assertEqual(default_probed_classes(M_UNIFORM), (("s0", "s1"),))
        self.assertEqual(default_coarse_classes(M_SEP), (("s0",), ("s1",)))
        self.assertEqual(default_probed_classes(M_SEP), (("s0",), ("s1",)))

    def test_criterion_3_genuine_comprehension_and_zero_sidecars(self) -> None:
        c3 = self.report["criteria"]["genuine_comprehension"]
        self.assertIs(c3["zero_bridge_sidecars"], True)
        self.assertEqual(c3["sidecar_hits"], [])
        self.assertEqual(len(c3["mutations"]), 5)
        for m in c3["mutations"]:
            self.assertIs(m["ok"], True, m["label"])
            self.assertNotEqual(m["left_digest"], m["right_digest"], m["label"])
            if m["surface_swap_verified"] is not None:
                self.assertIs(m["surface_swap_verified"], True, m["label"])

    def test_criterion_4_honest_omission(self) -> None:
        c4 = self.report["criteria"]["honest_omission"]
        by_label = {case["label"]: case for case in c4["cases"]}
        self.assertIs(by_label["omitted_empty_ctx"]["expect_error"], True)
        self.assertIs(by_label["omitted_ambiguous_ctx"]["expect_error"], True)
        self.assertEqual(
            by_label["omitted_unique_l1_ctx"]["digest_sha256"],
            by_label["explicit_l1_empty_ctx"]["digest_sha256"],
        )
        self.assertEqual(
            by_label["omitted_unique_l2_ctx"]["digest_sha256"],
            by_label["explicit_l2_ambiguous_ctx"]["digest_sha256"],
        )
        self.assertNotEqual(
            by_label["omitted_unique_l1_ctx"]["digest_sha256"],
            by_label["omitted_unique_l2_ctx"]["digest_sha256"],
        )

    def test_criterion_5_wall_preservation_and_yuan_none(self) -> None:
        c5 = self.report["criteria"]["wall_preservation"]
        self.assertEqual(len(c5["wall_cases"]), 7)
        for w in c5["wall_cases"]:
            self.assertIs(w["ok"], True, w["label"])
        for s in c5["stance_under_dynamics"]:
            self.assertIs(s["ok"], True, s["stream"])
            self.assertEqual(s["wall"], WallTag.S3_YUAN.value)
            self.assertEqual(
                s["values"],
                {"M_SPLIT": None, "M_UNIFORM": None, "M_SEP": None},
            )
            # Re-check directly on semantics layer too.
            j = elaborate(M0_SAMPLE_STREAMS[s["stream"]])
            res = eval_formula(j.formula, M_SPLIT)
            self.assertIsNone(res.value)
            self.assertIn(EvidenceOrigin.NORMATIVE_STANCE, res.dependencies)

    def test_criterion_6_codec_audit_and_human_caveat(self) -> None:
        c6 = self.report["criteria"]["codec_audit_and_readability"]
        self.assertEqual(len(c6["audits"]), 3)
        for audit in c6["audits"]:
            self.assertIs(audit["ok"], True, audit["codec_name"])
            self.assertEqual(audit["checked_streams"], 15)
            self.assertTrue(all(audit["checks"].values()))
        self.assertEqual(c6["human_readability_status"], "PENDING_REN_BLIND_TRIAL")
        self.assertIs(c6["machine_cannot_substitute_human_judgment"], True)

    def test_default_audit_without_extra_slot_checks_and_premature_bridge_blocked(self) -> None:
        from discourse.articulation import Op, OpCode, WallViolationError
        from discourse.codecs.protocol import check_codec_consistency

        for codec in (
            ClassicalZhCodec(DEFAULT_ZH_LEXICON),
            ClassicalZhCodec(ALT_SWAPPED_LEXICON),
            BinaryPrefixCodec(),
        ):
            audit = check_codec_consistency(codec, tuple(M0_SAMPLE_STREAMS.values()))
            self.assertTrue(audit.ok, f"{codec.name}: {audit.errors}")
            self.assertTrue(audit.checks["slot_checks"])

            for bad_stream, exp_code in (
                (
                    (
                        Op(OpCode.BRIDGE_NO_SPLIT),
                        Op(OpCode.TAG_EVIDENTIAL_FINITE),
                        Op(OpCode.OBS_SAME_DIFF_HARM),
                        Op(OpCode.PROMOTE_TO_LI),
                    ),
                    "W1_BRIDGE_REQUIRES_ALL_SAFE_OBS",
                ),
                (
                    (
                        Op(OpCode.BRIDGE_NO_SPLIT),
                        Op(OpCode.TAG_EVIDENTIAL_FINITE),
                        Op(OpCode.OBS_SAME_DIFF_HARM),
                        Op(OpCode.CLAIM_UNIVERSAL_SAFE),
                    ),
                    "W1_BRIDGE_REQUIRES_ALL_SAFE_OBS",
                ),
                (
                    (
                        Op(OpCode.BRIDGE_NO_SPLIT),
                        Op(OpCode.TAG_EVIDENTIAL_FINITE),
                        Op(OpCode.CLAIM_UNIVERSAL_SAFE),
                    ),
                    "W1_BRIDGE_REQUIRES_ALL_SAFE_OBS",
                ),
                (
                    (Op(OpCode.OBS_SAME_DIFF_HARM), Op(OpCode.CLAIM_UNIVERSAL_SAFE)),
                    "W1_HARM_SPLIT_BLOCKS_UNIVERSAL_SAFE",
                ),
            ):
                decoded = codec.decode(codec.encode(bad_stream))
                with self.assertRaises(WallViolationError) as cm:
                    elaborate(decoded)
                self.assertEqual(cm.exception.code, exp_code)

    def test_cli_json_and_check_byte_identical(self) -> None:
        json_buf = io.StringIO()
        with redirect_stdout(json_buf):
            rc_json = main(["--json"])
        self.assertEqual(rc_json, 0)
        parsed = json.loads(json_buf.getvalue())
        self.assertEqual(parsed["passed"], 6)
        self.assertIs(parsed["all_ok"], True)

        check_buf = io.StringIO()
        with redirect_stdout(check_buf):
            rc_check = main(["--check"])
        self.assertEqual(rc_check, 0)
        self.assertIn("[PASS] report_byte_identical", check_buf.getvalue())

        self.assertTrue(DEFAULT_REPORT_PATH.exists())
        expected_bytes = render_report_zh(self.report).encode("utf-8")
        self.assertEqual(DEFAULT_REPORT_PATH.read_bytes(), expected_bytes)

    def test_discourse_package_hygiene(self) -> None:
        for path in sorted(DISCOURSE_DIR.rglob("*.py")):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(_SIDECAR_NEEDLE, text, f"sidecar marker in {path}")
            self.assertNotIn(_ARCHIVE_NEEDLE, text, f"archive reference in {path}")
            tree = ast.parse(text, filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {path}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"float literal in {path}")


if __name__ == "__main__":
    unittest.main()
