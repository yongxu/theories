#!/usr/bin/env python3
"""Unit tests for wen/classical/ Wen-Core AST, codec, and 3-style compiler.

Stdlib unittest only; safe under ``python3 -B -O`` (zero bare ``assert``).
"""
from __future__ import annotations

import io
from contextlib import redirect_stdout
from pathlib import Path
import sys
import unittest

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
WEN_ROOT = CLASSICAL_DIR.parent
FIXTURES_DIR = WEN_ROOT / "crates" / "daoli-wen-m0" / "examples" / "fixtures"
NATIVE_DIR = WEN_ROOT / "wen-native"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

import compiler  # noqa: E402
import wenz_codec as wc  # noqa: E402

REAL_FIXTURES = (
    "m2_ad1_overlap_overclaim.wenz",
    "m2_ad1_non_overlap_allow.wenz",
    "m2_tr2_split_grounding.wenz",
    "m2_tr2_evolved.wenz",
)


class TestKeywordBindings(unittest.TestCase):
    def test_bindings_live_against_atlas(self) -> None:
        res = compiler.validate_keyword_bindings()
        self.assertTrue(res["ok"], f"keyword binding validation failed: {res['errors']}")
        self.assertGreaterEqual(res["count"], 45)
        self.assertEqual(res["wall_leaks"], 0)
        self.assertEqual(res["errors"], [])

    def test_normative_wall_not_allowed_in_s1(self) -> None:
        kb = compiler.load_keyword_bindings()
        yuan = [e for e in kb["bindings"] if e["keyword"] == "愿"]
        self.assertEqual(len(yuan), 1)
        self.assertFalse(yuan[0]["allowed_in_s1_proof"])
        self.assertEqual(yuan[0]["stratum"], "S3")


class TestLosslessRoundTrip(unittest.TestCase):
    def _assert_roundtrip_all_styles(self, path: Path) -> None:
        self.assertTrue(path.exists(), f"missing fixture: {path}")
        orig = path.read_text(encoding="utf-8")
        for style in compiler.VALID_STYLES:
            with self.subTest(file=path.name, style=style):
                lifted = compiler.lift_from_wenz(orig, style=style)
                ast = compiler.parse_classical(lifted)
                rt = compiler.lower_to_wenz(ast)
                self.assertTrue(
                    wc.sexpr_equal(orig, rt),
                    f"round-trip sexpr mismatch for {path.name} ({style})",
                )

    def test_all_four_m0_fixtures(self) -> None:
        for name in REAL_FIXTURES:
            self._assert_roundtrip_all_styles(FIXTURES_DIR / name)

    def test_c0_bootstrap(self) -> None:
        self._assert_roundtrip_all_styles(NATIVE_DIR / "00_c0_bootstrap.wenz")

    def test_c1_four_laws(self) -> None:
        path = NATIVE_DIR / "01_c1_four_laws.wenz"
        orig = path.read_text(encoding="utf-8")
        for style in compiler.VALID_STYLES:
            with self.subTest(file=path.name, style=style):
                lifted = compiler.lift_from_wenz(orig, style=style)
                ast = compiler.parse_classical(lifted)
                # Default fail-closed wall guard blocks normative (愿) laws
                with self.assertRaises(compiler.WallLeakError):
                    compiler.lower_to_wenz(ast)
                # Explicit verbatim-wall round-trip preserves (愿) with zero loss
                rt = compiler.lower_to_wenz(ast, allow_normative_wall=True)
                self.assertTrue(
                    wc.sexpr_equal(orig, rt),
                    f"round-trip sexpr mismatch for {path.name} ({style})",
                )

    def test_bilingual_names_and_recursor_preserved(self) -> None:
        orig = (FIXTURES_DIR / "m2_ad1_overlap_overclaim.wenz").read_text(encoding="utf-8")
        for style in compiler.VALID_STYLES:
            lifted = compiler.lift_from_wenz(orig, style=style)
            ast = compiler.parse_classical(lifted)
            ind = ast["modules"][0]["decls"][0]
            self.assertEqual(ind["kind"], "inductive")
            self.assertEqual(ind["name"], "代理迹态|Ad1TraceState")
            self.assertEqual(ind["rec_name"], "代理归|Ad1TraceState.rec")
            self.assertEqual(ind["ctors"][0]["name"], "代理迹录|Ad1TraceState.mk")
            self.assertEqual(ast["modules"][0]["en_label"], "Ad1OverlapOverclaim")

    def test_styles_are_genuinely_distinct(self) -> None:
        orig = (FIXTURES_DIR / "m2_ad1_overlap_overclaim.wenz").read_text(encoding="utf-8")
        m = compiler.lift_from_wenz(orig, "mojing")
        s = compiler.lift_from_wenz(orig, "sanwen")
        j = compiler.lift_from_wenz(orig, "jingshuo")
        self.assertNotEqual(m, s)
        self.assertNotEqual(m, j)
        self.assertNotEqual(s, j)
        self.assertIn("显透 体", s)
        self.assertIn("【标】", j)
        self.assertIn("【说】", j)
        self.assertIn("【证】", j)


class TestThreeZerosNegative(unittest.TestCase):
    def test_unknown_top_level_token_fails_closed(self) -> None:
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical("幻词 XYZ\n")

    def test_unclosed_module_fails_closed(self) -> None:
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical('卷 TEST|"甲"|"Test"\n')

    def test_unknown_decl_keyword_fails_closed(self) -> None:
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical('卷 TEST|"甲"|"Test"\n妄 透 x 〔理〕 () : 理境\n终 TEST\n')

    def test_bare_hazard_bi_triggers_hazard_error(self) -> None:
        claim = (
            "境「H-BI」〔理〕：\n"
            "设：闭\n"
            "则：有危。\n"
        )
        with self.assertRaises(compiler.HazardError) as ctx:
            compiler.parse_l3_claim(claim)
        err = ctx.exception
        self.assertEqual(err.code, "AMBIGUOUS_OPEN_LOCUS")
        self.assertEqual(err.char, "闭")
        self.assertTrue(len(err.candidates) >= 2)
        self.assertTrue(len(err.hazard_notes) >= 1)

    def test_bare_hazard_ying_triggers_hazard_error(self) -> None:
        claim = (
            "境「H-YING」〔理〕：\n"
            "设：应\n"
            "则：有异。\n"
        )
        with self.assertRaises(compiler.HazardError) as ctx:
            compiler.parse_l3_claim(claim)
        self.assertEqual(ctx.exception.code, "AMBIGUOUS_OPEN_LOCUS")
        self.assertEqual(ctx.exception.char, "应")

    def test_wall_leak_normative_marker_in_li_claim(self) -> None:
        claim = (
            "境「W2-LEAK」〔理〕：\n"
            "设：同律而异愿。\n"
            "则：应当守界。\n"
        )
        with self.assertRaises(compiler.WallLeakError):
            compiler.parse_l3_claim(claim)

    def test_wall_leak_lowering_yuan_law_to_wenz(self) -> None:
        bad_src = (
            '卷 WL|"越界"|"WallLeak"\n'
            "律 藏 越界律|bad_law 〔愿〕 () : 理境 :=\n"
            "  真立\n"
            "终 WL\n"
        )
        ast = compiler.parse_classical(bad_src)
        with self.assertRaises(compiler.WallLeakError):
            compiler.lower_to_wenz(ast)

    def test_wall_leak_lowering_yuan_l3_claim_to_wenz(self) -> None:
        claim = (
            "境「W2-OK」〔愿〕：\n"
            "设：同律而异愿。\n"
            "则：应当守界。\n"
        )
        ast = compiler.parse_l3_claim(claim)
        self.assertEqual(ast["wall"], "愿")
        with self.assertRaises(compiler.WallLeakError):
            compiler.lower_to_wenz(ast)

    def test_jingshuo_canon_wall_mismatch_triggers_wall_leak(self) -> None:
        forged = (
            '【标】卷 JS-WALL|"壁异"|"JsWall"\n'
            "【标】律「foo」〔理〕，参零，得 理境。\n"
            "【说】律 透 bar 〔愿〕 () : 理境\n"
            "【证】真立\n"
            "终 JS-WALL\n"
        )
        with self.assertRaises(compiler.WallLeakError) as ctx:
            compiler.parse_classical(forged)
        self.assertEqual(ctx.exception.wall, "愿")
        self.assertEqual(ctx.exception.target_wall, "理")
        self.assertEqual(ctx.exception.line, 2)

    def test_jingshuo_canon_summary_drift_fails_closed(self) -> None:
        drifted = (
            '【标】卷 JS-DRIFT|"标异"|"JsDrift"\n'
            "【标】律「foo」〔理〕，参零，得 理境。\n"
            "【说】律 透 bar 〔理〕 () : 理境\n"
            "【证】真立\n"
            "终 JS-DRIFT\n"
        )
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical(drifted)

    def test_jingshuo_empty_canon_line_fails_closed(self) -> None:
        empty_canon = (
            '【标】卷 JS-EMPTY|"空标"|"JsEmpty"\n'
            "【标】\n"
            "【说】律 透 bar 〔理〕 () : 理境\n"
            "【证】真立\n"
            "终 JS-EMPTY\n"
        )
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical(empty_canon)

    def test_mojing_law_without_body_fails_closed(self) -> None:
        bodyless = (
            '卷 MJ-NOBODY|"无证"|"MjNoBody"\n'
            "律 藏 缺证律|missing_body 〔理〕 () : 理境\n"
            "终 MJ-NOBODY\n"
        )
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical(bodyless)

    def test_jingshuo_law_with_both_assign_and_zheng_fails_closed(self) -> None:
        dup_body = (
            '【标】卷 JS-DUP|"双证"|"JsDup"\n'
            "【标】律「dup_law」〔理〕，参零，得 理境。\n"
            "【说】律 藏 dup_law 〔理〕 () : 理境 := body1\n"
            "【证】body2\n"
            "终 JS-DUP\n"
        )
        with self.assertRaises(compiler.CompileError):
            compiler.parse_classical(dup_body)


class TestChannelBL3AndAtlasAudit(unittest.TestCase):
    def test_l3_claim_positive_with_metadata(self) -> None:
        claim = (
            "境「AD1-NON-OVERLAP」〔理〕：\n"
            "设：于「W1」之观，二历同录而一安一危。\n"
            "行：先期施探。\n"
            "则：唯于无分异之类得精证。\n"
            "截：「cut_1」\n"
            "护：「overlap_guard」\n"
            "底：1\n"
            "耗：1\n"
            "补：0\n"
            "期：2\n"
            "限：10\n"
        )
        ast = compiler.parse_classical(claim)
        self.assertEqual(ast["kind"], "l3_claim")
        self.assertEqual(ast["claim_id"], "AD1-NON-OVERLAP")
        self.assertEqual(ast["wall"], "理")
        self.assertEqual(len(ast["clauses"]["设"]), 1)
        self.assertEqual(len(ast["clauses"]["行"]), 1)
        self.assertEqual(len(ast["clauses"]["则"]), 1)
        for mk in ("截", "护", "底", "耗", "补", "期", "限"):
            self.assertEqual(len(ast["meta"][mk]), 1)

    def test_l3_claim_malformed_line_fails_closed(self) -> None:
        bad = (
            "境「BAD」〔理〕：\n"
            "妄行：无此子句。\n"
        )
        with self.assertRaises(compiler.CompileError):
            compiler.parse_l3_claim(bad)

    def test_atlas_36_laws_and_20_specimens(self) -> None:
        res = compiler.check_atlas_laws_and_specimens()
        self.assertTrue(res["ok"], f"atlas audit failed: {res}")
        self.assertEqual(res["laws"]["total"], 36)
        self.assertEqual(res["laws"]["passed"], 36)
        self.assertEqual(res["specimens"]["total"], 20)
        self.assertEqual(res["specimens"]["passed"], 20)
        self.assertEqual(res["dropped_tokens"], 0)
        self.assertEqual(res["silent_guesses"], 0)


class TestCLI(unittest.TestCase):
    def test_cli_roundtrip_and_check(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = compiler.main(["roundtrip", str(FIXTURES_DIR / "m2_ad1_overlap_overclaim.wenz"), "--style", "all"])
        self.assertEqual(rc, 0)
        self.assertIn("[PASS]", buf.getvalue())

        buf2 = io.StringIO()
        with redirect_stdout(buf2):
            rc2 = compiler.main(["check"])
        self.assertEqual(rc2, 0)
        self.assertIn("dropped_tokens=0", buf2.getvalue())


if __name__ == "__main__":
    unittest.main()
