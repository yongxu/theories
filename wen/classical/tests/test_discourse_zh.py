#!/usr/bin/env python3
"""Unit tests for the Wen M0 swappable, bracketless Classical Chinese codec.

Stdlib unittest only; safe under ``python3 -B -O`` (zero bare ``assert``).
"""
from __future__ import annotations

import ast
from pathlib import Path
import re
import sys
import unittest

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
CODEC_PATH = CLASSICAL_DIR / "discourse" / "codecs" / "classical_zh_codec.py"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

from discourse import (  # noqa: E402
    M0_SAMPLE_STREAMS,
    M_SEP,
    M_SPLIT,
    M_UNIFORM,
    EvidenceOrigin,
    LibraryContext,
    NormativeCommit,
    Op,
    OpCode,
    Sort,
    StanceAction,
    UnresolvedOmissionError,
    WallTag,
    WallViolationError,
    elaborate,
    eval_formula,
)
from discourse.codecs import (  # noqa: E402
    CodecConsistencyError,
    CodecError,
    WenCodec,
    check_codec_consistency,
)
from discourse.codecs.classical_zh_codec import (  # noqa: E402
    ALT_SWAPPED_LEXICON,
    DEFAULT_ZH_LEXICON,
    ClassicalZhCodec,
    SurfaceLexicon,
    make_lexicon,
    validate_lexicon,
)

CJK_RE = re.compile(r"[\u4e00-\u9fff]")
BRACKET_CHARS = frozenset("()[]{}「」『』（）【】《》〈〉")


def _all_lexicon_chars(lexicon: SurfaceLexicon) -> set[str]:
    chars: set[str] = set()
    for _name, tok in lexicon._scalar_fields():
        chars.update(tok)
    for _k, tok in lexicon.sort_tokens:
        chars.update(tok)
    for _k, tok in lexicon.stance_action_tokens:
        chars.update(tok)
    for _k, tok in lexicon.domain_tokens:
        chars.update(tok)
    for _k, tok in lexicon.level_numerals:
        chars.update(tok)
    return chars


class TestHygieneAndLexiconPurity(unittest.TestCase):
    def test_no_bridge_history_compiler_floats_or_bare_asserts(self) -> None:
        source = CODEC_PATH.read_text(encoding="utf-8")
        self.assertNotIn("; @bridge", source)
        self.assertNotIn("@bridge", source)
        self.assertNotIn("history/", source)
        self.assertNotIn(".wenz", source)
        self.assertNotIn("compiler", source)

        tree = ast.parse(source, filename=str(CODEC_PATH))
        for node in ast.walk(tree):
            self.assertNotIsInstance(
                node,
                ast.Assert,
                f"bare assert at line {getattr(node, 'lineno', '?')}",
            )
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(
                    node.value,
                    float,
                    f"float literal at line {getattr(node, 'lineno', '?')}",
                )
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    self.assertIn(top, sys.stdlib_module_names)
            elif isinstance(node, ast.ImportFrom):
                if node.level == 0 and node.module:
                    top = node.module.split(".")[0]
                    self.assertIn(top, sys.stdlib_module_names)

    def test_zero_cjk_inside_codec_and_parser_functions(self) -> None:
        source = CODEC_PATH.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(CODEC_PATH))
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for inner in ast.walk(node):
                    if isinstance(inner, ast.Constant) and isinstance(inner.value, str):
                        matches = CJK_RE.findall(inner.value)
                        self.assertEqual(
                            matches,
                            [],
                            f"hardcoded CJK {matches!r} inside function {node.name}",
                        )

    def test_default_and_alt_lexicons_have_zero_char_overlap(self) -> None:
        default_chars = _all_lexicon_chars(DEFAULT_ZH_LEXICON)
        alt_chars = _all_lexicon_chars(ALT_SWAPPED_LEXICON)
        self.assertTrue(default_chars)
        self.assertTrue(alt_chars)
        self.assertEqual(default_chars & alt_chars, set())


class TestCodecProtocolAndConsistency(unittest.TestCase):
    def test_protocol_and_consistency_both_lexicons(self) -> None:
        streams = list(M0_SAMPLE_STREAMS.values())
        self.assertEqual(len(streams), 15)

        for lexicon in (DEFAULT_ZH_LEXICON, ALT_SWAPPED_LEXICON):
            codec = ClassicalZhCodec(lexicon)
            self.assertIsInstance(codec, WenCodec)
            audit = check_codec_consistency(
                codec,
                streams,
                extra_slot_checks=codec.slot_checks,
                extra_wall_checks=codec.wall_checks,
            )
            self.assertTrue(
                audit.ok,
                f"consistency audit failed for {lexicon.name}: {audit.errors}",
            )
            self.assertEqual(audit.checked_streams, 15)
            for check_name, passed in audit.checks.items():
                self.assertTrue(passed, f"{lexicon.name}: check {check_name} failed")

    def test_no_brackets_or_ascii_variables_in_rendered_streams(self) -> None:
        for lexicon in (DEFAULT_ZH_LEXICON, ALT_SWAPPED_LEXICON):
            codec = ClassicalZhCodec(lexicon)
            for name, stream in M0_SAMPLE_STREAMS.items():
                rendered = codec.encode(stream)
                overlap = set(rendered) & BRACKET_CHARS
                self.assertEqual(overlap, set(), f"{name}: found brackets {overlap}")
                self.assertTrue(
                    rendered.isascii() is False,
                    f"{name}: expected non-ASCII Wen text",
                )
                self.assertFalse(
                    any(ch.isascii() and ch.isalnum() for ch in rendered),
                    f"{name}: unexpected ASCII variable/digit in {rendered!r}",
                )


class TestExactClassicalZhSentences(unittest.TestCase):
    def setUp(self) -> None:
        self.zh = ClassicalZhCodec(DEFAULT_ZH_LEXICON)
        self.alt = ClassicalZhCodec(ALT_SWAPPED_LEXICON)

    def test_all_target_sentences_encode_and_decode_exact(self) -> None:
        cases: list[tuple[str, tuple[Op, ...]]] = [
            ("各境皆有策可全。", M0_SAMPLE_STREAMS["forall_exists"]),
            ("有一策可全诸境。", M0_SAMPLE_STREAMS["exists_forall"]),
            ("同见而异害。", M0_SAMPLE_STREAMS["obs_split_li"]),
            ("尝同见而异害。", M0_SAMPLE_STREAMS["obs_split_yan"]),
            ("同见而皆安。", M0_SAMPLE_STREAMS["obs_all_safe_li"]),
            ("尝同见而皆安。", M0_SAMPLE_STREAMS["obs_all_safe_yan"]),
            ("尝同见而皆安，且无分异，故必恒安。", M0_SAMPLE_STREAMS["obs_all_safe_bridged"]),
            ("必恒安。", M0_SAMPLE_STREAMS["universal_safe_li"]),
            ("愿缓其行。", M0_SAMPLE_STREAMS["stance_hold"]),
            ("愿速其行。", M0_SAMPLE_STREAMS["stance_act"]),
            ("未辨其异，愿缓其行。", M0_SAMPLE_STREAMS["guarded_stance_hold"]),
            ("未辨其异，愿速其行。", M0_SAMPLE_STREAMS["guarded_stance_act"]),
            ("有甲属试域使真。", M0_SAMPLE_STREAMS["exist_trial_omitted"]),
            ("一阶之有甲属试域使真。", M0_SAMPLE_STREAMS["exist_trial_l1"]),
            ("二阶之有甲属试域使真。", M0_SAMPLE_STREAMS["exist_trial_l2"]),
            (
                "尝同见而皆安，故必恒安。",
                (
                    Op(OpCode.TAG_EVIDENTIAL_FINITE),
                    Op(OpCode.OBS_SAME_ALL_SAFE),
                    Op(OpCode.CLAIM_UNIVERSAL_SAFE),
                ),
            ),
            (
                "同见而异害，故当缓其行。",
                (
                    Op(OpCode.OBS_SAME_DIFF_HARM),
                    Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.HOLD),
                ),
            ),
            (
                "未辨其异，故当缓其行。",
                (
                    Op(OpCode.GUARD_UNRESOLVED),
                    Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.HOLD),
                ),
            ),
            (
                "未辨其异，愿缓其行，故实为理。",
                (
                    Op(OpCode.GUARD_UNRESOLVED),
                    Op(OpCode.STANCE_YUAN, StanceAction.HOLD),
                    Op(OpCode.PROMOTE_TO_LI),
                ),
            ),
            (
                "尝同见而皆安，故实为理。",
                (
                    Op(OpCode.TAG_EVIDENTIAL_FINITE),
                    Op(OpCode.OBS_SAME_ALL_SAFE),
                    Op(OpCode.PROMOTE_TO_LI),
                ),
            ),
        ]
        for sentence, expected_ops in cases:
            self.assertEqual(
                self.zh.decode(sentence),
                expected_ops,
                f"decode mismatch for {sentence!r}",
            )
            self.assertEqual(
                self.zh.encode(expected_ops),
                sentence,
                f"encode mismatch for {expected_ops!r}",
            )

    def test_compositional_generalization_beyond_sample_streams(self) -> None:
        extra_streams: list[tuple[Op, ...]] = [
            (
                Op(OpCode.INTRO_FORALL, Sort.ACT),
                Op(OpCode.INTRO_EXISTS, Sort.SIT),
                Op(OpCode.APPLY_SAFE),
            ),
            (
                Op(OpCode.INTRO_EXISTS, Sort.SIT),
                Op(OpCode.INTRO_FORALL, Sort.ACT),
                Op(OpCode.APPLY_SAFE),
            ),
            (
                Op(OpCode.INTRO_FORALL, Sort.SIT),
                Op(OpCode.INTRO_FORALL, Sort.ACT),
                Op(OpCode.APPLY_SAFE),
            ),
            (
                Op(OpCode.INTRO_EXISTS, Sort.ACT),
                Op(OpCode.INTRO_EXISTS, Sort.SIT),
                Op(OpCode.APPLY_SAFE),
            ),
            (Op(OpCode.EXIST_IN_DOMAIN, ("BASE", 0)),),
            (Op(OpCode.EXIST_IN_DOMAIN, ("META", 9)),),
            (Op(OpCode.OBS_SAME_ALL_SAFE), Op(OpCode.TAG_EVIDENTIAL_FINITE)),
            (Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.ACT),),
            (Op(OpCode.PROMOTE_TO_LI),),
        ]
        for stream in extra_streams:
            for codec in (self.zh, self.alt):
                text = codec.encode(stream)
                self.assertEqual(codec.decode(text), stream)

    def test_operative_word_swaps_flip_semantics_and_digest(self) -> None:
        hold_ops = self.zh.decode("未辨其异，愿缓其行。")
        act_ops = self.zh.decode("未辨其异，愿速其行。")
        hold_j = elaborate(hold_ops)
        act_j = elaborate(act_ops)

        self.assertIsInstance(hold_j.formula, NormativeCommit)
        self.assertIsInstance(act_j.formula, NormativeCommit)
        self.assertEqual(hold_j.formula.stance_action, StanceAction.HOLD)
        self.assertEqual(act_j.formula.stance_action, StanceAction.ACT)
        self.assertEqual(hold_j.wall, WallTag.S3_YUAN)
        self.assertEqual(act_j.wall, WallTag.S3_YUAN)
        self.assertNotEqual(hold_j.digest_sha256, act_j.digest_sha256)

        fe_j = elaborate(self.zh.decode("各境皆有策可全。"))
        ef_j = elaborate(self.zh.decode("有一策可全诸境。"))
        self.assertNotEqual(fe_j.digest_sha256, ef_j.digest_sha256)
        self.assertIs(eval_formula(fe_j.formula, M_SPLIT).value, True)
        self.assertIs(eval_formula(ef_j.formula, M_SPLIT).value, False)
        self.assertIs(eval_formula(fe_j.formula, M_UNIFORM).value, True)
        self.assertIs(eval_formula(ef_j.formula, M_UNIFORM).value, True)
        self.assertIs(eval_formula(fe_j.formula, M_SEP).value, True)
        self.assertIs(eval_formula(ef_j.formula, M_SEP).value, False)

    def test_wall_violations_and_bridged_promotion(self) -> None:
        with self.assertRaises(WallViolationError) as cm_w1:
            elaborate(self.zh.decode("尝同见而皆安，故必恒安。"))
        self.assertEqual(cm_w1.exception.code, "W1_YAN_NOT_ENTAILS_LI")

        bridged = elaborate(self.zh.decode("尝同见而皆安，且无分异，故必恒安。"))
        self.assertEqual(bridged.wall, WallTag.S1_LI)
        self.assertIn(EvidenceOrigin.DEDUCTIVE, bridged.evidence)
        self.assertIn(EvidenceOrigin.OBSERVATION, bridged.evidence)

        with self.assertRaises(WallViolationError) as cm_w2_obs:
            elaborate(self.zh.decode("同见而异害，故当缓其行。"))
        self.assertEqual(cm_w2_obs.exception.code, "W2_DU_NOT_ENTAILS_YUAN")
        self.assertEqual(cm_w2_obs.exception.source_wall, WallTag.S1_LI)

        with self.assertRaises(WallViolationError) as cm_w2_guard:
            elaborate(self.zh.decode("未辨其异，故当缓其行。"))
        self.assertEqual(cm_w2_guard.exception.code, "W2_DU_NOT_ENTAILS_YUAN")

        with self.assertRaises(WallViolationError) as cm_w2_promo:
            elaborate(self.zh.decode("未辨其异，愿缓其行，故实为理。"))
        self.assertEqual(cm_w2_promo.exception.code, "W2_YUAN_CANNOT_BE_LI")

        with self.assertRaises(WallViolationError) as cm_w1_promo:
            elaborate(self.zh.decode("尝同见而皆安，故实为理。"))
        self.assertEqual(cm_w1_promo.exception.code, "W1_YAN_NOT_ENTAILS_LI")

    def test_omitted_universe_level_fails_closed_under_ambiguity(self) -> None:
        omitted_ops = self.zh.decode("有甲属试域使真。")
        with self.assertRaises(UnresolvedOmissionError) as cm_empty:
            elaborate(omitted_ops, LibraryContext())
        self.assertEqual(cm_empty.exception.domain_id, "TRIAL")
        self.assertEqual(cm_empty.exception.candidates, ())

        with self.assertRaises(UnresolvedOmissionError) as cm_amb:
            elaborate(omitted_ops, LibraryContext({"TRIAL": (1, 2)}))
        self.assertEqual(cm_amb.exception.code, "AMBIGUOUS_UNIVERSE_LEVEL")
        self.assertEqual(cm_amb.exception.candidates, (1, 2))

        j_omitted_l1 = elaborate(omitted_ops, LibraryContext({"TRIAL": (1,)}))
        j_explicit_l1 = elaborate(self.zh.decode("一阶之有甲属试域使真。"))
        j_explicit_l2 = elaborate(self.zh.decode("二阶之有甲属试域使真。"))
        self.assertEqual(j_omitted_l1.digest_sha256, j_explicit_l1.digest_sha256)
        self.assertNotEqual(j_explicit_l1.digest_sha256, j_explicit_l2.digest_sha256)


class TestAlphabetIndependenceAndValidation(unittest.TestCase):
    def test_full_alphabet_swap_preserves_ops_and_digests(self) -> None:
        zh = ClassicalZhCodec(DEFAULT_ZH_LEXICON)
        alt = ClassicalZhCodec(ALT_SWAPPED_LEXICON)
        ctx = LibraryContext({"TRIAL": (1,)})

        for name, stream in M0_SAMPLE_STREAMS.items():
            zh_text = zh.encode(stream)
            alt_text = alt.encode(stream)
            self.assertNotEqual(zh_text, alt_text, f"{name}: texts should differ")
            zh_ops = zh.decode(zh_text)
            alt_ops = alt.decode(alt_text)
            self.assertEqual(zh_ops, stream, f"{name}: zh round-trip mismatch")
            self.assertEqual(alt_ops, stream, f"{name}: alt round-trip mismatch")
            self.assertEqual(zh_ops, alt_ops, f"{name}: decoded ops diverged")

            j_zh = elaborate(zh_ops, ctx)
            j_alt = elaborate(alt_ops, ctx)
            self.assertEqual(
                j_zh.digest_sha256,
                j_alt.digest_sha256,
                f"{name}: digest diverged under alphabet swap",
            )
            self.assertEqual(j_zh.canonical_json, j_alt.canonical_json)

    def test_make_lexicon_ascii_swap(self) -> None:
        ascii_lex = make_lexicon(
            {
                "name": "wen-m0-ascii-swap",
                "comma": ";",
                "period": ".",
                "forall_lead": "ALL_",
                "forall_scope": "_EACH_",
                "forall_obj": "EVERY_",
                "exists_lead": "EX_",
                "one_marker": "ONE_",
                "safe_pred": "_SAFE_",
                "conj_er": "_AND_",
                "evidential_finite": "OBS_",
                "obs_same": "SAME_VIEW",
                "harm_diff": "DIFF_HARM",
                "all_safe": "ALL_OK",
                "bridge_lead": "PLUS_",
                "bridge_no_split": "NO_SPLIT",
                "infer_lead": "THUS_",
                "necessity_marker": "NEC_",
                "universal_safe": "UNIV_SAFE",
                "guard_unresolved": "UNRESOLVED",
                "stance_marker": "WILL_",
                "entailed_ought_marker": "OUGHT_",
                "promote_li_marker": "TO_LI",
                "stance_suffix": "_ACT",
                "exist_witness": "W_",
                "belong_marker": "_IN_",
                "such_that_marker": "_TRUE",
                "level_marker": "_LVL",
                "possessive_zhi": "_OF_",
                "sort_tokens": ((Sort.SIT, "SIT"), (Sort.ACT, "ACT")),
                "stance_action_tokens": (
                    (StanceAction.HOLD, "HOLD"),
                    (StanceAction.ACT, "PROCEED"),
                ),
                "domain_tokens": (("TRIAL", "TRIAL_DOM"),),
                "level_numerals": ((0, "L0"), (1, "L1"), (2, "L2")),
            }
        )
        ascii_codec = ClassicalZhCodec(ascii_lex)
        zh_codec = ClassicalZhCodec(DEFAULT_ZH_LEXICON)
        ctx = LibraryContext({"TRIAL": (1,)})
        for name, stream in M0_SAMPLE_STREAMS.items():
            rendered = ascii_codec.encode(stream)
            self.assertTrue(rendered.isascii(), f"{name}: expected ASCII text")
            decoded = ascii_codec.decode(rendered)
            self.assertEqual(decoded, stream)
            self.assertEqual(
                elaborate(decoded, ctx).digest_sha256,
                elaborate(zh_codec.decode(zh_codec.encode(stream)), ctx).digest_sha256,
            )

    def test_validate_lexicon_rejects_collisions_and_wall_collapse(self) -> None:
        # Wall collapse: S3 stance marker == S1 necessity marker
        wall_collapse = make_lexicon({"stance_marker": DEFAULT_ZH_LEXICON.necessity_marker})
        self.assertTrue(validate_lexicon(wall_collapse))
        with self.assertRaises(CodecConsistencyError):
            ClassicalZhCodec(wall_collapse)

        # Wall collapse: entailed ought == stance marker
        ought_collapse = make_lexicon({"entailed_ought_marker": DEFAULT_ZH_LEXICON.stance_marker})
        self.assertTrue(validate_lexicon(ought_collapse))

        # Prefix collision at clause head
        head_prefix = make_lexicon({"obs_same": DEFAULT_ZH_LEXICON.evidential_finite + "见"})
        self.assertTrue(validate_lexicon(head_prefix))

        # Collision after exists_lead
        exists_collision = make_lexicon({"exist_witness": DEFAULT_ZH_LEXICON.one_marker})
        self.assertTrue(validate_lexicon(exists_collision))

        # Delimiter leakage inside a token
        delim_leak = make_lexicon({"safe_pred": "可，全"})
        self.assertTrue(validate_lexicon(delim_leak))

        # Whitespace inside a token
        ws_tok = make_lexicon({"safe_pred": "可 全"})
        self.assertTrue(validate_lexicon(ws_tok))

        # Duplicate domain surface token
        dup_dom = make_lexicon({"domain_tokens": (("TRIAL", "试域"), ("BASE", "试域"))})
        self.assertTrue(validate_lexicon(dup_dom))

        # Missing Sort entry
        missing_sort = make_lexicon({"sort_tokens": ((Sort.SIT, "境"),)})
        self.assertTrue(validate_lexicon(missing_sort))

        # Empty token
        empty_tok = make_lexicon({"conj_er": ""})
        self.assertTrue(validate_lexicon(empty_tok))

    def test_decode_fails_closed_on_malformed_inputs(self) -> None:
        zh = ClassicalZhCodec(DEFAULT_ZH_LEXICON)
        bad_inputs = [
            "",
            "   \n\t  ",
            "。",
            "各境皆有策可全",  # missing period
            "各境皆有策可全。。",  # extra period
            "各境皆有策可全。多",  # trailing garbage after period
            "各境皆有策可全多。",  # unconsumed trailing token in clause
            "未辨其异，，愿缓其行。",  # empty clause
            "故必恒安。",  # infer_lead on opening clause
            "尝同见而皆安，必恒安。",  # missing infer_lead after comma
            "未知之语。",  # unknown head token
            "有甲属未知域使真。",  # unknown domain
            "愿静其行。",  # unknown stance action
            "九九阶之有甲属试域使真。",  # unmapped level numeral
            "各境皆有策 可全。",  # internal whitespace
            "未辨其异，故必缓其行。",  # necessity_marker cannot take stance action
            "尝同见而皆安，且无分异，故必恒安，废话。",  # trailing garbage clause
        ]
        for bad in bad_inputs:
            with self.assertRaises(CodecError, msg=f"expected CodecError for {bad!r}"):
                zh.decode(bad)


if __name__ == "__main__":
    unittest.main()
