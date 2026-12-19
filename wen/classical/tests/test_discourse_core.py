#!/usr/bin/env python3
"""Unit tests for Wen M0 Layer-0 semantics, Layer-1 calculus, and Layer-2 codec protocol.

Stdlib unittest only; safe under ``python3 -B -O`` (zero bare ``assert``).
"""
from __future__ import annotations

import ast
from collections.abc import Sequence
from pathlib import Path
import re
import sys
import unittest

CLASSICAL_DIR = Path(__file__).resolve().parent.parent
DISCOURSE_DIR = CLASSICAL_DIR / "discourse"

if str(CLASSICAL_DIR) not in sys.path:
    sys.path.insert(0, str(CLASSICAL_DIR))

from discourse import (  # noqa: E402
    CANONICAL_MODELS,
    M0_SAMPLE_STREAMS,
    M_SEP,
    M_SPLIT,
    M_UNIFORM,
    EvidenceOrigin,
    Exists,
    ExistsInDomain,
    Forall,
    LibraryContext,
    NormativeCommit,
    ObsEqAllSafe,
    ObsEqHarmSplit,
    Op,
    OpCode,
    SafePair,
    ScopeError,
    Sort,
    StanceAction,
    UniversalSafe,
    UnresolvedOmissionError,
    WallTag,
    WallViolationError,
    WorldModel,
    default_coarse_classes,
    default_probed_classes,
    elaborate,
    eval_formula,
)
from discourse.codecs import (  # noqa: E402
    CodecError,
    WenCodec,
    check_codec_consistency,
)

CJK_RE = re.compile(r"[\u4e00-\u9fff]")


def _discourse_py_files() -> list[Path]:
    return sorted(DISCOURSE_DIR.rglob("*.py"))


class TestHygieneInvariants(unittest.TestCase):
    def test_zero_cjk_in_discourse_sources(self) -> None:
        files = _discourse_py_files()
        self.assertGreaterEqual(len(files), 8)

        strict_zero_cjk = {
            DISCOURSE_DIR / "__init__.py",
            DISCOURSE_DIR / "semantics.py",
            DISCOURSE_DIR / "articulation.py",
            DISCOURSE_DIR / "compositional.py",
            DISCOURSE_DIR / "codecs" / "__init__.py",
            DISCOURSE_DIR / "codecs" / "protocol.py",
        }
        lexicon_only_cjk_files = {
            DISCOURSE_DIR / "codecs" / "comp_zh_codec.py",
            DISCOURSE_DIR / "codecs" / "idiomatic_zh_codec.py",
        }
        report_generators = {
            DISCOURSE_DIR / "m1_live_bridge.py",
            DISCOURSE_DIR / "idiomatic_parity.py",
            DISCOURSE_DIR / "blind_trial_m2.py",
        }

        seen_expected = strict_zero_cjk | lexicon_only_cjk_files | report_generators
        self.assertEqual(
            set(files),
            seen_expected,
            "categorize any new discourse/*.py file explicitly for CJK hygiene auditing",
        )

        # Layer 0, Layer 1, codec protocol, and binary codec: ZERO CJK anywhere.
        for path in sorted(strict_zero_cjk):
            text = path.read_text(encoding="utf-8")
            matches = CJK_RE.findall(text)
            self.assertEqual(
                matches,
                [],
                f"unexpected CJK characters {matches!r} in {path}",
            )

        # Layer-2 ZH codecs: CJK lives solely in lexicon data tables;
        # zero CJK characters inside any function/method AST node.
        for lex_file in sorted(lexicon_only_cjk_files):
            zh_tree = ast.parse(
                lex_file.read_text(encoding="utf-8"),
                filename=str(lex_file),
            )
            for node in ast.walk(zh_tree):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    for inner in ast.walk(node):
                        if isinstance(inner, ast.Constant) and isinstance(inner.value, str):
                            matches = CJK_RE.findall(inner.value)
                            self.assertEqual(
                                matches,
                                [],
                                f"hardcoded CJK {matches!r} in {lex_file.name}:{node.name}",
                            )

        # Report generators: zero CJK inside all computation functions;
        # Chinese report/sheet templates live exclusively inside the named renderer.
        report_template_funcs = {
            DISCOURSE_DIR / "m1_live_bridge.py": frozenset({"render_report_zh"}),
            DISCOURSE_DIR / "idiomatic_parity.py": frozenset({"render_report_zh"}),
            DISCOURSE_DIR / "blind_trial_m2.py": frozenset({"build_bundle"}),
        }
        for rep_file in sorted(report_generators):
            exp_tree = ast.parse(
                rep_file.read_text(encoding="utf-8"),
                filename=str(rep_file),
            )
            for node in ast.walk(exp_tree):
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    if node.name in report_template_funcs[rep_file]:
                        continue
                    for inner in ast.walk(node):
                        if isinstance(inner, ast.Constant) and isinstance(inner.value, str):
                            matches = CJK_RE.findall(inner.value)
                            self.assertEqual(
                                matches,
                                [],
                                f"unexpected CJK {matches!r} in {rep_file.name}:{node.name}",
                            )

    def test_zero_bare_asserts_and_floats_in_discourse_sources(self) -> None:
        for path in _discourse_py_files():
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    f"bare assert found in {path}:{getattr(node, 'lineno', '?')}",
                )
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(
                        node.value,
                        float,
                        f"float literal {node.value!r} found in {path}:{getattr(node, 'lineno', '?')}",
                    )

    def test_stdlib_only_and_no_history_or_bridge_sidecar(self) -> None:
        for path in _discourse_py_files():
            text = path.read_text(encoding="utf-8")
            self.assertNotIn("; @bridge", text, f"sidecar bridge metadata in {path}")
            self.assertNotIn("history/", text, f"history/ reference in {path}")
            tree = ast.parse(text, filename=str(path))
            if path == DISCOURSE_DIR / "m1_live_bridge.py":
                extra_allowed = frozenset({"mirror", "discourse"})
            elif path == DISCOURSE_DIR / "blind_trial_m2.py":
                extra_allowed = frozenset({"discourse"})
            else:
                extra_allowed = frozenset()
            allowed = sys.stdlib_module_names | extra_allowed
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertIn(top, allowed, f"non-stdlib import {top} in {path}")
                elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
                    top = node.module.split(".")[0]
                    self.assertIn(top, allowed, f"non-stdlib import {top} in {path}")


class TestLayer0Semantics(unittest.TestCase):
    def test_world_model_is_immutable(self) -> None:
        with self.assertRaises(TypeError):
            M_SPLIT.obs_partition["s0"] = "o9"  # type: ignore[index]
        with self.assertRaises(TypeError):
            M_SPLIT.safe_pred[("s0", "a0")] = False  # type: ignore[index]
        self.assertEqual(set(CANONICAL_MODELS.keys()), {"M_SPLIT", "M_UNIFORM", "M_SEP"})

    def test_quantifier_order_and_debruijn_across_canonical_models(self) -> None:
        fe = Forall(Sort.SIT, Exists(Sort.ACT, SafePair(sit_idx=1, act_idx=0)))
        ef = Exists(Sort.ACT, Forall(Sort.SIT, SafePair(sit_idx=0, act_idx=1)))

        expected = {
            "M_SPLIT": (True, False, True),
            "M_UNIFORM": (True, True, False),
            "M_SEP": (True, False, False),
        }
        for name, (exp_fe, exp_ef, exp_split) in expected.items():
            model = CANONICAL_MODELS[name]
            res_fe = eval_formula(fe, model)
            res_ef = eval_formula(ef, model)
            res_split = eval_formula(ObsEqHarmSplit(evidential=False), model)
            self.assertEqual(res_fe.value, exp_fe, name)
            self.assertEqual(res_fe.wall, WallTag.S1_LI)
            self.assertEqual(res_fe.dependencies, frozenset({EvidenceOrigin.DEDUCTIVE}))
            self.assertEqual(res_ef.value, exp_ef, name)
            self.assertEqual(res_ef.wall, WallTag.S1_LI)
            self.assertEqual(res_split.value, exp_split, name)
            self.assertEqual(res_split.wall, WallTag.S1_LI)

    def test_continuation_classes_coarse_vs_probed(self) -> None:
        self.assertEqual(default_coarse_classes(M_SPLIT), (("s0", "s1"),))
        self.assertEqual(default_probed_classes(M_SPLIT), (("s0",), ("s1",)))

        self.assertEqual(default_coarse_classes(M_UNIFORM), (("s0", "s1"),))
        self.assertEqual(default_probed_classes(M_UNIFORM), (("s0", "s1"),))

        self.assertEqual(default_coarse_classes(M_SEP), (("s0",), ("s1",)))
        self.assertEqual(default_probed_classes(M_SEP), (("s0",), ("s1",)))

    def test_obs_all_safe_and_universal_safe(self) -> None:
        all_safe_model = WorldModel(
            name="M_ALL_SAFE",
            situations=("s0", "s1"),
            actions=("a0", "a1"),
            obs_partition={"s0": "o0", "s1": "o0"},
            safe_pred={
                ("s0", "a0"): True,
                ("s0", "a1"): True,
                ("s1", "a0"): True,
                ("s1", "a1"): True,
            },
        )
        self.assertIs(eval_formula(ObsEqAllSafe(evidential=True), all_safe_model).value, True)
        self.assertEqual(
            eval_formula(ObsEqAllSafe(evidential=True), all_safe_model).wall,
            WallTag.S2_YAN,
        )
        res_u = eval_formula(UniversalSafe(bridged=True), all_safe_model)
        self.assertIs(res_u.value, True)
        self.assertEqual(res_u.wall, WallTag.S1_LI)
        self.assertEqual(
            res_u.dependencies,
            frozenset({EvidenceOrigin.DEDUCTIVE, EvidenceOrigin.OBSERVATION}),
        )

        self.assertIs(eval_formula(ObsEqAllSafe(), M_SPLIT).value, False)
        self.assertIs(eval_formula(ObsEqAllSafe(), M_UNIFORM).value, False)
        self.assertIs(eval_formula(ObsEqAllSafe(), M_SEP).value, False)
        self.assertIs(eval_formula(UniversalSafe(), M_SPLIT).value, False)

    def test_normative_commit_requires_separate_stance_oracle(self) -> None:
        commit_hold = NormativeCommit(StanceAction.HOLD, "DIRECT")
        commit_act = NormativeCommit(StanceAction.ACT, "DIRECT")

        res_hold = eval_formula(commit_hold, M_SPLIT)
        res_act = eval_formula(commit_act, M_SPLIT)
        self.assertIsNone(res_hold.value)
        self.assertIsNone(res_act.value)
        self.assertEqual(res_hold.wall, WallTag.S3_YUAN)
        self.assertEqual(res_hold.dependencies, frozenset({EvidenceOrigin.NORMATIVE_STANCE}))

        oracle_model = WorldModel(
            name="M_ORACLE",
            situations=("s0",),
            actions=("a0",),
            obs_partition={"s0": "o0"},
            safe_pred={("s0", "a0"): True},
            preference_pred={StanceAction.HOLD: True, StanceAction.ACT: False},
        )
        self.assertIs(eval_formula(commit_hold, oracle_model).value, True)
        self.assertIs(eval_formula(commit_act, oracle_model).value, False)
        self.assertEqual(eval_formula(commit_hold, oracle_model).wall, WallTag.S3_YUAN)

    def test_debruijn_errors_and_missing_safety_entry(self) -> None:
        with self.assertRaises(ValueError):
            eval_formula(Forall(Sort.SIT, SafePair(0, 0)), M_SPLIT)
        with self.assertRaises(ValueError):
            eval_formula(SafePair(0, 0), M_SPLIT)

        partial = WorldModel(
            name="M_PARTIAL",
            situations=("s0",),
            actions=("a0",),
            obs_partition={"s0": "o0"},
            safe_pred={},
        )
        res = eval_formula(Forall(Sort.SIT, Exists(Sort.ACT, SafePair(1, 0))), partial)
        self.assertIsNone(res.value)
        self.assertEqual(res.wall, WallTag.U_WEI)

    def test_exists_in_domain_preserves_level(self) -> None:
        l0 = ExistsInDomain("TRIAL", 0)
        l1 = ExistsInDomain("TRIAL", 1)
        l2 = ExistsInDomain("TRIAL", 2)
        self.assertIs(eval_formula(l0, M_SPLIT).value, False)
        self.assertIs(eval_formula(l1, M_SPLIT).value, True)
        self.assertIs(eval_formula(l2, M_SPLIT).value, True)
        self.assertEqual(l1.to_dict()["level"], 1)
        self.assertEqual(l2.to_dict()["level"], 2)


class TestLayer1Articulation(unittest.TestCase):
    def test_quantifier_elaboration_matches_layer0_semantics(self) -> None:
        j_fe = elaborate(M0_SAMPLE_STREAMS["forall_exists"])
        j_ef = elaborate(M0_SAMPLE_STREAMS["exists_forall"])

        self.assertEqual(j_fe.formula, Forall(Sort.SIT, Exists(Sort.ACT, SafePair(1, 0))))
        self.assertEqual(j_ef.formula, Exists(Sort.ACT, Forall(Sort.SIT, SafePair(0, 1))))
        self.assertNotEqual(j_fe.digest_sha256, j_ef.digest_sha256)
        self.assertIs(eval_formula(j_fe.formula, M_SPLIT).value, True)
        self.assertIs(eval_formula(j_ef.formula, M_SPLIT).value, False)
        self.assertIs(eval_formula(j_ef.formula, M_UNIFORM).value, True)

    def test_nested_shadowed_binder_uses_most_recent_sit(self) -> None:
        stream = (
            Op(OpCode.INTRO_FORALL, Sort.SIT),
            Op(OpCode.INTRO_EXISTS, Sort.ACT),
            Op(OpCode.INTRO_FORALL, Sort.SIT),
            Op(OpCode.APPLY_SAFE),
        )
        judgment = elaborate(stream)
        self.assertEqual(
            judgment.formula,
            Forall(Sort.SIT, Exists(Sort.ACT, Forall(Sort.SIT, SafePair(sit_idx=0, act_idx=1)))),
        )
        self.assertIs(eval_formula(judgment.formula, M_SPLIT).value, False)
        self.assertIs(eval_formula(judgment.formula, M_UNIFORM).value, True)

    def test_evidential_wall_w1_and_bridge(self) -> None:
        j_li = elaborate(M0_SAMPLE_STREAMS["obs_split_li"])
        j_yan = elaborate(M0_SAMPLE_STREAMS["obs_split_yan"])
        self.assertEqual(j_li.wall, WallTag.S1_LI)
        self.assertEqual(j_yan.wall, WallTag.S2_YAN)
        self.assertEqual(j_li.formula, ObsEqHarmSplit(evidential=False))
        self.assertEqual(j_yan.formula, ObsEqHarmSplit(evidential=True))
        self.assertNotEqual(j_li.digest_sha256, j_yan.digest_sha256)

        j_suffix = elaborate((Op(OpCode.OBS_SAME_DIFF_HARM), Op(OpCode.TAG_EVIDENTIAL_FINITE)))
        self.assertEqual(j_suffix.formula, j_yan.formula)
        self.assertEqual(j_suffix.digest_sha256, j_yan.digest_sha256)

        with self.assertRaises(WallViolationError) as cm:
            elaborate((Op(OpCode.TAG_EVIDENTIAL_FINITE), Op(OpCode.CLAIM_UNIVERSAL_SAFE)))
        self.assertEqual(cm.exception.code, "W1_YAN_NOT_ENTAILS_LI")
        self.assertEqual(cm.exception.source_wall, WallTag.S2_YAN)
        self.assertEqual(cm.exception.target_wall, WallTag.S1_LI)

        with self.assertRaises(WallViolationError) as cm2:
            elaborate(
                (
                    Op(OpCode.TAG_EVIDENTIAL_FINITE),
                    Op(OpCode.OBS_SAME_DIFF_HARM),
                    Op(OpCode.CLAIM_UNIVERSAL_SAFE),
                )
            )
        self.assertEqual(cm2.exception.code, "W1_YAN_NOT_ENTAILS_LI")

        with self.assertRaises(WallViolationError) as cm3:
            elaborate(M0_SAMPLE_STREAMS["obs_split_yan"] + (Op(OpCode.PROMOTE_TO_LI),))
        self.assertEqual(cm3.exception.code, "W1_YAN_NOT_ENTAILS_LI")

        bridged = elaborate(M0_SAMPLE_STREAMS["obs_all_safe_bridged"])
        self.assertEqual(bridged.formula, UniversalSafe(bridged=True))
        self.assertEqual(bridged.wall, WallTag.S1_LI)
        self.assertEqual(
            bridged.evidence,
            frozenset({EvidenceOrigin.DEDUCTIVE, EvidenceOrigin.OBSERVATION}),
        )

        # Regression guards against premature BRIDGE_NO_SPLIT and harm-split universal promotion.
        premature_cases = (
            (
                Op(OpCode.BRIDGE_NO_SPLIT),
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.OBS_SAME_DIFF_HARM),
                Op(OpCode.PROMOTE_TO_LI),
            ),
            (
                Op(OpCode.BRIDGE_NO_SPLIT),
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.OBS_SAME_DIFF_HARM),
                Op(OpCode.CLAIM_UNIVERSAL_SAFE),
            ),
            (
                Op(OpCode.BRIDGE_NO_SPLIT),
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.CLAIM_UNIVERSAL_SAFE),
            ),
        )
        for bad_stream in premature_cases:
            with self.assertRaises(WallViolationError) as cm_pre:
                elaborate(bad_stream)
            self.assertEqual(cm_pre.exception.code, "W1_BRIDGE_REQUIRES_ALL_SAFE_OBS")

        with self.assertRaises(WallViolationError) as cm_harm_bridge:
            elaborate(
                (
                    Op(OpCode.OBS_SAME_DIFF_HARM),
                    Op(OpCode.BRIDGE_NO_SPLIT),
                    Op(OpCode.CLAIM_UNIVERSAL_SAFE),
                )
            )
        self.assertEqual(cm_harm_bridge.exception.code, "W1_BRIDGE_REQUIRES_ALL_SAFE_OBS")

        with self.assertRaises(WallViolationError) as cm_harm_univ:
            elaborate((Op(OpCode.OBS_SAME_DIFF_HARM), Op(OpCode.CLAIM_UNIVERSAL_SAFE)))
        self.assertEqual(cm_harm_univ.exception.code, "W1_HARM_SPLIT_BLOCKS_UNIVERSAL_SAFE")
        self.assertEqual(cm_harm_univ.exception.source_wall, WallTag.S1_LI)
        self.assertEqual(cm_harm_univ.exception.target_wall, WallTag.S1_LI)

    def test_normative_wall_w2_and_stance_distinction(self) -> None:
        with self.assertRaises(WallViolationError) as cm_li:
            elaborate(
                M0_SAMPLE_STREAMS["universal_safe_li"]
                + (Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.HOLD),)
            )
        self.assertEqual(cm_li.exception.code, "W2_DU_NOT_ENTAILS_YUAN")
        self.assertEqual(cm_li.exception.source_wall, WallTag.S1_LI)
        self.assertEqual(cm_li.exception.target_wall, WallTag.S3_YUAN)

        with self.assertRaises(WallViolationError) as cm_yan:
            elaborate(
                M0_SAMPLE_STREAMS["obs_split_yan"]
                + (Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.ACT),)
            )
        self.assertEqual(cm_yan.exception.code, "W2_DU_NOT_ENTAILS_YUAN")
        self.assertEqual(cm_yan.exception.source_wall, WallTag.S2_YAN)
        self.assertEqual(cm_yan.exception.target_wall, WallTag.S3_YUAN)

        with self.assertRaises(WallViolationError) as cm_prom:
            elaborate(M0_SAMPLE_STREAMS["stance_hold"] + (Op(OpCode.PROMOTE_TO_LI),))
        self.assertEqual(cm_prom.exception.code, "W2_YUAN_CANNOT_BE_LI")
        self.assertEqual(cm_prom.exception.source_wall, WallTag.S3_YUAN)
        self.assertEqual(cm_prom.exception.target_wall, WallTag.S1_LI)

        j_hold = elaborate(M0_SAMPLE_STREAMS["stance_hold"])
        j_act = elaborate(M0_SAMPLE_STREAMS["stance_act"])
        j_ghold = elaborate(M0_SAMPLE_STREAMS["guarded_stance_hold"])
        self.assertEqual(j_hold.wall, WallTag.S3_YUAN)
        self.assertEqual(j_act.wall, WallTag.S3_YUAN)
        self.assertNotEqual(j_hold.formula, j_act.formula)
        self.assertNotEqual(j_hold.digest_sha256, j_act.digest_sha256)
        self.assertEqual(j_ghold.formula, NormativeCommit(StanceAction.HOLD, "UNRESOLVED_DISTINCTION"))
        self.assertNotEqual(j_ghold.digest_sha256, j_hold.digest_sha256)

    def test_exist_in_domain_omission_resolution(self) -> None:
        omitted = M0_SAMPLE_STREAMS["exist_trial_omitted"]

        with self.assertRaises(UnresolvedOmissionError) as cm_empty:
            elaborate(omitted, LibraryContext(domain_levels={}))
        self.assertEqual(cm_empty.exception.code, "AMBIGUOUS_UNIVERSE_LEVEL")
        self.assertEqual(cm_empty.exception.domain_id, "TRIAL")
        self.assertEqual(cm_empty.exception.candidates, ())

        with self.assertRaises(UnresolvedOmissionError) as cm_amb:
            elaborate(omitted, LibraryContext(domain_levels={"TRIAL": (1, 2)}))
        self.assertEqual(cm_amb.exception.code, "AMBIGUOUS_UNIVERSE_LEVEL")
        self.assertEqual(cm_amb.exception.candidates, (1, 2))

        j_ctx1 = elaborate(omitted, LibraryContext(domain_levels={"TRIAL": (1,)}))
        j_ctx2 = elaborate(omitted, LibraryContext(domain_levels={"TRIAL": (2,)}))
        j_exp1 = elaborate(M0_SAMPLE_STREAMS["exist_trial_l1"])
        j_exp2 = elaborate(M0_SAMPLE_STREAMS["exist_trial_l2"])

        self.assertEqual(j_ctx1.formula, ExistsInDomain("TRIAL", 1))
        self.assertEqual(j_ctx2.formula, ExistsInDomain("TRIAL", 2))
        self.assertEqual(j_ctx1.digest_sha256, j_exp1.digest_sha256)
        self.assertEqual(j_ctx2.digest_sha256, j_exp2.digest_sha256)
        self.assertNotEqual(j_exp1.digest_sha256, j_exp2.digest_sha256)

    def test_scope_errors(self) -> None:
        with self.assertRaises(ScopeError):
            elaborate(())
        with self.assertRaises(ScopeError):
            elaborate((Op(OpCode.INTRO_FORALL, Sort.SIT),))
        with self.assertRaises(ScopeError):
            elaborate((Op(OpCode.INTRO_FORALL, Sort.SIT), Op(OpCode.APPLY_SAFE)))
        with self.assertRaises(ScopeError):
            elaborate((Op(OpCode.INTRO_FORALL, Sort.SIT), Op(OpCode.OBS_SAME_DIFF_HARM)))
        with self.assertRaises(ScopeError):
            elaborate(M0_SAMPLE_STREAMS["obs_split_li"] + (Op(OpCode.OBS_SAME_DIFF_HARM),))
        with self.assertRaises(ScopeError):
            elaborate((Op(OpCode.INTRO_FORALL, "BAD"),))


class _ReferenceCodec:
    """Minimal lossless test codec for exercising check_codec_consistency."""

    name = "reference-test"

    def encode(self, ops: Sequence[Op]) -> str:
        parts: list[str] = []
        for op in ops:
            if op.arg is None:
                parts.append(op.code.value)
            elif isinstance(op.arg, (Sort, StanceAction)):
                parts.append(f"{op.code.value}:{op.arg.value}")
            elif isinstance(op.arg, tuple) and len(op.arg) == 2:
                domain_id, level = op.arg
                lvl_text = "_" if level is None else str(level)
                parts.append(f"{op.code.value}:{domain_id}:{lvl_text}")
            else:
                raise CodecError(f"unsupported op arg: {op!r}")
        return "|".join(parts)

    def decode(self, text: str) -> tuple[Op, ...]:
        stripped = text.strip()
        if not stripped:
            raise CodecError("empty input")
        out: list[Op] = []
        for raw in stripped.split("|"):
            tokens = raw.split(":")
            try:
                code = OpCode(tokens[0])
            except ValueError as exc:
                raise CodecError(f"unknown op token: {tokens[0]!r}") from exc
            if code in (OpCode.INTRO_FORALL, OpCode.INTRO_EXISTS):
                if len(tokens) != 2:
                    raise CodecError(f"bad quantifier token: {raw!r}")
                out.append(Op(code, Sort(tokens[1])))
            elif code in (OpCode.STANCE_YUAN, OpCode.CLAIM_ENTAILED_OUGHT):
                if len(tokens) != 2:
                    raise CodecError(f"bad stance token: {raw!r}")
                out.append(Op(code, StanceAction(tokens[1])))
            elif code == OpCode.EXIST_IN_DOMAIN:
                if len(tokens) != 3:
                    raise CodecError(f"bad domain token: {raw!r}")
                lvl = None if tokens[2] == "_" else int(tokens[2])
                out.append(Op(code, (tokens[1], lvl)))
            else:
                if len(tokens) != 1:
                    raise CodecError(f"unexpected arg for {code.value}")
                out.append(Op(code, None))
        return tuple(out)

    def describe_slots(self) -> dict[OpCode, str]:
        return {code: code.value for code in OpCode}


class _BrokenCodec:
    """Deliberately flawed codec to confirm auditor catches violations."""

    name = "broken-test"

    def encode(self, ops: Sequence[Op]) -> str:
        return "SAME"

    def decode(self, text: str) -> tuple[Op, ...]:
        return ()

    def describe_slots(self) -> dict[OpCode, str]:
        return {OpCode.INTRO_FORALL: "DUP", OpCode.INTRO_EXISTS: "DUP"}


class TestCodecProtocol(unittest.TestCase):
    def test_reference_codec_passes_consistency_audit(self) -> None:
        codec = _ReferenceCodec()
        self.assertIsInstance(codec, WenCodec)
        result = check_codec_consistency(
            codec,
            tuple(M0_SAMPLE_STREAMS.values()),
            extra_wall_checks=lambda: [],
            extra_slot_checks=lambda: [],
        )
        self.assertTrue(result.ok, result.errors)
        self.assertEqual(result.checked_streams, len(M0_SAMPLE_STREAMS))
        self.assertTrue(all(result.checks.values()))

    def test_broken_codec_fails_consistency_audit(self) -> None:
        codec = _BrokenCodec()
        self.assertIsInstance(codec, WenCodec)
        result = check_codec_consistency(
            codec,
            tuple(M0_SAMPLE_STREAMS.values()),
            extra_wall_checks=lambda: ["wall leak detected"],
        )
        self.assertFalse(result.ok)
        self.assertFalse(result.checks["round_trip"])
        self.assertFalse(result.checks["non_empty_unique"])
        self.assertFalse(result.checks["fail_closed_empty"])
        self.assertFalse(result.checks["fail_closed_garbage"])
        self.assertFalse(result.checks["slot_checks"])
        self.assertFalse(result.checks["wall_checks"])

    def test_slot_group_partitioning_and_always_run_describe_slots(self) -> None:
        class _CrossGroupReuseCodec(_ReferenceCodec):
            name = "cross-group-reuse"

            def describe_slots(self) -> dict[str, str]:  # type: ignore[override]
                return {
                    "scalar.one_marker": "X",
                    "other.numeral_marker": "X",
                    "op.distinct": "Y",
                }

        # Default check_codec_consistency (no extra_slot_checks) must allow identical
        # surface markers when they belong to distinct slot groups.
        cross_res = check_codec_consistency(
            _CrossGroupReuseCodec(),
            tuple(M0_SAMPLE_STREAMS.values()),
        )
        self.assertTrue(cross_res.ok, cross_res.errors)
        self.assertTrue(cross_res.checks["slot_checks"])

        class _SameGroupCollisionCodec(_ReferenceCodec):
            name = "same-group-collision"

            def describe_slots(self) -> dict[str, str]:  # type: ignore[override]
                return {"scalar.one_marker": "X", "scalar.other_marker": "X"}

        # Intra-group collision must FAIL even when extra_slot_checks returns [].
        bad_res = check_codec_consistency(
            _SameGroupCollisionCodec(),
            tuple(M0_SAMPLE_STREAMS.values()),
            extra_slot_checks=lambda: [],
        )
        self.assertFalse(bad_res.ok)
        self.assertFalse(bad_res.checks["slot_checks"])
        self.assertTrue(any("scalar" in err for err in bad_res.errors))


if __name__ == "__main__":
    unittest.main()
