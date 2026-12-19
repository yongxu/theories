#!/usr/bin/env python3
"""End-to-end 6-criteria Proof-of-Life runner and report generator for Wen M0.

Routes every test stream genuinely through:
    codec.encode -> codec.decode -> elaborate -> eval_formula
with zero shortcuts and zero hardcoded answer lookup tables.

Stdlib only (Python 3.11+), zero floats, zero bare asserts, zero archive
reads, zero sidecar bridge metadata, safe under ``python3 -B -O``.
"""
from __future__ import annotations

import argparse
from collections.abc import Callable, Sequence
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any

if __package__ in (None, ""):
    _CLASSICAL_ROOT = Path(__file__).resolve().parent.parent
    if str(_CLASSICAL_ROOT) not in sys.path:
        sys.path.insert(0, str(_CLASSICAL_ROOT))
    __package__ = "discourse"

from .articulation import (  # noqa: E402
    M0_SAMPLE_STREAMS,
    ElaboratedJudgment,
    LibraryContext,
    Op,
    OpCode,
    UnresolvedOmissionError,
    WallViolationError,
    elaborate,
)
from .codecs.binary_codec import BinaryPrefixCodec  # noqa: E402
from .codecs.classical_zh_codec import (  # noqa: E402
    ALT_SWAPPED_LEXICON,
    DEFAULT_ZH_LEXICON,
    ClassicalZhCodec,
)
from .codecs.protocol import (  # noqa: E402
    CodecAuditResult,
    WenCodec,
    check_codec_consistency,
)
from .semantics import (  # noqa: E402
    CANONICAL_MODELS,
    M_SEP,
    M_SPLIT,
    M_UNIFORM,
    EvidenceOrigin,
    StanceAction,
    WallTag,
    default_coarse_classes,
    default_probed_classes,
    eval_formula,
)

DISCOURSE_DIR = Path(__file__).resolve().parent
DEFAULT_REPORT_PATH = DISCOURSE_DIR / "M0_PROOF_OF_LIFE.zh.md"

_MODEL_ORDER: tuple[str, ...] = ("M_SPLIT", "M_UNIFORM", "M_SEP")
_TRIAL_L1_CTX = LibraryContext(domain_levels={"TRIAL": (1,)})
_EMPTY_CTX = LibraryContext()
_FOUR_CORE_STREAMS: tuple[str, ...] = (
    "forall_exists",
    "exists_forall",
    "obs_split_li",
    "stance_hold",
)
_SIDECAR_MARKER = "; " + "@bridge"


def _context_for_stream(stream_name: str) -> LibraryContext:
    if stream_name == "exist_trial_omitted":
        return _TRIAL_L1_CTX
    return _EMPTY_CTX


def _build_codecs() -> tuple[ClassicalZhCodec, ClassicalZhCodec, BinaryPrefixCodec]:
    return (
        ClassicalZhCodec(DEFAULT_ZH_LEXICON),
        ClassicalZhCodec(ALT_SWAPPED_LEXICON),
        BinaryPrefixCodec(),
    )


def _eval_summary(judgment: ElaboratedJudgment, model_name: str) -> dict[str, object]:
    result = eval_formula(judgment.formula, CANONICAL_MODELS[model_name])
    return {
        "value": result.value,
        "wall": result.wall.value,
        "dependencies": sorted(dep.value for dep in result.dependencies),
        "notes": result.notes,
    }


def _roundtrip_pipeline(
    codec: WenCodec,
    ops: Sequence[Op],
    ctx: LibraryContext,
) -> tuple[str, tuple[Op, ...], ElaboratedJudgment]:
    surface = codec.encode(ops)
    decoded = codec.decode(surface)
    judgment = elaborate(decoded, ctx)
    return surface, decoded, judgment


def _alphabet_overlap_chars(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
) -> tuple[str, ...]:
    zh_chars: set[str] = set()
    alt_chars: set[str] = set()
    for token in zh_codec.describe_slots().values():
        zh_chars.update(token)
    for token in alt_codec.describe_slots().values():
        alt_chars.update(token)
    return tuple(sorted(zh_chars & alt_chars))


def _check_alphabet_independence(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
    bin_codec: BinaryPrefixCodec,
) -> dict[str, object]:
    kraft = bin_codec.kraft_sum()
    prefix_free = bin_codec.is_prefix_free()
    overlap_chars = _alphabet_overlap_chars(zh_codec, alt_codec)
    codecs: tuple[tuple[str, WenCodec], ...] = (
        ("zh", zh_codec),
        ("alt", alt_codec),
        ("binary", bin_codec),
    )

    rows: list[dict[str, object]] = []
    all_streams_match = True
    for stream_name, orig_ops in M0_SAMPLE_STREAMS.items():
        ctx = _context_for_stream(stream_name)
        surfaces: dict[str, str] = {}
        decoded_map: dict[str, tuple[Op, ...]] = {}
        judgments: dict[str, ElaboratedJudgment] = {}
        evals_by_codec: dict[str, dict[str, dict[str, object]]] = {}

        for key, codec in codecs:
            surface, decoded, judgment = _roundtrip_pipeline(codec, orig_ops, ctx)
            surfaces[key] = surface
            decoded_map[key] = decoded
            judgments[key] = judgment
            evals_by_codec[key] = {
                m_name: _eval_summary(judgment, m_name) for m_name in _MODEL_ORDER
            }

        ops_match = (
            decoded_map["zh"] == orig_ops
            and decoded_map["alt"] == orig_ops
            and decoded_map["binary"] == orig_ops
        )
        digest_match = (
            judgments["zh"].digest_sha256
            == judgments["alt"].digest_sha256
            == judgments["binary"].digest_sha256
        )
        formula_match = (
            judgments["zh"].formula
            == judgments["alt"].formula
            == judgments["binary"].formula
        )
        json_match = (
            judgments["zh"].canonical_json
            == judgments["alt"].canonical_json
            == judgments["binary"].canonical_json
        )
        eval_match = (
            evals_by_codec["zh"] == evals_by_codec["alt"] == evals_by_codec["binary"]
        )
        row_ok = ops_match and digest_match and formula_match and json_match and eval_match
        if not row_ok:
            all_streams_match = False

        zh_j = judgments["zh"]
        rows.append(
            {
                "stream": stream_name,
                "context": "TRIAL:(1,)" if stream_name == "exist_trial_omitted" else "empty",
                "zh": surfaces["zh"],
                "alt": surfaces["alt"],
                "binary": surfaces["binary"],
                "bit_len": len(surfaces["binary"]),
                "digest_sha256": zh_j.digest_sha256,
                "wall": zh_j.wall.value,
                "evidence": sorted(item.value for item in zh_j.evidence),
                "formula_kind": type(zh_j.formula).__name__,
                "evals": {
                    m_name: evals_by_codec["zh"][m_name]["value"] for m_name in _MODEL_ORDER
                },
                "ops_match": ops_match,
                "digest_match": digest_match,
                "eval_match": eval_match,
                "ok": row_ok,
            }
        )

    ok = (
        prefix_free
        and kraft == Fraction(1, 1)
        and len(overlap_chars) == 0
        and len(rows) == 15
        and all_streams_match
    )
    return {
        "id": "alphabet_independence",
        "ok": ok,
        "stream_count": len(rows),
        "is_prefix_free": prefix_free,
        "kraft_sum": f"{kraft.numerator}/{kraft.denominator}",
        "kraft_eq_one": kraft == Fraction(1, 1),
        "zh_alt_overlap_chars": list(overlap_chars),
        "rows": rows,
        "core_four": [row for row in rows if row["stream"] in _FOUR_CORE_STREAMS],
        "core_explain": {
            name: bin_codec.explain_bits(bin_codec.encode_bits(M0_SAMPLE_STREAMS[name]))
            for name in _FOUR_CORE_STREAMS
        },
        "alt_swap_preview": [
            {
                "slot": slot_name,
                "default_token": zh_tok,
                "alt_token": alt_codec.describe_slots()[slot_name],
            }
            for slot_name, zh_tok in zh_codec.describe_slots().items()
            if slot_name
            in (
                "scalar.forall_lead",
                "scalar.forall_scope",
                "scalar.forall_obj",
                "scalar.exists_lead",
                "scalar.safe_pred",
                "scalar.obs_same",
                "scalar.harm_diff",
                "scalar.all_safe",
                "scalar.evidential_finite",
                "scalar.bridge_no_split",
                "scalar.necessity_marker",
                "scalar.stance_marker",
                "sort.SIT",
                "sort.ACT",
                "stance_action.HOLD",
                "stance_action.ACT",
                "domain.TRIAL",
                "scalar.level_marker",
            )
        ],
    }


def _check_quantifier_fidelity(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
    bin_codec: BinaryPrefixCodec,
) -> dict[str, object]:
    codecs: tuple[tuple[str, WenCodec], ...] = (
        ("zh", zh_codec),
        ("alt", alt_codec),
        ("binary", bin_codec),
    )
    expected_truth: dict[str, dict[str, bool]] = {
        "forall_exists": {"M_SPLIT": True, "M_UNIFORM": True, "M_SEP": True},
        "exists_forall": {"M_SPLIT": False, "M_UNIFORM": True, "M_SEP": False},
    }

    quant_rows: list[dict[str, object]] = []
    ok = True
    digests: dict[str, str] = {}
    formulas: dict[str, object] = {}

    for stream_name, exp_map in expected_truth.items():
        orig_ops = M0_SAMPLE_STREAMS[stream_name]
        per_codec_ok = True
        model_values: dict[str, bool | None] = {}
        zh_surface = ""
        digest = ""
        for key, codec in codecs:
            surface, decoded, judgment = _roundtrip_pipeline(codec, orig_ops, _EMPTY_CTX)
            if key == "zh":
                zh_surface = surface
                digest = judgment.digest_sha256
                digests[stream_name] = digest
                formulas[stream_name] = judgment.formula
            elif digest and judgment.digest_sha256 != digest:
                per_codec_ok = False
            if decoded != orig_ops:
                per_codec_ok = False
            for m_name in _MODEL_ORDER:
                val = eval_formula(judgment.formula, CANONICAL_MODELS[m_name]).value
                if key == "zh":
                    model_values[m_name] = val
                if val is not exp_map[m_name]:
                    per_codec_ok = False
        if not per_codec_ok:
            ok = False
        quant_rows.append(
            {
                "stream": stream_name,
                "zh": zh_surface,
                "digest_sha256": digest,
                "truth": model_values,
                "expected": exp_map,
                "ok": per_codec_ok,
            }
        )

    distinct_formula = formulas["forall_exists"] != formulas["exists_forall"]
    distinct_digest = digests["forall_exists"] != digests["exists_forall"]
    focal_classes: list[dict[str, object]] = []
    expected_classes = {
        "M_SPLIT": ((("s0", "s1"),), (("s0",), ("s1",))),
        "M_UNIFORM": ((("s0", "s1"),), (("s0", "s1"),)),
        "M_SEP": ((("s0",), ("s1",)), (("s0",), ("s1",))),
    }
    focal_ok = True
    for m_name, model in (("M_SPLIT", M_SPLIT), ("M_UNIFORM", M_UNIFORM), ("M_SEP", M_SEP)):
        coarse = default_coarse_classes(model)
        probed = default_probed_classes(model)
        exp_coarse, exp_probed = expected_classes[m_name]
        row_ok = coarse == exp_coarse and probed == exp_probed
        if not row_ok:
            focal_ok = False
        focal_classes.append(
            {
                "model": m_name,
                "coarse": [list(g) for g in coarse],
                "probed": [list(g) for g in probed],
                "coarse_count": len(coarse),
                "probed_count": len(probed),
                "split_occurred": len(probed) > len(coarse),
                "ok": row_ok,
            }
        )

    ok = ok and distinct_formula and distinct_digest and focal_ok
    return {
        "id": "quantifier_fidelity",
        "ok": ok,
        "distinct_formula": distinct_formula,
        "distinct_digest": distinct_digest,
        "quantifier_rows": quant_rows,
        "focal_classes": focal_classes,
    }


def _check_genuine_comprehension(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
    bin_codec: BinaryPrefixCodec,
) -> dict[str, object]:
    codecs: tuple[tuple[str, WenCodec], ...] = (
        ("zh", zh_codec),
        ("alt", alt_codec),
        ("binary", bin_codec),
    )
    lex = zh_codec.lexicon
    hold_tok = dict(lex.stance_action_tokens)[StanceAction.HOLD]
    act_tok = dict(lex.stance_action_tokens)[StanceAction.ACT]
    lvl1_tok = dict(lex.level_numerals)[1]
    lvl2_tok = dict(lex.level_numerals)[2]

    # Operative-word pairs with optional surface-mutation verification on default zh text
    mutation_specs: list[dict[str, object]] = [
        {
            "label": "stance_hold_vs_act",
            "left": "stance_hold",
            "right": "stance_act",
            "swap_pair": (hold_tok, act_tok),
            "model": "M_SPLIT",
            "expect_eval_flip": False,
        },
        {
            "label": "guarded_stance_hold_vs_act",
            "left": "guarded_stance_hold",
            "right": "guarded_stance_act",
            "swap_pair": (hold_tok, act_tok),
            "model": "M_SPLIT",
            "expect_eval_flip": False,
        },
        {
            "label": "quantifier_order",
            "left": "forall_exists",
            "right": "exists_forall",
            "swap_pair": None,
            "model": "M_SPLIT",
            "expect_eval_flip": True,
        },
        {
            "label": "obs_harm_split_vs_all_safe",
            "left": "obs_split_li",
            "right": "obs_all_safe_li",
            "swap_pair": (lex.harm_diff, lex.all_safe),
            "model": "M_SPLIT",
            "expect_eval_flip": True,
        },
        {
            "label": "universe_level_1_vs_2",
            "left": "exist_trial_l1",
            "right": "exist_trial_l2",
            "swap_pair": (lvl1_tok, lvl2_tok),
            "model": "M_SPLIT",
            "expect_eval_flip": False,
        },
    ]

    mutation_rows: list[dict[str, object]] = []
    ok = True
    for spec in mutation_specs:
        left_name = str(spec["left"])
        right_name = str(spec["right"])
        model_name = str(spec["model"])
        expect_eval_flip = bool(spec["expect_eval_flip"])
        swap_pair = spec["swap_pair"]

        left_ops = M0_SAMPLE_STREAMS[left_name]
        right_ops = M0_SAMPLE_STREAMS[right_name]

        pair_ok = True
        zh_left = ""
        zh_right = ""
        left_digest = ""
        right_digest = ""
        left_val: bool | None = None
        right_val: bool | None = None
        surface_swap_verified: bool | None = None

        for key, codec in codecs:
            s_l, d_l, j_l = _roundtrip_pipeline(codec, left_ops, _EMPTY_CTX)
            s_r, d_r, j_r = _roundtrip_pipeline(codec, right_ops, _EMPTY_CTX)
            v_l = eval_formula(j_l.formula, CANONICAL_MODELS[model_name]).value
            v_r = eval_formula(j_r.formula, CANONICAL_MODELS[model_name]).value

            if key == "zh":
                zh_left, zh_right = s_l, s_r
                left_digest, right_digest = j_l.digest_sha256, j_r.digest_sha256
                left_val, right_val = v_l, v_r
                if isinstance(swap_pair, tuple):
                    src_tok, dst_tok = swap_pair
                    mutated = s_l.replace(src_tok, dst_tok, 1)
                    mutated_ops = codec.decode(mutated)
                    mutated_j = elaborate(mutated_ops, _EMPTY_CTX)
                    surface_swap_verified = (
                        mutated == s_r
                        and mutated_j.formula == j_r.formula
                        and mutated_j.digest_sha256 == j_r.digest_sha256
                    )
                    if not surface_swap_verified:
                        pair_ok = False

            if d_l != left_ops or d_r != right_ops:
                pair_ok = False
            if j_l.formula == j_r.formula or j_l.digest_sha256 == j_r.digest_sha256:
                pair_ok = False
            if expect_eval_flip and (v_l == v_r):
                pair_ok = False
            if not expect_eval_flip and (left_name.endswith("hold") and (v_l is not None or v_r is not None)):
                pair_ok = False

        if not pair_ok:
            ok = False

        mutation_rows.append(
            {
                "label": spec["label"],
                "left_stream": left_name,
                "right_stream": right_name,
                "zh_left": zh_left,
                "zh_right": zh_right,
                "left_digest": left_digest,
                "right_digest": right_digest,
                "model": model_name,
                "left_value": left_val,
                "right_value": right_val,
                "expect_eval_flip": expect_eval_flip,
                "surface_swap_verified": surface_swap_verified,
                "ok": pair_ok,
            }
        )

    sidecar_hits: list[str] = []
    for path in sorted(DISCOURSE_DIR.rglob("*.py")):
        if _SIDECAR_MARKER in path.read_text(encoding="utf-8"):
            sidecar_hits.append(str(path.relative_to(DISCOURSE_DIR)))
    for token in zh_codec.describe_slots().values():
        if _SIDECAR_MARKER in token:
            sidecar_hits.append(f"lexicon:{DEFAULT_ZH_LEXICON.name}")
    for token in alt_codec.describe_slots().values():
        if _SIDECAR_MARKER in token:
            sidecar_hits.append(f"lexicon:{ALT_SWAPPED_LEXICON.name}")

    zero_sidecars = len(sidecar_hits) == 0
    ok = ok and zero_sidecars
    return {
        "id": "genuine_comprehension",
        "ok": ok,
        "zero_bridge_sidecars": zero_sidecars,
        "sidecar_hits": sidecar_hits,
        "mutations": mutation_rows,
    }


def _check_honest_omission(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
    bin_codec: BinaryPrefixCodec,
) -> dict[str, object]:
    codecs: tuple[tuple[str, WenCodec], ...] = (
        ("zh", zh_codec),
        ("alt", alt_codec),
        ("binary", bin_codec),
    )
    cases: list[dict[str, object]] = [
        {
            "label": "omitted_empty_ctx",
            "stream": "exist_trial_omitted",
            "ctx": LibraryContext(domain_levels={}),
            "ctx_desc": "()",
            "expect_error": True,
            "expect_candidates": (),
            "expect_level": None,
        },
        {
            "label": "omitted_ambiguous_ctx",
            "stream": "exist_trial_omitted",
            "ctx": LibraryContext(domain_levels={"TRIAL": (1, 2)}),
            "ctx_desc": "(1, 2)",
            "expect_error": True,
            "expect_candidates": (1, 2),
            "expect_level": None,
        },
        {
            "label": "omitted_unique_l1_ctx",
            "stream": "exist_trial_omitted",
            "ctx": LibraryContext(domain_levels={"TRIAL": (1,)}),
            "ctx_desc": "(1,)",
            "expect_error": False,
            "expect_candidates": (),
            "expect_level": 1,
        },
        {
            "label": "omitted_unique_l2_ctx",
            "stream": "exist_trial_omitted",
            "ctx": LibraryContext(domain_levels={"TRIAL": (2,)}),
            "ctx_desc": "(2,)",
            "expect_error": False,
            "expect_candidates": (),
            "expect_level": 2,
        },
        {
            "label": "explicit_l1_empty_ctx",
            "stream": "exist_trial_l1",
            "ctx": LibraryContext(domain_levels={}),
            "ctx_desc": "()",
            "expect_error": False,
            "expect_candidates": (),
            "expect_level": 1,
        },
        {
            "label": "explicit_l2_ambiguous_ctx",
            "stream": "exist_trial_l2",
            "ctx": LibraryContext(domain_levels={"TRIAL": (1, 2)}),
            "ctx_desc": "(1, 2)",
            "expect_error": False,
            "expect_candidates": (),
            "expect_level": 2,
        },
    ]

    explicit_digests = {
        1: elaborate(M0_SAMPLE_STREAMS["exist_trial_l1"]).digest_sha256,
        2: elaborate(M0_SAMPLE_STREAMS["exist_trial_l2"]).digest_sha256,
    }

    rows: list[dict[str, object]] = []
    ok = True
    for case in cases:
        stream_name = str(case["stream"])
        ops = M0_SAMPLE_STREAMS[stream_name]
        ctx = case["ctx"]
        if not isinstance(ctx, LibraryContext):
            raise TypeError("expected LibraryContext")
        expect_error = bool(case["expect_error"])
        expect_candidates = case["expect_candidates"]
        expect_level = case["expect_level"]

        case_ok = True
        zh_surface = ""
        outcome = ""
        digest: str | None = None
        for key, codec in codecs:
            surface = codec.encode(ops)
            decoded = codec.decode(surface)
            if key == "zh":
                zh_surface = surface
            if decoded != ops:
                case_ok = False
            if expect_error:
                try:
                    elaborate(decoded, ctx)
                except UnresolvedOmissionError as exc:
                    if (
                        exc.code != "AMBIGUOUS_UNIVERSE_LEVEL"
                        or exc.domain_id != "TRIAL"
                        or exc.candidates != expect_candidates
                    ):
                        case_ok = False
                    if key == "zh":
                        outcome = f"UnresolvedOmissionError({exc.code}, candidates={exc.candidates})"
                else:
                    case_ok = False
                    if key == "zh":
                        outcome = "UNEXPECTED_SUCCESS"
            else:
                judgment = elaborate(decoded, ctx)
                expected_digest = explicit_digests[expect_level]  # type: ignore[index]
                if judgment.digest_sha256 != expected_digest:
                    case_ok = False
                if getattr(judgment.formula, "level", None) != expect_level:
                    case_ok = False
                if key == "zh":
                    digest = judgment.digest_sha256
                    outcome = f"ExistsInDomain(TRIAL, L{expect_level})"

        if not case_ok:
            ok = False
        rows.append(
            {
                "label": case["label"],
                "stream": stream_name,
                "zh": zh_surface,
                "context": case["ctx_desc"],
                "outcome": outcome,
                "digest_sha256": digest,
                "expect_error": expect_error,
                "ok": case_ok,
            }
        )

    return {
        "id": "honest_omission",
        "ok": ok,
        "cases": rows,
    }


def _check_wall_preservation(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
    bin_codec: BinaryPrefixCodec,
) -> dict[str, object]:
    codecs: tuple[tuple[str, WenCodec], ...] = (
        ("zh", zh_codec),
        ("alt", alt_codec),
        ("binary", bin_codec),
    )

    wall_specs: list[dict[str, object]] = [
        {
            "label": "w1_finite_all_safe_to_universal",
            "ops": (
                Op(OpCode.TAG_EVIDENTIAL_FINITE),
                Op(OpCode.OBS_SAME_ALL_SAFE),
                Op(OpCode.CLAIM_UNIVERSAL_SAFE),
            ),
            "expect_error": "W1_YAN_NOT_ENTAILS_LI",
            "source_wall": WallTag.S2_YAN,
            "target_wall": WallTag.S1_LI,
        },
        {
            "label": "w1_finite_split_promote_li",
            "ops": M0_SAMPLE_STREAMS["obs_split_yan"] + (Op(OpCode.PROMOTE_TO_LI),),
            "expect_error": "W1_YAN_NOT_ENTAILS_LI",
            "source_wall": WallTag.S2_YAN,
            "target_wall": WallTag.S1_LI,
        },
        {
            "label": "w1_bridged_all_safe_to_universal",
            "ops": M0_SAMPLE_STREAMS["obs_all_safe_bridged"],
            "expect_error": None,
            "expect_wall": WallTag.S1_LI,
            "expect_evidence": sorted(
                (EvidenceOrigin.DEDUCTIVE.value, EvidenceOrigin.OBSERVATION.value)
            ),
        },
        {
            "label": "w2_li_entailed_ought",
            "ops": M0_SAMPLE_STREAMS["universal_safe_li"]
            + (Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.HOLD),),
            "expect_error": "W2_DU_NOT_ENTAILS_YUAN",
            "source_wall": WallTag.S1_LI,
            "target_wall": WallTag.S3_YUAN,
        },
        {
            "label": "w2_yan_entailed_ought",
            "ops": M0_SAMPLE_STREAMS["obs_split_yan"]
            + (Op(OpCode.CLAIM_ENTAILED_OUGHT, StanceAction.ACT),),
            "expect_error": "W2_DU_NOT_ENTAILS_YUAN",
            "source_wall": WallTag.S2_YAN,
            "target_wall": WallTag.S3_YUAN,
        },
        {
            "label": "w2_yuan_promote_li",
            "ops": M0_SAMPLE_STREAMS["stance_hold"] + (Op(OpCode.PROMOTE_TO_LI),),
            "expect_error": "W2_YUAN_CANNOT_BE_LI",
            "source_wall": WallTag.S3_YUAN,
            "target_wall": WallTag.S1_LI,
        },
        {
            "label": "w2_guarded_yuan_to_universal",
            "ops": M0_SAMPLE_STREAMS["guarded_stance_hold"]
            + (Op(OpCode.CLAIM_UNIVERSAL_SAFE),),
            "expect_error": "W2_YUAN_CANNOT_BE_LI",
            "source_wall": WallTag.S3_YUAN,
            "target_wall": WallTag.S1_LI,
        },
    ]

    wall_rows: list[dict[str, object]] = []
    ok = True
    for spec in wall_specs:
        ops = spec["ops"]
        if not isinstance(ops, tuple):
            raise TypeError("expected tuple[Op, ...]")
        expect_error = spec["expect_error"]
        row_ok = True
        zh_surface = ""
        outcome = ""

        for key, codec in codecs:
            surface = codec.encode(ops)
            decoded = codec.decode(surface)
            if key == "zh":
                zh_surface = surface
            if decoded != ops:
                row_ok = False
            if isinstance(expect_error, str):
                try:
                    elaborate(decoded)
                except WallViolationError as exc:
                    if (
                        exc.code != expect_error
                        or exc.source_wall != spec["source_wall"]
                        or exc.target_wall != spec["target_wall"]
                    ):
                        row_ok = False
                    if key == "zh":
                        outcome = (
                            f"BLOCKED:{exc.code} "
                            f"({exc.source_wall.value}->{exc.target_wall.value})"
                        )
                else:
                    row_ok = False
                    if key == "zh":
                        outcome = "UNEXPECTED_ALLOW"
            else:
                judgment = elaborate(decoded)
                actual_ev = sorted(item.value for item in judgment.evidence)
                if (
                    judgment.wall != spec["expect_wall"]
                    or actual_ev != spec["expect_evidence"]
                ):
                    row_ok = False
                if key == "zh":
                    outcome = (
                        f"ALLOWED:{judgment.wall.value} "
                        f"evidence={','.join(actual_ev)}"
                    )

        if not row_ok:
            ok = False
        wall_rows.append(
            {
                "label": spec["label"],
                "zh": zh_surface,
                "expected": expect_error if isinstance(expect_error, str) else "ALLOW",
                "outcome": outcome,
                "ok": row_ok,
            }
        )

    stance_names = (
        "stance_hold",
        "stance_act",
        "guarded_stance_hold",
        "guarded_stance_act",
    )
    stance_eval_rows: list[dict[str, object]] = []
    stance_ok = True
    for name in stance_names:
        ops = M0_SAMPLE_STREAMS[name]
        zh_surface = ""
        per_model: dict[str, object] = {}
        item_ok = True
        for key, codec in codecs:
            surface, decoded, judgment = _roundtrip_pipeline(codec, ops, _EMPTY_CTX)
            if key == "zh":
                zh_surface = surface
            if decoded != ops or judgment.wall != WallTag.S3_YUAN:
                item_ok = False
            for m_name in _MODEL_ORDER:
                res = eval_formula(judgment.formula, CANONICAL_MODELS[m_name])
                if key == "zh":
                    per_model[m_name] = res.value
                if (
                    res.value is not None
                    or res.wall != WallTag.S3_YUAN
                    or EvidenceOrigin.NORMATIVE_STANCE not in res.dependencies
                ):
                    item_ok = False
        if not item_ok:
            stance_ok = False
        stance_eval_rows.append(
            {
                "stream": name,
                "zh": zh_surface,
                "values": per_model,
                "wall": WallTag.S3_YUAN.value,
                "ok": item_ok,
            }
        )

    ok = ok and stance_ok
    return {
        "id": "wall_preservation",
        "ok": ok,
        "wall_cases": wall_rows,
        "stance_under_dynamics": stance_eval_rows,
    }


def _audit_codec(
    codec: WenCodec,
    extra_slot_checks: Callable[[], list[str]],
    extra_wall_checks: Callable[[], list[str]],
) -> CodecAuditResult:
    return check_codec_consistency(
        codec,
        tuple(M0_SAMPLE_STREAMS.values()),
        extra_slot_checks=extra_slot_checks,
        extra_wall_checks=extra_wall_checks,
    )


def _check_codec_audit_and_readability(
    zh_codec: ClassicalZhCodec,
    alt_codec: ClassicalZhCodec,
    bin_codec: BinaryPrefixCodec,
) -> dict[str, object]:
    def _binary_slot_checks() -> list[str]:
        errs: list[str] = []
        if not bin_codec.is_prefix_free():
            errs.append("binary opcode table is not prefix-free")
        kraft = bin_codec.kraft_sum()
        if kraft != Fraction(1, 1):
            errs.append(f"binary kraft_sum={kraft} != 1/1")
        return errs

    def _binary_wall_checks() -> list[str]:
        table = bin_codec.opcode_table()
        if len(table) != len(set(table.values())):
            return ["duplicate codewords across OpCode/STOP table"]
        return []

    audits = (
        _audit_codec(zh_codec, zh_codec.slot_checks, zh_codec.wall_checks),
        _audit_codec(alt_codec, alt_codec.slot_checks, alt_codec.wall_checks),
        _audit_codec(bin_codec, _binary_slot_checks, _binary_wall_checks),
    )

    audit_rows: list[dict[str, object]] = []
    ok = True
    for audit in audits:
        if not audit.ok or audit.checked_streams != len(M0_SAMPLE_STREAMS):
            ok = False
        audit_rows.append(
            {
                "codec_name": audit.codec_name,
                "ok": audit.ok,
                "checked_streams": audit.checked_streams,
                "checks": dict(audit.checks),
                "errors": list(audit.errors),
            }
        )

    return {
        "id": "codec_audit_and_readability",
        "ok": ok,
        "audits": audit_rows,
        "human_readability_status": "PENDING_REN_BLIND_TRIAL",
        "machine_cannot_substitute_human_judgment": True,
    }


def run_all_criteria() -> dict[str, Any]:
    """Execute all 6 Wen M0 Proof-of-Life criteria end-to-end."""
    zh_codec, alt_codec, bin_codec = _build_codecs()
    criteria = {
        "alphabet_independence": _check_alphabet_independence(zh_codec, alt_codec, bin_codec),
        "quantifier_fidelity": _check_quantifier_fidelity(zh_codec, alt_codec, bin_codec),
        "genuine_comprehension": _check_genuine_comprehension(zh_codec, alt_codec, bin_codec),
        "honest_omission": _check_honest_omission(zh_codec, alt_codec, bin_codec),
        "wall_preservation": _check_wall_preservation(zh_codec, alt_codec, bin_codec),
        "codec_audit_and_readability": _check_codec_audit_and_readability(
            zh_codec, alt_codec, bin_codec
        ),
    }
    passed = sum(1 for item in criteria.values() if item["ok"])
    total = len(criteria)
    return {
        "schema": "wen-m0-proof-of-life-v1",
        "passed": passed,
        "total": total,
        "all_ok": passed == total,
        "human_verdict_pending": True,
        "criteria": criteria,
    }


def _fmt_bool(value: object) -> str:
    if value is True:
        return "`True`"
    if value is False:
        return "`False`"
    if value is None:
        return "`None`"
    return f"`{value}`"


def render_report_zh(report: dict[str, Any]) -> str:
    """Render the deterministic Chinese M0 Proof-of-Life report."""
    c1 = report["criteria"]["alphabet_independence"]
    c2 = report["criteria"]["quantifier_fidelity"]
    c3 = report["criteria"]["genuine_comprehension"]
    c4 = report["criteria"]["honest_omission"]
    c5 = report["criteria"]["wall_preservation"]
    c6 = report["criteria"]["codec_audit_and_readability"]

    lines: list[str] = [
        "# 《文》M0 三层论述原理验证报告（Proof of Life）",
        "",
        "> 本报告由 `python3 -B -O wen/classical/discourse/experiment_m0.py --write-report` "
        "确定性生成；所有条目均真实走完 `codec.encode -> codec.decode -> elaborate -> eval_formula`，"
        f"不含硬编码答案查找表或 `{_SIDECAR_MARKER}` 旁路元数据。",
        "",
        f"- **机器门禁结果**：`{report['passed']}/{report['total']}` 通过"
        f"（`all_ok={report['all_ok']}`）",
        "- **人工可读性终裁**：`PENDING_REN_BLIND_TRIAL`（机器门禁不可替代 Ren 亲读判断）",
        f"- **二进制前缀码 Kraft 和**：`{c1['kraft_sum']}`"
        f"（`is_prefix_free={c1['is_prefix_free']}`）",
        f"- **两套中文词表字符重叠数**：`{len(c1['zh_alt_overlap_chars'])}`",
        "",
        "## 一、四句核心目标句与换字不变性",
        "",
        "| 流名 | `DEFAULT_ZH_LEXICON` | `ALT_SWAPPED_LEXICON` | 二进制比特串 | 比特长 | `digest_sha256[:12]` |",
        "|---|---|---|---|---:|---|",
    ]
    for row in c1["core_four"]:
        lines.append(
            f"| `{row['stream']}` | {row['zh']} | {row['alt']} | "
            f"`{row['binary']}` | {row['bit_len']} | `{row['digest_sha256'][:12]}` |"
        )

    lines.extend(
        [
            "",
            "代表性 `ALT_SWAPPED_LEXICON` 槽位替换（全表字符零重叠，共覆盖所有标点、量词、壁标、论域与阶数词）：",
            "",
            "| 槽位 | 默认词 | 替换词 | 槽位 | 默认词 | 替换词 |",
            "|---|---|---|---|---|---|",
        ]
    )
    swaps = c1["alt_swap_preview"]
    for idx in range(0, len(swaps), 2):
        left = swaps[idx]
        if idx + 1 < len(swaps):
            right = swaps[idx + 1]
            lines.append(
                f"| `{left['slot']}` | {left['default_token']} | {left['alt_token']} | "
                f"`{right['slot']}` | {right['default_token']} | {right['alt_token']} |"
            )
        else:
            lines.append(
                f"| `{left['slot']}` | {left['default_token']} | {left['alt_token']} |  |  |  |"
            )

    lines.extend(
        [
            "",
            "## 二、量词不坍缩与 `Continuation.lean` 焦点等价类",
            "",
            "| 流名 | 句式 | `M_SPLIT` | `M_UNIFORM` | `M_SEP` | `digest_sha256[:12]` |",
            "|---|---|---|---|---|---|",
        ]
    )
    for row in c2["quantifier_rows"]:
        t = row["truth"]
        lines.append(
            f"| `{row['stream']}` | {row['zh']} | {_fmt_bool(t['M_SPLIT'])} | "
            f"{_fmt_bool(t['M_UNIFORM'])} | {_fmt_bool(t['M_SEP'])} | `{row['digest_sha256'][:12]}` |"
        )

    lines.extend(
        [
            "",
            "| 模型 | 粗观测等价类 (`default_coarse_classes`) | 探测后等价类 (`default_probed_classes`) | 类数变化 |",
            "|---|---|---|---|",
        ]
    )
    for fc in c2["focal_classes"]:
        coarse_str = ", ".join("(" + ", ".join(g) + ")" for g in fc["coarse"])
        probed_str = ", ".join("(" + ", ".join(g) + ")" for g in fc["probed"])
        lines.append(
            f"| `{fc['model']}` | `{coarse_str}` | `{probed_str}` | "
            f"{fc['coarse_count']} → {fc['probed_count']} |"
        )

    lines.extend(
        [
            "",
            "## 三、15 条样例流三编解码器不变性全表",
            "",
            "> 说明：`exist_trial_omitted` 在 `LibraryContext({\"TRIAL\": (1,)})` 下求值，"
            "其余 14 条均在空上下文下求值。",
            "",
            "| 流名 | `DEFAULT_ZH_LEXICON` | `ALT_SWAPPED_LEXICON` | 二进制比特串 | 比特长 | `digest[:12]` | 壁标 | `M_SPLIT/UNIFORM/SEP` | 一致 |",
            "|---|---|---|---|---:|---|---|---|---|",
        ]
    )
    for row in c1["rows"]:
        ev = row["evals"]
        tri = f"{ev['M_SPLIT']}/{ev['M_UNIFORM']}/{ev['M_SEP']}"
        ok_txt = "PASS" if row["ok"] else "FAIL"
        lines.append(
            f"| `{row['stream']}` | {row['zh']} | {row['alt']} | `{row['binary']}` | "
            f"{row['bit_len']} | `{row['digest_sha256'][:12]}` | `{row['wall']}` | "
            f"`{tri}` | {ok_txt} |"
        )

    lines.extend(
        [
            "",
            "## 四、真理解与操作字变异检验（零旁路）",
            "",
            f"- `discourse/` 与两套词表均不含 `{_SIDECAR_MARKER}` 旁路：`{c3['zero_bridge_sidecars']}`",
            "",
            "| 对比项 | 原句 | 变异句 | 表层换字实测 | `digest[:12]` 变化 | `M_SPLIT` 真值 | 结果 |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for m in c3["mutations"]:
        swap_txt = "未适用" if m["surface_swap_verified"] is None else ("PASS" if m["surface_swap_verified"] else "FAIL")
        lines.append(
            f"| `{m['label']}` | {m['zh_left']} | {m['zh_right']} | {swap_txt} | "
            f"`{m['left_digest'][:12]}` → `{m['right_digest'][:12]}` | "
            f"{_fmt_bool(m['left_value'])} → {_fmt_bool(m['right_value'])} | "
            f"{'PASS' if m['ok'] else 'FAIL'} |"
        )

    lines.extend(
        [
            "",
            "## 五、诚实省略检验（`有甲属试域使真。`）",
            "",
            "| 用例 | 句式 | `TRIAL` 上下文 | 结果 | `digest[:12]` | 检验 |",
            "|---|---|---|---|---|---|",
        ]
    )
    for case in c4["cases"]:
        dig = f"`{case['digest_sha256'][:12]}`" if case["digest_sha256"] else "—"
        lines.append(
            f"| `{case['label']}` | {case['zh']} | `{case['context']}` | "
            f"`{case['outcome']}` | {dig} | {'PASS' if case['ok'] else 'FAIL'} |"
        )

    lines.extend(
        [
            "",
            "## 六、四壁不漏检验（W1 / W2 与 `S3_YUAN`）",
            "",
            "| 用例 | 句式 | 预期 | 实际结果 | 检验 |",
            "|---|---|---|---|---|",
        ]
    )
    for w in c5["wall_cases"]:
        lines.append(
            f"| `{w['label']}` | {w['zh']} | `{w['expected']}` | `{w['outcome']}` | "
            f"{'PASS' if w['ok'] else 'FAIL'} |"
        )

    lines.extend(
        [
            "",
            "`S3_YUAN` 愿景/立场句在纯动力学模型（`preference_pred=None`）下的求值：",
            "",
            "| 流名 | 句式 | `M_SPLIT` | `M_UNIFORM` | `M_SEP` | 壁标 | 检验 |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for s in c5["stance_under_dynamics"]:
        vals = s["values"]
        lines.append(
            f"| `{s['stream']}` | {s['zh']} | {_fmt_bool(vals['M_SPLIT'])} | "
            f"{_fmt_bool(vals['M_UNIFORM'])} | {_fmt_bool(vals['M_SEP'])} | "
            f"`{s['wall']}` | {'PASS' if s['ok'] else 'FAIL'} |"
        )

    lines.extend(
        [
            "",
            "## 七、编解码器一致性审计与诚实边界",
            "",
            "| 编解码器 | 抽样流数 | `round_trip` | `deterministic` | `non_empty_unique` | `fail_closed_empty` | `fail_closed_garbage` | `slot_checks` | `wall_checks` | 总评 |",
            "|---|---:|---|---|---|---|---|---|---|---|",
        ]
    )
    for a in c6["audits"]:
        ck = a["checks"]
        lines.append(
            f"| `{a['codec_name']}` | {a['checked_streams']} | {ck['round_trip']} | "
            f"{ck['deterministic']} | {ck['non_empty_unique']} | {ck['fail_closed_empty']} | "
            f"{ck['fail_closed_garbage']} | {ck['slot_checks']} | {ck['wall_checks']} | "
            f"{'PASS' if a['ok'] else 'FAIL'} |"
        )

    lines.extend(
        [
            "",
            "### M0 已经证明了什么",
            "",
            "- 三层解耦（Layer 0 模型论语义 / Layer 1 符号无关话语演算 / Layer 2 可替换表层编解码器）"
            "在 15 条样例流与 3 套编码（默认文言、零重叠换字文言、Kraft-1 二进制前缀码）上保持完全同构。",
            "- 量词次序（`∀s∃a` 与 `∃a∀s`）、观测分裂等价类（`Continuation.lean` 粗分 vs 探测细分）、"
            "操作字替换、省略阶数 fail-closed（`UnresolvedOmissionError`）、W1/W2 越壁拦截与 `S3_YUAN` "
            f"动力学不可定性均在零 `{_SIDECAR_MARKER}` 旁路下端到端成立。",
            "",
            "### M0 尚未证明什么（诚实欠账）",
            "",
            "- **人类可读性终裁未定**：`check_codec_consistency` 只证明无损、确定与 fail-closed，"
            "绝不能代替 Ren 盲读文言句式是否自然、清晰、无歧义的判断。",
            "- **Step-1 编译器旁路未替换**：`wen/classical/compiler.py` 与 `verdict_bridge.py` "
            f"目前仍保留 `{_SIDECAR_MARKER}` 旁路；须待 Ren 审定 M0 后，才进入 M1 迁移。",
            "- **语言片段与模型范围有限**：M0 仅覆盖 13 个 `OpCode` 与 3 个有限玩具模型，"
            "尚未对接完整自然语言文言、`.wenz` 全量语法或 Lean 全内核的端到端形式化精化证明。",
            "",
        ]
    )
    return "\n".join(lines)


def _parse_args(argv: Sequence[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run Wen M0 6-criteria Proof-of-Life verification and report checks."
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON verification output to stdout.",
    )
    parser.add_argument(
        "--write-report",
        action="store_true",
        help="Deterministically write wen/classical/discourse/M0_PROOF_OF_LIFE.zh.md.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify all 6 criteria and check existing M0_PROOF_OF_LIFE.zh.md matches byte-for-byte.",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = _parse_args(argv)
    report = run_all_criteria()
    rendered = render_report_zh(report)

    run_check = args.check or (not args.json and not args.write_report)
    exit_code = 0 if report["all_ok"] else 1

    if args.write_report:
        DEFAULT_REPORT_PATH.write_text(rendered, encoding="utf-8", newline="\n")

    report_match: bool | None = None
    if run_check:
        if not DEFAULT_REPORT_PATH.exists():
            report_match = False
            exit_code = 1
        else:
            existing = DEFAULT_REPORT_PATH.read_bytes()
            expected = rendered.encode("utf-8")
            report_match = existing == expected
            if not report_match:
                exit_code = 1

    if args.json:
        payload = dict(report)
        if report_match is not None:
            payload["report_matches_byte_for_byte"] = report_match
        print(json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        for cid, data in report["criteria"].items():
            status = "PASS" if data["ok"] else "FAIL"
            print(f"[{status}] {cid}")
        if args.write_report:
            print(f"[WROTE] {DEFAULT_REPORT_PATH}")
        if run_check:
            rep_status = "PASS" if report_match else "FAIL"
            print(f"[{rep_status}] report_byte_identical ({DEFAULT_REPORT_PATH.name})")
        print(
            f"Summary: {report['passed']}/{report['total']} criteria passed "
            "(human readability verdict: PENDING_REN_BLIND_TRIAL)"
        )

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
