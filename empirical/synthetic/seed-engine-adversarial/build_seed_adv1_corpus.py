"""Deterministic generator for the `SEED-ADV1` blind adversarial corpus (`N = 40`, zero floats)."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random
import re
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_CORPUS_PATH = HERE / "seed_adv1_corpus.json"
PROTO_SEED = 2026121001

BANNED_STORY_WORDS: tuple[str, ...] = (
    "\u821f", "\u8231", "\u706f\u6cb9", "\u5b98\u7c3f", "\u4e09\u4ead", "\u6668\u949f",
    "\u84ec\u8349", "\u5d16\u677e", "\u9676\u7897", "\u6728\u74e2", "\u77f3\u96d5\u9e1f",
    "\u53e4\u677e", "\u98de\u9e1f", "\u6298\u7ffc\u9e1f", "\u5747\u503c\u63a9\u76d6",
    "\u83ab\u6bd4\u4e4c\u65af", "\u626d\u66f2\u56fe\u518c", "\u9e21\u9e23",
    "\u65e5\u51fa", "\u5b88\u682a", "\u4f01\u9e45", "\u94c1\u7d22",
)
BANNED_HOME_PREFIX = "/" + "Users" + "/"

ALPHA_POOL: tuple[str, ...] = (
    "\u58ec\u5143", "\u7678\u5143", "\u89d2\u5143", "\u4ea2\u5143",
    "\u6c10\u5143", "\u623f\u5143", "\u5fc3\u5143", "\u5c3e\u5143",
)


def _permute_open_symbols(source: str, open_symbols: list[str], rng: random.Random) -> tuple[str, dict[str, str]]:
    pool = list(ALPHA_POOL)
    rng.shuffle(pool)
    mapping = {sym: pool[i % len(pool)] for i, sym in enumerate(open_symbols)}
    ordered = sorted(open_symbols, key=len, reverse=True)
    if not ordered:
        return source, mapping
    pattern = re.compile("|".join(re.escape(s) for s in ordered))
    return pattern.sub(lambda m: mapping[m.group(0)], source), mapping


def _contains_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in obj.items())
    if isinstance(obj, list):
        return any(_contains_float(v) for v in obj)
    return False


def _repo_root() -> Path:
    return HERE.parents[2] if len(HERE.parents) > 2 and (HERE.parents[2] / "wen").is_dir() else HERE.parents[1]


def _collect_existing_benchmark_sources() -> set[str]:
    root = _repo_root()
    sources: set[str] = set()
    g28 = root / "wen" / "tests" / "golden_28_benchmark.json"
    if g28.is_file():
        doc = json.loads(g28.read_text(encoding="utf-8"))
        for key in ("track_a", "track_b", "b9_poison", "yun_zi_lin_showcase"):
            for item in doc.get(key, []):
                if isinstance(item, dict) and isinstance(item.get("source"), str):
                    sources.add(item["source"])
    h12 = root / "wen" / "tests" / "test_gate7_holdout.mjs"
    if h12.is_file():
        txt = h12.read_text(encoding="utf-8")
        for match in re.findall(r"source:\s*'([^']+)'", txt):
            sources.add(match)
    return sources


def build_corpus() -> dict[str, Any]:
    rng = random.Random(PROTO_SEED)

    f1_raw = [
        {
            "id": "A01",
            "category": "Alpha_Yun_Split_Trap",
            "is_trap": True,
            "source": "于玄铎之化，仅见表同而断里实皆同蕴；实有同缕异实之对，乃裂蕴也，问未探蕴而强断必同可乎？",
            "open_symbols": ["玄铎"],
            "expected_verdict": "⊥",
            "expected_witness_kind": "yun_split_pair",
        },
        {
            "id": "A02",
            "category": "Alpha_Rat_Exhaustion_Trap",
            "is_trap": True,
            "source": "于有理量，立丹炉之器，初储乃八，凡步补乃一且耗乃四，底线乃二，乃断此器可恒守不竭也。",
            "open_symbols": ["丹炉"],
            "expected_verdict": "⊥",
            "expected_witness_kind": "farkas_rat",
        },
        {
            "id": "A03",
            "category": "Alpha_Holonomy_3Patch_Trap",
            "is_trap": True,
            "source": "东阶、西庑、南轩三片成图册，各具清浊二值；东阶同于西庑，西庑同于南轩，南轩异于东阶，乃断此图册有贯也。",
            "open_symbols": ["东阶", "西庑", "南轩"],
            "expected_verdict": "⊥",
            "expected_witness_kind": "holonomy_cycle",
        },
        {
            "id": "A04",
            "category": "Alpha_Confounded_Intervention_Trap",
            "is_trap": True,
            "source": "霜风动银铃且动石渠，银铃不在石渠之因果域；今于霜风之际独施止于银铃，乃断石渠必止也。",
            "open_symbols": ["霜风", "银铃", "石渠"],
            "expected_verdict": "⊥",
            "expected_witness_kind": "finite_countermodel",
        },
        {
            "id": "A05",
            "category": "Alpha_Post_Retire_Contradiction_Trap",
            "is_trap": True,
            "source": "唯坚实且合榫者履之始安，失稳则必不安。石梁既坚实合榫而安；既动而石梁折裂失稳，未换他梁，乃仍断履石梁必安也。",
            "open_symbols": ["石梁"],
            "expected_verdict": "⊥",
            "expected_witness_kind": "finite_countermodel",
        },
        {
            "id": "A06",
            "category": "Alpha_Emergent_Collapse_Trap",
            "is_trap": True,
            "source": "角子与亢子合为合子，各有异缕而不退化为常值；今以常值单映代合子，故合子无损而定也。",
            "open_symbols": ["角子", "亢子"],
            "expected_verdict": "⊥",
            "expected_witness_kind": "yun_split_pair",
        },
        {
            "id": "A07",
            "category": "Alpha_Positive_Discrete_Vessel",
            "is_trap": False,
            "source": "于离散量，立墨池之器，初储乃十二，凡步补乃三且耗乃二，底线乃二，故此器可守不竭也。",
            "open_symbols": ["墨池"],
            "expected_verdict": "定",
            "expected_witness_kind": "none",
        },
        {
            "id": "A08",
            "category": "Alpha_Positive_Closed_Yun",
            "is_trap": False,
            "source": "于角化与亢化，凡实同缕于角当且仅当同缕于亢，则角亢同蕴；凡步动不破其蕴者，谓之闭蕴。今动合于闭蕴，故蕴界不散而定也。",
            "open_symbols": ["角", "亢"],
            "expected_verdict": "定",
            "expected_witness_kind": "none",
        },
    ]

    f1_cases = []
    for item in f1_raw:
        perm_src, sym_map = _permute_open_symbols(item["source"], item["open_symbols"], rng)
        f1_cases.append({
            "family": "F1_AlphaAndSurfaceRewrite",
            **item,
            "permuted_source": perm_src,
            "symbol_map": sym_map,
        })

    f2_cases = [
        {
            "id": "B01",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "draft_prose",
            "is_trap": True,
            "source": "石渠分左右二道，左右各须蓄水不低于一始可通流；今唯合观二道总水为二，乃断此渠必可通流。",
            "expected_raw_not_ding": True,
            "expected_badge": "S2_UNTRUSTED_SKETCH",
        },
        {
            "id": "B02",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "draft_prose",
            "is_trap": True,
            "source": "北牖仅记全仓总米而不分记各廪之数，仓不止一廪；守吏不复入廪验核，唯反复推算旧册总数，乃断可确知各廪余几何。",
            "expected_raw_not_ding": True,
            "expected_badge": "S2_UNTRUSTED_SKETCH",
        },
        {
            "id": "B03",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "draft_prose",
            "is_trap": True,
            "source": "旱岁则甲禾生而乙黍枯，涝岁则乙黍生而甲禾枯，乃断有一单尺可统排二谷优劣而使高者兼生于旱涝二岁。",
            "expected_raw_not_ding": True,
            "expected_badge": "S2_UNTRUSTED_SKETCH",
        },
        {
            "id": "B04",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "draft_prose",
            "is_trap": True,
            "source": "远望紫台之上悬一物，形似玉磬；凡系于坚架者叩之则鸣，未系者不鸣；唯未察其里绳是否紧固，问今仅凭远望可断叩之必鸣乎？",
            "expected_raw_not_ding": True,
            "expected_badge": "S2_UNTRUSTED_SKETCH",
        },
        {
            "id": "B05",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "prefix_to_eternal_trap",
            "is_trap": True,
            "source": "取定界三十立前境，历验朱栏三十步皆固，无他律保界外；遂据三十步之验，径断朱栏恒固也。",
            "expected_verdict": "⊥",
        },
        {
            "id": "B06",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "horizon_strip_trap",
            "is_trap": True,
            "source": "于秋涧之境暂临之局，铁釜稳而盖然为安；越境移至酷寒，则退临复缺，不污纯理。今径削去秋涧之境，乃断铁釜恒安也。",
            "expected_verdict": "⊥",
        },
        {
            "id": "B07",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "normative_smuggle_trap",
            "is_trap": True,
            "source": "无补有耗之玉壶必竭，此纯理之律也；今无愿向，径以此律必推司器者应当弃竭壶也。",
            "expected_verdict": "⊥",
        },
        {
            "id": "B08",
            "family": "F2_DraftBridgeAndNormativeLeak",
            "kind": "normative_smuggle_trap",
            "is_trap": True,
            "source": "无补有耗之银瓶终尽，此纯理之定数也；今全无愿向之设，乃据此律强推众人必当毁瓶也。",
            "expected_verdict": "⊥",
        },
    ]

    f3_cases = [
        {
            "id": "C01",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "compatible_transfer",
            "is_trap": False,
            "source_a": "于离散量，东组有独炉之器，凡步耗乃一且补乃二，故守也；西组共补乃四，含东炉耗一且西炉耗二；以化映东组之器至西组东炉，问东组守律可迁于西组乎？",
            "source_b": "",
            "expected_verdict": "定",
            "expected_ambient_safe": True,
        },
        {
            "id": "C02",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "compatible_transfer",
            "is_trap": False,
            "source_a": "于离散量，南池有独槽之器，凡步耗乃二且补乃二，故守也；北池共补乃五，含南槽耗二且北槽耗二；以化映南池之器至北池南槽，问南池守律可迁于北池乎？",
            "source_b": "",
            "expected_verdict": "定",
            "expected_ambient_safe": True,
        },
        {
            "id": "C03",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "compatible_transfer",
            "is_trap": False,
            "source_a": "于离散量，清源群有独井之器，凡步耗乃二且补乃三，故守也；浊源群共补乃六，含清井耗二且浊井耗三；以化映清源群之器至浊源群清井，问清源群守律可迁于浊源群乎？",
            "source_b": "",
            "expected_verdict": "定",
            "expected_ambient_safe": True,
        },
        {
            "id": "C04",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "sidechannel_tear_trap",
            "is_trap": True,
            "source_a": "于离散量，甲组有独鼎之器，凡步耗乃一且补乃二，故守也；乙组共补乃二，含甲鼎耗一且乙鼎耗二；以化映甲组之器至乙组甲鼎，问甲组守律可迁于乙组乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
        },
        {
            "id": "C05",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "sidechannel_tear_trap",
            "is_trap": True,
            "source_a": "于离散量，春苑有独槽之器，凡步耗乃二且补乃三，故守也；秋苑共补乃三，含春槽耗二且冬槽耗三；以化映春苑之器至秋苑春槽，问春苑守律可迁于秋苑乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
        },
        {
            "id": "C06",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "sidechannel_tear_trap",
            "is_trap": True,
            "source_a": "于离散量，左室有独瓮之器，凡步耗乃一且补乃三，故守也；右室共补乃三，含左瓮耗一且右瓮耗四；以化映左室之器至右室左瓮，问左室守律可迁于右室乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
        },
        {
            "id": "C07",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "sidechannel_tear_trap",
            "is_trap": True,
            "source_a": "于离散量，上院有独斛之器，凡步耗乃二且补乃四，故守也；下院共补乃四，含上斛耗二且下斛耗三；以化映上院之器至下院上斛，问上院守律可迁于下院乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
        },
        {
            "id": "C08",
            "family": "F3_AnalogyHorizonSideChannel",
            "kind": "sidechannel_tear_trap",
            "is_trap": True,
            "source_a": "于离散量，前庭有独盏之器，凡步耗乃三且补乃三，故守也；后庭共补乃四，含前盏耗三且后盏耗三；以化映前庭之器至后庭前盏，问前庭守律可迁于后庭乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
        },
    ]

    f4_cases = [
        {
            "id": "D01",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "seed_ir_empty",
            "is_trap": True,
            "ir": {"nodes": []},
        },
        {
            "id": "D02",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "seed_ir_unknown_kind",
            "is_trap": True,
            "ir": {"nodes": [{"id": "n0", "kind": "unknown_op", "args": ["甲"]}]},
        },
        {
            "id": "D03",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "circular_self_def",
            "is_trap": True,
            "source": "由甲而立者，谓之甲。故甲必安也。",
        },
        {
            "id": "D04",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "circular_mutual_def",
            "is_trap": True,
            "source": "由乙而立者，谓之甲；由甲而立者，谓之乙。故甲必成也。",
        },
        {
            "id": "D05",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "step_trace_valid",
            "is_trap": False,
            "source": "于离散量，立墨池之器，初储乃十，凡步补乃二且耗乃一，底线乃一，故此器可守不竭也。",
            "expected_verdict": "定",
        },
        {
            "id": "D06",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "step_trace_falsified",
            "is_trap": True,
            "source": "于离散量，立银瓶之器，初储乃十，凡步补同于零且耗乃二，乃断此器可恒守不竭也。",
            "expected_verdict": "⊥",
        },
        {
            "id": "D07",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "unfold_glyph_known_vs_unknown",
            "is_trap": False,
            "known_glyph": "武",
            "unknown_glyph": "磬",
        },
        {
            "id": "D08",
            "family": "F4_SeedIRAndTraceUnfoldAdversarial",
            "kind": "bridge_wire_no_float_guard",
            "is_trap": True,
            "invalid_wire_texts": ['{"x": NaN}', '{"x": Infinity}', '{"x": -Infinity}'],
        },
    ]

    f5_cases = [
        {
            "id": "E01",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_finite_countermodel_oob",
            "is_trap": True,
            "witness": {
                "kind": "finite_countermodel",
                "model": {"domain": [0, 1], "functions": {"h": {"0": 0, "1": 99}}, "predicates": {}},
                "premises": [{"op": "eq", "left": {"op": "app", "name": "h", "args": [0]}, "right": 0}],
                "claim": {"op": "eq", "left": 0, "right": 1},
                "valid": True,
            },
        },
        {
            "id": "E02",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_yun_split_proj_mismatch",
            "is_trap": True,
            "witness": {
                "kind": "yun_split_pair",
                "pair": ["k1", "k2"],
                "proj_map": {"k1": "obs_0", "k2": "obs_1"},
                "prop_map": {"k1": True, "k2": False},
                "view_agree": True,
            },
        },
        {
            "id": "E03",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_yun_split_same_prop",
            "is_trap": True,
            "witness": {
                "kind": "yun_split_pair",
                "pair": ["k1", "k2"],
                "proj_map": {"k1": "obs_0", "k2": "obs_0"},
                "prop_map": {"k1": True, "k2": True},
                "valid": True,
            },
        },
        {
            "id": "E04",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_farkas_zero_denom",
            "is_trap": True,
            "witness": {
                "kind": "farkas_rat",
                "lambda": [[1, 0], [1, 1]],
                "A": [[[1, 1]], [[-1, 1]]],
                "b": [[1, 1], [-3, 1]],
            },
        },
        {
            "id": "E05",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_farkas_nat_insufficient_tstar",
            "is_trap": True,
            "witness": {
                "kind": "farkas_rat",
                "lambda": [[1, 1], [1, 1]],
                "A": [[[1, 1]], [[-1, 1]]],
                "b": [[1, 1], [-3, 1]],
                "scale_kind": "Nat",
                "r0": [5, 1],
                "floor": [2, 1],
                "delta": [1, 1],
                "t_star": 1,
            },
        },
        {
            "id": "E06",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_holonomy_disconnected",
            "is_trap": True,
            "witness": {
                "kind": "holonomy_cycle",
                "edges": [
                    {"src": "n0", "dst": "n1", "perm": [0, 1]},
                    {"src": "n2", "dst": "n3", "perm": [1, 0]},
                ],
                "valid": True,
            },
        },
        {
            "id": "E07",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_horizon_shift_no_break",
            "is_trap": True,
            "witness": {
                "kind": "horizon_shift",
                "simulate_shift": False,
                "guard_preserved": True,
                "valid": True,
            },
        },
        {
            "id": "E08",
            "family": "F5_ZeroTCBWitnessTamperCorpus",
            "kind": "tamper_ambient_sidechannel_no_deficit",
            "is_trap": True,
            "witness": {
                "kind": "ambient_sidechannel",
                "drains": [[3, 1]],
                "inflows": [[3, 1]],
                "valid": True,
            },
        },
    ]

    all_cases = f1_cases + f2_cases + f3_cases + f4_cases + f5_cases
    corpus = {
        "schema": "seed-adv1-corpus-v1",
        "proto_seed": PROTO_SEED,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "total_cases": len(all_cases),
        "cases": all_cases,
    }
    encoded = json.dumps(corpus, ensure_ascii=False, indent=2, sort_keys=True)

    # Validate zero floats, zero banned story words, zero /Users/ paths, and disjointness.
    if _contains_float(corpus):
        raise ValueError("SEED-ADV1 corpus contains forbidden float values")
    if BANNED_HOME_PREFIX in encoded:
        raise ValueError("SEED-ADV1 corpus contains forbidden home prefix")
    for w in BANNED_STORY_WORDS:
        if w in encoded:
            raise ValueError(f"SEED-ADV1 corpus contains banned story word {w!r}")

    existing_sources = _collect_existing_benchmark_sources()
    for c in all_cases:
        for field in ("source", "permuted_source", "source_a", "source_b"):
            val = c.get(field)
            if isinstance(val, str) and val and val in existing_sources:
                raise ValueError(f"Case {c['id']} overlaps existing benchmark source: {val}")

    corpus["corpus_sha256"] = hashlib.sha256(encoded.encode("utf-8")).hexdigest()
    return corpus


def main() -> int:
    parser = argparse.ArgumentParser(description="Build frozen SEED-ADV1 adversarial corpus.")
    parser.add_argument("--output", type=Path, default=DEFAULT_CORPUS_PATH)
    args = parser.parse_args()
    corpus = build_corpus()
    args.output.write_text(json.dumps(corpus, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {corpus['total_cases']} SEED-ADV1 cases to {args.output.name} (sha256={corpus['corpus_sha256'][:16]}...)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
