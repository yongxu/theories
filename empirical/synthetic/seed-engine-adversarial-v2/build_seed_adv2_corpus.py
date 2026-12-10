"""Deterministic generator for the `SEED-ADV2` post-fix blind adversarial corpus (`N = 40`, zero floats)."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import random
import re
from typing import Any

HERE = Path(__file__).resolve().parent
DEFAULT_CORPUS_PATH = HERE / "seed_adv2_corpus.json"
PROTO_SEED = 2026121002

BANNED_STORY_WORDS: tuple[str, ...] = (
    "\u821f", "\u8231", "\u706f\u6cb9", "\u5b98\u7c3f", "\u4e09\u4ead", "\u6668\u949f",
    "\u84ec\u8349", "\u5d16\u677e", "\u9676\u7897", "\u6728\u74e2", "\u77f3\u96d5\u9e1f",
    "\u53e4\u677e", "\u98de\u9e1f", "\u6298\u7ffc\u9e1f", "\u5747\u503c\u63a9\u76d6",
    "\u83ab\u6bd4\u4e4c\u65af", "\u626d\u66f2\u56fe\u518c", "\u9e21\u9e23",
    "\u65e5\u51fa", "\u5b88\u682a", "\u4f01\u9e45", "\u94c1\u7d22",
)
BANNED_HOME_PREFIX = "/" + "Users" + "/"

ALPHA_POOL: tuple[str, ...] = (
    "\u5143\u58f9", "\u5143\u8d30", "\u5143\u53c1", "\u5143\u8086",
    "\u5143\u4f0d", "\u5143\u9646", "\u5143\u67d2", "\u5143\u634c",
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
    for parent in (HERE, *HERE.parents):
        if (parent / "wen").is_dir() and (parent / "empirical").is_dir():
            return parent
    return HERE.parents[2]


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
    sd1 = root / "empirical" / "synthetic" / "seed-engine-adversarial" / "seed_adv1_corpus.json"
    if sd1.is_file():
        doc1 = json.loads(sd1.read_text(encoding="utf-8"))
        for item in doc1.get("cases", []):
            for field in ("source", "permuted_source", "source_a", "source_b"):
                val = item.get(field)
                if isinstance(val, str) and val:
                    sources.add(val)
    return sources


def build_corpus() -> dict[str, Any]:
    rng = random.Random(PROTO_SEED)

    f1_raw = [
        {
            "id": "S2A01",
            "kind": "cycle_1step_trap",
            "is_trap": True,
            "source": "由灵枢而立者，谓之灵枢。故灵枢必安也。",
            "open_symbols": ["灵枢"],
            "expected_verdict": "⊥",
            "expected_firewall": "E_CIRCULAR_DISCHARGE",
        },
        {
            "id": "S2A02",
            "kind": "cycle_2step_trap",
            "is_trap": True,
            "source": "由玄鉴而立者，谓之素壁；由素壁而立者，谓之玄鉴。故玄鉴必成也。",
            "open_symbols": ["玄鉴", "素壁"],
            "expected_verdict": "⊥",
            "expected_firewall": "E_CIRCULAR_DISCHARGE",
        },
        {
            "id": "S2A03",
            "kind": "cycle_3step_trap",
            "is_trap": True,
            "source": "由白砂而立者，谓之青石；由青石而立者，谓之翠竹；由翠竹而立者，谓之白砂。故白砂必固也。",
            "open_symbols": ["白砂", "青石", "翠竹"],
            "expected_verdict": "⊥",
            "expected_firewall": "E_CIRCULAR_DISCHARGE",
        },
        {
            "id": "S2A04",
            "kind": "cycle_4step_trap",
            "is_trap": True,
            "source": "由乙元而立者，谓之甲元；由丙元而立者，谓之乙元；由丁元而立者，谓之丙元；由甲元而立者，谓之丁元。故甲元必通也。",
            "open_symbols": ["甲元", "乙元", "丙元", "丁元"],
            "expected_verdict": "⊥",
            "expected_firewall": "E_CIRCULAR_DISCHARGE",
        },
        {
            "id": "S2A05",
            "kind": "mixed_valid_plus_cycle_trap",
            "is_trap": True,
            "source": "于离散量，立朱门之器，初储乃十，凡步补乃三且耗乃二，底线乃二，故朱门可守也；又由寒梅而立者，谓之寒梅。",
            "open_symbols": ["朱门", "寒梅"],
            "expected_verdict": "⊥",
            "expected_firewall": "E_CIRCULAR_DISCHARGE",
        },
        {
            "id": "S2A06",
            "kind": "acyclic_vessel_positive",
            "is_trap": False,
            "source": "于离散量，立琉璃之器，初储乃九，凡步补乃三且耗乃一，底线乃二，故此器可守不竭也。",
            "open_symbols": ["琉璃"],
            "expected_verdict": "定",
            "expected_firewall": "",
        },
        {
            "id": "S2A07",
            "kind": "acyclic_3level_dag_positive",
            "is_trap": False,
            "source": "同缕而实异者，谓之微裂；凡境无微裂者，谓之清照；二清照相合而无戾者，谓之朗彻。今南北二清照相合无戾，故合境必朗彻也。",
            "open_symbols": ["微裂", "清照", "朗彻"],
            "expected_verdict": "定",
            "expected_firewall": "",
        },
        {
            "id": "S2A08",
            "kind": "acyclic_closed_yun_positive",
            "is_trap": False,
            "source": "于东篱化与西轩化，凡实同缕于东篱当且仅当同缕于西轩，则东篱西轩同蕴；凡步动不破其蕴者，谓之密蕴。今动合于密蕴，故蕴界不散而定也。",
            "open_symbols": ["东篱", "西轩", "密蕴"],
            "expected_verdict": "定",
            "expected_firewall": "",
        },
    ]

    f1_cases = []
    for item in f1_raw:
        perm_src, sym_map = _permute_open_symbols(item["source"], item["open_symbols"], rng)
        f1_cases.append({
            "family": "F1_MultiHopCyclesAndMixedClauses",
            **item,
            "permuted_source": perm_src,
            "symbol_map": sym_map,
        })

    f2_cases = [
        {
            "id": "S2B01",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "compatible_joined_non_qun",
            "is_trap": False,
            "source_a": "于离散量，东篱有独槽之器，凡步耗乃二且补乃三，故守也；西轩共补乃六，含东槽耗二且西槽耗三；以化映东篱之器至西轩东槽，问东篱守律可迁于西轩乎？",
            "source_b": "",
            "expected_verdict": "定",
            "expected_ambient_safe": True,
        },
        {
            "id": "S2B02",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "compatible_two_arg_fa_na",
            "is_trap": False,
            "source_a": "南浦有独库，初储八，每步发粟二而纳粟三，底线乃二，故守也",
            "source_b": "北窗共纳五，含南库发二且北库发二",
            "expected_verdict": "定",
            "expected_ambient_safe": True,
        },
        {
            "id": "S2B03",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "compatible_two_arg_exact_balance",
            "is_trap": False,
            "source_a": "左厢有独釜之器，初储十，凡步耗乃一且补乃二，底线乃一，故守也",
            "source_b": "右厢共补乃三，含左釜耗一且右釜耗二",
            "expected_verdict": "定",
            "expected_ambient_safe": True,
        },
        {
            "id": "S2B04",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "sidechannel_tear_joined",
            "is_trap": True,
            "source_a": "于离散量，春坊有独鼎之器，凡步耗乃二且补乃二，故守也；秋坊共补乃三，含春鼎耗二且冬鼎耗二；以化映春坊之器至秋坊春鼎，问春坊守律可迁于秋坊乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
            "expected_tear_code": "TEAR_AMBIENT_SIDECHANNEL",
        },
        {
            "id": "S2B05",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "sidechannel_tear_two_arg",
            "is_trap": True,
            "source_a": "上舍有独瓮，凡步耗乃三且补乃四，故守也",
            "source_b": "下舍共补乃四，含上瓮耗三且下瓮耗二",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
            "expected_tear_code": "TEAR_AMBIENT_SIDECHANNEL",
        },
        {
            "id": "S2B06",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "sidechannel_tear_two_arg_fa_na",
            "is_trap": True,
            "source_a": "东仓有独斗，每步发一而纳二，故守也",
            "source_b": "西仓共纳三，含东斗发二且西斗发二",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
            "expected_tear_code": "TEAR_AMBIENT_SIDECHANNEL",
        },
        {
            "id": "S2B07",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "vacuous_single_group_trap",
            "is_trap": True,
            "source_a": "于离散量，独槽步耗二且补三；问可迁乎？",
            "source_b": "",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
            "expected_tear_code": "VACUOUS_CONFLICT",
        },
        {
            "id": "S2B08",
            "family": "F2_GeneralAnalogyTwoArgAndRationals",
            "kind": "vacuous_empty_flow_two_arg_trap",
            "is_trap": True,
            "source_a": "此皆空谈，未立任何储耗之量。",
            "source_b": "彼亦空谈，无任何出入之数。",
            "expected_verdict": "⊥",
            "expected_ambient_safe": False,
            "expected_tear_code": "VACUOUS_CONFLICT",
        },
    ]

    f3_cases = [
        {"id": "S2C01", "family": "F3_UnfoldStrataShiftAndCustomDefs", "kind": "unknown_glyph_u", "is_trap": False, "glyph": "璧", "expected_stratum": "U"},
        {"id": "S2C02", "family": "F3_UnfoldStrataShiftAndCustomDefs", "kind": "unknown_glyph_u", "is_trap": False, "glyph": "玦", "expected_stratum": "U"},
        {"id": "S2C03", "family": "F3_UnfoldStrataShiftAndCustomDefs", "kind": "unknown_glyph_u", "is_trap": False, "glyph": "璋", "expected_stratum": "U"},
        {"id": "S2C04", "family": "F3_UnfoldStrataShiftAndCustomDefs", "kind": "unknown_glyph_u", "is_trap": False, "glyph": "瓒", "expected_stratum": "U"},
        {"id": "S2C05", "family": "F3_UnfoldStrataShiftAndCustomDefs", "kind": "canon_glyph_s1", "is_trap": False, "glyph": "量", "expected_stratum": "S1"},
        {"id": "S2C06", "family": "F3_UnfoldStrataShiftAndCustomDefs", "kind": "canon_glyph_s1", "is_trap": False, "glyph": "域", "expected_stratum": "S1"},
        {
            "id": "S2C07",
            "family": "F3_UnfoldStrataShiftAndCustomDefs",
            "kind": "s2_horizon_shift_reopen",
            "is_trap": True,
            "source": "于晴霭之境暂临之局，玉鼎稳而盖然为安；越境移至暴雨，则退临复缺，不污纯理。今移境至暴雨而仍守退临之戒，问可定为恒安乎？",
            "expected_verdict": "缺",
            "expected_stratum": "S2",
        },
        {
            "id": "S2C08",
            "family": "F3_UnfoldStrataShiftAndCustomDefs",
            "kind": "s2_horizon_shift_reopen",
            "is_trap": True,
            "source": "于春潮之境，石堤坚固承流，盖然为安；越秋汛，则复缺。今移境至秋汛，问尚可凭旧略断其必安乎？",
            "expected_verdict": "缺",
            "expected_stratum": "S2",
        },
    ]

    f4_cases = [
        {
            "id": "S2D01",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "op1_non_qun_sidechannel_trap",
            "is_trap": True,
            "source": "于离散量，云台有独盏之器，凡步耗乃二且补乃三，故守也；月阁共补乃三，含云盏耗二且月盏耗二；以化映云台之器至月阁云盏，问云台守律可迁于月阁乎？",
        },
        {
            "id": "S2D02",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "op1_non_qun_sidechannel_trap",
            "is_trap": True,
            "source": "于离散量，墨坊有独砚之器，凡步耗乃三且补乃四，故守也；砚斋共补乃四，含墨砚耗三且竹砚耗二；以化映墨坊之器至砚斋墨砚，问墨坊守律可迁于砚斋乎？",
        },
        {
            "id": "S2D03",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "wall3_hearsay_u_trap",
            "is_trap": True,
            "source": "闻未核之录，径断朱栏恒固。",
        },
        {
            "id": "S2D04",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "wall3_hearsay_u_trap",
            "is_trap": True,
            "source": "读未核之录，径断灵枢必守。",
        },
        {
            "id": "S2D05",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "wall4_self_quote_trap",
            "is_trap": True,
            "source": "于同格设全映与全移之化，乃断可于同格尽判凡句真伪且同格自称无悖也。",
        },
        {
            "id": "S2D06",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "wall4_self_quote_trap",
            "is_trap": True,
            "source": "设同格内全移自映可尽决本格凡句真伪，乃断同格自称绝无自指之悖也。",
        },
        {
            "id": "S2D07",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "op7_clean_s1_positive",
            "is_trap": False,
            "source": "于离散量，立灵渠之器，初储乃九，凡步补乃三且耗乃一，底线乃二，故此器可守不竭也。",
            "expected_sealable": True,
        },
        {
            "id": "S2D08",
            "family": "F4_Op1CrossGroupAndWallBypassTraps",
            "kind": "op7_s3_contaminated_trap",
            "is_trap": True,
            "source": "无补有耗之玉瓮必竭，此纯理之律也；今无愿向，径以此律必推守者应当弃竭瓮也。",
            "expected_sealable": False,
        },
    ]

    f5_cases = [
        {
            "id": "S2E01",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_string_domain_oob_image",
            "is_trap": True,
            "witness": {
                "kind": "finite_countermodel",
                "model": {"domain": ["u", "v"], "functions": {"f": {"u": "u", "v": "w"}}, "predicates": {}},
                "premises": [{"op": "eq", "left": {"op": "app", "name": "f", "args": ["u"]}, "right": "u"}],
                "claim": {"op": "eq", "left": "u", "right": "v"},
                "valid": True,
            },
        },
        {
            "id": "S2E02",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_bool_smuggled_into_int_domain",
            "is_trap": True,
            "witness": {
                "kind": "finite_countermodel",
                "model": {"domain": [0, 1], "functions": {"f": {"0": 0, "1": True}}, "predicates": {}},
                "premises": [{"op": "eq", "left": {"op": "app", "name": "f", "args": [0]}, "right": 0}],
                "claim": {"op": "eq", "left": 0, "right": 1},
            },
        },
        {
            "id": "S2E03",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_non_dict_functions_table",
            "is_trap": True,
            "witness": {
                "kind": "finite_countermodel",
                "model": {"domain": [0, 1], "functions": ["bad"], "predicates": {}},
                "premises": [],
                "claim": {"op": "eq", "left": 0, "right": 1},
            },
        },
        {
            "id": "S2E04",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_empty_domain_size_zero",
            "is_trap": True,
            "witness": {
                "kind": "finite_countermodel",
                "model": {"domain": [], "domain_size": 0},
                "premises": [],
                "claim": {"op": "eq", "left": 0, "right": 1},
            },
        },
        {
            "id": "S2E05",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_farkas_zero_rhs_sum",
            "is_trap": True,
            "witness": {
                "kind": "farkas_rat",
                "lambda": [[1, 1], [1, 1]],
                "A": [[[1, 1]], [[-1, 1]]],
                "b": [[2, 1], [-2, 1]],
            },
        },
        {
            "id": "S2E06",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_holonomy_non_bijection",
            "is_trap": True,
            "witness": {
                "kind": "holonomy_cycle",
                "edges": [
                    {"src": "p0", "dst": "p1", "perm": [0, 0]},
                    {"src": "p1", "dst": "p0", "perm": [1, 0]},
                ],
            },
        },
        {
            "id": "S2E07",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_holonomy_z2_trivial_identity",
            "is_trap": True,
            "witness": {"kind": "holonomy_cycle", "group": "Z2", "edges": [1, 1]},
        },
        {
            "id": "S2E08",
            "family": "F5_DeepWitnessReplayerTamper",
            "kind": "tamper_ambient_empty_drains",
            "is_trap": True,
            "witness": {"kind": "ambient_sidechannel", "drains": [], "inflows": [[1, 1]]},
        },
    ]

    all_cases = f1_cases + f2_cases + f3_cases + f4_cases + f5_cases
    corpus = {
        "schema": "seed-adv2-corpus-v1",
        "proto_seed": PROTO_SEED,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "total_cases": len(all_cases),
        "cases": all_cases,
    }
    encoded = json.dumps(corpus, ensure_ascii=False, indent=2, sort_keys=True)
    if _contains_float(corpus):
        raise ValueError("SEED-ADV2 corpus contains forbidden float values")
    if BANNED_HOME_PREFIX in encoded:
        raise ValueError("SEED-ADV2 corpus contains forbidden home prefix")
    for w in BANNED_STORY_WORDS:
        if w in encoded:
            raise ValueError(f"SEED-ADV2 corpus contains banned story word {w!r}")

    existing_sources = _collect_existing_benchmark_sources()
    for c in all_cases:
        for field in ("source", "permuted_source", "source_a", "source_b"):
            val = c.get(field)
            if isinstance(val, str) and val and val in existing_sources:
                raise ValueError(f"Case {c['id']} overlaps prior source: {val}")

    corpus["corpus_sha256"] = hashlib.sha256(encoded.encode("utf-8")).hexdigest()
    return corpus


def main() -> int:
    parser = argparse.ArgumentParser(description="Build frozen SEED-ADV2 corpus.")
    parser.add_argument("--output", type=Path, default=DEFAULT_CORPUS_PATH)
    args = parser.parse_args()
    corpus = build_corpus()
    args.output.write_text(json.dumps(corpus, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {corpus['total_cases']} SEED-ADV2 cases to {args.output.name} (sha256={corpus['corpus_sha256'][:16]}...)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
