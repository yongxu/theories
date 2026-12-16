#!/usr/bin/env python3
"""Zero-dependency verifier for M0 frozen Wen 4.0 specification files.

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (uses explicit checks
instead of bare `assert` statements so `-O` never strips invariants).
Enforces first-principles lossless `FullGlyphDelta` and `daoli-kernel v2`
contracts with zero bitmask truncation or artificial byte/LOC ceilings.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

EXPECTED_CANON_VERSION = "05-wen4-first-principles"
EXPECTED_GRAMMAR_VERSION = "wen4_grammar_v1"

EXPECTED_L0_16 = [
    "域", "映", "境", "合", "分", "覆",
    "同", "非", "凡", "有",
    "动", "施", "极", "量",
    "述", "愿",
]
EXPECTED_L0_PLUS_2 = ["混", "并"]
EXPECTED_L0_PLUS_CALC_5 = ["导", "夹", "逼", "指", "取对"]
EXPECTED_WALLS_5 = ["理", "验", "愿", "闻", "运"]
EXPECTED_VERDICTS_5 = ["定", "闭", "缺", "悖", "退"]
EXPECTED_NEW_9_GLYPHS = ["映", "述", "闭", "分", "混", "并", "极", "运", "循"]
EXPECTED_SYNTAX_METAPHOR_8_GLYPHS = ["所", "者", "使", "令", "以", "于", "其", "喻"]
EXPECTED_RETIRED_6 = {"化", "称", "迭", "略", "谬", "并证"}
VALID_FORMATION_KINDS = {"会意同构", "形声归类", "象形引申", "假借约定"}

# Constructed dynamically so this file itself contains zero home-path literals.
FORBIDDEN_PATH_SNIPPETS = (
    "/" + "Users" + "/",
    "/" + "home" + "/",
    "C:" + "\\",
)

# Forbidden legacy bit-golfing / artificial ceiling keys purged per first-principles review.
FORBIDDEN_BITGOLF_SNIPPETS = (
    "W4TR\\x01",
    "bytes_per_glyph",
    "ten_thousand_glyph_budget_bytes",
    "w4tr_u16_bit",
    "wen_witness_replay_target_max_loc",
    "session_slab_max_bytes",
)


class SpecVerificationError(RuntimeError):
    """Raised when any Wen 4.0 M0 specification invariant fails."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SpecVerificationError(message)


def load_json(path: Path, check_no_bitgolf: bool = False) -> dict:
    require(path.is_file(), f"Missing required file: {path.name}")
    raw = path.read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in raw, f"Forbidden host path {bad!r} leaked in {path.name}")
    if check_no_bitgolf:
        for relic in FORBIDDEN_BITGOLF_SNIPPETS:
            require(
                relic not in raw,
                f"Forbidden bit-compression / byte-golf relic {relic!r} found in {path.name}",
            )
    return json.loads(raw)


def verify_path_hygiene_and_legacy_coexistence(spec_dir: Path) -> int:
    checked_files = 0
    for p in sorted(spec_dir.rglob("*")):
        if not p.is_file():
            continue
        text = p.read_text(encoding="utf-8")
        rel = p.relative_to(spec_dir)
        for bad in FORBIDDEN_PATH_SNIPPETS:
            require(bad not in text, f"Forbidden host path {bad!r} in {rel}")
        if p.suffix == ".json":
            json.loads(text)
        checked_files += 1
    require(checked_files >= 18, f"Expected >= 18 spec files, found {checked_files}")
    return checked_files


def verify_kernel_and_full_delta_contracts(repo_root: Path, canon: dict) -> None:
    kec = canon["kernel_evolution_contract"]
    require(
        kec.get("target_kernel_generation") == "daoli-kernel-v2"
        and kec.get("native_wire_format") == "DCERT\\x02",
        "kernel_evolution_contract must target daoli-kernel-v2 / DCERT\\x02",
    )
    v1_rel = kec["historical_regression_baseline"]["v1_wasm_rel_path"]
    require(
        (repo_root / v1_rel).is_file(),
        f"Historical regression baseline missing at {v1_rel}",
    )

    fgd = canon["full_glyph_delta_contract"]
    require(
        fgd.get("type_name") == "FullGlyphDelta"
        and fgd.get("zero_bitmask_truncation") is True
        and fgd.get("arbitrary_nesting_allowed") is True,
        "FullGlyphDelta contract must forbid bitmask truncation and allow arbitrary nesting",
    )
    field_names = [f["field"] for f in fgd["fields"]]
    require(
        field_names == [
            "glyph_span_and_op",
            "write_footprint",
            "delta_phi",
            "delta_xin",
            "delta_bian",
            "delta_zi",
            "sub_deltas",
        ],
        f"FullGlyphDelta fields mismatch: {field_names}",
    )

    purity = canon["engineering_purity_invariants"]
    for key in (
        "forbid_unsafe_code",
        "zero_floating_point",
        "delta_is_execution_sealed_slab",
        "zero_lossy_bitmask_compression",
        "persistent_dag_structural_sharing",
        "zero_artificial_byte_or_loc_ceilings",
    ):
        require(purity.get(key) is True, f"engineering_purity_invariants.{key} must be true")


def verify_canon_05(canon: dict) -> dict[str, set[str]]:
    require(
        canon.get("canon_version") == EXPECTED_CANON_VERSION,
        f"canon_version mismatch: {canon.get('canon_version')!r}",
    )

    l0_entries = canon["l0_pure_atoms"]
    l0_glyphs = [e["glyph"] for e in l0_entries]
    require(l0_glyphs == EXPECTED_L0_16, f"L0 16-atom sequence mismatch: {l0_glyphs}")
    require(
        all(len(g) == 1 for g in l0_glyphs) and len(set(l0_glyphs)) == 16,
        "L0 atoms must be 16 unique single-character glyphs",
    )

    sublayers = Counter(e["sublayer"] for e in l0_entries)
    require(
        sublayers == {
            "structure": 6,
            "logic": 4,
            "causality_and_scale": 4,
            "stratification_and_stance": 2,
        },
        f"Unexpected L0 sublayer counts: {dict(sublayers)}",
    )

    liang_entry = next(e for e in l0_entries if e["glyph"] == "量")
    scale_subs = [s["glyph"] for s in liang_entry["scale_suboperators"]]
    require(
        scale_subs == ["零", "益", "不逾", "一"],
        f"Unexpected 量 suboperators: {scale_subs}",
    )

    l0p_entries = canon["l0_plus_stochastic_atoms"]
    l0p_glyphs = [e["glyph"] for e in l0p_entries]
    require(l0p_glyphs == EXPECTED_L0_PLUS_2, f"L0+ dyad mismatch: {l0p_glyphs}")
    require(
        set(l0_glyphs).isdisjoint(l0p_glyphs),
        "Collision detected between L0 and L0+",
    )

    l0c_entries = canon["l0_plus_calculus_atoms"]
    l0c_glyphs = [e["glyph"] for e in l0c_entries]
    require(
        l0c_glyphs == EXPECTED_L0_PLUS_CALC_5,
        f"L0+ calculus atoms mismatch: {l0c_glyphs}",
    )
    require("微" not in l0c_glyphs, "微 must remain reserved for 微子/微域")

    walls = [w["glyph"] for w in canon["four_wall_guardrail"]["walls"]]
    require(walls == EXPECTED_WALLS_5, f"Four-wall + Eff mismatch: {walls}")

    verdicts = [v["glyph"] for v in canon["epistemic_verdicts"]["primary_verdicts"]]
    require(verdicts == EXPECTED_VERDICTS_5, f"Primary verdicts mismatch: {verdicts}")
    require(
        canon["epistemic_verdicts"]["scale_refinement_subverdict"]["glyph"] == "逾",
        "Scale refinement sub-verdict must be 逾",
    )
    require(
        len(canon["epistemic_verdicts"]["triple_que_subkinds"]) == 3,
        "Must specify exact 3 sub-kinds of 缺",
    )
    require(
        canon["open_precondition_fiber_spec"].get("zero_fixed_bit_ceiling") is True,
        "open_precondition_fiber_spec must enforce zero_fixed_bit_ceiling=true",
    )

    retired = {r["token"] for r in canon["retired_legacy_tokens"]}
    require(retired == EXPECTED_RETIRED_6, f"Retired token set mismatch: {retired}")
    sc_block = canon.get("syntax_combinators_focus_stack")
    require(isinstance(sc_block, dict), "Missing syntax_combinators_focus_stack in wen4_canon_05.json")
    require(
        "I × 临" in sc_block.get("state_carrier", "") and sc_block.get("zero_l0_bloat") is True,
        "syntax_combinators_focus_stack must target I × 临 with zero_l0_bloat=true",
    )
    sc_list = sc_block.get("combinators", [])
    require(len(sc_list) == 6, f"Expected 6 syntax combinators, got {len(sc_list)}")
    sc_glyphs = []
    for c in sc_list:
        sc_glyphs.append(c["glyph"])
        if "paired_glyph" in c:
            sc_glyphs.append(c["paired_glyph"])
    require(
        set(sc_glyphs) == {"所", "者", "使", "令", "以", "于", "其"},
        f"Syntax combinators glyph set mismatch: {sc_glyphs}",
    )
    sc_qi = next(c for c in sc_list if c["glyph"] == "其")
    require(
        sc_qi.get("error_code") == "E-WEN4-ELLIPSIS-AMBIG",
        "其 / 零省略 combinator must specify E-WEN4-ELLIPSIS-AMBIG",
    )

    yu_block = canon.get("analogy_metaphor_operator_yu")
    require(isinstance(yu_block, dict), "Missing analogy_metaphor_operator_yu in wen4_canon_05.json")
    require(
        yu_block.get("glyph") == "喻"
        and yu_block.get("decl_id") == "DECL-09"
        and yu_block.get("head") == "立喻曰",
        "analogy_metaphor_operator_yu must declare 喻 / DECL-09 / 立喻曰",
    )
    yu_err_codes = {v.get("error_code") for v in yu_block.get("verdicts", []) if v.get("error_code")}
    require(
        {"E-YU-OUT-OF-FIDELITY", "E-YU-UNAUDITED-DIM"} <= yu_err_codes,
        f"喻 verdicts missing required error codes: {yu_err_codes}",
    )

    core_primitives = (
        set(l0_glyphs)
        | set(l0p_glyphs)
        | set(l0c_glyphs)
        | set(walls)
        | set(verdicts)
        | {e["glyph"] for e in canon["execution_sandbox_chronicle_ops"]}
    )
    syntax_metaphor_set = set(sc_glyphs) | {"喻"}
    require(
        core_primitives.isdisjoint(syntax_metaphor_set),
        f"Collision between core primitives and syntax/metaphor glyphs: {core_primitives & syntax_metaphor_set}",
    )
    active_all = core_primitives | syntax_metaphor_set
    require(
        set(l0c_glyphs).isdisjoint(set(l0_glyphs) | set(l0p_glyphs) | set(walls) | set(verdicts)),
        "Collision between L0+ calculus atoms and active canon sets",
    )
    require(
        active_all.isdisjoint(retired),
        f"Active/retired collision: {active_all & retired}",
    )

    genera_members = []
    for g in canon["three_mother_genera"]:
        genera_members.extend(g["members"])
    require(
        len(genera_members) == len(set(genera_members)),
        "Duplicate operator in three_mother_genera",
    )
    require(
        set(genera_members) == (set(l0_glyphs) | set(walls)),
        "three_mother_genera must cover L0 (16) U Four-Wall+Eff cleanly",
    )

    accounts = [a["id"] for a in canon["four_orthogonal_accounts"]]
    require(
        accounts == ["ΔΦ", "Δ信", "Δ变", "Δ子"],
        f"Orthogonal accounts mismatch: {accounts}",
    )
    roots = canon["state_roots_10"]
    require(
        [r["slot"] for r in roots] == list(range(10)),
        "StateRoots slots must be 0..9",
    )
    dims = [d for r in roots for d in r["logical_dims"]]
    require(
        len(dims) == 14 and len(set(dims)) == 14,
        f"10 StateRoots must partition exact 14 logical dimensions, got {len(dims)}",
    )
    covered_accounts = {a for r in roots for a in r["accounts"]}
    require(covered_accounts == set(accounts), "Uncovered orthogonal account in StateRoots")

    polarities = canon["info_polarities_7"]
    require(
        [p["symbol"] for p in polarities] == ["≡", "▼", "▲", "⊕", "⋈", "⚡", "◇"]
        and [p["code"] for p in polarities] == list(range(7)),
        "InfoPolarity 7-tuple mismatch",
    )

    return {
        "l0": set(l0_glyphs),
        "l0_plus": set(l0p_glyphs),
        "walls": set(walls),
        "verdicts": set(verdicts),
    }


def verify_grammar_v1(grammar: dict) -> None:
    require(
        grammar.get("grammar_version") == EXPECTED_GRAMMAR_VERSION,
        f"grammar_version mismatch: {grammar.get('grammar_version')!r}",
    )
    require(
        grammar.get("canon_version") == EXPECTED_CANON_VERSION,
        f"grammar canon_version mismatch: {grammar.get('canon_version')!r}",
    )
    require(
        len(grammar["top_level_forms"]) == 9,
        f"Expected 9 primary top-level forms (DECL-01..DECL-09), got {len(grammar['top_level_forms'])}",
    )
    heads = [f["head"] for f in grammar["top_level_forms"]]
    require(
        heads == [
            "立通域曰", "立定域曰", "立型曰", "立映曰",
            "立定曰", "立律曰", "归图曰", "立运曰", "立喻曰",
        ],
        f"Unexpected top-level heads: {heads}",
    )
    decl09 = grammar["top_level_forms"][-1]
    require(
        decl09.get("id") == "DECL-09"
        and "立喻曰<名>，自<源>拟<靶>，保<保真账>，舍<失真账>。" in decl09.get("pattern", ""),
        "DECL-09 pattern mismatch in wen4_grammar_v1.json",
    )
    sc_g = grammar.get("syntax_combinators_6", {})
    require(
        len(sc_g.get("combinators", [])) == 6,
        f"Expected 6 combinators in wen4_grammar_v1.json, got {len(sc_g.get('combinators', []))}",
    )
    yu_g = grammar.get("analogy_metaphor_yu_spec", {})
    require(
        yu_g.get("decl_id") == "DECL-09" and yu_g.get("head") == "立喻曰",
        "Missing analogy_metaphor_yu_spec in wen4_grammar_v1.json",
    )
    chron_heads = [f["head"] for f in grammar["chronicle_and_narrative_forms"]]
    require(
        chron_heads == ["立纪年曰", "辞曰", "闻曰", "愿曰"],
        f"Unexpected Track-C heads: {chron_heads}",
    )
    require(len(grammar["five_proof_idioms"]) == 5, "Expected 5 proof idioms")

    allowed_punct = set(grammar["allowed_punctuation"])
    forbidden_west = set(grammar["forbidden_western_tokens"])
    require(
        allowed_punct.isdisjoint(forbidden_west),
        f"Punctuation whitelist/blacklist overlap: {allowed_punct & forbidden_west}",
    )

    for idiom in grammar["five_proof_idioms"]:
        pat = idiom["pattern"]
        require("并证" not in pat, f"Retired 并证 leaked in idiom pattern: {pat}")
        for tok in ("(", ")", "[", "]", "{", "}", "->", "=>", ".{", "@", "——"):
            require(tok not in pat, f"Forbidden token {tok!r} in idiom pattern: {pat}")
    require(
        any("合证" in i["pattern"] and "算得" in i["pattern"] for i in grammar["five_proof_idioms"]),
        "IDIOM-4 must specify 合证 and 算得",
    )

    levels = [lvl["level"] for lvl in grammar["operator_precedence_9"]]
    require(levels == list(range(1, 10)), f"Precedence levels must be 1..9, got {levels}")

    pron = grammar["lexical_three_laws"]["pronoun_binding"]
    require(
        pron["allowed_pronoun"] == "其"
        and "本身" in pron["banned_pronouns"]
        and pron["on_zero_or_multiple_candidates"]["error_code"] == "E-WEN4-PRONOUN-AMBIG"
        and pron["on_zero_or_multiple_candidates"].get("focus_stack_ellipsis_error_code") == "E-WEN4-ELLIPSIS-AMBIG",
        "Pronoun binding rule mismatch",
    )

    err_codes = set(grammar.get("mandatory_error_codes", []))
    for req_code in (
        "E-WEN4-PRONOUN-AMBIG",
        "E-WEN4-ELLIPSIS-AMBIG",
        "E-YU-OUT-OF-FIDELITY",
        "E-YU-UNAUDITED-DIM",
    ):
        require(req_code in err_codes, f"Missing mandatory error code {req_code!r}")

    univ = grammar["shared_universe_header_rule"]
    require(
        univ.get("deterministic_stateless_rule") is True
        and univ.get("zero_constraint_unification") is True,
        "Shared stateless universe header rule invariant mismatch",
    )


def verify_kangxi_79(kangxi: dict, canon_sets: dict[str, set[str]]) -> None:
    meta = kangxi["meta"]
    require(
        meta.get("canon_alignment") == EXPECTED_CANON_VERSION,
        f"kangxi canon_alignment mismatch: {meta.get('canon_alignment')!r}",
    )
    require(
        meta.get("readonly_ui_lens_only") is True
        and meta.get("never_enters_kernel_or_solver") is True,
        "kangxi_214_operators.json must enforce §5.2 readonly_ui_lens_only=true",
    )

    require(len(kangxi["families"]) == 7, "Expected 7 structural families (0..6)")
    radicals = kangxi["radicals"]
    require(len(radicals) == 214, f"Expected 214 Kangxi radicals, got {len(radicals)}")
    require(
        [r["id"] for r in radicals] == list(range(1, 215)),
        "Kangxi radical IDs must be contiguous 1..214",
    )
    tier_counts = Counter(r["tier"] for r in radicals)
    require(
        tier_counts == {"A": 75, "B": 125, "C": 14},
        f"Kangxi tier counts mismatch: {dict(tier_counts)}",
    )
    require(len(kangxi["cognate_roots"]) == 28, "Expected 28 cognate roots")
    require(len(kangxi["orthographic_conflations"]) == 14, "Expected 14 conflation entries")

    anatomy = kangxi["canon_05_anatomy"]
    require(len(anatomy) == 79, f"Expected exact 79 glyph anatomies, got {len(anatomy)}")
    by_glyph = {e["glyph"]: e for e in anatomy}
    require(len(by_glyph) == 79, "Duplicate glyph collision in canon_05_anatomy")

    for g, e in by_glyph.items():
        require(len(g) == 1, f"Non-single-char glyph {g!r}")
        require(1 <= e["radical_id"] <= 214, f"Invalid radical_id on {g}")
        require(1 <= e["etymological_radical_id"] <= 214, f"Invalid etymological_radical_id on {g}")
        require(
            e.get("formation_kind") in VALID_FORMATION_KINDS,
            f"Invalid formation_kind on {g}: {e.get('formation_kind')!r}",
        )
        require(bool(e.get("role_kind", "").strip()), f"Missing role_kind on {g}")
        require(bool(e.get("operator_meaning_05", "").strip()), f"Missing operator_meaning_05 on {g}")

    for g in EXPECTED_NEW_9_GLYPHS:
        require(g in by_glyph, f"Missing newly required 05 glyph {g!r} in 79-glyph table")
    for g in EXPECTED_SYNTAX_METAPHOR_8_GLYPHS:
        require(g in by_glyph, f"Missing syntax/metaphor glyph {g!r} in 79-glyph table")

    require(
        by_glyph["喻"]["radical_id"] == 30
        and "口" in by_glyph["喻"]["role_kind"]
        and "俞" in by_glyph["喻"]["role_kind"],
        "喻 entry must specify 口(#30) + 俞",
    )
    require(
        by_glyph["所"]["radical_id"] == 63
        and "戶" in by_glyph["所"]["role_kind"]
        and "斤" in by_glyph["所"]["role_kind"],
        "所 entry must specify 戶(#63) + 斤",
    )
    require(
        by_glyph["使"]["radical_id"] == 9
        and "亻" in by_glyph["使"]["role_kind"]
        and "吏" in by_glyph["使"]["role_kind"],
        "使 entry must specify 亻(#9) + 吏",
    )
    require(
        "亼" in by_glyph["令"]["role_kind"] and "卩" in by_glyph["令"]["role_kind"],
        "令 entry must specify 亼 + 卩",
    )
    require(
        by_glyph["其"]["formation_kind"] == "假借约定"
        and "箕" in by_glyph["其"]["role_kind"],
        "其 entry must specify [假借约定] originally winnowing basket 箕",
    )
    require(
        by_glyph["以"]["formation_kind"] in ("象形引申", "会意同构"),
        "以 entry must specify ancient 象形引申 or 会意同构",
    )
    require(
        by_glyph["于"]["formation_kind"] == "假借约定",
        "于 entry must specify 假借约定",
    )

    anatomy_l0 = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_l0"}
    require(anatomy_l0 == canon_sets["l0"], f"L0 sync mismatch: {anatomy_l0 ^ canon_sets['l0']}")

    anatomy_l0p = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_l0_plus"}
    require(
        anatomy_l0p == canon_sets["l0_plus"],
        f"L0+ sync mismatch: {anatomy_l0p ^ canon_sets['l0_plus']}",
    )

    for v in canon_sets["verdicts"]:
        require(v in by_glyph, f"Verdict {v!r} missing from 71-glyph table")
    for w in canon_sets["walls"]:
        require(w in by_glyph, f"Wall {w!r} missing from 71-glyph table")

    for ret in ("化", "称", "略"):
        require(
            by_glyph[ret]["canon_05_status"] == "retired_in_05",
            f"Legacy glyph {ret!r} must be marked retired_in_05",
        )
    require(
        by_glyph["迭"]["canon_05_status"] == "axis_name_only_in_05",
        "迭 must be marked axis_name_only_in_05",
    )

    yun = by_glyph["运"]
    require(
        yun["traditional_glyph"] == "運"
        and yun["radical_id"] == 162
        and "軍" in yun["role_kind"]
        and "云" in yun["role_kind"],
        "运 entry must specify traditional 運 = 辶(#162) + 軍 and warn against simplified 云",
    )
    fu = by_glyph["覆"]
    require(
        fu["radical_id"] == 146
        and fu["formation_kind"] == "形声归类"
        and "復" in fu["role_kind"],
        "覆 entry must specify 襾(#146) + 復 (形声归类)",
    )
    require(
        by_glyph["有"]["etymological_radical_id"] == 130,
        "有 entry must record etymological_radical_id=130 (肉⺼, not moon #74)",
    )
    require(
        by_glyph["理"]["radical_id"] == 96 and "玉" in by_glyph["理"]["role_kind"],
        "理 entry must record radical #96 玉 (not king)",
    )
    require(
        by_glyph["并"]["etymological_radical_id"] == 117 and "从二立" in by_glyph["并"]["role_kind"],
        "并 entry must record ancient 从二立 (#117 立)",
    )

    counts = meta["counts"]
    require(counts["total_radicals"] == 214, "meta.counts.total_radicals != 214")
    require(counts["canon_05_and_seed_glyphs"] == 79, "meta.counts.canon_05_and_seed_glyphs != 79")
    require(
        sum(counts["canon_formation_counts"].values()) == 79
        and sum(counts["canon_05_status_counts"].values()) == 79,
        "meta.counts formation/status sums must equal 79",
    )
    actual_formations = dict(Counter(e["formation_kind"] for e in anatomy))
    actual_statuses = dict(Counter(e["canon_05_status"] for e in anatomy))
    require(
        actual_formations == counts["canon_formation_counts"],
        f"Formation counts drift: {actual_formations} != {counts['canon_formation_counts']}",
    )
    require(
        actual_statuses == counts["canon_05_status_counts"],
        f"Status counts drift: {actual_statuses} != {counts['canon_05_status_counts']}",
    )


def main() -> int:
    spec_dir = Path(__file__).resolve().parent
    repo_root = spec_dir.parent.parent

    checked_files = verify_path_hygiene_and_legacy_coexistence(spec_dir)
    canon = load_json(spec_dir / "wen4_canon_05.json", check_no_bitgolf=True)
    grammar = load_json(spec_dir / "wen4_grammar_v1.json", check_no_bitgolf=True)
    kangxi = load_json(spec_dir / "kangxi_214_operators.json", check_no_bitgolf=True)

    verify_kernel_and_full_delta_contracts(repo_root, canon)
    canon_sets = verify_canon_05(canon)
    verify_grammar_v1(grammar)
    verify_kangxi_79(kangxi, canon_sets)

    print(
        "[PASS] verify_wen4_spec.py | "
        f"canon={canon['canon_version']} (daoli-kernel-v2 / FullGlyphDelta lossless, 0 bitmask compression) | "
        f"L0={len(canon_sets['l0'])} L0+={len(canon_sets['l0_plus'])} syntax_combinators=6 yu=DECL-09 | "
        f"grammar={grammar['grammar_version']} (9+4 forms, 5 idioms, 9-lvl prec) | "
        "kangxi=214 radicals / 79 glyphs (readonly_ui_lens_only=true, 0 collisions, 運=辶+軍 verified) | "
        f"spec_files_clean={checked_files} (0 host paths, 0 collisions, 0 byte/LOC ceilings)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SpecVerificationError as exc:
        print(f"[FAIL] verify_wen4_spec.py: {exc}", file=sys.stderr)
        sys.exit(1)
