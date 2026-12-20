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
EXPECTED_WAVE1_3 = ["先", "隔", "互饲"]
EXPECTED_WAVE2_5 = ["对易", "扰测", "换位", "序守", "溯复"]
EXPECTED_NEW_8_HEAD_GLYPHS = ["先", "隔", "饲", "易", "扰", "换", "序", "溯"]
EXPECTED_WALLS_5 = ["理", "验", "愿", "闻", "运"]
EXPECTED_VERDICTS_5 = ["定", "闭", "缺", "悖", "退"]
EXPECTED_NEW_9_GLYPHS = ["映", "述", "闭", "分", "混", "并", "极", "运", "循"]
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

    w1_entries = canon["causal_poset_and_feedback_ops"]
    w1_glyphs = [e["glyph"] for e in w1_entries]
    require(w1_glyphs == EXPECTED_WAVE1_3, f"Wave 1 causal poset/feedback mismatch: {w1_glyphs}")
    require(
        set(w1_glyphs).isdisjoint(l0_glyphs) and set(w1_glyphs).isdisjoint(l0p_glyphs),
        "Collision detected between Wave 1 ops and L0/L0+",
    )

    w2_entries = canon["l0_plus_plus_quantum_ops"]
    w2_glyphs = [e["glyph"] for e in w2_entries]
    require(w2_glyphs == EXPECTED_WAVE2_5, f"Wave 2 F6 quantum ops mismatch: {w2_glyphs}")
    require(
        set(w2_glyphs).isdisjoint(l0_glyphs)
        and set(w2_glyphs).isdisjoint(l0p_glyphs)
        and set(w2_glyphs).isdisjoint(w1_glyphs),
        "Collision detected between Wave 2 F6 ops and L0/L0+/Wave 1",
    )
    raoce_entry = next(e for e in w2_entries if e["glyph"] == "扰测")
    require(
        raoce_entry.get("mandatory_back_action_footprint") is True,
        "扰测 must enforce mandatory_back_action_footprint=true",
    )
    suf_entry = next(e for e in w2_entries if e["glyph"] == "溯复")
    require(
        suf_entry.get("guardrail_error") == "E-QUANTUM-NO-CLASSICAL-PINSKER",
        "溯复 must declare E-QUANTUM-NO-CLASSICAL-PINSKER guardrail",
    )

    l0c_entries = canon["l0_plus_calculus_atoms"]
    l0c_glyphs = [e["glyph"] for e in l0c_entries]
    require(
        l0c_glyphs == EXPECTED_L0_PLUS_CALC_5,
        f"L0+ calculus atoms mismatch: {l0c_glyphs}",
    )
    require("微" not in l0c_glyphs, "微 must remain reserved for 微子/微域")
    require(
        set(l0c_glyphs).isdisjoint(w1_glyphs) and set(l0c_glyphs).isdisjoint(w2_glyphs),
        "Collision detected between L0+ calculus atoms and Wave 1/Wave 2 ops",
    )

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
    require(
        "YuDualLedger" in canon["open_precondition_fiber_spec"].get("precond_node_kinds", []),
        "open_precondition_fiber_spec.precond_node_kinds must include YuDualLedger",
    )

    l1_ops = canon.get("l1_first_class_derived_operators", [])
    yu_entry = next((e for e in l1_ops if e.get("glyph") == "喻"), None)
    require(yu_entry is not None, "l1_first_class_derived_operators must register '喻'")
    require(
        yu_entry.get("layer") == 1
        and yu_entry.get("rank") == 2
        and yu_entry.get("deps") == ["映", "境", "覆", "分", "量"],
        f"L1 '喻' metadata mismatch: {yu_entry}",
    )
    require(
        yu_entry.get("boundary_enforcement", {}).get("error_code") == "E-YU-BEYOND-BOUND"
        and yu_entry.get("boundary_enforcement", {}).get("label") == "喻逾其界",
        "L1 '喻' must declare 喻逾其界 / E-YU-BEYOND-BOUND boundary enforcement",
    )
    require(
        yu_entry.get("dual_ledger", {}).get("preserved_glyph") == "契"
        and yu_entry.get("dual_ledger", {}).get("discarded_glyph") == "▼ 裂蕴",
        "L1 '喻' dual_ledger must specify 契 and ▼ 裂蕴",
    )

    comb_alg = canon.get("combinator_algebra_on_i_lin", {})
    comb_glyphs = [c.get("glyph") for c in comb_alg.get("combinators", [])]
    for req_comb in ("所", "者", "使", "以", "于", "其", "倒装"):
        require(req_comb in comb_glyphs, f"combinator_algebra_on_i_lin missing combinator {req_comb!r}")
    shi_comb = next(c for c in comb_alg["combinators"] if c["glyph"] == "使")
    require(shi_comb.get("paired_glyph") == "令", "Combinator '使' must pair with '令'")
    qi_comb = next(c for c in comb_alg["combinators"] if c["glyph"] == "其")
    require(
        qi_comb.get("paired_mechanism") == "ZeroEllipsis"
        and qi_comb.get("error_code_on_tie_or_missing") == "E-WEN4-PRONOUN-AMBIG",
        "Combinator '其' must pair with ZeroEllipsis and E-WEN4-PRONOUN-AMBIG",
    )

    comb_single_glyphs: set[str] = set()
    for c in comb_alg.get("combinators", []):
        g = c.get("glyph", "")
        if len(g) == 1:
            comb_single_glyphs.add(g)
        pg = c.get("paired_glyph", "")
        if len(pg) == 1:
            comb_single_glyphs.add(pg)
    l1_yu_glyphs = [e["glyph"] for e in l1_ops]
    retired = {r["token"] for r in canon["retired_legacy_tokens"]}
    require(retired == EXPECTED_RETIRED_6, f"Retired token set mismatch: {retired}")
    active_all = (
        set(l0_glyphs)
        | set(l0p_glyphs)
        | set(w1_glyphs)
        | set(w2_glyphs)
        | set(l0c_glyphs)
        | set(l1_yu_glyphs)
        | comb_single_glyphs
        | set(walls)
        | set(verdicts)
        | {e["glyph"] for e in canon["execution_sandbox_chronicle_ops"]}
    )
    require(
        set(l0c_glyphs).isdisjoint(set(l0_glyphs) | set(l0p_glyphs) | set(l1_yu_glyphs) | set(walls) | set(verdicts)),
        "Collision between L0+ calculus atoms and active canon sets",
    )
    require(
        set(l1_yu_glyphs).isdisjoint(set(l0_glyphs) | set(l0p_glyphs) | set(l0c_glyphs) | set(walls) | set(verdicts)),
        "Collision between L1 analogy ops and active canon sets",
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

    stage_ops = canon.get("cross_stage_meta_operators")
    require(
        isinstance(stage_ops, list)
        and any(
            op.get("glyph") == "开维"
            and op.get("head") == "立开维曰"
            and op.get("dao_anchor") == "Dao.Core.Kernel.Openness.OpenDimExtension"
            and op.get("l0_preserved_16") is True
            for op in stage_ops
        ),
        "cross_stage_meta_operators must register 开维 / 立开维曰 anchored to Dao.Core.Kernel.Openness.OpenDimExtension",
    )

    return {
        "l0": set(l0_glyphs),
        "l0_plus": set(l0p_glyphs),
        "l0_plus_calc": set(l0c_glyphs),
        "wave1": set(w1_glyphs),
        "wave2": set(w2_glyphs),
        "combinators": comb_single_glyphs,
        "l1_yu": set(l1_yu_glyphs),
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
        len(grammar["top_level_forms"]) == 8,
        f"Expected 8 primary top-level forms, got {len(grammar['top_level_forms'])}",
    )
    heads = [f["head"] for f in grammar["top_level_forms"]]
    require(
        heads == [
            "立通域曰", "立定域曰", "立型曰", "立映曰",
            "立定曰", "立律曰", "归图曰", "立运曰",
        ],
        f"Unexpected top-level heads: {heads}",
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
        and pron["on_zero_or_multiple_candidates"]["error_code"] == "E-WEN4-PRONOUN-AMBIG",
        "Pronoun binding rule mismatch",
    )

    univ = grammar["shared_universe_header_rule"]
    require(
        univ.get("deterministic_stateless_rule") is True
        and univ.get("zero_constraint_unification") is True,
        "Shared stateless universe header rule invariant mismatch",
    )

    stage_forms = grammar.get("cross_stage_meta_forms")
    require(
        isinstance(stage_forms, list)
        and any(f.get("head") == "立开维曰" and f.get("operator") == "开维" for f in stage_forms),
        "cross_stage_meta_forms must include 立开维曰 (开维)",
    )
    err_codes = set(grammar.get("mandatory_error_codes", []))
    for req_code in ("E-STAGE-OPEN-INVALID", "E-STAGE-NO-BLINDSPOT", "E-STAGE-GLUING-OBSTRUCTION"):
        require(req_code in err_codes, f"mandatory_error_codes missing Wave 4 code {req_code}")

    import_forms = grammar.get("module_import_forms")
    require(
        isinstance(import_forms, list)
        and len(import_forms) == 1
        and import_forms[0].get("head") == "引"
        and import_forms[0].get("shared_identically_by") == ["daoli-wen4-goal", "daoli-wen4-elab"],
        "module_import_forms must declare the single cross-file form 引, shared by goal and elab",
    )
    import_codes = import_forms[0].get("error_codes", [])
    require(
        import_codes
        == ["E-WEN4-IMPORT-NOT-FOUND", "E-WEN4-IMPORT-CYCLE", "E-WEN4-IMPORT-TAINT-LEAK"],
        f"module_import_forms error_codes mismatch: {import_codes}",
    )
    crates_dir = Path(__file__).resolve().parent.parent / "crates"
    loaders = [
        (crates_dir / crate / "src" / "module_loader.rs").read_text(encoding="utf-8")
        for crate in import_forms[0]["shared_identically_by"]
    ]
    require(loaders[0] == loaders[1], "module_loader.rs differs between daoli-wen4-goal and daoli-wen4-elab")
    for code in import_codes:
        require(code in err_codes, f"mandatory_error_codes missing import code {code}")
        require(f'"{code}"' in loaders[0], f"module_loader.rs does not define import code {code}")

    power = grammar.get("power_form")
    require(
        isinstance(power, dict)
        and power.get("exponent_carrier") == "自然数"
        and power.get("base_carriers") == ["自然数", "有理"]
        and power.get("non_nat_exponent_error") == "E-TYPE-MISMATCH"
        and power.get("shared_identically_by") == ["daoli-wen4-goal", "daoli-wen4-elab"],
        "power_form must declare a 自然数 exponent over 自然数/有理 bases, rejected otherwise with E-TYPE-MISMATCH",
    )
    for crate in power["shared_identically_by"]:
        dep_src = (crates_dir / crate / "src" / "dep_expr.rs").read_text(encoding="utf-8")
        require(
            f"pub fn {power['non_nat_exponent_check']}(" in dep_src,
            f"{crate}/src/dep_expr.rs lacks the power exponent check {power['non_nat_exponent_check']}",
        )
        require(
            "if let Some(exp_val) = find_nat_lit(exp_s).filter(|&k| k <= 16) {" not in dep_src,
            f"{crate}/src/dep_expr.rs still restricts 幂 to a literal exponent",
        )
    require(power["non_nat_exponent_error"] in err_codes, "mandatory_error_codes missing the power exponent code")
    decl05 = next(f for f in grammar["top_level_forms"] if f["id"] == "DECL-05")
    pred = decl05.get("predicate_rule", {})
    require(
        "（，属<型>）？" in decl05["pattern"]
        and pred.get("form") == "立定曰<名>，入<参表>，属命题，谓<命题>。"
        and all(c in pred.get("parameter_carriers", []) for c in ("自然数", "整数", "有理"))
        and pred.get("type_error_code") == "E-TYPE-MISMATCH",
        "DECL-05 must declare the result sort slot and the predicate rule over 自然数/整数/有理",
    )
    dep_exprs = [
        (crates_dir / crate / "src" / "dep_expr.rs").read_text(encoding="utf-8")
        for crate in ("daoli-wen4-goal", "daoli-wen4-elab")
    ]
    for src in dep_exprs:
        require(
            "pub fn applied_predicate" in src and "let is_pred = ret_ty == Term::prop()" in src,
            "dep_expr.rs of both crates must lower predicates and guard their application",
        )

    decl04 = next(f for f in grammar["top_level_forms"] if f["id"] == "DECL-04")
    require(
        decl04.get("yu_alias_head") == "立喻曰",
        "DECL-04 must declare yu_alias_head == '立喻曰'",
    )
    comb_forms = grammar.get("combinator_algebra_forms", [])
    require(len(comb_forms) >= 6, f"Expected >= 6 combinator_algebra_forms, got {len(comb_forms)}")
    comb_ops_str = " ".join(c.get("operator", "") for c in comb_forms)
    for tok in ("所", "者", "使", "令", "以", "于", "其", "零省略", "倒装"):
        require(tok in comb_ops_str, f"combinator_algebra_forms missing {tok!r}")

    yu_forms = grammar.get("yu_lax_functor_forms", [])
    yu_heads_str = " ".join(y.get("head", "") for y in yu_forms)
    require(
        "立喻曰" in yu_heads_str and "施喻" in yu_heads_str,
        "yu_lax_functor_forms must declare 立喻曰 and 施喻",
    )
    require(
        "E-YU-BEYOND-BOUND" in grammar.get("mandatory_error_codes", []),
        "mandatory_error_codes must include E-YU-BEYOND-BOUND",
    )


def verify_kangxi_91(kangxi: dict, canon_sets: dict[str, set[str]]) -> None:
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
    require(len(anatomy) == 91, f"Expected exact 91 glyph anatomies, got {len(anatomy)}")
    by_glyph = {e["glyph"]: e for e in anatomy}
    require(len(by_glyph) == 91, "Duplicate glyph in canon_05_anatomy")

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
        require(g in by_glyph, f"Missing newly required 05 glyph {g!r} in 91-glyph table")
    for g in EXPECTED_NEW_8_HEAD_GLYPHS:
        require(g in by_glyph, f"Missing Wave 1/2 head glyph {g!r} in 91-glyph table")
    require(
        by_glyph["隔"]["radical_id"] == 170 and "左阝" in by_glyph["隔"]["role_kind"],
        "隔 entry must record left radical #170 阜 (not right city #163)",
    )

    anatomy_l0 = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_l0"}
    require(anatomy_l0 == canon_sets["l0"], f"L0 sync mismatch: {anatomy_l0 ^ canon_sets['l0']}")

    anatomy_l0p = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_l0_plus"}
    require(
        anatomy_l0p == canon_sets["l0_plus"],
        f"L0+ sync mismatch: {anatomy_l0p ^ canon_sets['l0_plus']}",
    )

    anatomy_calc = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_l0_plus_calculus"}
    expected_calc_single = {g for g in canon_sets["l0_plus_calc"] if len(g) == 1}
    require(
        anatomy_calc == expected_calc_single,
        f"L0+ calculus single-glyph sync mismatch: {anatomy_calc ^ expected_calc_single}",
    )

    anatomy_comb = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_i_lin_combinator"}
    require(
        anatomy_comb == canon_sets["combinators"],
        f"I × 临 combinator sync mismatch: {anatomy_comb ^ canon_sets['combinators']}",
    )

    anatomy_yu = {g for g, e in by_glyph.items() if e["canon_05_status"] == "active_l1_yu_functor"}
    require(
        anatomy_yu == canon_sets["l1_yu"],
        f"L1 喻 functor sync mismatch: {anatomy_yu ^ canon_sets['l1_yu']}",
    )

    for v in canon_sets["verdicts"]:
        require(v in by_glyph, f"Verdict {v!r} missing from 91-glyph table")
    for w in canon_sets["walls"]:
        require(w in by_glyph, f"Wall {w!r} missing from 91-glyph table")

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
    dao_calc = by_glyph["导"]
    require(
        dao_calc["traditional_glyph"] == "導"
        and dao_calc["radical_id"] == 41
        and "巳" in dao_calc["role_kind"],
        "导 entry must specify traditional 導 = 寸(#41) + 道 and warn against simplified 巳",
    )
    require(
        by_glyph["者"]["etymological_radical_id"] == 106 and "白" in by_glyph["者"]["role_kind"],
        "者 entry must record etymological_radical_id=106 (白, not 日)",
    )
    require(
        by_glyph["其"]["etymological_radical_id"] == 118 and by_glyph["其"]["formation_kind"] == "假借约定",
        "其 entry must record etymological_radical_id=118 (竹/箕) and 假借约定",
    )
    require(
        by_glyph["于"]["formation_kind"] == "假借约定" and "WriteFootprint" in by_glyph["于"]["operator_meaning_05"],
        "于 entry must distinguish orthographic 假借约定 from CarrierAnchor WriteFootprint dynamics",
    )
    require(
        by_glyph["喻"]["radical_id"] == 30 and "俞" in by_glyph["喻"]["role_kind"],
        "喻 entry must specify 口(#30) + 俞",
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
    require(counts["canon_05_and_seed_glyphs"] == 91, "meta.counts.canon_05_and_seed_glyphs != 91")
    actual_formation = dict(Counter(e["formation_kind"] for e in anatomy))
    actual_status = dict(Counter(e["canon_05_status"] for e in anatomy))
    require(
        counts["canon_formation_counts"] == actual_formation,
        f"meta.counts.canon_formation_counts mismatch: {counts['canon_formation_counts']} != {actual_formation}",
    )
    require(
        counts["canon_05_status_counts"] == actual_status,
        f"meta.counts.canon_05_status_counts mismatch: {counts['canon_05_status_counts']} != {actual_status}",
    )


def verify_compound_dynamics_spec(repo_root: Path, spec_dir: Path) -> int:
    comp = load_json(spec_dir / "compound_dynamics_v1.json", check_no_bitgolf=True)
    require(comp.get("readonly_ui_lens_only") is True, "compound_dynamics_v1 must enforce readonly_ui_lens_only=true")
    require(comp.get("never_enters_kernel_or_solver") is True, "compound_dynamics_v1 must enforce never_enters_kernel_or_solver=true")
    ladder = comp.get("multiscale_ladder", [])
    mechs = comp.get("formation_mechanisms", [])
    axes = comp.get("order_asymmetry_axes", [])
    findings = comp.get("reverse_stress_test_findings", [])
    exemplars = comp.get("canonical_exemplars", [])
    counts = comp.get("counts", {})
    require(counts.get("multiscale_ladder") == len(ladder) == 4, f"compound multiscale_ladder count mismatch: {len(ladder)}")
    require(counts.get("formation_mechanisms") == len(mechs) == 8, f"compound formation_mechanisms count mismatch: {len(mechs)}")
    require(counts.get("order_asymmetry_axes") == len(axes) == 4, f"compound order_asymmetry_axes count mismatch: {len(axes)}")
    require(counts.get("reverse_stress_test_findings") == len(findings) == 5, f"compound findings count mismatch: {len(findings)}")
    require(counts.get("canonical_exemplars") == len(exemplars) == 38, f"compound canonical_exemplars count mismatch: {len(exemplars)}")

    serve_text = (repo_root / "wen" / "web" / "serve_local.mjs").read_text(encoding="utf-8")
    require("/spec/slot_fiber_atlas.json" in serve_text, "serve_local.mjs must expose read-only /spec/slot_fiber_atlas.json")
    require("/spec/compound_dynamics_v1.json" in serve_text, "serve_local.mjs must expose read-only /spec/compound_dynamics_v1.json")
    return len(exemplars)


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
    verify_kangxi_91(kangxi, canon_sets)
    compound_count = verify_compound_dynamics_spec(repo_root, spec_dir)

    print(
        "[PASS] verify_wen4_spec.py | "
        f"canon={canon['canon_version']} (daoli-kernel-v2 / FullGlyphDelta lossless, 0 bitmask compression) | "
        f"L0={len(canon_sets['l0'])} L0+={len(canon_sets['l0_plus'])} Calc(F7)={len(canon_sets['l0_plus_calc'])} "
        f"Wave1={len(canon_sets['wave1'])} Wave2(F6)={len(canon_sets['wave2'])} Comb={len(canon_sets['combinators'])} L1_yu={len(canon_sets['l1_yu'])} | "
        f"grammar={grammar['grammar_version']} (8+4 forms, 5 idioms, 9-lvl prec, combinators+立喻曰+施喻) | "
        "kangxi=214 radicals / 91 glyphs (readonly_ui_lens_only=true, SSOT bidirectional sync verified) | "
        f"compound={compound_count} exemplars (4 scales, readonly_ui_lens_only=true) | "
        f"spec_files_clean={checked_files} (0 host paths, 0 collisions, 0 byte/LOC ceilings)"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SpecVerificationError as exc:
        print(f"[FAIL] verify_wen4_spec.py: {exc}", file=sys.stderr)
        sys.exit(1)
