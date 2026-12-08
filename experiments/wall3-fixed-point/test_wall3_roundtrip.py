#!/usr/bin/env python3
"""Black-box acceptance, Padoa, Task-A, round-trip & tamper suite for M2 (`W3F1`).

Pure Python stdlib, `-B -O`-safe (zero bare `assert` statements).
Validates `experiments/wall3-fixed-point/wall3_glyph_algebra.json` and
`experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md` against `wall3_census.json`,
`SPEC.md` §3, `AGENTS.md` Rule 2, `CP1` `FiberContextDisjoint`, and `daoli-kernel`
frozen 7-constructor / 8-slot ABI.
"""
from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import re
import sys
import unittest
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
CENSUS_PATH = HERE / "wall3_census.json"
ALGEBRA_JSON_PATH = HERE / "wall3_glyph_algebra.json"
ALGEBRA_DOC_PATH = HERE / "WALL3-GLYPH-ALGEBRA.md"
GLYPH_DAG_PATH = REPO_ROOT / "theories/becoming/results/data/daoli-glyph-dag.json"

FROZEN_KERNEL_TERM_CTORS = frozenset({"Sort", "Var", "Const", "Pi", "Lam", "App", "Let"})
FROZEN_KERNEL_ROLE_SLOTS = frozenset(
    {"Any", "Premise", "Witness", "Domain", "Value", "Proof", "Motive", "Elim"}
)
FROZEN_KERNEL_STRATA = frozenset({"S1", "S2", "S3", "U"})

REQUIRED_K_FAMILIES = ("K_1", "K_2", "K_3", "K_4", "K_5")
SEPARATED_K6_GATES = ("K_6a", "K_6b", "K_6c")

REQUIRED_NONCOMM_COMPOUNDS = (
    ("蜂蜜", "蜜蜂"),
    ("爱情[S1]", "友情[S1]"),
    ("有情", "无情"),
    ("假如", "如果"),
)
REQUIRED_PROBE_COMPOUNDS = (
    "蜂蜜",
    "蜜蜂",
    "爱情",
    "友情",
    "有情",
    "无情",
    "假如",
    "如果",
    "如何",
    "生生",
    "界盲",
    "储耗",
)
REQUIRED_WALL3_COVERED_MODULES = (
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.PredicateIteration",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.FiniteCounting",
    "DaoliGrammar.Syntax",
    "DaoliGrammar.FormalChinese.Syntax",
    "StructuralBasis.MinimalGenerators",
    "BoundaryCalculusCore",
    "CompilerTarget",
    "DaoliUCIC.Syntax",
    "DaoliL2",
    "CharacterPolymorphism.Core",
)

HIJACKED_GLYPHS_9: dict[str, str] = {
    "退": "退相",
    "聚": "鞅聚",
    "破": "扰破",
    "显": "共显",
    "隐": "界隐",
    "实": "有限实",
    "源": "外源",
    "开": "补开",
    "易": "对易",
}

CP1_CONFLICT_GLYPHS = ("用", "读", "引", "假")
VALID_SK1_ROLES = frozenset({"invariant", "projection", "construction", "orientation"})
LEGACY_C_PREFIXES = tuple(f"C{i}" for i in range(1, 9))


def _collect_compiled_compounds(algebra: dict[str, Any]) -> dict[str, str]:
    """Extract compiled compound expression map from M2 `c1_to_c8_compilation`."""
    out: dict[str, str] = {}
    ca = algebra.get("compositional_algebra") or {}
    for row in ca.get("c1_to_c8_compilation") or []:
        if isinstance(row, dict) and isinstance(row.get("compiled_algebra"), dict):
            for k, v in row["compiled_algebra"].items():
                out[str(k)] = str(v)
    return out


def _iter_role_values(obj: Any) -> list[str]:
    found: list[str] = []
    if isinstance(obj, dict):
        if "role" in obj and isinstance(obj["role"], str):
            found.append(obj["role"])
        for v in obj.values():
            found.extend(_iter_role_values(v))
    elif isinstance(obj, list):
        for v in obj:
            found.extend(_iter_role_values(v))
    return found


def _is_cjk(ch: str) -> bool:
    return len(ch) == 1 and 0x4E00 <= ord(ch) <= 0x9FFF


def _cjk_chars(text: str) -> set[str]:
    return {ch for ch in text if _is_cjk(ch)}


def _load_closed_target_vocab(algebra: dict[str, Any]) -> set[str]:
    """Build closed target CJK vocab from daoli-glyph-dag.json plus M2 Defect 01/02/09 promotions."""
    vocab: set[str] = set()
    if GLYPH_DAG_PATH.is_file():
        dag = json.loads(GLYPH_DAG_PATH.read_text(encoding="utf-8"))
        sub = dag.get("lexical_substrate") or {}
        for v in sub.values():
            if isinstance(v, str):
                vocab |= _cjk_chars(v)
        for row in dag.get("roots") or []:
            if isinstance(row, dict) and isinstance(row.get("char"), str):
                vocab.add(row["char"])
        for row in dag.get("derived") or []:
            if isinstance(row, dict) and isinstance(row.get("char"), str):
                vocab.add(row["char"])
    vocab.discard("当")
    vocab.update({"即", "今", "应"})
    ta = algebra.get("task_a_10_defects_resolution") or {}
    d2 = ta.get("defect_02_tier_b_ghost_roster") or {}
    for row in d2.get("tier_b0_promotions") or []:
        if isinstance(row, dict) and isinstance(row.get("char"), str):
            vocab.add(row["char"])
    for row in d2.get("missing_b1_and_non_cwm_promotions") or []:
        if isinstance(row, dict) and isinstance(row.get("char"), str):
            vocab.add(row["char"])
    basis = algebra.get("minimal_primitive_glyph_basis") or {}
    tl = basis.get("tier_lattice") or {}
    vocab |= _cjk_chars((tl.get("tier_b0_irreducible") or {}).get("chars", ""))
    vocab |= _cjk_chars((tl.get("tier_b1_unique") or {}).get("chars", ""))
    tc_obj = tl.get("tier_c_domain_axiom_roots") or {}
    for k, vals in tc_obj.items():
        if isinstance(vals, list):
            for ch in vals:
                if isinstance(ch, str):
                    vocab |= _cjk_chars(ch)
    for extra in (algebra.get("basis_summary") or {}).get("closed_vocab_additions") or []:
        if isinstance(extra, str):
            vocab |= _cjk_chars(extra)
    return vocab


def validate_algebra_contract(
    algebra: dict[str, Any],
    census: dict[str, Any],
    algebra_doc_text: str | None = None,
) -> list[str]:
    """Black-box validator for M2 `wall3_glyph_algebra.json`."""
    errors: list[str] = []
    if not isinstance(algebra, dict):
        return ["wall3_glyph_algebra.json root must be a JSON object"]

    if not algebra.get("schema_version"):
        errors.append("missing schema_version")

    raw_blob = json.dumps(algebra, ensure_ascii=False)
    if "HarmonyAesthetics" in raw_blob or "harmony-aesthetics-lab" in raw_blob:
        errors.append("HarmonyAesthetics cross-session leakage in algebra")

    # 0. Invariant 1 (Gemini 4 Neon): Stratum lattice strictly uses S1 <= S2 <= S3 + isolated U (never S3 <= U).
    bad_stratum_re = re.compile(r"S1\s*(?:<=|≤|<)\s*S2\s*(?:<=|≤|<)\s*S3\s*(?:<=|≤|<)\s*U|S3\s*(?:<=|≤|<)\s*U")
    if bad_stratum_re.search(raw_blob):
        errors.append("Stratum lattice violation: JSON contains invalid ordering S3 <= U / S1 <= S2 <= S3 <= U; U must be strictly isolated")
    if algebra_doc_text and bad_stratum_re.search(algebra_doc_text):
        errors.append("Stratum lattice violation: WALL3-GLYPH-ALGEBRA.md contains invalid ordering S3 <= U")

    # 1. Orthogonal K_1..K_5 + separated K_6a/K_6b/K_6c (never pre-bundled K_6) & no active C1-C8 exception tables.
    ca = algebra.get("compositional_algebra")
    if not isinstance(ca, dict):
        errors.append("missing compositional_algebra section")
        return errors

    generators = ca.get("generators")
    if not isinstance(generators, list) or not generators:
        errors.append("missing non-empty compositional_algebra.generators list")
        return errors

    gen_by_id: dict[str, dict[str, Any]] = {}
    for g in generators:
        if isinstance(g, dict) and isinstance(g.get("id"), str):
            gen_by_id[g["id"]] = g

    for kfam in REQUIRED_K_FAMILIES:
        if kfam not in gen_by_id:
            errors.append(f"missing orthogonal generator family {kfam}")
    for k6 in SEPARATED_K6_GATES:
        if k6 not in gen_by_id:
            errors.append(f"missing separated boundary gate {k6}")
    if "K_6" in gen_by_id or "K6" in gen_by_id:
        errors.append("K_6 must NOT be bundled into a single generator; keep K_6a/K_6b/K_6c separated")

    if isinstance(algebra.get("ad_hoc_c1_c8_table"), dict) or isinstance(algebra.get("c1_c8_exceptions"), list):
        errors.append("ad-hoc C1-C8 exception table must not exist")

    # 2. Padoa independence per generator (including K_6a/K_6b/K_6c individually) & MinGen11.
    padoa_matrix = ca.get("padoa_matrix")
    if not isinstance(padoa_matrix, dict):
        errors.append("missing compositional_algebra.padoa_matrix")
    else:
        if padoa_matrix.get("separately_tested_boundary_gates") is not True:
            errors.append("padoa_matrix.separately_tested_boundary_gates must be true")
        if padoa_matrix.get("beth_definable_among_8") != []:
            errors.append(f"unexpected Beth-definable generators: {padoa_matrix.get('beth_definable_among_8')}")
        tested_set = set(padoa_matrix.get("tested_set") or [])
        expected_set = set(REQUIRED_K_FAMILIES) | set(SEPARATED_K6_GATES)
        if tested_set != expected_set:
            errors.append(f"padoa_matrix.tested_set mismatch: {sorted(tested_set)} != {sorted(expected_set)}")
        pairwise = padoa_matrix.get("pairwise_independence_status") or {}
        for gid in expected_set:
            g = gen_by_id.get(gid)
            if not g:
                continue
            sep = g.get("two_model_separation")
            if not isinstance(sep, dict) or not sep.get("model_1") or not sep.get("model_2"):
                errors.append(f"generator {gid}: missing two_model_separation model_1/model_2")
            pinfo = pairwise.get(gid)
            if not isinstance(pinfo, dict) or set(pinfo.get("independent_of") or []) != (expected_set - {gid}):
                errors.append(f"padoa_matrix.pairwise_independence_status incomplete for {gid}")

        # Invariant 4 (Gemini 4 Neon): K_6a/K_6b/K_6c predicative Padoa signature (no Type-in-Type / Prop->Type).
        padoa_blob = json.dumps(padoa_matrix, ensure_ascii=False)
        for k6 in SEPARATED_K6_GATES:
            g6 = gen_by_id.get(k6) or {}
            sig_blob = json.dumps(g6, ensure_ascii=False)
            if "Type : Type" in sig_blob or "Sort u → Sort u" in sig_blob or "Sort u -> Sort u" in sig_blob:
                errors.append(f"{k6}: impredicative/unsound universe signature detected")
            padoa_sig = g6.get("padoa_signature") or g6.get("predicative_signature") or padoa_matrix.get("predicative_padoa_schema")
            if padoa_sig is not None and not padoa_sig:
                errors.append(f"{k6}: empty predicative Padoa signature")
        if "predicative_padoa_schema" in padoa_matrix and not padoa_matrix.get("predicative_padoa_schema"):
            errors.append("padoa_matrix.predicative_padoa_schema must be non-empty when declared")
        _ = padoa_blob

    # 3. 100% Wall 3 coverage linkage against wall3_census.json.
    cov = algebra.get("wall3_coverage") or algebra.get("census_coverage")
    if not isinstance(cov, dict):
        errors.append(
            "missing machine-checkable wall3_coverage / census_coverage ledger tying 100% of wall3_census.json modules/constructors to the algebra"
        )
    else:
        pct = cov.get("coverage_pct")
        if pct not in (100, 100.0):
            errors.append(f"Wall 3 coverage must be 100%, got {pct!r}")
        expected_mods = census.get("totals", {}).get("wall3_internal_modules")
        cov_mods = cov.get("wall3_internal_modules")
        if expected_mods is not None and cov_mods != expected_mods:
            errors.append(f"wall3_coverage.wall3_internal_modules mismatch ({cov_mods} != {expected_mods})")
    for mod in REQUIRED_WALL3_COVERED_MODULES:
        if mod not in raw_blob:
            errors.append(f"Wall 3 module {mod} not covered anywhere in wall3_glyph_algebra.json")

    # 4. Non-commutativity (AB != BA), canonical compounds & Rule 2 idiom_drift.
    compiled = _collect_compiled_compounds(algebra)
    for a, b in REQUIRED_NONCOMM_COMPOUNDS:
        if a not in compiled or b not in compiled:
            errors.append(f"missing non-commutative pair ({a!r}, {b!r}) in c1_to_c8_compilation")
        elif compiled[a] == compiled[b]:
            errors.append(f"non-commutativity violated: {a!r} == {b!r} ({compiled[a]!r})")

    for word in REQUIRED_PROBE_COMPOUNDS:
        if word not in raw_blob:
            errors.append(f"missing required canonical compound {word!r}")

    idiom_drift = ca.get("idiom_drift")
    if not isinstance(idiom_drift, dict) or not idiom_drift.get("canonical_examples"):
        errors.append("missing Rule 2 compositional_algebra.idiom_drift.canonical_examples")

    # 5. MinGen11, OpenSlots, BoundaryCalculus 6x12, Tier Lattice & Rule 2 unmapped_yet.
    basis = algebra.get("minimal_primitive_glyph_basis")
    if not isinstance(basis, dict):
        errors.append("missing minimal_primitive_glyph_basis")
    else:
        open_slots = basis.get("open_slots") or []
        summary_open = (algebra.get("basis_summary") or {}).get("open_slots_count")
        if len(open_slots) != 2 or summary_open != 2 or summary_open != len(open_slots):
            errors.append(
                f"open_slots_count ({summary_open!r}) and len(open_slots) ({len(open_slots)}) must both equal 2"
            )
        mg11 = basis.get("min_gen_11") or []
        if len(mg11) != 11:
            errors.append(f"expected 11 MinGen11 primitives, got {len(mg11)}")
        for item in mg11:
            if not item.get("lean_padoa_thm"):
                errors.append(f"MinGen11 {item.get('glyph')} missing lean_padoa_thm")
        tier_lat = basis.get("tier_lattice") or {}
        b0_chars = set((tier_lat.get("tier_b0_irreducible") or {}).get("chars", ""))
        b1_chars_raw = (tier_lat.get("tier_b1_unique") or {}).get("chars", "")
        b1_chars = set(b1_chars_raw)
        if len(b1_chars_raw) != 41 or len(b1_chars) != 41 or b1_chars_raw.count("动") != 1:
            errors.append(f"tier_b1_unique must have 41 unique chars (1 '动'), got len={len(b1_chars_raw)} uniq={len(b1_chars)}")
        tc_obj = tier_lat.get("tier_c_domain_axiom_roots") or {}
        tier_c_chars: set[str] = set()
        for vals in tc_obj.values():
            if isinstance(vals, list):
                for ch in vals:
                    if isinstance(ch, str):
                        tier_c_chars |= _cjk_chars(ch)
        unmapped_pol = tier_lat.get("unmapped_yet_policy") or {}
        if "如" not in (unmapped_pol.get("preserved_glyphs") or []):
            errors.append("Rule 2 violation: '如' missing from unmapped_yet_policy.preserved_glyphs")
    if not isinstance(basis, dict):
        b0_chars = set()
        b1_chars = set()
        tier_c_chars = set()

    if "如" not in ((algebra.get("basis_summary") or {}).get("unmapped_yet_preserved") or []):
        errors.append("Rule 2 violation: '如' missing from basis_summary.unmapped_yet_preserved")

    # 6. All 10 Task A X-ray invariants.
    ta = algebra.get("task_a_10_defects_resolution")
    if not isinstance(ta, dict):
        errors.append("missing task_a_10_defects_resolution")
    else:
        # #1 Unsplit 当 removed from structural_relators (formerly pure_grammar) & split into 即/今/应
        d1 = ta.get("defect_01_unsplit_dang") or {}
        actions = d1.get("actions") or []
        pg_after = next(
            (
                a.get("after", "")
                for a in actions
                if a.get("target") in ("lexical_substrate.structural_relators", "lexical_substrate.pure_grammar")
            ),
            "",
        )
        if not pg_after or "当" in pg_after:
            errors.append("Task A #1 violation: defect_01 structural_relators.after missing or still contains '当'")
        d1_blob = json.dumps(d1, ensure_ascii=False)
        for rep in ("即", "今", "应"):
            if rep not in d1_blob:
                errors.append(f"Task A #1 violation: 当 three-way split missing {rep!r}")

        # #2 Tier B0/B1 promotions & 动 dedup + acyclicity/OOV check
        d2 = ta.get("defect_02_tier_b_ghost_roster") or {}
        b1_dedup = d2.get("b1_deduplication") or {}
        after_s = b1_dedup.get("after_string", "")
        if len(after_s) != 41 or len(set(after_s)) != 41 or after_s.count("动") != 1:
            errors.append("Task A #2 violation: defect_02 b1_deduplication.after_string not 41 unique chars")

        closed_vocab = _load_closed_target_vocab(algebra)
        for row in d2.get("tier_b0_promotions") or []:
            ch = str(row.get("char", ""))
            df = str(row.get("def_expr", ""))
            if not df or df.startswith("substrate"):
                continue
            if ch and ch in df:
                errors.append(f"Defect 02 Tier B0 self-cycle: {ch!r} in {df!r}")
            b1_hits = sorted(_cjk_chars(df) & b1_chars)
            if b1_hits:
                errors.append(f"Defect 02 Tier B0->B1 upward leak on {ch!r}: {b1_hits} in {df!r}")
            c_hits = sorted(_cjk_chars(df) & tier_c_chars)
            if c_hits:
                errors.append(f"Defect 02 Tier B0->C upward leak on {ch!r}: {c_hits} in {df!r}")
            oov = sorted(_cjk_chars(df) - closed_vocab)
            if oov:
                errors.append(f"Defect 02 Tier B0 OOV chars on {ch!r}: {oov} in {df!r}")

        for row in d2.get("missing_b1_and_non_cwm_promotions") or []:
            ch = str(row.get("char", ""))
            df = str(row.get("def_expr", ""))
            tloc = str(row.get("target_location", ""))
            if ch and ch in df:
                errors.append(f"Defect 02 Tier B1 self-cycle: {ch!r} in {df!r}")
            if ch in b1_chars or "Tier B1" in tloc:
                if "Tier C" not in tloc:
                    c_hits = sorted(_cjk_chars(df) & tier_c_chars)
                    if c_hits:
                        errors.append(f"Defect 02 Tier B1->C upward leak on {ch!r}: {c_hits} in {df!r}")
            oov = sorted(_cjk_chars(df) - closed_vocab)
            if oov:
                errors.append(f"Defect 02 Tier B1 OOV chars on {ch!r}: {oov} in {df!r}")

        # #3 9 hijacked glyphs freed to canonical aliases + acyclicity/OOV check
        d3 = ta.get("defect_03_domain_hijack_liberation") or {}
        d3_entries = [e for e in (d3.get("entries") or []) if isinstance(e, dict)]
        d3_map = {e.get("bare_glyph"): e.get("domain_alias") for e in d3_entries}
        for orig, alias in HIJACKED_GLYPHS_9.items():
            if d3_map.get(orig) != alias:
                errors.append(f"Task A #3 violation: hijacked glyph {orig}->{d3_map.get(orig)!r} != {alias!r}")
        for entry in d3_entries:
            ch = str(entry.get("bare_glyph", ""))
            bdef = str(entry.get("freed_tier_b_def", ""))
            if ch and ch in bdef:
                errors.append(f"Defect 03 freed Tier B self-cycle: {ch!r} in {bdef!r}")
            c_hits = sorted(_cjk_chars(bdef) & tier_c_chars)
            if c_hits:
                errors.append(f"Defect 03 Tier B->C upward leak on {ch!r}: {c_hits} in {bdef!r}")
            oov = sorted(_cjk_chars(bdef) - closed_vocab)
            if oov:
                errors.append(f"Defect 03 freed Tier B OOV chars on {ch!r}: {oov} in {bdef!r}")
            ddef = str(entry.get("domain_def", ""))
            if ddef:
                oov_d = sorted(_cjk_chars(ddef) - closed_vocab)
                if oov_d:
                    errors.append(f"Defect 03 domain_def OOV chars on {entry.get('domain_alias')!r}: {oov_d} in {ddef!r}")

        # #4 Acyclic tier fixes & 34 更 splits + self-cycle/OOV check
        d4 = ta.get("defect_04_upward_leaks_and_geng_split") or {}
        for row in d4.get("tier_b_to_c_leak_fixes") or []:
            if not isinstance(row, dict):
                continue
            ch = str(row.get("char", ""))
            adf = row.get("after_def_expr")
            if isinstance(adf, str) and adf:
                if ch and ch in adf:
                    errors.append(f"Defect 04 self-cycle on {ch!r} in {adf!r}")
                c_hits = sorted(_cjk_chars(adf) & tier_c_chars)
                if c_hits:
                    errors.append(f"Defect 04 Tier B->C upward leak on {ch!r}: {c_hits} in {adf!r}")
                oov = sorted(_cjk_chars(adf) - closed_vocab)
                if oov:
                    errors.append(f"Defect 04 OOV chars on {ch!r}: {oov} in {adf!r}")
        geng_splits = d4.get("geng_34_way_split") or []
        if len(geng_splits) != 34:
            errors.append(f"Task A #4 violation: expected 34 更 splits, got {len(geng_splits)}")
        for row in geng_splits:
            if not isinstance(row, dict):
                continue
            ch = str(row.get("char", ""))
            adf = str(row.get("after", ""))
            if ch and ch in adf:
                errors.append(f"Defect 04 geng_split self-cycle on {ch!r} in {adf!r}")
            oov = sorted(_cjk_chars(adf) - closed_vocab)
            if oov:
                errors.append(f"Defect 04 geng_split OOV chars on {ch!r}: {oov} in {adf!r}")

        # #5 否则 closed-vocab
        d5 = ta.get("defect_05_fouze_closed_vocab") or {}
        if d5.get("after_target") != "不+然+则" or "否" in (d5.get("closed_vocab_verified") or []):
            errors.append("Task A #5 violation: 否则 must reduce to 不+然+则 inside closed vocab")

        # #6 SK1 role='invariant' (zero legacy 'map' outside historical 'before' documentation)
        d6 = ta.get("defect_06_sk1_role_invariant") or {}
        if "invariant" not in (d6.get("valid_roles_after") or []) or "map" in (d6.get("valid_roles_after") or []):
            errors.append("Task A #6 violation: valid_roles_after must replace 'map' with 'invariant'")
        # Check live specification sections do not assign role='map'
        for live_sec_key in ("compositional_algebra", "minimal_primitive_glyph_basis", "role_stratum_taint_and_roundtrip"):
            if "map" in _iter_role_values(algebra.get(live_sec_key)):
                errors.append(f"Task A #6 violation: legacy role='map' found in {live_sec_key}")

        # #7 FW2 16 slots / 17 glyphs
        d7 = ta.get("defect_07_fw2_slot_count") or {}
        if d7.get("logical_slot_count") != 16 or d7.get("guarded_glyph_count") != 17:
            errors.append("Task A #7 violation: FW2 slot/glyph count must be 16 slots / 17 glyphs")

        # #8 CP1 FiberContextDisjoint across 用/读/引/假
        d8 = ta.get("defect_08_cp1_fiber_table") or {}
        cp1_entries = {e.get("glyph"): e.get("fibers", []) for e in (d8.get("cp1_fiber_table") or []) if isinstance(e, dict)}
        for ch in CP1_CONFLICT_GLYPHS:
            if ch not in cp1_entries or len(cp1_entries[ch]) < 2:
                errors.append(f"Task A #8 violation: CP1 glyph {ch!r} missing multi-fiber disambiguation")
        for ch, fibers in cp1_entries.items():
            seen_fibers: set[str] = set()
            for fobj in fibers:
                fname = str(fobj.get("fiber", ""))
                if fname in seen_fibers:
                    errors.append(f"Task A #8 violation: duplicate fiber {fname!r} for glyph {ch!r}")
                seen_fibers.add(fname)

        # #9 189 slots, 42 pointers, 18 wen heads
        d9 = ta.get("defect_09_189_slot_matrix_and_wen_heads") or {}
        if (d9.get("slot_accounting") or {}).get("total_189_slots") != 189:
            errors.append("Task A #9 violation: total_189_slots != 189")
        ptrs = d9.get("cross_layer_pointers") or {}
        if len(ptrs.get("root_pointers_8") or []) != 8 or len(ptrs.get("der_pointers_34") or []) != 34:
            errors.append("Task A #9 violation: cross_layer_pointers must be 8 + 34")
        if len(d9.get("unified_wen_syntactic_heads_18") or []) != 18:
            errors.append("Task A #9 violation: unified_wen_syntactic_heads_18 must have 18 heads")

        # #10 compounds schema v3 & Check 15 transition
        d10 = ta.get("defect_10_compounds_schema_and_check15") or {}
        ctors = set((d10.get("compounds_schema_v3") or {}).get("allowed_algebra_ctors") or [])
        if len(ctors) < 8 or "TIER_B_PROMOTED" not in ((d10.get("check15_status_transition") or {}).get("valid_wisdom_status_v30") or []):
            errors.append("Task A #10 violation: compounds_schema_v3 or TIER_B_PROMOTED missing")

    # 7. RoleSlot / Stratum / Taint / UCIC symbol table & 4-surface lossless bidirectional round-trip.
    rst = algebra.get("role_stratum_taint_and_roundtrip")
    if not isinstance(rst, dict):
        errors.append("missing role_stratum_taint_and_roundtrip")
        return errors

    rsu = rst.get("role_slot_unification") or {}
    if set(rsu.get("frozen_kernel_8") or []) != FROZEN_KERNEL_ROLE_SLOTS:
        errors.append("role_slot_unification.frozen_kernel_8 mismatch")
    p23 = rsu.get("project_zh23_to_cgg11") or {}
    p11 = rsu.get("project_cgg_to_kernel") or {}
    emb = rsu.get("embed_kernel_to_cgg") or {}
    if set(emb) != FROZEN_KERNEL_ROLE_SLOTS:
        errors.append("embed_kernel_to_cgg does not cover all 8 frozen RoleSlots")
    for kslot, cgg_slot in emb.items():
        if p11.get(cgg_slot) != kslot:
            errors.append(f"project_cgg_to_kernel(embed_kernel_to_cgg({kslot})) != {kslot}")
    for cgg_slot, kslot in p11.items():
        if kslot not in FROZEN_KERNEL_ROLE_SLOTS:
            errors.append(f"project_cgg_to_kernel maps {cgg_slot} to non-frozen slot {kslot!r}")
    retraction_note = str(rsu.get("lossless_roundtrip_invariant") or "")
    if "embed_kernel_to_cgg then project_cgg_to_kernel is NOT identity" in retraction_note:
        errors.append("RoleSlot retraction wording inverted: project ∘ embed IS id_8; embed ∘ project is NOT id_11")
    if not any(tok in retraction_note for tok in ("project ∘ embed = id", "project_cgg_to_kernel ∘ embed_kernel_to_cgg = id", "retraction")):
        errors.append("RoleSlot lossless_roundtrip_invariant must accurately state project ∘ embed = id_8 retraction direction")

    st = rst.get("stratum_and_taint") or {}
    if set(st.get("strata") or []) != FROZEN_KERNEL_STRATA:
        errors.append("stratum_and_taint.strata mismatch")
    taint_laws_blob = json.dumps(st.get("taint_lattice_laws") or [], ensure_ascii=False)
    if "U strictly isolated" not in taint_laws_blob and "join(U, non-U) = none" not in taint_laws_blob:
        errors.append("stratum_and_taint.taint_lattice_laws must explicitly isolate U (join(U, non-U) = none)")

    ucic_tbl = rst.get("ucic_combinator_symbol_table") or {}
    ucic_entries = ucic_tbl.get("entries") or []
    if not ucic_entries:
        errors.append("missing ucic_combinator_symbol_table.entries")

    rt_vecs = rst.get("roundtrip_vectors") or []
    if not rt_vecs:
        errors.append("missing role_stratum_taint_and_roundtrip.roundtrip_vectors")
    else:
        seen_zh: dict[str, str] = {}
        seen_ascii: dict[str, str] = {}
        seen_math: dict[str, str] = {}
        for vec in rt_vecs:
            vid = str(vec.get("id", "?"))
            for field in ("surface_zh", "surface_math", "surface_ascii", "algebra_ctor", "cgg_ctor"):
                if not vec.get(field):
                    errors.append(f"roundtrip vector {vid}: missing {field}")
            # Require explicit 4th Lean surface / UCIC lowering target for Lean <-> Glyph <-> Math <-> ASCII.
            if not (vec.get("surface_lean") or vec.get("lean_expr") or vec.get("lean")):
                errors.append(f"roundtrip vector {vid}: missing explicit 4th 'surface_lean'/'lean_expr' surface")
            if vec.get("expected_roundtrip_ok") is not True:
                errors.append(f"roundtrip vector {vid}: expected_roundtrip_ok != true")

            r23, r11, r8 = vec.get("role_slot_23"), vec.get("role_slot_11"), vec.get("role_slot_8")
            if p23.get(r23) != r11 or p11.get(r11) != r8 or r8 not in FROZEN_KERNEL_ROLE_SLOTS:
                errors.append(f"roundtrip vector {vid}: inconsistent RoleSlot projection ({r23}->{r11}->{r8})")

            stratum = vec.get("stratum")
            taint = vec.get("taint") or {}
            if stratum not in FROZEN_KERNEL_STRATA or taint.get("stratum") != stratum:
                errors.append(f"roundtrip vector {vid}: invalid/mismatched stratum {stratum!r}")
            if stratum == "S1" and taint.get("offers"):
                errors.append(f"FW2 violation on {vid}: S1 vector has non-empty offers")
            if stratum == "S3" and vec.get("lean_anchors"):
                errors.append(f"FW2 violation on {vid}: S3 vector has non-empty lean_anchors")

            # Invariant 2 (Gemini 4 Neon): RT-17 (如) uses unmapped_yet; RT-18 (东西) uses idiom_drift (never K_1..K_5).
            if vid == "RT-17" or vec.get("surface_zh") == "如":
                if vec.get("rule2_tag") != "unmapped_yet" or vec.get("algebra_ctor") in REQUIRED_K_FAMILIES:
                    errors.append(
                        f"{vid} ('如') must use unmapped_yet and NEVER masquerade as K_1..K_5 (got algebra_ctor={vec.get('algebra_ctor')!r})"
                    )
            if vid == "RT-18" or vec.get("surface_zh") == "东西":
                if vec.get("rule2_tag") != "idiom_drift" or vec.get("algebra_ctor") in REQUIRED_K_FAMILIES:
                    errors.append(
                        f"{vid} ('东西') must use idiom_drift and NEVER masquerade as K_1..K_5 (got algebra_ctor={vec.get('algebra_ctor')!r})"
                    )

            zh_s = str(vec.get("surface_zh", ""))
            math_s = str(vec.get("surface_math", ""))
            asc_s = str(vec.get("surface_ascii", ""))
            sig = f"{vec.get('algebra_ctor')}:{vec.get('cgg_ctor')}:{math_s}"
            if zh_s in seen_zh and seen_zh[zh_s] != sig:
                errors.append(f"roundtrip surface_zh collision on {zh_s!r}")
            seen_zh[zh_s] = sig
            if asc_s in seen_ascii and seen_ascii[asc_s] != sig:
                errors.append(f"roundtrip surface_ascii collision on {asc_s!r}")
            seen_ascii[asc_s] = sig
            if math_s in seen_math and seen_math[math_s] != zh_s:
                errors.append(f"roundtrip surface_math collision on {math_s!r}")
            seen_math[math_s] = zh_s

    return errors


class Wall3RoundTripAcceptanceTests(unittest.TestCase):
    def test_zero_bare_asserts_and_pure_stdlib(self) -> None:
        stdlib_names = getattr(sys, "stdlib_module_names", frozenset())
        src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(Path(__file__)))
        for node in ast.walk(tree):
            self.assertNotIsInstance(
                node,
                ast.Assert,
                f"Bare `assert` forbidden for -B -O safety at line {getattr(node, 'lineno', '?')}",
            )
            if stdlib_names:
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name.split(".")[0], stdlib_names)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    if top != "__future__":
                        self.assertIn(top, stdlib_names)

    def test_m2_deliverables_present_and_pass_contract(self) -> None:
        self.assertTrue(
            ALGEBRA_DOC_PATH.is_file(),
            f"M2 deliverable missing: {ALGEBRA_DOC_PATH.relative_to(REPO_ROOT)} has not landed yet",
        )
        self.assertTrue(
            ALGEBRA_JSON_PATH.is_file(),
            f"M2 deliverable missing: {ALGEBRA_JSON_PATH.relative_to(REPO_ROOT)} has not landed yet",
        )
        census = json.loads(CENSUS_PATH.read_text(encoding="utf-8"))
        algebra = json.loads(ALGEBRA_JSON_PATH.read_text(encoding="utf-8"))
        doc_text = ALGEBRA_DOC_PATH.read_text(encoding="utf-8")
        errors = validate_algebra_contract(algebra, census, doc_text)
        self.assertEqual(errors, [], f"M2 algebra contract errors: {errors}")

    def test_negative_tampers_rejected(self) -> None:
        self.assertTrue(
            ALGEBRA_JSON_PATH.is_file(),
            f"M2 deliverable missing: {ALGEBRA_JSON_PATH.relative_to(REPO_ROOT)} has not landed yet",
        )
        census = json.loads(CENSUS_PATH.read_text(encoding="utf-8"))
        algebra = json.loads(ALGEBRA_JSON_PATH.read_text(encoding="utf-8"))

        # 1. Bundling K_6a/K_6b/K_6c into K_6 must fail.
        bundled_k6 = copy.deepcopy(algebra)
        bundled_k6["compositional_algebra"]["generators"].append({"id": "K_6", "name": "Bundled"})
        self.assertTrue(
            any("K_6 must NOT be bundled" in e for e in validate_algebra_contract(bundled_k6, census)),
            "Bundled K_6 was not rejected",
        )

        # 2. Re-introducing legacy role='map' in live spec must fail SK1 check.
        bad_role = copy.deepcopy(algebra)
        bad_role["compositional_algebra"]["generators"][0]["role"] = "map"
        self.assertTrue(
            any("legacy role='map'" in e for e in validate_algebra_contract(bad_role, census)),
            "Legacy role='map' was not rejected",
        )

        # 3. Collapsing non-commutative AB != BA (蜂蜜 == 蜜蜂) must fail.
        comm_tamper = copy.deepcopy(algebra)
        c1_row = comm_tamper["compositional_algebra"]["c1_to_c8_compilation"][0]
        c1_row["compiled_algebra"]["蜜蜂"] = c1_row["compiled_algebra"]["蜂蜜"]
        self.assertTrue(
            any("non-commutativity violated" in e for e in validate_algebra_contract(comm_tamper, census)),
            "AB==BA collapse was not rejected",
        )

        # 4. Deleting Rule 2 '如' from unmapped_yet must fail.
        drop_ru = copy.deepcopy(algebra)
        drop_ru["basis_summary"]["unmapped_yet_preserved"] = []
        drop_ru["minimal_primitive_glyph_basis"]["tier_lattice"]["unmapped_yet_policy"]["preserved_glyphs"] = []
        self.assertTrue(
            any("Rule 2 violation" in e for e in validate_algebra_contract(drop_ru, census)),
            "Deleting unmapped_yet '如' was not rejected",
        )

        # 5. FW2 taint leak (S3 vector with non-empty lean_anchors or S1 with offers) must fail.
        fw2_leak = copy.deepcopy(algebra)
        s3_vec = next(v for v in fw2_leak["role_stratum_taint_and_roundtrip"]["roundtrip_vectors"] if v["stratum"] == "S3")
        s3_vec["lean_anchors"] = ["Becoming.Grammar.«际»"]
        self.assertTrue(
            any("FW2 violation" in e for e in validate_algebra_contract(fw2_leak, census)),
            "FW2 S3 lean_anchors leak was not rejected",
        )

        # 6. CP1 duplicate fiber on 用 must fail.
        cp1_leak = copy.deepcopy(algebra)
        yong_entry = cp1_leak["task_a_10_defects_resolution"]["defect_08_cp1_fiber_table"]["cp1_fiber_table"][0]
        yong_entry["fibers"].append({"fiber": "RegisterTag", "concept_id": "dup"})
        self.assertTrue(
            any("duplicate fiber" in e for e in validate_algebra_contract(cp1_leak, census)),
            "CP1 duplicate fiber tamper was not rejected",
        )

        # 7. Round-trip collision (two distinct vectors sharing identical surface_zh) must fail.
        rt_leak = copy.deepcopy(algebra)
        vecs = rt_leak["role_stratum_taint_and_roundtrip"]["roundtrip_vectors"]
        vecs[1]["surface_zh"] = vecs[0]["surface_zh"]
        self.assertTrue(
            any("surface_zh collision" in e for e in validate_algebra_contract(rt_leak, census)),
            "Round-trip surface_zh collision was not rejected",
        )

        # 8. Non-frozen daoli-kernel RoleSlot mapping must fail.
        abi_leak = copy.deepcopy(algebra)
        abi_leak["role_stratum_taint_and_roundtrip"]["role_slot_unification"]["project_cgg_to_kernel"]["subject"] = "InventedSlot9"
        self.assertTrue(
            any("non-frozen slot" in e for e in validate_algebra_contract(abi_leak, census)),
            "Non-frozen RoleSlot tamper was not rejected",
        )

        # 9. Stratum ordering S1 <= S2 <= S3 <= U must fail.
        stratum_leak = copy.deepcopy(algebra)
        stratum_leak["role_stratum_taint_and_roundtrip"]["stratum_and_taint"]["taint_lattice_laws"].append("S1 <= S2 <= S3 <= U")
        self.assertTrue(
            any("Stratum lattice violation" in e for e in validate_algebra_contract(stratum_leak, census)),
            "S3 <= U ordering tamper was not rejected",
        )

        # 10. RT-17 (如) or RT-18 (东西) masquerading as K_1..K_5 must fail.
        rule2_leak = copy.deepcopy(algebra)
        for v in rule2_leak["role_stratum_taint_and_roundtrip"]["roundtrip_vectors"]:
            if v.get("id") == "RT-17":
                v["algebra_ctor"] = "K_4"
            if v.get("id") == "RT-18":
                v["algebra_ctor"] = "K_1"
        r2_errs = validate_algebra_contract(rule2_leak, census)
        self.assertTrue(
            any("RT-17" in e and "unmapped_yet" in e for e in r2_errs)
            and any("RT-18" in e and "idiom_drift" in e for e in r2_errs),
            "RT-17/RT-18 masquerading as K_1..K_5 was not rejected",
        )

        # 11. Defect 02/03 self-cycle, Tier B0->C leak, and OOV char must fail.
        tier_leak = copy.deepcopy(algebra)
        tier_leak["task_a_10_defects_resolution"]["defect_02_tier_b_ghost_roster"]["tier_b0_promotions"][0]["def_expr"] = "化生锆"
        t_errs = validate_algebra_contract(tier_leak, census)
        self.assertTrue(
            any("self-cycle" in e for e in t_errs)
            and any("upward leak" in e for e in t_errs)
            and any("OOV chars" in e for e in t_errs),
            "Self-cycle / upward leak / OOV tamper was not rejected",
        )

        # 12. open_slots_count mismatch and inverted retraction wording must fail.
        open_leak = copy.deepcopy(algebra)
        open_leak["basis_summary"]["open_slots_count"] = 1
        open_leak["role_stratum_taint_and_roundtrip"]["role_slot_unification"]["lossless_roundtrip_invariant"] = (
            "embed_kernel_to_cgg then project_cgg_to_kernel is NOT identity"
        )
        o_errs = validate_algebra_contract(open_leak, census)
        self.assertTrue(
            any("open_slots_count" in e for e in o_errs)
            and any("retraction wording inverted" in e for e in o_errs),
            "open_slots_count / retraction tamper was not rejected",
        )


if __name__ == "__main__":
    unittest.main()
