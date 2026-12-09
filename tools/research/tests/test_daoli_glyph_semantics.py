#!/usr/bin/env python3
"""Programmatic Bonfire semantic-drift linter & ratchet gate for `daoli-glyph-dag.json`.

Operationalizes `theories/becoming/review/BONFIRE-REVIEW-2026-12-06.md` and
`theories/becoming/review/BONFIRE-SEMANTIC-REMEDIATION-2026-12-08.md` in pure
stdlib `-B -O`-safe Python:
1. Cross-checks the 10 semantic-drift glyphs (`续/显/解/存/环/锥/异/亡/入/间`)
   plus §1.2 companions (`动/立/及`) and homonym `核` directly against live
   `.lean` declarations (never trusting `semantic_status` labels blindly).
2. Enforces substrate liberation and ratchets every residual use of the 8
   common-word hijacked characters (`间/中/实/随/共/未/先/后`) across `derived`
   and `classical_wisdom_map`, catching any *new* uncatalogued hijacking while
   allowing future cleanups that shrink the baseline sets.
3. Ratchets remaining Bonfire gaps (`name_checked_only <= 206`,
   `formal ∩ CWM <= 19`, `unused_in_derived <= 114`, `b0_irreducible` split,
   and `Grammar.lean` bridge symbols) so `make research-test` stays green on
   the known baseline while rejecting any regression or uncatalogued drift.
"""
from __future__ import annotations

import copy
import json
import re
import unittest
from pathlib import Path

from tools.research import daoli_glyph_dag as dgd

DATA_PATH = dgd.DATA_PATH
LEAN_BASE = dgd.LEAN_BASE

# --- Baseline inventories observed in daoli-glyph-dag.json v3.1.0 ---

LIBERATED_COMMON_WORDS: tuple[str, ...] = ("间", "中", "实", "随", "共", "未", "先", "后")

BASELINE_HEADROOM_GLYPHS: tuple[str, ...] = ("压", "借", "裕", "余", "探", "托")

# Residual occurrences of liberated common words in `derived[*].def_expr`.
# Ratchet allows shrinking (subset) as entries are rewritten, but rejects any new char.
BASELINE_DERIVED_SUBSTRATE_USES: dict[str, frozenset[str]] = {
    "间": frozenset({"窗", "效", "差", "纵", "滞", "隙", "叠", "媒"}),
    "中": frozenset({"复", "折", "决", "功", "和", "点", "媒"}),
    "实": frozenset({"盲", "廉", "情", "敌", "延", "点"}),
    "随": frozenset({"鞅", "穿", "跃", "模", "漂", "追", "信", "趋", "特", "损"}),
    "共": frozenset({"基", "孤", "横", "池", "私", "博", "裁", "演", "纠", "枢", "锐", "叠", "和", "点"}),
    "未": frozenset({"预", "持", "接", "溃", "新", "惑"}),
    "先": frozenset({
        "止", "返", "宽", "移", "窗", "记", "预", "缩", "扰", "破", "传", "倾", "均", "滞",
        "缓", "几", "察", "切", "持", "惯", "接", "演", "逆", "增", "减", "出", "新", "贯",
        "学", "筹", "挽", "退", "轮", "仍", "已", "常", "早", "晚", "更", "越", "定", "变",
    }),
    "后": frozenset({
        "窗", "测", "破", "险", "切", "接", "撤", "折", "演", "扶",
        "逆", "增", "减", "出", "贯", "学", "纠", "源", "仍", "晚",
    }),
}

BASELINE_CWM_SUBSTRATE_USES: dict[str, frozenset[str]] = {
    "间": frozenset({"辨", "平", "睦", "中", "妙"}),
    "中": frozenset({"理", "恒", "常", "觉", "醒", "忠", "和", "礼", "恭", "节", "庸", "艺", "乐", "物", "子"}),
    "实": frozenset({
        "器", "慧", "知", "识", "格", "鉴", "法", "诚", "厚", "誉", "权", "吝",
        "救", "举", "艺", "技", "拙", "废", "执", "迷", "瞒", "狭", "净", "物",
    }),
    "随": frozenset({
        "变", "恒", "循", "运", "观", "警", "亲", "法", "柔", "权",
        "熟", "废", "执", "谄", "僵", "空", "果", "玄", "物", "子",
    }),
    "共": frozenset({
        "忠", "喜", "和", "法", "让", "平", "良", "盟", "誉", "露",
        "取", "嗔", "奸", "乱", "祸", "争", "达",
    }),
    "未": frozenset({"知", "问", "谦", "俭", "慎", "忍", "朴", "断", "吝", "进", "躁", "无"}),
    "先": frozenset({
        "变", "化", "命", "灭", "循", "智", "觉", "悟", "观", "审", "识", "思", "考", "鉴",
        "警", "孝", "恩", "让", "宽", "誉", "谨", "勇", "虚", "敏", "谋", "断", "备", "防",
        "救", "发", "露", "进", "废", "痴", "执", "妄", "昏", "惰", "塞", "无", "玄", "脱", "达",
    }),
    "后": frozenset({"省", "谋", "吝", "怠", "塞", "果"}),
}

# Remediated narrow-sense residuals (must remain empty: 随->随流, 共->共衡)
BASELINE_UNALIASED_HIJACK_RESIDUALS: dict[str, tuple[str, str]] = {
    "鞅": ("随", "随流"),
    "孤": ("共", "共衡"),
    "锐": ("共", "共衡"),
    "跃": ("随", "随流"),
}

BASELINE_NAME_CHECKED_ONLY_MAX = 200
BASELINE_UNUSED_IN_DERIVED_MAX = 113
BASELINE_FORMAL_CWM_OVERLAP = frozenset({
    "正", "义",
    "宽", "容", "私", "信", "权", "和", "常", "化", "成", "定", "进", "虚", "取", "舍", "观", "变", "断",
})

# Lean ground-truth verification specs for the Bonfire §1.2 + §1.3 glyphs and §1.1 bridge.
LEAN_ANCHOR_PROOFS: list[tuple[str, str, str]] = [
    ("becoming/Becoming/Grammar.lean", "def «续»", "«合» R E"),
    ("becoming/Becoming/Grammar.lean", "def «有后»", "∃ y, «续» R E x y"),
    ("becoming/Becoming/Grammar.lean", "def «住»", "«有前» R E x ∧ «有后» R E x"),
    ("becoming/Becoming/Grammar.lean", "def «无环»", "¬ «及» R x x"),
    ("becoming/Becoming/Kernel/FiniteCounting.lean", "inductive Reach", "| one"),
    ("becoming/Becoming/Grammar.lean", "def «异»", "«续» R E x y ∧ ¬ F x y"),
    ("becoming/Becoming/Grammar.lean", "def «亡»", "¬ «有后» R E x"),
    ("becoming/Becoming/Grammar.lean", "abbrev «及»", "Reach R"),
    ("becoming/Becoming/Grammar.lean", "structure «类»", "Prop where"),
    ("becoming/Becoming/Grammar.lean", "def «一»", "fun _ _ => True"),
    ("becoming/Becoming/Grammar.lean", "def «生»", "¬ «有前» R E y"),
    ("becoming/Becoming/Grammar.lean", "def «生生»", "Prop :="),
    ("becoming/Becoming/Grammar.lean", "def «核»", "«有常» R S"),
    ("becoming/Becoming/GrammarLaws.lean", "def «入»", "«闭» R P"),
    ("becoming/Becoming/Kernel/Modal.lean", "theorem widening_pair_breaks_agree", "¬ AgreeWide u₁ u₂"),
    ("becoming/Becoming/Kernel/Modal.lean", "theorem fiberDecode_exact_iff", "fiberDecode q P"),
    ("becoming/Becoming/Kernel/Modal.lean", "def Gfp", "S → Prop"),
    ("quantum-operator-layer/QuantumOperatorLayer/QuantumCone.lean", "theorem quantum_classical_equiv_iff_subsingleton", "Subsingleton n"),
    ("structural-basis/StructuralBasis/ThreeTierBoundary.lean", "def tierB_li", "∃ x, P x"),
    ("becoming/Becoming/Optimum/Base.lean", "def Room", "Exceeds ds o'' o"),
    ("constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean", "def IsNonnegSupermartingale", "∑ o : Obs, (K h).w o * M (o :: h) ≤ M h"),
    ("constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean", "theorem anytime_ville_inequality", "treeProb K (crossed M (1 / α)) [] T ≤ α"),
    ("quantum-operator-layer/QuantumOperatorLayer/PureMarginalFactorization.lean", "theorem l3_no_faithful_qubit_pair_broadcasting", "thirdMixture zeroQubit plusState"),
    ("quantum-operator-layer/QuantumOperatorLayer/PureMarginalFactorization.lean", "theorem pure_broadcasting_eq_cloning", "prodDensity (DensityState.pure ψ hψ)"),
    ("quantum-operator-layer/QuantumOperatorLayer/PauliCompatibility.lean", "theorem unsharp_xz_joint_iff", "2 * η ^ 2 ≤ 1"),
    ("constructive-synthesis/ConstructiveSynthesis/StochasticDissipativity.lean", "theorem stochastic_sublevel_exit_bound", "treeProb K (crossed V c) [] T ≤ V [] / c"),
]

# Semantic-drift invariants for the 10 Bonfire §1.2/§1.3 glyphs + 3 companions (动, 立, 及).
SEMANTIC_REMEDIATION_RULES: dict[str, dict[str, object]] = {
    "续": {
        "required_anchors": ("«续»",),
        "must_contain_all": ("际", "合", "同", "界"),
        "forbidden_substrings": ("仍有后步",),
    },
    "显": {
        "required_anchors": ("widening_pair_breaks_agree",),
        "must_contain_all": ("闭界", "分"),
        "forbidden_anchors": ("ContextEq",),
        "forbidden_substrings": ("可分而各名",),
    },
    "解": {
        "required_anchors": ("fiberDecode", "fiberDecode_exact_iff"),
        "must_contain_all": ("同读", "界"),
        "forbidden_substrings": ("分其所同之态",),
    },
    "存": {
        "required_anchors": ("«住»",),
        "must_contain_all": ("既", "亦", "续"),
        "forbidden_substrings": ("仍不入亡",),
    },
    "环": {
        "required_anchors": ("«无环»",),
        "must_contain_all": ("及", "自态"),
        "forbidden_substrings": ("二以上步",),
    },
    "锥": {
        "required_anchors": ("quantum_classical_equiv_iff_subsingleton",),
        "must_contain_all": ("正", "闭", "一以下", "可分"),
        "forbidden_substrings": ("唯一可分",),
    },
    "异": {
        "required_anchors": ("«异»",),
        "must_contain_all": ("相续", "他界", "非同"),
        "forbidden_exact": ("非同",),
    },
    "亡": {
        "required_anchors": ("«亡»",),
        "must_contain_all": ("续", "无"),
        "forbidden_substrings": ("态入际后再无后步可至",),
    },
    "入": {
        "required_anchors": ("«入»", "«入当且仅当有不返»"),
        "must_contain_all": ("不返", "非静态集合属于"),
        "forbidden_substrings": ("落入、属于或步入某区域",),
    },
    "动": {
        "required_anchors": ("«有后»",),
        "must_contain_all": ("续", "至"),
        "forbidden_substrings": ("异于先态",),
    },
    "立": {
        "required_anchors": ("tierB_li",),
        "must_contain_all": ("界", "态"),
        "forbidden_substrings": ("可名",),
    },
    "及": {
        "required_anchors": ("«及»",),
        "must_contain_all": ("一或二以上步",),
        "forbidden_substrings": ("由二以上步",),
    },
    "鞅": {
        "required_anchors": ("IsNonnegSupermartingale", "anytime_ville_inequality"),
        "must_contain_all": ("全正", "随流", "不增"),
        "forbidden_substrings": ("由随而不增",),
    },
    "孤": {
        "required_anchors": ("l3_no_faithful_qubit_pair_broadcasting", "pure_broadcasting_eq_cloning"),
        "must_contain_all": ("非共衡", "并传"),
        "forbidden_substrings": ("非共之二态",),
    },
    "锐": {
        "required_anchors": ("unsharp_xz_joint_iff", "unsharpEffect"),
        "must_contain_all": ("对易", "共衡"),
        "forbidden_substrings": ("必相易乃共",),
    },
    "跃": {
        "required_anchors": ("stochastic_sublevel_exit_bound", "ExpectedDissipative"),
        "must_contain_all": ("随流", "储下限"),
        "forbidden_substrings": ("虽有随耗",),
    },
}


def audit_glyph_semantics(data: dict, lean_base: Path = LEAN_BASE) -> dict[str, object]:
    """Run programmatic Bonfire semantic-drift and common-word-hijacking checks.

    Returns a structured report containing both `errors` (new/uncatalogued drift or
    regressions against the v3.1.0 remediation ratchet) and `inventory` (counts of
    remediated vs remaining open gaps).
    """
    errors: list[str] = []
    roots = {r["char"]: r for r in data.get("roots", [])}
    derived = {x["char"]: x for x in data.get("derived", [])}
    formal = {**roots, **derived}
    substrate_all = {ch for vals in data.get("lexical_substrate", {}).values() for ch in vals}
    cwm = {x["char"]: x for x in data.get("classical_wisdom_map", [])}

    # 1. Verify live Lean anchor signatures referenced by Bonfire §1.1–§1.3 actually hold.
    missing_lean: list[str] = []
    for rel, decl_prefix, body_fragment in LEAN_ANCHOR_PROOFS:
        fpath = lean_base / rel
        if not fpath.is_file():
            missing_lean.append(f"missing Lean file {rel}")
            continue
        src = fpath.read_text(encoding="utf-8")
        idx = src.find(decl_prefix)
        if idx < 0:
            missing_lean.append(f"missing Lean decl {decl_prefix!r} in {rel}")
            continue
        window = src[idx : idx + 600]
        if body_fragment not in window:
            missing_lean.append(f"missing fragment {body_fragment!r} near {decl_prefix!r} in {rel}")
    if missing_lean:
        errors.extend(f"Lean ground-truth check: {m}" for m in missing_lean)

    # 2. Verify all 12 remediated §1.2 glyphs + '间' liberation against semantic rules.
    for ch, rule in SEMANTIC_REMEDIATION_RULES.items():
        entry = formal.get(ch)
        if entry is None:
            errors.append(f"Missing formal glyph {ch!r}")
            continue
        if entry.get("semantic_status") != "verified_against_lean":
            errors.append(
                f"Glyph {ch!r} must have semantic_status='verified_against_lean', "
                f"got {entry.get('semantic_status')!r}"
            )
        if not str(entry.get("semantic_audit_note", "")).strip():
            errors.append(f"Glyph {ch!r} missing non-empty semantic_audit_note")
        text = str(entry.get("def_expr") if ch in derived else entry.get("gloss", ""))
        anchors = set(entry.get("anchors") or [])
        for req_a in rule.get("required_anchors", ()):
            if req_a not in anchors:
                errors.append(f"Glyph {ch!r} missing required Lean anchor {req_a!r} (got {sorted(anchors)})")
        for bad_a in rule.get("forbidden_anchors", ()):
            if bad_a in anchors:
                errors.append(f"Glyph {ch!r} regressed to wrong Lean anchor {bad_a!r}")
        for req_s in rule.get("must_contain_all", ()):
            if req_s not in text:
                errors.append(f"Glyph {ch!r} definition {text!r} missing semantic marker {req_s!r}")
        for bad_s in rule.get("forbidden_substrings", ()):
            if bad_s in text:
                errors.append(f"Glyph {ch!r} regressed to drifted phrase {bad_s!r} in {text!r}")
        if text in rule.get("forbidden_exact", ()):
            errors.append(f"Glyph {ch!r} regressed to exact drifted definition {text!r}")

    # 3. Common-word liberation & '间' headroom isolation.
    lib_rows = {
        row.get("glyph"): row
        for row in data.get("domain_hijack_registry", {}).get("substrate_liberations", [])
    }
    for ch in LIBERATED_COMMON_WORDS:
        if ch in formal:
            errors.append(f"Common-word hijack regression: {ch!r} re-entered formal roots/derived")
        if ch not in substrate_all:
            errors.append(f"Common-word liberation missing from lexical_substrate: {ch!r}")
        if ch not in lib_rows:
            errors.append(f"Common-word liberation missing from substrate_liberations: {ch!r}")

    for hg in BASELINE_HEADROOM_GLYPHS:
        entry = derived.get(hg)
        if entry is None:
            errors.append(f"Headroom glyph {hg!r} missing from derived")
            continue
        if "间" in entry.get("def_expr", ""):
            errors.append(f"Headroom glyph {hg!r} uses '间' again in def_expr={entry['def_expr']!r}")

    # 4. Ratchet all residual occurrences of liberated common words in derived & CWM.
    derived_sub_uses: dict[str, set[str]] = {}
    cwm_sub_uses: dict[str, set[str]] = {}
    for ch in LIBERATED_COMMON_WORDS:
        d_hits = {x["char"] for x in data.get("derived", []) if ch in x.get("def_expr", "")}
        w_hits = {x["char"] for x in data.get("classical_wisdom_map", []) if ch in x.get("def_expr", "")}
        derived_sub_uses[ch] = d_hits
        cwm_sub_uses[ch] = w_hits
        new_d = sorted(d_hits - BASELINE_DERIVED_SUBSTRATE_USES[ch])
        new_w = sorted(w_hits - BASELINE_CWM_SUBSTRATE_USES[ch])
        if new_d:
            errors.append(f"New uncatalogued common-word use of {ch!r} in derived: {new_d}")
        if new_w:
            errors.append(f"New uncatalogued common-word use of {ch!r} in CWM: {new_w}")

    # Enforce zero un-aliased narrow-sense residuals (鞅/跃:随->随流, 孤/锐:共->共衡)
    unaliased_residuals_present: list[str] = []
    for g, (bare, alias) in BASELINE_UNALIASED_HIJACK_RESIDUALS.items():
        de = derived.get(g, {}).get("def_expr", "")
        if bare in de and alias not in de:
            tag = f"{g}:{bare}->{alias}"
            unaliased_residuals_present.append(tag)
            errors.append(f"Un-aliased hijack residual regressed: {tag} in {de!r}")

    # 5. Ratchet remaining open Bonfire gaps (so regressions fail, improvements stay green).
    name_checked_only = [
        x["char"] for x in data.get("derived", []) if x.get("semantic_status") == "name_checked_only"
    ]
    if len(name_checked_only) > BASELINE_NAME_CHECKED_ONLY_MAX:
        errors.append(
            f"Unverified derived glyphs increased: {len(name_checked_only)} > {BASELINE_NAME_CHECKED_ONLY_MAX}"
        )

    unused_in_derived = [
        x["char"]
        for x in data.get("derived", [])
        if not any(x["char"] in y.get("def_expr", "") for y in data.get("derived", []) if y is not x)
    ]
    if len(unused_in_derived) > BASELINE_UNUSED_IN_DERIVED_MAX:
        errors.append(
            f"Single-use derived glyphs increased: {len(unused_in_derived)} > {BASELINE_UNUSED_IN_DERIVED_MAX}"
        )

    formal_cwm_overlap = set(formal) & set(cwm)
    new_overlap = sorted(formal_cwm_overlap - BASELINE_FORMAL_CWM_OVERLAP)
    if new_overlap:
        errors.append(f"New uncatalogued formal/CWM homograph overlap: {new_overlap}")

    # Homonym audit for '核' (Modal.Gfp region vs Grammar.«核» relation)
    he_entry = derived.get("核", {})
    if "Grammar.lean" not in he_entry.get("semantic_audit_note", "") and "Grammar.lean" not in he_entry.get("premise_note", ""):
        errors.append("Derived '核' lost its Grammar.lean «核» homonym disclosure")

    # §1.6 b0_irreducible check (none in roots)
    b0 = data.get("three_tier_boundary_law", {}).get("tier_b_universal_process", {}).get("b0_irreducible", "")
    b0_in_roots = [c for c in b0 if c in roots]

    inventory = {
        "verified_against_lean_count": sum(
            1 for x in formal.values() if x.get("semantic_status") == "verified_against_lean"
        ),
        "name_checked_only_count": len(name_checked_only),
        "normative_zero_anchor_count": sum(
            1 for x in formal.values() if x.get("semantic_status") == "normative_zero_anchor"
        ),
        "derived_substrate_use_counts": {k: len(v) for k, v in derived_sub_uses.items()},
        "cwm_substrate_use_counts": {k: len(v) for k, v in cwm_sub_uses.items()},
        "unaliased_hijack_residuals": unaliased_residuals_present,
        "unused_in_derived_count": len(unused_in_derived),
        "formal_cwm_overlap_count": len(formal_cwm_overlap),
        "b0_irreducible_in_roots": b0_in_roots,
        "grammar_symbols_missing_from_formal": [c for c in ("类", "一") if c not in formal],
    }
    return {"errors": errors, "inventory": inventory}


class DaoliGlyphSemanticsRatchetTests(unittest.TestCase):
    def test_live_dag_passes_bonfire_semantic_ratchet(self) -> None:
        data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
        report = audit_glyph_semantics(data, LEAN_BASE)
        self.assertEqual(report["errors"], [], f"Unexpected semantic regression: {report['errors']}")

        inv = report["inventory"]
        self.assertGreaterEqual(inv["verified_against_lean_count"], 64)
        self.assertLessEqual(inv["name_checked_only_count"], BASELINE_NAME_CHECKED_ONLY_MAX)
        self.assertEqual(inv["normative_zero_anchor_count"], 3)
        self.assertEqual(inv["b0_irreducible_in_roots"], [])
        self.assertLessEqual(inv["unused_in_derived_count"], BASELINE_UNUSED_IN_DERIVED_MAX)
        self.assertLessEqual(inv["formal_cwm_overlap_count"], len(BASELINE_FORMAL_CWM_OVERLAP))
        # Documented open gaps remain honestly inventoried rather than hidden
        self.assertEqual(inv["grammar_symbols_missing_from_formal"], ["类", "一"])
        self.assertEqual(inv["unaliased_hijack_residuals"], [])

    def test_linter_catches_reintroduced_semantic_drift_and_hijacking(self) -> None:
        base = json.loads(DATA_PATH.read_text(encoding="utf-8"))

        # 1. Semantic drift regression: '环' reverted to '二以上步'
        bad_ring = copy.deepcopy(base)
        next(x for x in bad_ring["derived"] if x["char"] == "环")["def_expr"] = "从一态由二以上步际而再至自态"
        errs_ring = audit_glyph_semantics(bad_ring, LEAN_BASE)["errors"]
        self.assertTrue(any("Glyph '环'" in e and "二以上步" in e for e in errs_ring), errs_ring)

        # 2. Semantic drift regression: '显' reverted to wrong ContextEq anchor
        bad_xian = copy.deepcopy(base)
        xian = next(x for x in bad_xian["derived"] if x["char"] == "显")
        xian["anchors"] = ["ContextEq"]
        errs_xian = audit_glyph_semantics(bad_xian, LEAN_BASE)["errors"]
        self.assertTrue(any("Glyph '显'" in e and "ContextEq" in e for e in errs_xian), errs_xian)

        # 3. Semantic drift regression: '入' reverted to static set membership
        bad_ru = copy.deepcopy(base)
        next(x for x in bad_ru["roots"] if x["char"] == "入")["gloss"] = "落入、属于或步入某区域（∈ / enter）"
        errs_ru = audit_glyph_semantics(bad_ru, LEAN_BASE)["errors"]
        self.assertTrue(any("Glyph '入'" in e for e in errs_ru), errs_ru)

        # 4. Headroom glyph '裕' using '间' again
        bad_room = copy.deepcopy(base)
        next(x for x in bad_room["derived"] if x["char"] == "裕")["def_expr"] = "储高逾底之安全间"
        errs_room = audit_glyph_semantics(bad_room, LEAN_BASE)["errors"]
        self.assertTrue(any("Headroom glyph '裕'" in e for e in errs_room), errs_room)

        # 5. Re-introducing liberated common word '中' into derived[]
        bad_sub = copy.deepcopy(base)
        bad_sub["derived"].append({
            "char": "中",
            "tag": "关系与模态",
            "def_expr": "在粗细之间",
            "module": "becoming/Becoming/Grammar.lean",
            "anchors": ["«续»"],
            "role": "invariant",
            "semantic_status": "name_checked_only",
        })
        errs_sub = audit_glyph_semantics(bad_sub, LEAN_BASE)["errors"]
        self.assertTrue(any("re-entered formal roots/derived" in e for e in errs_sub), errs_sub)

        # 6. New uncatalogued common-word usage of '随' in an existing derived def_expr
        bad_new_use = copy.deepcopy(base)
        next(x for x in bad_new_use["derived"] if x["char"] == "闭")["def_expr"] += "而随"
        errs_use = audit_glyph_semantics(bad_new_use, LEAN_BASE)["errors"]
        self.assertTrue(any("New uncatalogued common-word use of '随'" in e for e in errs_use), errs_use)

        # 7. Increasing name_checked_only count above baseline 200
        bad_nco = copy.deepcopy(base)
        bad_nco["derived"].append({
            "char": "测测测"[0] if False else "讬",
            "tag": "关系与模态",
            "def_expr": "由际而立",
            "module": "becoming/Becoming/Grammar.lean",
            "anchors": ["«续»"],
            "role": "invariant",
            "semantic_status": "name_checked_only",
        })
        errs_nco = audit_glyph_semantics(bad_nco, LEAN_BASE)["errors"]
        self.assertTrue(any("Unverified derived glyphs increased" in e for e in errs_nco), errs_nco)

        # 8. New formal/CWM homograph collision
        bad_cwm = copy.deepcopy(base)
        bad_cwm["classical_wisdom_map"].append({
            "char": "续",
            "def_expr": "于界相接",
        })
        errs_cwm = audit_glyph_semantics(bad_cwm, LEAN_BASE)["errors"]
        self.assertTrue(any("New uncatalogued formal/CWM homograph overlap" in e and "续" in e for e in errs_cwm), errs_cwm)

        # 9. Regression on remediated Bonfire residuals (鞅:随->随流, 孤:共->共衡, 锐, 跃)
        for ch, old_def in (
            ("鞅", "全正且由随而不增之率流"),
            ("孤", "非共之二态不可为同渠并传而各保自态"),
            ("锐", "唯无与一之至极效而必相易乃共"),
            ("跃", "虽有随耗而仍逾储下限之外出率"),
        ):
            bad_res = copy.deepcopy(base)
            next(x for x in bad_res["derived"] if x["char"] == ch)["def_expr"] = old_def
            errs_res = audit_glyph_semantics(bad_res, LEAN_BASE)["errors"]
            self.assertTrue(any(f"Glyph {ch!r}" in e for e in errs_res), (ch, errs_res))
            self.assertTrue(any("Un-aliased hijack residual regressed" in e for e in errs_res), (ch, errs_res))


if __name__ == "__main__":
    unittest.main()
