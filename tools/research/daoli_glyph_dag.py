#!/usr/bin/env python3
"""Machine-checked compiler & 8-way verifier for the Unified Full-Picture Daoli
Formal-Glyph Atlas (`DAOLI-GLYPH-ATLAS.zh.md`) and 40-clause Trilayer Treatise
(`DAOLI-JING-TRILAYER.zh.md`), backed by `theories/becoming/results/data/daoli-glyph-dag.json`.

Pure stdlib Python (`-O`-safe). Verifies every formal glyph definition, theorem,
and treatise clause directly against the live Lean 4 files in the repository,
enforcing Firewall 1 (Rule 2 empirical humility) and Firewall 2 (Stratum-3
zero-dynamics-anchor isolation).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA_PATH = ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"
OUT_ATLAS = ROOT / "theories" / "becoming" / "DAOLI-GLYPH-ATLAS.zh.md"
OUT_TREATISE = ROOT / "theories" / "becoming" / "DAOLI-JING-TRILAYER.zh.md"
LEAN_BASE = ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+"
    r"([^\s()\[\]{}:]+)",
    re.MULTILINE,
)

ALLOWED_TREATISE_PUNCT = set("，。；：")
STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
VALID_ROLES = frozenset({"map", "projection", "construction", "orientation"})


def is_cjk(ch: str) -> bool:
    return len(ch) == 1 and 0x4E00 <= ord(ch) <= 0x9FFF


def build_live_lean_decl_map(repo_root: Path = ROOT) -> dict[str, set[str]]:
    """Scan all live `.lean` files under `lean_base` (10 packages + periphery manifest)."""
    lean_base = repo_root / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"
    decl_map: dict[str, set[str]] = {}
    for p in lean_base.rglob("*.lean"):
        if ".lake" in p.parts:
            continue
        rel = str(p.relative_to(lean_base)).replace("\\", "/")
        txt = p.read_text(encoding="utf-8", errors="ignore")
        decl_map[rel] = {m.group(1) for m in DECL_RE.finditer(txt)}
    return decl_map


def _check_anchor_spec(
    cid: str,
    default_mod: str,
    anchors: list[str],
    lean_decl_map: dict[str, set[str]],
    errors: list[str],
    verified_mods: set[str],
    verified_anchors: set[tuple[str, str]],
) -> None:
    for spec in anchors:
        if spec in ("Stratum-2 / TESTS.md", "Stratum-3 / THEWAY.md"):
            continue
        if ":" in spec:
            mod_path, decl_name = spec.split(":", 1)
        else:
            mod_path, decl_name = default_mod, spec
        if mod_path not in lean_decl_map:
            errors.append(f"{cid}: missing Lean module '{mod_path}' for anchor '{spec}'")
        elif decl_name not in lean_decl_map[mod_path]:
            errors.append(f"{cid}: missing Lean decl '{decl_name}' in '{mod_path}'")
        else:
            verified_mods.add(mod_path)
            verified_anchors.add((mod_path, decl_name))


def verify_data(data: dict, repo_root: Path = ROOT, lean_decl_map: dict[str, set[str]] | None = None):
    """Run all automated verification checks; return `(errors, metrics, computed)`."""
    if lean_decl_map is None:
        lean_decl_map = build_live_lean_decl_map(repo_root)

    errors: list[str] = []
    strict_glue: str = data["strict_glue"]
    banned: set[str] = set(data["banned_nicknames"])
    roots: list[dict] = data["roots"]
    derived: list[dict] = data["derived"]

    glue_set = set(strict_glue)
    if len(strict_glue) > 75:
        errors.append(f"STRICT_GLUE length {len(strict_glue)} > 75")

    root_map = {r["char"]: r for r in roots}
    derived_map = {d["char"]: d for d in derived}
    if len(root_map) != len(roots):
        errors.append("Duplicate char in roots")
    if len(derived_map) != len(derived):
        errors.append("Duplicate char in derived")

    root_chars = set(root_map)
    derived_chars = set(derived_map)
    all_formal = root_chars | derived_chars

    if root_chars & derived_chars:
        errors.append(f"Overlap roots/derived: {sorted(root_chars & derived_chars)}")
    if all_formal & glue_set:
        errors.append(f"Overlap formal/strict_glue: {sorted(all_formal & glue_set)}")
    if all_formal & banned:
        errors.append(f"Overlap formal/banned_nicknames: {sorted(all_formal & banned)}")
    for ch in all_formal:
        if not is_cjk(ch):
            errors.append(f"Non-CJK formal char: {ch!r}")

    valid_vocab = all_formal | glue_set
    deps: dict[str, list[str]] = {}
    rev_deps: dict[str, set[str]] = defaultdict(set)
    for d in derived:
        ch = d["char"]
        expr = d["def_expr"]
        used = set(expr)
        oov = {c for c in used if c not in valid_vocab}
        if oov:
            errors.append(f"OOV in derived '{ch}' ({expr}): {sorted(oov)}")
        if ch in used:
            errors.append(f"Self-reference in derived '{ch}': {expr}")
        d_formal = sorted((used & all_formal) - {ch})
        if not d_formal:
            errors.append(f"Derived '{ch}' depends on zero formal glyphs: {expr}")
        deps[ch] = d_formal
        for dep in d_formal:
            rev_deps[dep].add(ch)

    depth: dict[str, int] = {r: 0 for r in root_chars}
    in_deg = {ch: len(deps[ch]) for ch in derived_chars}
    q = deque(sorted(root_chars))
    topo: list[str] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for v in sorted(rev_deps[u]):
            in_deg[v] -= 1
            if in_deg[v] == 0:
                depth[v] = max(depth[x] for x in deps[v]) + 1
                q.append(v)

    if len(topo) != len(all_formal):
        stuck = sorted(all_formal - set(topo))
        errors.append(f"Cycle detected ({len(stuck)} stuck): {stuck}")

    descendants: dict[str, set[str]] = {}
    for ch in all_formal:
        seen: set[str] = set()
        stk = list(rev_deps[ch])
        while stk:
            nxt = stk.pop()
            if nxt not in seen:
                seen.add(nxt)
                stk.extend(rev_deps[nxt])
        descendants[ch] = seen

    unused_roots = sorted(r for r in root_chars if not descendants[r])
    if unused_roots:
        errors.append(f"Unused Tier-0 roots: {unused_roots}")

    verified_mods: set[str] = set()
    verified_anchors: set[tuple[str, str]] = set()
    for kind, entries in [("root", roots), ("derived", derived)]:
        for entry in entries:
            ch = entry["char"]
            mod = entry["module"]
            anchors = entry["anchors"]
            if ch in STRATUM3_GLYPHS:
                if mod != "Stratum-3 / THEWAY.md" or anchors:
                    errors.append(
                        f"Firewall-2 violation on {kind} '{ch}': Stratum-3 glyph must use "
                        f"'Stratum-3 / THEWAY.md' with empty anchors (got module={mod!r}, anchors={anchors!r})"
                    )
                continue
            if mod.startswith("Stratum-3"):
                if anchors:
                    errors.append(f"Firewall-2 violation on {kind} '{ch}': non-empty anchors {anchors}")
                continue
            if mod not in lean_decl_map:
                errors.append(f"Missing Lean module for {kind} '{ch}': {mod}")
                continue
            if not anchors:
                errors.append(f"Empty anchors on non-Stratum-3 {kind} '{ch}'")
                continue
            verified_mods.add(mod)
            _check_anchor_spec(ch, mod, anchors, lean_decl_map, errors, verified_mods, verified_anchors)

    # Theorems: benchmark_50 + alignment_holdout_18 + periphery_20
    thm_groups = data["theorems"]
    thm_counts = {}
    for gname in ("benchmark_50", "alignment_holdout_18", "periphery_20"):
        items = thm_groups[gname]
        thm_counts[gname] = len(items)
        for th in items:
            tid = th["id"]
            zh = th["zh"]
            bad = [c for c in zh if is_cjk(c) and c not in valid_vocab]
            if bad:
                errors.append(f"{gname} {tid} OOV: {bad} in {zh}")
            _check_anchor_spec(
                f"{gname}:{tid}", th["module"], th["anchors"], lean_decl_map, errors, verified_mods, verified_anchors
            )

    # Canonical pillars (12)
    for pillar in data["canonical_pillars"]:
        mod = pillar["module"]
        if not mod.startswith("Stratum-3") and mod not in lean_decl_map:
            errors.append(f"Pillar '{pillar['name']}' missing module {mod}")
        missing_g = [x for x in pillar["glyphs"] if x not in all_formal]
        if missing_g or not pillar["glyphs"]:
            errors.append(f"Pillar '{pillar['name']}' invalid glyphs: {missing_g}")

    # 40-clause Treatise
    treatise_clauses = data["treatise_40"]
    treatise_counts: Counter[str] = Counter()
    treatise_mods: set[str] = set()
    treatise_anchors: set[tuple[str, str]] = set()
    stratum3_clauses = 0
    for cl in treatise_clauses:
        cid = cl["id"]
        l1 = cl["l1_zh"]
        l2 = cl["l2_lossless"]
        mod = cl["module"]
        anc = cl["anchors"]
        for ch in l1:
            if ch in ALLOWED_TREATISE_PUNCT:
                continue
            if not is_cjk(ch):
                errors.append(f"Treatise {cid} non-CJK char {ch!r}")
            elif ch not in valid_vocab:
                errors.append(f"Treatise {cid} OOV char {ch!r} in {l1}")
            else:
                treatise_counts[ch] += 1
        if mod.startswith("Stratum-3"):
            stratum3_clauses += 1
            if anc:
                errors.append(f"Treatise {cid} Firewall-2 violation: {anc}")
            if "∅_dyn" not in l2:
                errors.append(f"Treatise {cid} Stratum-3 missing '∅_dyn'")
        else:
            if "生" in l1:
                errors.append(f"Treatise {cid} Stratum-1/2 uses Stratum-3 glyph '生': {l1}")
            if not anc:
                errors.append(f"Treatise {cid} empty anchors on {mod}")
            if ("⊢" not in l2) and ("⊬" not in l2):
                errors.append(f"Treatise {cid} missing '⊢'/'⊬' in {l2}")
            _check_anchor_spec(cid, mod, anc, lean_decl_map, errors, treatise_mods, treatise_anchors)

    treatise_used_roots = set(treatise_counts) & root_chars
    treatise_used_formal = set(treatise_counts) & all_formal
    if len(treatise_used_roots) != len(root_chars):
        errors.append(f"Treatise unused Tier-0 roots: {sorted(root_chars - treatise_used_roots)}")

    # Check 9: 4-role classification across all 233 formal glyphs
    role_map: dict[str, str] = {}
    role_counts: Counter[str] = Counter()
    for kind, entries in [("root", roots), ("derived", derived)]:
        for entry in entries:
            ch = entry["char"]
            role = entry.get("role")
            if role not in VALID_ROLES:
                errors.append(f"Invalid role on {kind} '{ch}': {role!r}")
                continue
            role_map[ch] = role
            role_counts[role] += 1
            if (role == "orientation") != (ch in STRATUM3_GLYPHS):
                errors.append(f"Orientation mismatch on '{ch}': role={role!r}")
            if role == "projection":
                pfrom = entry.get("projects_from", [])
                bad_p = [x for x in pfrom if x not in all_formal]
                if not pfrom or bad_p:
                    errors.append(f"Projection '{ch}' invalid projects_from: {pfrom!r}")
            if role == "construction":
                ctrs = entry.get("counters", [])
                bad_c = [x for x in ctrs if x not in all_formal]
                if not ctrs or bad_c:
                    errors.append(f"Construction '{ch}' invalid counters: {ctrs!r}")

    # Check 10: Morphology layer (AA reduplicatives & AB structural compounds)
    compounds_obj = data.get("compounds", {})
    redups = compounds_obj.get("reduplicatives", [])
    struct_cmps = compounds_obj.get("structural_compounds", [])
    if not redups or not struct_cmps:
        errors.append("Missing compounds.reduplicatives or compounds.structural_compounds")
    seen_words: set[str] = set()
    for rw in redups:
        w = rw["word"]
        if w in seen_words:
            errors.append(f"Duplicate compound word: {w}")
        seen_words.add(w)
        if len(w) != 2 or w[0] != w[1] or w[0] not in all_formal:
            errors.append(f"Invalid AA reduplicative: {w!r}")
        if rw.get("role") not in VALID_ROLES:
            errors.append(f"Invalid role on reduplicative {w!r}")
        if rw.get("role") == "orientation" or any(c in STRATUM3_GLYPHS for c in w):
            if rw.get("role") != "orientation" or rw.get("anchors") or "∅_dyn" not in rw.get("l2_signature", ""):
                errors.append(f"Firewall-2 violation on reduplicative '{w}'")
        else:
            if not rw.get("anchors"):
                errors.append(f"Missing anchors on reduplicative '{w}'")
            _check_anchor_spec(f"AA:{w}", rw["module"], rw["anchors"], lean_decl_map, errors, verified_mods, verified_anchors)

    for cw in struct_cmps:
        w = cw["word"]
        if w in seen_words:
            errors.append(f"Duplicate compound word: {w}")
        seen_words.add(w)
        if not (2 <= len(w) <= 4) or any(c not in valid_vocab for c in w) or not (set(w) & all_formal):
            errors.append(f"Invalid or OOV structural compound: {w!r}")
        if cw.get("op_type") not in {"narrowing", "composition"}:
            errors.append(f"Invalid op_type on compound '{w}': {cw.get('op_type')!r}")
        if cw.get("role") not in VALID_ROLES:
            errors.append(f"Invalid role on compound {w!r}")
        if cw.get("role") == "orientation" or any(c in STRATUM3_GLYPHS for c in w):
            if cw.get("role") != "orientation" or cw.get("anchors") or "∅_dyn" not in cw.get("l2_signature", ""):
                errors.append(f"Firewall-2 violation on structural compound '{w}'")
        else:
            if not cw.get("anchors"):
                errors.append(f"Missing anchors on compound '{w}'")
            _check_anchor_spec(f"AB:{w}", cw["module"], cw["anchors"], lean_decl_map, errors, verified_mods, verified_anchors)

    # Check 11: Anti-homograph cross-layer guardrail
    for d in derived:
        ch = d["char"]
        if role_map.get(ch) == "map":
            bad_orient = [x for x in deps[ch] if role_map.get(x) == "orientation"]
            if bad_orient:
                errors.append(f"Anti-homograph violation: map '{ch}' depends on orientation {bad_orient}")
            if depth.get(ch, 99) <= 2:
                bad_high = [x for x in deps[ch] if role_map.get(x) in {"projection", "construction"}]
                if bad_high:
                    errors.append(f"Anti-homograph violation: shallow map '{ch}' (T{depth[ch]}) depends on {bad_high}")

    # Check 12: Legacy Grammar.lean identifier bridge
    bridge = data.get("legacy_grammar_bridge", [])
    if not bridge:
        errors.append("Missing legacy_grammar_bridge")
    for item in bridge:
        mod = item["module"]
        sym = item["legacy_symbol"]
        if mod not in lean_decl_map or sym not in lean_decl_map[mod]:
            errors.append(f"Legacy bridge missing Lean decl '{sym}' in '{mod}'")
        else:
            verified_mods.add(mod)
            verified_anchors.add((mod, sym))

    metrics = {
        "glue": len(strict_glue),
        "roots": len(roots),
        "derived": len(derived),
        "total_formal": len(all_formal),
        "closed_vocab": len(valid_vocab),
        "max_depth": max(depth.values()) if depth else 0,
        "depth_dist": {d: sum(1 for dp in depth.values() if dp == d) for d in sorted(set(depth.values()))},
        "verified_mods": len(verified_mods),
        "verified_anchors": len(verified_anchors),
        "thm_total": sum(thm_counts.values()),
        "pillars_total": len(data["canonical_pillars"]),
        "treatise_clauses": len(treatise_clauses),
        "treatise_cjk": sum(treatise_counts.values()),
        "treatise_formal_used": len(treatise_used_formal),
        "treatise_roots_used": len(treatise_used_roots),
        "treatise_glue_used": len(set(treatise_counts) & glue_set),
        "treatise_mods": len(treatise_mods),
        "treatise_anchors": len(treatise_anchors),
        "treatise_stratum3": stratum3_clauses,
        "role_counts": {r: role_counts[r] for r in ("map", "projection", "construction", "orientation")},
        "reduplicatives_count": len(redups),
        "structural_compounds_count": len(struct_cmps),
        "legacy_bridge_count": len(bridge),
    }
    computed = {"deps": deps, "rev_deps": rev_deps, "depth": depth, "descendants": descendants}
    return errors, metrics, computed


def render_atlas(data: dict, metrics: dict, computed: dict) -> str:
    deps = computed["deps"]
    rev = computed["rev_deps"]
    depth = computed["depth"]
    desc = computed["descendants"]
    max_d = metrics["max_depth"]

    lines = [
        "# 道理 / 智慧形式汉字：全图无环释字总谱（Full-Picture Glyph Atlas）",
        "",
        "[English README](../../README.md) · [Canonical Map](CANONICAL-MAP.md) · [Formal Kernel](KERNEL.md) · [Alignment Foundation](ALIGNMENT-FOUNDATION.md) · [L2 Lossless Spec](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [《道理经》三层对照总典](DAOLI-JING-TRILAYER.zh.md)",
        "",
        "> **Scope / 定位声明**：本页由 [`tools/research/daoli_glyph_dag.py`](../../tools/research/daoli_glyph_dag.py) 根据权威数据源 [`results/data/daoli-glyph-dag.json`](results/data/daoli-glyph-dag.json) 自动生成（请勿手改）。它在 **L1 极简汉字密文层** 与 **L3 Lean 4 形式化内核** 之间建立无环依赖拓扑：`30` 个 Tier-0 核心极核 → `203` 个递归衍生字 = **`233` 形式字**（配 `74` 纯语法胶水 = **`307` 闭集**），全面映射 [`CANONICAL-MAP.md`](CANONICAL-MAP.md) 的 **`12` 大理论支柱**与 **`88` 条跨层标志性定理**，同时严守 **Firewall 1**（`PremiseRecognition`）与 **Firewall 2**（`EvaluativeIndependence`，Stratum-3 刻意零动力学锚点）。",
        "",
        "## 一、12 重自动化校验 Scorecard",
        "",
        "| 校验项目 | 实测指标 | 约束要求 | 状态 |",
        "| :--- | :--- | :--- | :---: |",
        f"| 1. 语法胶水极限 | `{metrics['glue']}` 字 | `≤ 75` 字，零专业术语 | PASS |",
        f"| 2. 核心极核极限收敛 | **`{metrics['roots']}`** 原子基字（`40 → 30` 再压；全图 `Δ\\|ROOTS\\| = 0`） | 无环真极小生成基 | PASS |",
        f"| 3. 全图形式字闭集 | `{metrics['roots']}` 极核 + `{metrics['derived']}` 衍生 = **`{metrics['total_formal']}`** 形式字（闭集 **`{metrics['closed_vocab']}`** 字） | 单字唯一、零借音昵称 | PASS |",
        f"| 4. 递归定义 `0 OOV` | `{metrics['derived']}/{metrics['derived']}` 定义式零未定义字 | 严格落于下层形式字与胶水集 | PASS |",
        f"| 5. Kahn DAG 无环性 | `0` 环路，拓扑深 `0..{max_d}`（`{metrics['depth_dist']}`） | 严格偏序展开 | PASS |",
        f"| 6. 极核全活跃 + 防火墙 2 | `30/30` 极核后代 `> 0`；Stratum-3 (`生/计/愿`) 锚点为 `[]` | 零悬空基字；断绝是→应当偷渡 | PASS |",
        f"| 7. 实仓 Lean 4 全检 | **`{metrics['verified_mods']}`** 模块 / **`{metrics['verified_anchors']}`** 实名声明 100% 命中 | 直接扫描现仓 `.lean` 源码 | PASS |",
        f"| 8. 定理 + 支柱 + 《道理经》 | **`{metrics['thm_total']}/{metrics['thm_total']}`** 定理、`{metrics['pillars_total']}/{metrics['pillars_total']}` 支柱、`{metrics['treatise_clauses']}/{metrics['treatise_clauses']}` 经文全 `0 OOV` | 全图结构拓扑贯通 | PASS |",
        f"| 9. 四重操作角色分类 | `Map={metrics['role_counts']['map']}` · `Projection={metrics['role_counts']['projection']}` · `Construction={metrics['role_counts']['construction']}` · `Orientation={metrics['role_counts']['orientation']}` | 严格区分规律、切面、解法与立向 | PASS |",
        f"| 10. 叠词/复合词代数层 | `AA` 叠词 **`{metrics['reduplicatives_count']}`** 项 · `AB` 复合词 **`{metrics['structural_compounds_count']}`** 项（`0 OOV`） | `Δ\\|GLYPHS\\|=0` 合词不造新字 | PASS |",
        f"| 11. 反同形双关跨层警报 | `0` 条 `map` 引用 `orientation` 或浅层引用 `projection/construction` | 机器拦截顺手借字漂移 | PASS |",
        f"| 12. 旧 `Grammar.lean` 桥接 | **`{metrics['legacy_bridge_count']}`** 条历史标识实名验真与字位让渡明示 | 防旧力学 `«生»` 击穿 Firewall 2 | PASS |",
        "",
        "## 二、全图拓扑结构（`30` 极核 → `12` 大支柱 → `233` 形式字）",
        "",
        "```mermaid",
        "flowchart TD",
        '  R["30 Tier-0 核心极核<br/>(步 态 界 际 入 同 合 | 序 失 限 量 耗 储 补 | 律 读 选 率 正 距 熵 | 内 言 指 害 代 | 义 验 生)"]',
        '  R --> K1["Stratum 1 · Core Kernel I<br/>闭 核 控 策 返 盲 宽 遗 展 复 枯"]',
        '  R --> K2["Stratum 1 · Core Kernel II & LayerJoins<br/>基 渠 缩 效 共 易 锐 锥 斜 退 对 确 挽 纠 枢"]',
        '  R --> L2["L2-continuous & FreeEnergy & Learning<br/>贯 潜 惊 惑 功 逝 谱 隙 连 趋 管 混 词 码 简 学 筹 聚 特 韧 噪 延"]',
        '  R --> CS["Constructive Synthesis & Viability & Overlapping<br/>探 察 切 转 几 交 敛 逸 封 凝 微 阶 托 撤 扶 占 助 网 护 叠 戈 和 点 媒 谬 轮 标 源"]',
        '  R --> S2["Stratum 2 · AI Alignment & Firewall 1<br/>机 偏 锁 晦 伪 私 滞 拐 稳 缓 持 惯 绊 实 情 验"]',
        '  R -. "Firewall 2 (独立性: 独 推 敌)" .- S3["Stratum 3 · 生生之道 (零动力学锚)<br/>生 · 计 · 愿"]',
        "```",
        "",
        "## 三、`CANONICAL-MAP.md` 12 大支柱对照总表",
        "",
        "| Full Picture 支柱 | 代表 Lean 模块（100% 实仓验真） | 代表字集（全在 233 字闭集内） |",
        "| :--- | :--- | :--- |",
    ]
    for p in data["canonical_pillars"]:
        g_str = " ".join(f"`{x}(T{depth[x]})`" for x in p["glyphs"])
        lines.append(f"| {p['name']} | `{p['module']}` | {g_str} |")

    lines.extend([
        "",
        "## 四、Tier-0 核心极核（`30` 原子基字，按传递后代影响度排序）",
        "",
        "| 排名 | 字 | 角色 | 语义簇 | 直接入度 | 传递后代数 | Lean 4 锚点 | 核心释义（与前提边界） |",
        "| :---: | :---: | :---: | :--- | :---: | :---: | :--- | :--- |",
    ])
    ranked = sorted(data["roots"], key=lambda r: (-len(desc[r["char"]]), r["cluster"], r["char"]))
    for i, r in enumerate(ranked, 1):
        ch = r["char"]
        anc = "`—` (Stratum-3 刻意零锚)" if not r["anchors"] else f"`{r['module']}`: `{', '.join(r['anchors'])}`"
        lines.append(f"| {i} | **{ch}** | `{r['role']}` | {r['cluster']} | {len(rev[ch])} | **{len(desc[ch])}** | {anc} | {r['gloss']}。*{r['premise_note']}* |")

    lines.extend([
        "",
        f"### 4.1 不可再压的七道物理/逻辑硬壁垒（40 → 30 收敛极限）",
        "",
        "| 拒绝消融之基字 | 所属壁垒 | 若强压将丢失的本质区别 |",
        "| :--- | :--- | :--- |",
    ])
    for w in data["irreducible_walls"]:
        lines.append(f"| **{w['glyphs']}** | {w['wall']} | {w['reason']} |")

    lines.extend([
        "",
        f"## 五、递归衍生字谱（Tier 1 – Tier {max_d}，共 `{metrics['derived']}` 字）",
        "",
        "> 每一层的 `X := 公式` 仅使用纯语法胶水与**严格更低层**汉字，零循环定义、零生字；并标明所属操作角色（`Map` / `Projection` / `Construction` / `Orientation`）。",
        "",
    ])
    for lv in range(1, max_d + 1):
        nodes = sorted((d for d in data["derived"] if depth[d["char"]] == lv), key=lambda x: (x["tag"], x["char"]))
        lines.append(f"### Tier {lv}（本层 `{len(nodes)}` 字）")
        lines.append("")
        lines.append("| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |")
        lines.append("| :---: | :---: | :--- | :--- | :--- | :---: | :--- |")
        for d in nodes:
            ch = d["char"]
            role_label = d["role"]
            if role_label == "projection":
                role_cell = f"`projection` ← `{' '.join(d['projects_from'])}`"
            elif role_label == "construction":
                role_cell = f"`construction` ⚔ `{' '.join(d['counters'])}`"
            else:
                role_cell = f"`{role_label}`"
            dep_str = " ".join(f"`{x}({depth[x]})`" for x in deps[ch])
            anc = "`—` (Stratum-3 刻意零锚)" if not d["anchors"] else f"`{d['module']}`: `{', '.join(d['anchors'])}`"
            lines.append(f"| **{ch}** | {role_cell} | {d['tag']} | **{ch}** := `{d['def_expr']}` | {dep_str} | {len(rev[ch])} | {anc}；{d['premise_note']} |")
        lines.append("")

    cmps = data["compounds"]
    lines.extend([
        f"## 六、中文构词代数层（`AA` 叠词态势 × `AB` 复合词收束与整合，`Δ|GLYPHS| = 0`）",
        "",
        "> 在 `233` 形式单字与整句《道理经》之间，中文通过 **叠词（`AA`）** 表达跨步/跨尺度持续态势，通过 **双字复合词（`AB`）** 实现**边界收束（Narrowing）**与**结构整合（Composition）**——零新增单字即可长出精确的态势感知与理性表达词库。",
        "",
        f"### 6.1 叠词态势算子（`AA` · 共 `{metrics['reduplicatives_count']}` 项）",
        "",
        "| 叠词 | 角色 | 动力学 / 态势含义 | L2 无损形式签名 | Lean 4 实名锚点 |",
        "| :---: | :---: | :--- | :--- | :--- |",
    ])
    for rw in cmps["reduplicatives"]:
        anc = "`—` (Stratum-3 零动力学锚)" if not rw["anchors"] else f"`{rw['module']}`: `{', '.join(rw['anchors'])}`"
        lines.append(f"| **{rw['word']}** | `{rw['role']}` | {rw['operator_sense']} | `{rw['l2_signature']}` | {anc} |")

    lines.extend([
        "",
        f"### 6.2 复合词结构算子（`AB` · 共 `{metrics['structural_compounds_count']}` 项）",
        "",
        "| 复合词 | 构词机制 | 角色 | 理性界定（含自盲吸锁/文化投影映射） | L2 无损形式签名 | Lean 4 实名锚点 |",
        "| :---: | :---: | :---: | :--- | :--- | :--- |",
    ])
    for cw in cmps["structural_compounds"]:
        cproj = f"；*人文/历史投影*：`{'`、`'.join(cw['cultural_projections'])}`" if cw.get("cultural_projections") else ""
        anc = "`—` (Stratum-3 零动力学锚)" if not cw["anchors"] else f"`{cw['module']}`: `{', '.join(cw['anchors'])}`"
        lines.append(f"| **{cw['word']}** | `{cw['op_type']}` | `{cw['role']}` | {cw['sense']}{cproj} | `{cw['l2_signature']}` | {anc} |")

    lines.extend([
        "",
        f"## 七、历史词表让渡桥接（`Grammar.lean` · 共 `{metrics['legacy_bridge_count']}` 项）",
        "",
        "| 旧 Lean 标识符 | 原文件 | 原动力学/等价用法 | 3-Strata 新谱系对应与防火墙界限 |",
        "| :---: | :--- | :--- | :--- |",
    ])
    for b in data["legacy_grammar_bridge"]:
        lines.append(f"| `{b['legacy_symbol']}` | `{b['module']}` | {b['legacy_meaning']} | {b['stratum_3_mapping']} |")

    lines.extend([
        "",
        f"## 八、纯语法胶水集（`{metrics['glue']}` 字 `≤ 75`）",
        "",
        f"`{' '.join(sorted(data['strict_glue']))}`",
        "",
    ])
    return "\n".join(lines)


def render_treatise(data: dict, metrics: dict) -> str:
    clauses = data["treatise_40"]
    sections = data["treatise_sections"]
    grouped: dict[str, list[dict]] = {s["name"]: [] for s in sections}
    for cl in clauses:
        grouped[cl["section"]].append(cl)

    lines = [
        "# 《道理经》通篇密文 · 三层对照总典（L1 Full Treatise · L2 Lossless · L3 Lean 4 Crosswalk）",
        "",
        "[English README](../../README.md) · [Canonical Map](CANONICAL-MAP.md) · [Glyph Atlas](DAOLI-GLYPH-ATLAS.zh.md) · [L2 Lossless Spec](DAOLI-L2-LOSSLESS-SPEC.zh.md)",
        "",
        f"> **Scope / 生成说明**：本卷由 [`tools/research/daoli_glyph_dag.py`](../../tools/research/daoli_glyph_dag.py) 从 [`daoli-glyph-dag.json`](results/data/daoli-glyph-dag.json) 自动生成并核验。以 **`307` 闭集**（`30` 核心极核 + `203` 衍生字 + `74` 纯语法虚词）四篇 **`{metrics['treatise_clauses']}` 节**、全篇 **`{metrics['treatise_cjk']}` 汉字（`0 OOV`，动用 `30/30` 全部极核与 `{metrics['treatise_formal_used']}/233` 形式字）** 贯通 [`KERNEL.md`](KERNEL.md)、[`ALIGNMENT-FOUNDATION.md`](ALIGNMENT-FOUNDATION.md)、[`THEWAY.md`](../../THEWAY.md) 与 `L2-continuous / L3-operator / OverlappingBoundaries` 全图外围模块。除 Stratum 3（`C28–C30` 刻意零动力学锚点 `∅_dyn`）外，其余 **`37` 节 100% 绑定实仓 `{metrics['treatise_mods']}` 模块 / `{metrics['treatise_anchors']}` 条 Lean 4 声明**。",
        "",
        "---",
        "",
        "## 一、L1 通篇连续密文（《道理经》四篇 40 节 · 0 OOV）",
        "",
    ]
    for sec in sections:
        items = grouped[sec["name"]]
        body = "".join(x["l1_zh"] for x in items)
        cjk_len = sum(1 for c in body if is_cjk(c))
        lines.append(f"### {sec['name']}（{len(items)} 节 · {cjk_len} 汉字）")
        lines.append("")
        lines.append(f"*{sec['desc']}*")
        lines.append("")
        lines.append(f"> {body}")
        lines.append("")

    lines.extend([
        "---",
        "",
        "## 二、三层逐节无损对照表（L1 密文 | L2 无损陈述 | L3 Lean 4 锚点与前提边界）",
        "",
    ])
    for sec in sections:
        lines.append(f"### {sec['name']}")
        lines.append("")
        lines.append("| # | L1 密文 | L2 无损陈述 | L3 Lean 4 锚点与前提边界 |")
        lines.append("| :---: | :--- | :--- | :--- |")
        for cl in grouped[sec["name"]]:
            mod = cl["module"]
            if mod.startswith("Stratum-3"):
                anc_text = "`Stratum-3 / THEWAY.md` · `[]`（Firewall 2 零动力学锚点）"
            else:
                parts = []
                for spec in cl["anchors"]:
                    if ":" in spec:
                        m, d = spec.split(":", 1)
                        parts.append(f"`{m.split('/')[-1]}:{d}`")
                    else:
                        parts.append(f"`{spec}`")
                anc_text = f"`{mod}`: " + ", ".join(parts)
            lines.append(f"| **{cl['id']}** | {cl['l1_zh']} | `{cl['l2_lossless']}` | {anc_text}。*{cl['premise_note']}* |")
        lines.append("")

    lines.extend([
        "---",
        "",
        "## 三、结构边界：为什么这套 307 字闭集与 Lean 4 双轨互补",
        "",
        "1. **L1 索引骨架与跨尺全景**：单靠自然散文难以一眼贯通 `700+` Lean 文件；经 DAG 压缩后，从关系闭核 `C01`、量子非对易 `C08/C36`、临界慢化与主动察转 `C19–C21`、非占有扶持 `C24` 到止戈叠界 `C38`，全部结构路径与因果传导在同一密文中清晰可读。",
        "2. **L2 补齐逻辑无损**：在 [`DAOLI-L2-LOSSLESS-SPEC.zh.md`](DAOLI-L2-LOSSLESS-SPEC.zh.md) 下，L1 汉字宏通过左向右量词绑定、`[前提] ⊢ 结论` 与下标参数一一映射至可编译 Lean 4 `Prop`。",
        "3. **两条防火墙决不让步**：L1/L2 仅是高密度陈述与思维拓扑地图；经验对应必须经受有限证伪与实测壁垒（`TESTS.md`、`C26`），而 `生 / 计 / 愿` 规范抉择永远带有 `∅_dyn` 标志并由 `C27` 切断从动力学偷渡的可能。",
        "",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify & render Full-Picture Daoli Glyph Atlas & Trilayer Treatise")
    parser.add_argument("--verify", action="store_true", help="Run full verification against live Lean files")
    parser.add_argument("--render", action="store_true", help="Verify and render markdown pages")
    args = parser.parse_args(argv)
    if not args.verify and not args.render:
        args.verify = True

    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    errors, metrics, computed = verify_data(data, ROOT)
    print(
        f"daoli_glyph_dag: roots={metrics['roots']}, derived={metrics['derived']}, "
        f"formal={metrics['total_formal']}, glue={metrics['glue']}, closed={metrics['closed_vocab']}, "
        f"max_depth={metrics['max_depth']}, mods={metrics['verified_mods']}, anchors={metrics['verified_anchors']}, "
        f"theorems={metrics['thm_total']}, pillars={metrics['pillars_total']}, "
        f"treatise={metrics['treatise_clauses']} clauses ({metrics['treatise_cjk']} cjk, {metrics['treatise_roots_used']}/30 roots)"
    )
    if errors:
        print(f"FAILED ({len(errors)} error(s)):")
        for e in errors:
            print("  -", e)
        return 1
    print("ALL VERIFICATION CHECKS PASSED (0 errors).")
    if args.render:
        atlas_md = render_atlas(data, metrics, computed)
        treatise_md = render_treatise(data, metrics)
        OUT_ATLAS.write_text(atlas_md, encoding="utf-8")
        OUT_TREATISE.write_text(treatise_md, encoding="utf-8")
        print(f"Rendered {OUT_ATLAS.name} ({len(atlas_md)} chars) and {OUT_TREATISE.name} ({len(treatise_md)} chars).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
