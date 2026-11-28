#!/usr/bin/env python3
"""Canonical Wisdom IR compiler, Firewall-2 schema lock, and Level-2 Classical Chinese modal linter.

AI-written (28 November 2026). Pure Python 3 standard library.
Single compiler driving the 4-register architecture from
`theories/becoming/results/data/wisdom-ir.json`:
  - Auto-pulls exact Lean header signatures, line links, and axiom badges from passed
    verification receipts via `tools/research/lean_anchors.py`.
  - Auto-joins empirical `tests.json` / `tests.zh.json` outcomes sorted failures-first.
  - Enforces Firewall-2 schema lock: Stratum-3 `normative_commitments[]` CANNOT carry
    non-empty `lean_anchors` (physically blocking proof-halo laundering).
  - Enforces the Level-2 Classical Chinese (`classical_zh`) unqualified-modal linter:
    hard-bans green-light overclaims (`乃全`, `必安`, `万全`, `恒存`, etc.), bans necessity
    modals (`必`, `定`, `恒`, `绝`, `皆`) on `existential_witness` entries, and requires
    explicit premise-scoping triggers (`若`, `苟`, `凡`, `设`, etc.) plus non-empty
    `rule2_empirical_caveat` on conditional/impossibility entries using `必`/`莫能`/`不得`.
  - Enforces a hard `<= 1200`-token budget on compiled `WISDOM-KERNEL.md` (+ `.zh.md`).
  - Renders `theories/becoming/WISDOM-KERNEL(.zh).md`, `theories/becoming/DAOLI-ROSETTA(.zh).md`,
    and `theories/becoming/BREAKAGE-ATLAS(.zh).md`.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import lean_anchors as la  # noqa: E402

ROOT = HERE.parents[1]
IR_PATH = ROOT / "theories/becoming/results/data/wisdom-ir.json"
TESTS_EN_PATH = ROOT / "theories/becoming/results/data/tests.json"
TESTS_ZH_PATH = ROOT / "theories/becoming/results/data/tests.zh.json"

OUT_WISDOM_KERNEL_EN = ROOT / "theories/becoming/WISDOM-KERNEL.md"
OUT_WISDOM_KERNEL_ZH = ROOT / "theories/becoming/WISDOM-KERNEL.zh.md"
OUT_ROSETTA_EN = ROOT / "theories/becoming/DAOLI-ROSETTA.md"
OUT_ROSETTA_ZH = ROOT / "theories/becoming/DAOLI-ROSETTA.zh.md"
OUT_ATLAS_EN = ROOT / "theories/becoming/BREAKAGE-ATLAS.md"
OUT_ATLAS_ZH = ROOT / "theories/becoming/BREAKAGE-ATLAS.zh.md"

MAX_KERNEL_TOKENS = 1200

BANNED_GREENLIGHT_MODALS = (
    "乃全",
    "必安",
    "永安",
    "万全",
    "恒存",
    "无虞",
    "永保",
    "必成",
    "定胜",
    "无不",
)
EXISTENTIAL_BANNED_MODALS = ("必", "定", "恒", "绝", "皆", "必溃", "必失", "必固")
CONDITIONAL_NECESSITY_MODALS = ("必", "莫能", "不得")
PREMISE_SCOPING_TRIGGERS = ("若", "苟", "凡", "设", "既", "唯", "使")
VALID_MODALITY_CLASSES = frozenset(
    {"conditional_universal", "existential_witness", "impossibility_under_premises", "normative_offer"}
)
OUTCOME_SORT_RANK = {
    "failed": 0,
    "mixed": 1,
    "refused": 2,
    "other": 3,
    "passed": 4,
    "unrun": 5,
}


def count_compact_tokens(text: str) -> int:
    """Deterministic cross-script token budget counter (Latin words + individual CJK chars)."""
    cjk = re.findall(r"[\u4e00-\u9fff]", text)
    non_cjk = re.sub(r"[\u4e00-\u9fff]", " ", text)
    words = re.findall(r"[A-Za-z0-9_./:-]+", non_cjk)
    return len(cjk) + len(words)


def lint_classical_crest(
    entry_id: str,
    crest: dict[str, Any] | str | None,
    modality_class: str,
    rule2_caveat: str,
) -> list[str]:
    """Validate non-canonical Classical Chinese mnemonic crest against anti-overclaim rules."""
    errors: list[str] = []
    if crest is None:
        return errors
    if isinstance(crest, str):
        text = crest.strip()
        canonical_flag = False
    elif isinstance(crest, dict):
        text = str(crest.get("text", "")).strip()
        canonical_flag = bool(crest.get("canonical", False))
        if canonical_flag:
            errors.append(f"{entry_id}: crest.canonical must be false (文言简铭 is non-canonical)")
    else:
        return [f"{entry_id}: crest must be object or string"]

    if not text:
        return errors
    if modality_class not in VALID_MODALITY_CLASSES:
        errors.append(f"{entry_id}: invalid modality_class {modality_class!r}")
        return errors

    for bad in BANNED_GREENLIGHT_MODALS:
        if bad in text:
            errors.append(f"{entry_id}: banned green-light overclaim {bad!r} in classical crest {text!r}")

    if modality_class == "existential_witness":
        for bad in EXISTENTIAL_BANNED_MODALS:
            if bad in text:
                errors.append(
                    f"{entry_id}: existential_witness crest {text!r} must not use necessity modal {bad!r}"
                )
    elif modality_class in ("conditional_universal", "impossibility_under_premises"):
        if any(m in text for m in CONDITIONAL_NECESSITY_MODALS):
            has_trigger = any(t in text for t in PREMISE_SCOPING_TRIGGERS)
            if not has_trigger:
                errors.append(
                    f"{entry_id}: necessity modal in crest {text!r} requires explicit premise trigger ({', '.join(PREMISE_SCOPING_TRIGGERS[:6])}...)"
                )
            if not rule2_caveat.strip():
                errors.append(
                    f"{entry_id}: necessity modal in crest {text!r} requires non-empty rule2_empirical_caveat"
                )
    return errors


def load_tests_index(repo_root: Path = ROOT) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    en_path = repo_root / "theories/becoming/results/data/tests.json"
    zh_path = repo_root / "theories/becoming/results/data/tests.zh.json"
    en_map: dict[str, dict[str, Any]] = {}
    zh_map: dict[str, dict[str, Any]] = {}
    if en_path.is_file():
        raw = json.loads(en_path.read_text(encoding="utf-8"))
        items = raw.get("tests", raw) if isinstance(raw, dict) else raw
        if isinstance(items, list):
            for t in items:
                if isinstance(t, dict) and t.get("id"):
                    en_map[str(t["id"])] = t
        elif isinstance(items, dict):
            for k, v in items.items():
                if isinstance(v, dict):
                    en_map[str(k)] = v
    # Start zh_map from en_map so tests that ran in EN but lack a Chinese gloss keep their
    # real outcome (e.g. `no-verdict` / `passed` / `failed`) rather than falling back to `unrun`.
    zh_map = {tid: dict(entry) for tid, entry in en_map.items()}
    if zh_path.is_file():
        raw = json.loads(zh_path.read_text(encoding="utf-8"))
        items = raw.get("lines", raw.get("tests", raw)) if isinstance(raw, dict) else raw
        if isinstance(items, list):
            for t in items:
                if isinstance(t, dict) and t.get("id"):
                    tid = str(t["id"])
                    merged = dict(en_map.get(tid, {}))
                    merged.update(t)
                    zh_map[tid] = merged
        elif isinstance(items, dict):
            for k, v in items.items():
                if isinstance(v, dict):
                    tid = str(k)
                    merged = dict(en_map.get(tid, {}))
                    merged.update(v)
                    zh_map[tid] = merged
    return en_map, zh_map


def format_failure_strip(
    test_ids: list[str],
    tests_map: dict[str, dict[str, Any]],
    *,
    zh: bool = False,
) -> str:
    if not test_ids:
        return "无绑定实测条目（见规则 2 否证条件）。" if zh else "No bound empirical test IDs (see Rule 2 falsifier)."
    rows: list[tuple[int, str, str, str]] = []
    counts: dict[str, int] = {}
    for tid in test_ids:
        t = tests_map.get(tid, {})
        outcome = str(t.get("outcome", t.get("status", "unrun"))).lower()
        rank = OUTCOME_SORT_RANK.get(outcome, 3)
        counts[outcome] = counts.get(outcome, 0) + 1
        note = str(t.get("gloss", t.get("summary", t.get("finding", t.get("name", t.get("title", "")))))).strip()
        # Strip inline markdown links before truncation so slicing never emits a broken relative target
        note = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", note)
        if len(note) > 100:
            note = note[:97] + "..."
        rows.append((rank, tid, outcome, note))
    rows.sort(key=lambda r: (r[0], r[1]))
    badge = ", ".join(f"{k}={v}" for k, v in sorted(counts.items(), key=lambda kv: OUTCOME_SORT_RANK.get(kv[0], 3)))
    top = "; ".join(f"`{tid}` ({out}): {note}" if note else f"`{tid}` ({out})" for _, tid, out, note in rows[:3])
    link = "[TESTS.zh.md](../../TESTS.zh.md)" if zh else "[TESTS.md](../../TESTS.md)"
    return f"{badge} — {top} ({link})"


def verify_ir(data: dict[str, Any], repo_root: Path = ROOT, *, strict_sha: bool = True) -> tuple[list[str], dict[str, la.VerifiedAnchor]]:
    """Fail-closed verification of `wisdom-ir.json` schema, Lean anchors, tests, Firewall 2, and modal linter."""
    errors: list[str] = []
    if data.get("schema_version") != 3:
        errors.append(f"Expected schema_version=3, got {data.get('schema_version')!r}")

    atoms = data.get("atoms", [])
    firewalls = data.get("firewalls", [])
    normative = data.get("normative_commitments", [])
    breakage = data.get("breakage_atlas", [])

    if not isinstance(atoms, list) or not atoms:
        errors.append("atoms must be a non-empty list")
    if not isinstance(firewalls, list) or len(firewalls) < 2:
        errors.append("firewalls must list both Firewall 1 (Rule 2) and Firewall 2 (not_entails)")
    if not isinstance(normative, list) or not normative:
        errors.append("normative_commitments must be a non-empty list (Stratum 3)")

    # Collect every declared Lean anchor across atoms, firewalls, and breakage atlas
    all_anchors: list[str] = []
    for entry in list(atoms) + list(firewalls) + list(breakage):
        if isinstance(entry, dict):
            for a in entry.get("lean_anchors") or []:
                all_anchors.append(str(a))

    resolved, missing = la.resolve_anchors_with_signatures(all_anchors, repo_root=repo_root, strict_sha=strict_sha)
    for m in sorted(set(missing)):
        errors.append(f"Unverified Lean anchor (missing from passed receipts or stale sha256): {m}")

    tests_en, _ = load_tests_index(repo_root)
    seen_ids: set[str] = set()

    for entry in atoms:
        eid = str(entry.get("id", "<missing>"))
        if eid in seen_ids:
            errors.append(f"Duplicate atom id: {eid}")
        seen_ids.add(eid)
        for req in ("kernel_slot", "en_name", "zh_name", "plain_en", "plain_zh", "modality_class", "rule2_empirical_caveat"):
            if not str(entry.get(req, "")).strip():
                errors.append(f"{eid}: missing required field {req!r}")
        if not (entry.get("lean_anchors") or []):
            errors.append(f"{eid}: Stratum-1 atom must declare >= 1 verified lean_anchor")
        for tid in entry.get("test_ids") or []:
            if tests_en and str(tid) not in tests_en:
                errors.append(f"{eid}: unknown test_id {tid!r} not in tests.json")
        errors.extend(
            lint_classical_crest(
                eid,
                entry.get("crest"),
                str(entry.get("modality_class", "")),
                str(entry.get("rule2_empirical_caveat", "")),
            )
        )

    for fw in firewalls:
        fid = str(fw.get("id", "<missing-fw>"))
        if fw.get("lean_anchors") and fw.get("role") != "negative_firewall":
            errors.append(f"{fid}: firewall carrying lean_anchors must set role='negative_firewall'")
        errors.extend(
            lint_classical_crest(
                fid,
                fw.get("crest"),
                str(fw.get("modality_class", "impossibility_under_premises")),
                str(fw.get("rule2_empirical_caveat", fw.get("plain_en", ""))),
            )
        )

    # FIREWALL 2 HARD SCHEMA LOCK: Stratum-3 normative commitments CANNOT carry lean_anchors!
    for nc in normative:
        nid = str(nc.get("id", "<missing-norm>"))
        if nc.get("lean_anchors"):
            errors.append(
                f"FIREWALL_2_VIOLATION ({nid}): Stratum-3 normative commitment must NOT declare lean_anchors (got {nc.get('lean_anchors')!r})"
            )
        errors.extend(
            lint_classical_crest(
                nid,
                nc.get("crest"),
                "normative_offer",
                str(nc.get("rule2_empirical_caveat", "Normative offer held openly outside dynamics.")),
            )
        )

    return errors, resolved


GENERATED_HEADER = (
    "<!-- Generated by tools/research/research.py render (tools/research/wisdom_ir.py) "
    "from theories/becoming/results/data/wisdom-ir.json; do not hand-edit. -->"
)


def _cell(text: str) -> str:
    return " ".join(str(text).replace("|", "\\|").split())


def render_wisdom_kernel(data: dict[str, Any], resolved: dict[str, la.VerifiedAnchor], *, zh: bool = False) -> str:
    """Render compact <=1,200-token executive kernel card (compiled strictly from wisdom-ir.json)."""
    lines: list[str] = [GENERATED_HEADER, ""]
    if zh:
        lines += [
            "# 道理最小形式核（`WISDOM-KERNEL` · 编译精要）",
            "",
            "[首页](../../README.zh.md) · [English](WISDOM-KERNEL.md) · [纯数学核 `KERNEL`](KERNEL.zh.md) · [对照表 `DAOLI-ROSETTA`](DAOLI-ROSETTA.zh.md) · [破缺图谱 `BREAKAGE-ATLAS`](BREAKAGE-ATLAS.zh.md) · [道理读本](THE-MAP-OF-WISDOM.zh.md)",
            "",
            "> **AI 自动编译自 `wisdom-ir.json`（严格受 `≤ 1,200` tokens 预算约束）。** 三级权威序：一级 = 已核验 Lean 4 签名 → 二级 = 受控中/英精确前提 → 三级 = 非规范文言简铭（经词法模态检查，仅作记忆徽记）。",
            "",
            "## 三阶两墙一平面",
            "",
            "- **一阶（纯数学双核 + 形式综合层）：** `Core I`（`5` 锚定文件于 `16` 模块 0 公理 `Init` `L0-kernel`）+ `Core II`（`OperationalSpace`，由独立 `UniversalKernel` 向下引用）+ `ConstructiveSynthesis`（七大形式综合支柱）。",
            "- **防火墙 1（规则 2）：** 定理只对满足前提者成立；有限通过前缀永不证成现实系统永恒满足前提，全部败绩原样保留。",
            "- **二阶（经验检验与对齐工程）：** 统一运行时 `tools/daoli.py`（`83` 项 `-O` 单测）、压力测试失败墙与 `TESTS.zh.md` 经验检验。",
            "- **防火墙 2（`not_entails`）：** 任何不读评价参数、在同动力学 `d` 可满足且容许反参数 `v₀` 的纯动力学定律，皆不蕴含全参数评价目标。",
            "- **三阶（公开规范承诺 `生生`）：** 计单向损、护未来可续；经 Schema 锁死，严禁挂载 `lean_anchors`。",
            "- **正交平面（测绘道理 / Wisdom）：** 跨学科、跨传统与文言翻译层（下表 `K1–K10` 为翻译槽位，各自锚点公理标牌自动取自回执）。",
            "",
            "## 最小不变量总览",
            "",
            "| 槽位 | 名称 | 核心命题（受控中文） | 首选 Lean 锚点（公理） | 文言简铭（非规范） |",
            "|---|---|---|---|---|",
        ]
        for a in data.get("atoms", []):
            anchor = (a.get("lean_anchors") or [""])[0]
            badge = resolved[anchor].axiom_badge() if anchor in resolved else ""
            crest = (a.get("crest") or {}).get("text", "") if isinstance(a.get("crest"), dict) else str(a.get("crest") or "")
            lines.append(f"| `{a['kernel_slot']}` | {_cell(a['zh_name'])} | {_cell(a.get('brief_zh') or a['plain_zh'])} | `{anchor}` ({badge}) | {_cell(crest)} |")
        lines += ["", "## 规范地平线（三阶 · 无 `lean_anchors`）", ""]
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **{nc['zh_name']}**：{nc.get('brief_zh') or nc['plain_zh']}（非规范铭：`{crest}`）")
    else:
        lines += [
            "# Wisdom Minimal Formal Kernel (`WISDOM-KERNEL` · Compiled Brief)",
            "",
            "[Home](../../README.md) · [中文](WISDOM-KERNEL.zh.md) · [Pure Math `KERNEL`](KERNEL.md) · [`DAOLI-ROSETTA`](DAOLI-ROSETTA.md) · [`BREAKAGE-ATLAS`](BREAKAGE-ATLAS.md) · [Map of Wisdom](THE-MAP-OF-WISDOM.md)",
            "",
            "> **AI auto-compiled from `wisdom-ir.json` (hard CI ceiling: `<= 1,200` tokens).** Authority order: Tier 1 = verified Lean 4 signature -> Tier 2 = Controlled EN/ZH premises -> Tier 3 = non-canonical Classical Chinese crest (lexical modal check only).",
            "",
            "## 3 Strata + 2 Firewalls + 1 Orthogonal Plane",
            "",
            "- **Stratum 1 (Dual Core + Formal Synthesis):** `Core I` (5 anchor files in 16-mod 0-ax `Init` `L0-kernel`) + `Core II` (`OperationalSpace`, imported by separate `UniversalKernel`) + 7-pillar `ConstructiveSynthesis`.",
            "- **Firewall 1 (Rule 2):** Theorems hold only of systems meeting premises; finite passing prefixes never certify eternal satisfaction (`TESTS.md`).",
            "- **Stratum 2 (Empirical & Alignment Engineering):** Unified `tools/daoli.py` runtime (`83` `-O` tests), neural stress walls, and frozen empirical tests.",
            "- **Firewall 2 (`not_entails`):** Any parameter-independent law satisfiable at `d` with a same-`d` counter-parameter `v₀` never entails the evaluative target.",
            "- **Stratum 3 (Open Normative Offer `生生`):** Counting one-way losses, keeping futures open; schema-locked against `lean_anchors`.",
            "- **Orthogonal Plane (Mapping 道理 / Wisdom):** Cross-discipline, cross-tradition, and Classical Chinese translation layer (`K1-K10` are translation slots; axiom badges come from receipts).",
            "",
            "## Minimal Invariants",
            "",
            "| Slot | Name | Controlled Statement | Primary Lean Anchor (Axioms) | Crest (Non-Canonical) |",
            "|---|---|---|---|---|",
        ]
        for a in data.get("atoms", []):
            anchor = (a.get("lean_anchors") or [""])[0]
            badge = resolved[anchor].axiom_badge() if anchor in resolved else ""
            crest = (a.get("crest") or {}).get("text", "") if isinstance(a.get("crest"), dict) else str(a.get("crest") or "")
            lines.append(f"| `{a['kernel_slot']}` | {_cell(a['en_name'])} | {_cell(a.get('brief_en') or a['plain_en'])} | `{anchor}` ({badge}) | {_cell(crest)} |")
        lines += ["", "## Normative Horizon (Stratum 3 · Zero `lean_anchors`)", ""]
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **{nc['en_name']}**: {nc.get('brief_en') or nc['plain_en']} (crest: `{crest}`)")
    return "\n".join(lines) + "\n"


def _anchor_link(anc: str, info: la.VerifiedAnchor | None) -> str:
    if info and info.source_rel:
        frag = f"#L{info.line_start}-L{info.line_end}" if info.line_start and info.line_end else ""
        return f"[`{anc}`](../../{info.source_rel}{frag}) (`{info.axiom_badge()}`)"
    if info:
        return f"`{anc}` (`{info.axiom_badge()}`)"
    return f"`{anc}`"


def render_breakage_atlas(data: dict[str, Any], resolved: dict[str, la.VerifiedAnchor], *, zh: bool = False) -> str:
    """Render the single unified substrate Breakage Atlas (`L0/L1` vs `L2` vs `L3`)."""
    lines: list[str] = [GENERATED_HEADER, ""]
    if zh:
        lines += [
            "# 跨基底破缺周期表（`BREAKAGE-ATLAS` · 唯一权威编译版）",
            "",
            "[首页](../../README.zh.md) · [English](BREAKAGE-ATLAS.md) · [纯数学核 `KERNEL`](KERNEL.zh.md) · [`WISDOM-KERNEL`](WISDOM-KERNEL.zh.md) · [`DAOLI-ROSETTA`](DAOLI-ROSETTA.zh.md)",
            "",
            "> **AI 自动编译自 `wisdom-ir.json` 与已通过验证的 Lean 4 收据。** 取代此前分散在多处的静态周期表；各锚点直接链接至对应 Lean 4 源码行与收据公理标牌，精确前提以所链源码签名为准。",
            "",
            "| 象限 / 层级 | 结构定律或破缺 | 经典 `L2` 表现 | 量子非对易 `L3` 表现 | 已核验 Lean 锚点（公理与源码行） |",
            "|---|---|---|---|---|",
        ]
        for row in data.get("breakage_atlas", []):
            anchors_fmt = [_anchor_link(a, resolved.get(a)) for a in row.get("lean_anchors") or []]
            lines.append(
                f"| `{row['quadrant']}` | {_cell(row['zh_title'])} | {_cell(row['l2_zh'])} | {_cell(row['l3_zh'])} | {_cell(' ; '.join(anchors_fmt))} |"
            )
    else:
        lines += [
            "# Cross-Substrate Breakage Atlas (`BREAKAGE-ATLAS` · Single Compiled Table)",
            "",
            "[Home](../../README.md) · [中文](BREAKAGE-ATLAS.zh.md) · [Pure Math `KERNEL`](KERNEL.md) · [`WISDOM-KERNEL`](WISDOM-KERNEL.md) · [`DAOLI-ROSETTA`](DAOLI-ROSETTA.md)",
            "",
            "> **AI auto-compiled from `wisdom-ir.json` and passed Lean 4 receipts.** Replaces the previously scattered static periodic tables; every anchor links directly to its verified Lean 4 source lines and receipt axiom badge, and exact hypotheses are governed by those linked Lean 4 declarations.",
            "",
            "| Quadrant | Law or Non-Commutative Break | Classical `L2` | Quantum `L3` | Verified Lean Anchors (Axioms & Source Lines) |",
            "|---|---|---|---|---|",
        ]
        for row in data.get("breakage_atlas", []):
            anchors_fmt = [_anchor_link(a, resolved.get(a)) for a in row.get("lean_anchors") or []]
            lines.append(
                f"| `{row['quadrant']}` | {_cell(row['en_title'])} | {_cell(row['l2_en'])} | {_cell(row['l3_en'])} | {_cell(' ; '.join(anchors_fmt))} |"
            )
    return "\n".join(lines) + "\n"


def render_rosetta(
    data: dict[str, Any],
    resolved: dict[str, la.VerifiedAnchor],
    tests_map: dict[str, dict[str, Any]],
    *,
    zh: bool = False,
) -> str:
    """Render full Orthogonal Plane `DAOLI-ROSETTA(.zh).md` with auto-pulled Lean signatures & failure strips."""
    lines: list[str] = [GENERATED_HEADER, ""]
    if zh:
        lines += [
            "# 道理罗塞塔石碑（`DAOLI-ROSETTA` · 正交翻译平面）",
            "",
            "[首页](../../README.zh.md) · [English](DAOLI-ROSETTA.md) · [纯数学核 `KERNEL`](KERNEL.zh.md) · [精要 `WISDOM-KERNEL`](WISDOM-KERNEL.zh.md) · [破缺图谱 `BREAKAGE-ATLAS`](BREAKAGE-ATLAS.zh.md) · [对照表](results/atlas/CROSSWALK.zh.md)",
            "",
            "> **AI 自动编译自 `wisdom-ir.json`。** 本页属于**正交翻译平面**。三级权威序：**(1) 已通过收据验证的 Lean 4 签名** → **(2) 受控现代中文/英文精确表述** → **(3) 非规范文言简铭**（经词法模态检查器校验，绝不替代精确前提）。",
            "",
            "## 总览：双核不变量与防火墙（含非规范文言简铭）",
            "",
            "| 槽位 | 名称 | 非规范文言简铭 | 受控中文精要 | 首选 Lean 锚点 | 实测失败优先条带 |",
            "|---|---|---|---|---|---|",
        ]
        for a in data.get("atoms", []):
            anchor = (a.get("lean_anchors") or [""])[0]
            crest = (a.get("crest") or {}).get("text", "") if isinstance(a.get("crest"), dict) else str(a.get("crest") or "")
            strip = format_failure_strip(a.get("test_ids") or [], tests_map, zh=True)
            lines.append(f"| `{a['kernel_slot']}` | [{_cell(a['zh_name'])}](#{a['id']}) | {_cell(crest)} | {_cell(a['plain_zh'])} | `{anchor}` | {_cell(strip)} |")
        lines += ["", "## 逐条详录（Lean 自动签名 + 实测败绩 + 跨范式对照）", ""]
        for a in data.get("atoms", []):
            crest = (a.get("crest") or {}).get("text", "") if isinstance(a.get("crest"), dict) else str(a.get("crest") or "")
            lines += [
                f"<a id=\"{a['id']}\"></a>",
                f"### `{a['kernel_slot']}` · {a['zh_name']}（{a['en_name']}）",
                "",
                f"- **非规范文言简铭（三级辅助，经词法模态检查）：** {crest}",
                f"- **受控中文（二级权威）：** {a['plain_zh']}",
                f"- **规则 2 否证前提：** {a.get('rule2_empirical_caveat_zh') or a['rule2_empirical_caveat']}",
                f"- **实测失败优先条带：** {format_failure_strip(a.get('test_ids') or [], tests_map, zh=True)}",
                "- **一级权威 Lean 4 签名（自动拉取）：**",
            ]
            for anc in a.get("lean_anchors") or []:
                info = resolved.get(anc)
                if info:
                    loc = f"L{info.line_start}-L{info.line_end}" if info.line_start else ""
                    lines.append(f"  - `{anc}` (`{info.axiom_badge()}` · `{info.source_rel}` {loc})")
                    if info.signature:
                        lines.append(f"    ```lean\n    {info.signature}\n    ```")
            if a.get("tier1_zh") or a.get("tier2_zh"):
                lines.append(f"- **行动双阶（未见全势先守其则 → 见道明理因势而行）：** {a.get('tier1_zh', '')} → {a.get('tier2_zh', '')}")
            if a.get("crosswalk_zh"):
                lines.append(f"- **跨传统/学科同异对照（和非同）：** {a['crosswalk_zh']}")
            lines.append("")
        lines += ["## 两道硬防火墙与三阶规范承诺（`生生`）", ""]
        for fw in data.get("firewalls", []):
            crest = (fw.get("crest") or {}).get("text", "") if isinstance(fw.get("crest"), dict) else str(fw.get("crest") or "")
            lines.append(f"- **防火墙 `{fw['id']}` · {fw['zh_name']}**：{fw['plain_zh']}（非规范铭：`{crest}`）")
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **三阶规范 `{nc['id']}` · {nc['zh_name']}（严禁 `lean_anchors`）**：{nc['plain_zh']}（非规范铭：`{crest}`）")
    else:
        lines += [
            "# The Daoli / Wisdom Rosetta (`DAOLI-ROSETTA` · Orthogonal Translation Plane)",
            "",
            "[Home](../../README.md) · [中文](DAOLI-ROSETTA.zh.md) · [Pure Math `KERNEL`](KERNEL.md) · [Brief `WISDOM-KERNEL`](WISDOM-KERNEL.md) · [`BREAKAGE-ATLAS`](BREAKAGE-ATLAS.md) · [Crosswalk](results/atlas/CROSSWALK.md)",
            "",
            "> **AI auto-compiled from `wisdom-ir.json`.** Orthogonal translation plane. Strict 3-tier authority order: **(1) Verified Lean 4 signature** -> **(2) Controlled EN/ZH statement** -> **(3) Non-canonical Classical Chinese mnemonic crest** (lexical modal-checked; never governs exact premises).",
            "",
            "## Dual-Core Minimal Invariants Overview",
            "",
            "| Slot | Name | Non-Canonical Crest | Controlled Statement | Primary Lean Anchor | Empirical Failure-First Strip |",
            "|---|---|---|---|---|---|",
        ]
        for a in data.get("atoms", []):
            anchor = (a.get("lean_anchors") or [""])[0]
            crest = (a.get("crest") or {}).get("text", "") if isinstance(a.get("crest"), dict) else str(a.get("crest") or "")
            strip = format_failure_strip(a.get("test_ids") or [], tests_map, zh=False)
            lines.append(f"| `{a['kernel_slot']}` | [{_cell(a['en_name'])}](#{a['id']}) | {_cell(crest)} | {_cell(a['plain_en'])} | `{anchor}` | {_cell(strip)} |")
        lines += ["", "## Detailed Entries (Auto-Pulled Lean Signatures + Failure Strips + Crosswalk)", ""]
        for a in data.get("atoms", []):
            crest = (a.get("crest") or {}).get("text", "") if isinstance(a.get("crest"), dict) else str(a.get("crest") or "")
            lines += [
                f"<a id=\"{a['id']}\"></a>",
                f"### `{a['kernel_slot']}` · {a['en_name']} ({a['zh_name']})",
                "",
                f"- **Non-Canonical Mnemonic Crest (Tier 3, lexical modal-checked):** {crest}",
                f"- **Controlled English (Tier 2):** {a['plain_en']}",
                f"- **Rule 2 Empirical Caveat / Falsifier:** {a['rule2_empirical_caveat']}",
                f"- **Empirical Failure-First Strip:** {format_failure_strip(a.get('test_ids') or [], tests_map, zh=False)}",
                "- **Tier 1 Verified Lean 4 Signatures (auto-pulled):**",
            ]
            for anc in a.get("lean_anchors") or []:
                info = resolved.get(anc)
                if info:
                    loc = f"L{info.line_start}-L{info.line_end}" if info.line_start else ""
                    lines.append(f"  - `{anc}` (`{info.axiom_badge()}` · `{info.source_rel}` {loc})")
                    if info.signature:
                        lines.append(f"    ```lean\n    {info.signature}\n    ```")
            if a.get("tier1_en") or a.get("tier2_en"):
                lines.append(f"- **Two-Tier Action Guide (Guardrail -> Direct Reason):** {a.get('tier1_en', '')} -> {a.get('tier2_en', '')}")
            if a.get("crosswalk_en"):
                lines.append(f"- **Cross-Paradigm Overlap & Divergence (`和非同`):** {a['crosswalk_en']}")
            lines.append("")
        lines += ["## Two Hard Firewalls & Stratum-3 Normative Horizon (`生生`)", ""]
        for fw in data.get("firewalls", []):
            crest = (fw.get("crest") or {}).get("text", "") if isinstance(fw.get("crest"), dict) else str(fw.get("crest") or "")
            lines.append(f"- **Firewall `{fw['id']}` · {fw['en_name']}**: {fw['plain_en']} (crest: `{crest}`)")
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **Stratum 3 `{nc['id']}` · {nc['en_name']} (zero `lean_anchors`)**: {nc['plain_en']} (crest: `{crest}`)")
    return "\n".join(lines) + "\n"


def render_all(data: dict[str, Any], repo_root: Path = ROOT, *, strict_sha: bool = True) -> tuple[dict[Path, str], list[str]]:
    errors, resolved = verify_ir(data, repo_root=repo_root, strict_sha=strict_sha)
    if errors:
        return {}, errors
    tests_en, tests_zh = load_tests_index(repo_root)
    wk_en = render_wisdom_kernel(data, resolved, zh=False)
    wk_zh = render_wisdom_kernel(data, resolved, zh=True)
    tok_en = count_compact_tokens(wk_en)
    tok_zh = count_compact_tokens(wk_zh)
    if tok_en > MAX_KERNEL_TOKENS:
        errors.append(f"WISDOM-KERNEL.md exceeds token budget: {tok_en} > {MAX_KERNEL_TOKENS}")
    if tok_zh > MAX_KERNEL_TOKENS:
        errors.append(f"WISDOM-KERNEL.zh.md exceeds token budget: {tok_zh} > {MAX_KERNEL_TOKENS}")
    if errors:
        return {}, errors
    outputs = {
        repo_root / "theories/becoming/WISDOM-KERNEL.md": wk_en,
        repo_root / "theories/becoming/WISDOM-KERNEL.zh.md": wk_zh,
        repo_root / "theories/becoming/DAOLI-ROSETTA.md": render_rosetta(data, resolved, tests_en, zh=False),
        repo_root / "theories/becoming/DAOLI-ROSETTA.zh.md": render_rosetta(data, resolved, tests_zh or tests_en, zh=True),
        repo_root / "theories/becoming/BREAKAGE-ATLAS.md": render_breakage_atlas(data, resolved, zh=False),
        repo_root / "theories/becoming/BREAKAGE-ATLAS.zh.md": render_breakage_atlas(data, resolved, zh=True),
    }
    return outputs, []


def inputs(repo_root: Path = ROOT) -> list[Path]:
    """Input paths read by wisdom_ir.render() for research.py's input snapshot."""
    ir = repo_root / "theories/becoming/results/data/wisdom-ir.json"
    if not ir.is_file():
        return []
    out = [ir]
    for rel in ("theories/becoming/results/data/tests.json", "theories/becoming/results/data/tests.zh.json"):
        p = repo_root / rel
        if p.is_file():
            out.append(p)
    return out


def render(repo_root: Path = ROOT) -> tuple[dict[str, str], list[str]]:
    """Hook for `tools/research/research.py render` and `check --strict-fresh`."""
    ir = repo_root / "theories/becoming/results/data/wisdom-ir.json"
    if not ir.is_file():
        return {}, []
    try:
        data = json.loads(ir.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return {}, [f"wisdom-ir: malformed JSON: {exc}"]
    outputs_abs, errors = render_all(data, repo_root=repo_root)
    if errors:
        return {}, ["wisdom-ir: " + e for e in errors]
    return {p.relative_to(repo_root).as_posix(): body for p, body in outputs_abs.items()}, []


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify and compile wisdom-ir.json outputs.")
    parser.add_argument("--data", type=Path, default=IR_PATH)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--render", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    if not (args.verify or args.render or args.check):
        args.verify = True

    data = json.loads(args.data.read_text(encoding="utf-8"))
    outputs, errors = render_all(data, repo_root=ROOT)
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1

    if args.render:
        for path, content in outputs.items():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        print(f"Rendered {len(outputs)} compiled IR pages cleanly.")
        return 0

    if args.check:
        stale: list[str] = []
        for path, expected in outputs.items():
            if not path.is_file() or path.read_text(encoding="utf-8") != expected:
                stale.append(path.relative_to(ROOT).as_posix())
        if stale:
            print(f"ERROR: Stale compiled IR pages: {', '.join(stale)}", file=sys.stderr)
            return 1
        print(f"OK: All {len(outputs)} compiled IR pages verified byte-for-byte.")
        return 0

    print(
        f"OK: wisdom-ir.json verified ({len(data.get('atoms', []))} atoms, "
        f"WISDOM-KERNEL EN={count_compact_tokens(outputs[OUT_WISDOM_KERNEL_EN])} tok, "
        f"ZH={count_compact_tokens(outputs[OUT_WISDOM_KERNEL_ZH])} tok)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
