#!/usr/bin/env python3
"""Canonical Wisdom IR compiler, Firewall-2 schema lock, and Level-2 Classical Chinese modal linter.

AI-written (28 November 2026). Pure Python 3 standard library.
Single compiler driving the 4-register architecture from
`theories/becoming/results/data/wisdom-ir.json`:
  - Auto-pulls exact Lean header signatures, line links, and axiom badges from passed
    verification receipts via `tools/research/lean_anchors.py`.
  - Auto-joins empirical `tests.json` / `tests.zh.json` outcomes sorted failures-first.
  - Enforces Firewall-2 schema lock: Normative Orientation (`向〔生〕`) `normative_commitments[]` CANNOT carry
    non-empty `lean_anchors` (physically blocking proof-halo laundering).
  - Enforces the Level-2 Classical Chinese (`classical_zh`) unqualified-modal linter:
    hard-bans green-light overclaims (`乃全`, `必安`, `万全`, `恒存`, etc.), bans necessity
    modals (`必`, `定`, `恒`, `绝`, `皆`) on `existential_witness` entries, and requires
    explicit premise-scoping triggers (`若`, `苟`, `凡`, `设`, etc.) plus non-empty
    `rule2_empirical_caveat` on conditional/impossibility entries using `必`/`莫能`/`不得`.
  - Counts the compiled `WISDOM-KERNEL.md` (+ `.zh.md`) in tokens and prints the count as information; no count
    fails (row NW: Ren's word of 30 November 2026, no hard limit on how many words a thing needs).
  - Renders `theories/becoming/daoli/WISDOM-KERNEL(.zh).md`, `theories/becoming/daoli/DAOLI-ROSETTA(.zh).md`,
    and `theories/becoming/daoli/BREAKAGE-ATLAS(.zh).md`.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import lean_anchors as la, live_metrics, wisdom  # noqa: E402

IR_PATH = ROOT / "theories/becoming/results/data/wisdom-ir.json"

OUT_WISDOM_KERNEL_EN = ROOT / "theories/becoming/daoli/WISDOM-KERNEL.md"
OUT_WISDOM_KERNEL_ZH = ROOT / "theories/becoming/daoli/WISDOM-KERNEL.zh.md"
OUT_ROSETTA_EN = ROOT / "theories/becoming/daoli/DAOLI-ROSETTA.md"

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
    """Deterministic cross-script token counter (Latin words + individual CJK chars), reported as information."""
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
    link = "[TESTS.zh.md](../../../TESTS.zh.md)" if zh else "[TESTS.md](../../../TESTS.md)"
    return f"{badge} — {top} ({link})"


def interpolate_metrics(data: dict[str, Any], repo_root: Path = ROOT) -> dict[str, Any]:
    """Expand string values throughout the IR without modifying the source document."""
    fill = live_metrics.template_renderer(repo_root, strict=True)

    def expand(value):
        if isinstance(value, dict):
            return {key: expand(item) for key, item in value.items()}
        if isinstance(value, list):
            return [expand(item) for item in value]
        if isinstance(value, str) and "{{" in value:
            return fill(value)
        return value

    return expand(data)


def _prepare_ir(data, repo_root, strict_sha):
    try:
        data = interpolate_metrics(data, repo_root)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return data, [f"wisdom-ir live metric: {exc}"], {}
    errors, resolved = _verify_fields(data, repo_root, strict_sha)
    return data, errors, resolved


def verify_ir(data: dict[str, Any], repo_root: Path = ROOT, *, strict_sha: bool = True) -> tuple[list[str], dict[str, la.VerifiedAnchor]]:
    """Verify interpolated schema fields, register exclusivity, Lean anchors, tests, Firewall 2 and crest modality."""
    _, errors, resolved = _prepare_ir(data, repo_root, strict_sha)
    return errors, resolved


def _verify_fields(data, repo_root, strict_sha):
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
        errors.append("normative_commitments must be a non-empty list (Normative Orientation)")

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
        if entry.get("register") != "formal" or entry.get("non_canonical"):
            errors.append(f"{eid}: Formal atom must have register='formal' and non_canonical absent/false (got {entry.get('register')!r})")
        for req in ("kernel_slot", "en_name", "zh_name", "plain_en", "plain_zh", "modality_class", "rule2_empirical_caveat"):
            if not str(entry.get(req, "")).strip():
                errors.append(f"{eid}: missing required field {req!r}")
        if not (entry.get("lean_anchors") or []):
            errors.append(f"{eid}: Formal atom must declare >= 1 verified lean_anchor")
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
        if fw.get("register") != "formal" or fw.get("non_canonical"):
            errors.append(f"{fid}: Firewall entry must have register='formal' and non_canonical absent/false (got {fw.get('register')!r})")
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

    # FIREWALL 2 HARD SCHEMA LOCK: Normative commitments CANNOT carry lean_anchors!
    for nc in normative:
        nid = str(nc.get("id", "<missing-norm>"))
        if nc.get("register") != "normative":
            errors.append(f"{nid}: Normative commitment must declare register='normative' (got {nc.get('register')!r})")
        if nc.get("lean_anchors"):
            errors.append(
                f"FIREWALL_2_VIOLATION ({nid}): Normative commitment must NOT declare lean_anchors (got {nc.get('lean_anchors')!r})"
            )
        errors.extend(
            lint_classical_crest(
                nid,
                nc.get("crest"),
                "normative_offer",
                str(nc.get("rule2_empirical_caveat", "Normative offer held openly outside dynamics.")),
            )
        )

    for row in breakage:
        bid = str(row.get("quadrant", "<missing-breakage>"))
        if row.get("register") != "formal" or row.get("non_canonical"):
            errors.append(f"{bid}: Breakage row must have register='formal' and non_canonical absent/false (got {row.get('register')!r})")
        if not (row.get("lean_anchors") or []):
            errors.append(f"{bid}: Breakage row must declare >= 1 verified lean_anchor")

    return errors, resolved


GENERATED_HEADER = (
    "<!-- Generated by tools/research/research.py render (tools/research/wisdom_ir.py) "
    "from theories/becoming/results/wisdom/; do not hand-edit. -->"
)


def _cell(text: str) -> str:
    return " ".join(str(text).replace("|", "\\|").split())


def render_wisdom_kernel(
    data: dict[str, Any],
    resolved: dict[str, la.VerifiedAnchor],
    *,
    zh: bool = False,
    runtime_tests: str | None = None,
) -> str:
    """Render the compact executive kernel card (compiled strictly from wisdom-ir.json)."""
    rt_tests = runtime_tests if runtime_tests is not None else live_metrics.runtime_metrics(ROOT)["tests"]
    lines: list[str] = [GENERATED_HEADER, ""]
    if zh:
        lines += [
            "# 道理最小形式核（`WISDOM-KERNEL` · 编译精要）",
            "",
            "[首页](../../../README.zh.md) · [English](WISDOM-KERNEL.md) · [纯数学核 `KERNEL`](../KERNEL.zh.md) · [道理地图（总入口）](THE-MAP-OF-WISDOM.zh.md) · [对照表 `DAOLI-ROSETTA`](DAOLI-ROSETTA.zh.md) · [破缺图谱 `BREAKAGE-ATLAS`](BREAKAGE-ATLAS.zh.md) · [文之全图 `Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.zh.md)",
            "",
            "> 哪些变化能影响选择，何时还来得及转向？每一行都给出可核验的定理。Lean 声明列出确切前提，中文陈述解释其含义；文言简铭见[对照表](DAOLI-ROSETTA.zh.md)。",
            "> **桥面层级（第二层精要）：** 第一层规范人类总入口见[`THE-MAP-OF-WISDOM.zh.md`](THE-MAP-OF-WISDOM.zh.md)；第二层编译参考见本页、[`DAOLI-ROSETTA.zh.md`](DAOLI-ROSETTA.zh.md) 与 [`BREAKAGE-ATLAS.zh.md`](BREAKAGE-ATLAS.zh.md)；第三层 `Daoli-Wen 2.0` 编译器与 431 字表规范见 [`DAOLI-WEN-FULL-MAP.zh.md`](DAOLI-WEN-FULL-MAP.zh.md) 与 [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md)。",
            "",
            "## 三域·二不推·公",
            "",
            "- **形式理域（`理 ⊢`：素核与算核）** `L0-kernel` 的 9 个模块含 5 个关系律锚点文件，仅用 `Init` 即可核验，公理依赖为空。核内的 `OperationalSpace` 给出操作模型共用的定律，供 `UniversalKernel` 引用。七组构造见 `ConstructiveSynthesis`。",
            "- **不推一 · 验（规则 2 / 有限前验边界 `⊭`）：** 定理只对满足前提者成立；有限通过前缀永不证成现实系统永恒满足前提，全部败绩原样保留。",
            f"- **经验用域（`用 ▷`：对齐护轨与界限试场）：** 统一运行时 `tools/daoli.py`（`{rt_tests}` 项 `-O` 单测）、边界实验失败墙与 `TESTS.zh.md` 经验检验。",
            "- **不推二 · 独（`not_entails` / `律 ⊭ 义`）：** 不读评价参数的定律，若在 `d` 可满足且同一 `d` 有反参数 `v₀`，就不蕴含该评价目标。",
            "- **规范立向（`向〔生〕 ∅_dyn`：开放规范承诺 `生生`）：** 计单向损、护未来可续；经 Schema 锁死，严禁挂载 `lean_anchors`。",
            f"- **公共桥面（`公 ⇄`：测绘道理 / Wisdom）：** 跨学科、跨传统与文言翻译层（下表 `K1–K{len(data.get('atoms', []))}` 为翻译槽位，各自锚点公理标牌自动取自回执）。",
            "",
            "## 最小不变量总览",
            "",
            "| 槽位 | 名称 | 核心命题（受控中文） | 首选 Lean 锚点（公理） |",
            "|---|---|---|---|",
        ]
        for a in data.get("atoms", []):
            anchor = (a.get("lean_anchors") or [""])[0]
            badge = resolved[anchor].axiom_badge() if anchor in resolved else ""
            lines.append(f"| `{a['kernel_slot']}` | {_cell(a['zh_name'])} | {_cell(a.get('brief_zh') or a['plain_zh'])} | `{anchor}` ({badge}) |")
        lines += ["", "## 规范立向（向〔生〕 · 无 `lean_anchors`）", ""]
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **{nc['zh_name']}**：{nc.get('brief_zh') or nc['plain_zh']}（非规范铭：`{crest}`）")
    else:
        lines += [
            "# Wisdom Minimal Formal Kernel (`WISDOM-KERNEL` · Compiled Brief)",
            "",
            "[Home](../../../README.md) · [中文](WISDOM-KERNEL.zh.md) · [Pure Math `KERNEL`](../KERNEL.md) · [Map of Wisdom (Entrypoint)](THE-MAP-OF-WISDOM.md) · [`DAOLI-ROSETTA`](DAOLI-ROSETTA.md) · [`BREAKAGE-ATLAS`](BREAKAGE-ATLAS.md) · [`Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.md)",
            "",
            "> Which changes can affect a decision, and when is there still time to act? Each row points to a theorem. The Lean declaration gives its exact premises, the English and Chinese statements explain them, and the Classical Chinese line serves as a mnemonic.",
            "> **Bridge Hierarchy (Layer 2 Brief):** Layer 1 canonical human entrypoint is [`THE-MAP-OF-WISDOM.md`](THE-MAP-OF-WISDOM.md); Layer 2 compiled references are this brief, [`DAOLI-ROSETTA.md`](DAOLI-ROSETTA.md), and [`BREAKAGE-ATLAS.md`](BREAKAGE-ATLAS.md); Layer 3 `Daoli-Wen 2.0` compiler & glyph-DAG specs live in [`DAOLI-WEN-FULL-MAP.md`](DAOLI-WEN-FULL-MAP.md) and [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md).",
            "",
            "## Three Registers · Two Proved Non-Entailments (⊭) · Common Ground (⇄)",
            "",
            "- **Formal Theory (`理 ⊢` — Relational Core & Operational Core).** Five files anchor the relational laws in the 9-module, zero-axiom `Init` base (`L0-kernel`). Within the same kernel, `OperationalSpace` supplies laws for operational models and is imported by `UniversalKernel`. `ConstructiveSynthesis` has seven pillars.",
            "- **Non-Entailment 1 (`验`, Rule 2 / Model–World Boundary):** Theorems hold only of systems meeting premises; finite passing prefixes never certify eternal satisfaction (`TESTS.md`).",
            f"- **Empirical Contact (`用 ▷` — Boundary Trials & Alignment Guard):** Unified `tools/daoli.py` runtime (`{rt_tests}` `-O` tests), neural failure-boundary walls, and frozen empirical tests.",
            "- **Non-Entailment 2 (`独`, `not_entails` / Is–Ought Boundary):** Any parameter-independent law satisfiable at `d` with a same-`d` counter-parameter `v₀` never entails the evaluative target.",
            "- **Normative Orientation (`向〔生〕 ∅_dyn` — Open Offer of `生生`):** Counting one-way losses, keeping futures open; schema-locked against `lean_anchors`.",
            f"- **Common Ground (`公 ⇄` — Mapping 道理 / Wisdom):** Cross-discipline, cross-tradition, and Classical Chinese translation layer (`K1-K{len(data.get('atoms', []))}` are translation slots; axiom badges come from receipts).",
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
        lines += ["", "## Normative Orientation (向〔生〕 · Zero `lean_anchors`)", ""]
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **{nc['en_name']}**: {nc.get('brief_en') or nc['plain_en']} (crest: `{crest}`)")
    return "\n".join(lines) + "\n"


def _anchor_link(anc: str, info: la.VerifiedAnchor | None) -> str:
    if info and info.source_rel:
        frag = f"#L{info.line_start}-L{info.line_end}" if info.line_start and info.line_end else ""
        return f"[`{anc}`](../../../{info.source_rel}{frag}) (`{info.axiom_badge()}`)"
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
            "[首页](../../../README.zh.md) · [English](BREAKAGE-ATLAS.md) · [纯数学核 `KERNEL`](../KERNEL.zh.md) · [道理地图（总入口）](THE-MAP-OF-WISDOM.zh.md) · [`WISDOM-KERNEL`](WISDOM-KERNEL.zh.md) · [`DAOLI-ROSETTA`](DAOLI-ROSETTA.zh.md) · [文之全图 `Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.zh.md)",
            "",
            "> 同一条规律在经典概率和量子模型中分别怎样成立？各行对照两种情形。点击 Lean 声明可查看精确前提，旁注列出证明使用的公理。",
            "> **桥面层级（第二层跨基底破缺参考）：** 人类叙事总入口见 [`THE-MAP-OF-WISDOM.zh.md`](THE-MAP-OF-WISDOM.zh.md)；同层精要与跨范式对照见 [`WISDOM-KERNEL.zh.md`](WISDOM-KERNEL.zh.md) 与 [`DAOLI-ROSETTA.zh.md`](DAOLI-ROSETTA.zh.md)；第三层 `Daoli-Wen 2.0` 编译器与 431 字表规范见 [`DAOLI-WEN-FULL-MAP.zh.md`](DAOLI-WEN-FULL-MAP.zh.md) 与 [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md)。",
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
            "[Home](../../../README.md) · [中文](BREAKAGE-ATLAS.zh.md) · [Pure Math `KERNEL`](../KERNEL.md) · [Map of Wisdom (Entrypoint)](THE-MAP-OF-WISDOM.md) · [`WISDOM-KERNEL`](WISDOM-KERNEL.md) · [`DAOLI-ROSETTA`](DAOLI-ROSETTA.md) · [`Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.md)",
            "",
            "> Which laws carry across classical probability and quantum models, and where do their predictions diverge? Each row compares the two settings and links to the Lean declarations with their premises and axioms.",
            "> **Bridge Hierarchy (Layer 2 Substrate Reference):** Canonical human entrypoint is [`THE-MAP-OF-WISDOM.md`](THE-MAP-OF-WISDOM.md); companion Layer 2 references are [`WISDOM-KERNEL.md`](WISDOM-KERNEL.md) and [`DAOLI-ROSETTA.md`](DAOLI-ROSETTA.md); Layer 3 `Daoli-Wen 2.0` compiler & glyph-DAG specs live in [`DAOLI-WEN-FULL-MAP.md`](DAOLI-WEN-FULL-MAP.md) and [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md).",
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
    """Render Common Ground `DAOLI-ROSETTA(.zh).md` with auto-pulled Lean signatures & failure strips."""
    lines: list[str] = [GENERATED_HEADER, ""]
    if zh:
        lines += [
            "# 道理罗塞塔石碑（`DAOLI-ROSETTA` · 公共桥面 `公 ⇄`）",
            "",
            "[首页](../../../README.zh.md) · [English](DAOLI-ROSETTA.md) · [纯数学核 `KERNEL`](../KERNEL.zh.md) · [道理地图（总入口）](THE-MAP-OF-WISDOM.zh.md) · [精要 `WISDOM-KERNEL`](WISDOM-KERNEL.zh.md) · [破缺图谱 `BREAKAGE-ATLAS`](BREAKAGE-ATLAS.zh.md) · [文之全图 `Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.zh.md) · [对照表](../results/atlas/CROSSWALK.zh.md)",
            "",
            "> 从一句熟悉的话出发，沿着对照表回到它所对应的定理。以核验过的 Lean 声明为准，受控的中英文陈述解释定理，文言简铭供记忆。各条目列出适用条件，以及哪些观察会使这一对读失效。",
            "> **桥面层级（第二层跨范式罗塞塔参考）：** 第一层人类叙事总入口见 [`THE-MAP-OF-WISDOM.zh.md`](THE-MAP-OF-WISDOM.zh.md)；第二层编译参考包括本表、[`WISDOM-KERNEL.zh.md`](WISDOM-KERNEL.zh.md) 与 [`BREAKAGE-ATLAS.zh.md`](BREAKAGE-ATLAS.zh.md)；第三层 `Daoli-Wen 2.0` 形式文字系统与编译器规范见 [`DAOLI-WEN-FULL-MAP.zh.md`](DAOLI-WEN-FULL-MAP.zh.md)、[`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md) 与 [`DAOLI-L2-LOSSLESS-SPEC.zh.md`](DAOLI-L2-LOSSLESS-SPEC.zh.md)。",
            "",
            "## 形式数学核的不变量与防火墙（附非规范文言简铭）",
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
                cw_zh = a["crosswalk_zh"].replace("](results/", "](../results/")
                lines.append(f"- **跨传统/学科同异对照（和非同）：** {cw_zh}")
            lines.append("")
        lines += ["## 二不推边界与规范立向承诺（`向〔生〕` · `生生`）", ""]
        for fw in data.get("firewalls", []):
            crest = (fw.get("crest") or {}).get("text", "") if isinstance(fw.get("crest"), dict) else str(fw.get("crest") or "")
            lines.append(f"- **不推边界 `{fw['id']}` · {fw['zh_name']}**：{fw['plain_zh']}（非规范铭：`{crest}`）")
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **规范立向 `{nc['id']}` · {nc['zh_name']}（严禁 `lean_anchors`）**：{nc['plain_zh']}（非规范铭：`{crest}`）")
    else:
        lines += [
            "# The Daoli / Wisdom Rosetta (`DAOLI-ROSETTA` · Common Ground Translation Layer `⇄`)",
            "",
            "[Home](../../../README.md) · [中文](DAOLI-ROSETTA.zh.md) · [Pure Math `KERNEL`](../KERNEL.md) · [Map of Wisdom (Entrypoint)](THE-MAP-OF-WISDOM.md) · [Brief `WISDOM-KERNEL`](WISDOM-KERNEL.md) · [`BREAKAGE-ATLAS`](BREAKAGE-ATLAS.md) · [`Daoli-Wen 2.0`](DAOLI-WEN-FULL-MAP.md) · [Crosswalk](../results/atlas/CROSSWALK.md)",
            "",
            "> Start with a familiar expression and follow it to the corresponding theorem. The verified Lean declaration sets the premises, the controlled English and Chinese statements explain the theorem, and the Classical Chinese line is a mnemonic. Each entry also names an observation that would count against the proposed correspondence.",
            "> **Bridge Hierarchy (Layer 2 Rosetta Reference):** Layer 1 canonical human entrypoint is [`THE-MAP-OF-WISDOM.md`](THE-MAP-OF-WISDOM.md); Layer 2 compiled references are this Rosetta, [`WISDOM-KERNEL.md`](WISDOM-KERNEL.md), and [`BREAKAGE-ATLAS.md`](BREAKAGE-ATLAS.md); Layer 3 `Daoli-Wen 2.0` compiler & glyph-DAG specs live in [`DAOLI-WEN-FULL-MAP.md`](DAOLI-WEN-FULL-MAP.md), [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md), and [`DAOLI-L2-LOSSLESS-SPEC.zh.md`](DAOLI-L2-LOSSLESS-SPEC.zh.md).",
            "",
            "## Invariants and firewalls of the formal mathematical kernel",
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
                cw_en = a["crosswalk_en"].replace("](results/", "](../results/")
                lines.append(f"- **Cross-Paradigm Overlap & Divergence (`和非同`):** {cw_en}")
            lines.append("")
        lines += ["## Two Non-Entailments (`⊭`) & Normative Orientation (`向〔生〕` · `生生`)", ""]
        for fw in data.get("firewalls", []):
            crest = (fw.get("crest") or {}).get("text", "") if isinstance(fw.get("crest"), dict) else str(fw.get("crest") or "")
            lines.append(f"- **Non-Entailment `{fw['id']}` · {fw['en_name']}**: {fw['plain_en']} (crest: `{crest}`)")
        for nc in data.get("normative_commitments", []):
            crest = (nc.get("crest") or {}).get("text", "") if isinstance(nc.get("crest"), dict) else str(nc.get("crest") or "")
            lines.append(f"- **Normative Orientation `{nc['id']}` · {nc['en_name']} (zero `lean_anchors`)**: {nc['plain_en']} (crest: `{crest}`)")
    return "\n".join(lines) + "\n"


def render_all(data: dict[str, Any], repo_root: Path = ROOT, *, strict_sha: bool = True) -> tuple[dict[Path, str], list[str]]:
    data, errors, resolved = _prepare_ir(data, repo_root, strict_sha)
    if errors:
        return {}, errors
    tests_en, tests_zh = load_tests_index(repo_root)
    rt_tests = live_metrics.runtime_metrics(repo_root)["tests"]
    wk_en = render_wisdom_kernel(data, resolved, zh=False, runtime_tests=rt_tests)
    wk_zh = render_wisdom_kernel(data, resolved, zh=True, runtime_tests=rt_tests)
    outputs = {
        repo_root / "theories/becoming/daoli/WISDOM-KERNEL.md": wk_en,
        repo_root / "theories/becoming/daoli/WISDOM-KERNEL.zh.md": wk_zh,
        repo_root / "theories/becoming/daoli/DAOLI-ROSETTA.md": render_rosetta(data, resolved, tests_en, zh=False),
        repo_root / "theories/becoming/daoli/DAOLI-ROSETTA.zh.md": render_rosetta(data, resolved, tests_zh or tests_en, zh=True),
        repo_root / "theories/becoming/daoli/BREAKAGE-ATLAS.md": render_breakage_atlas(data, resolved, zh=False),
        repo_root / "theories/becoming/daoli/BREAKAGE-ATLAS.zh.md": render_breakage_atlas(data, resolved, zh=True),
    }
    return outputs, []


def load_ir(repo_root: Path = ROOT) -> dict[str, Any] | None:
    """Load Schema-v3 wisdom IR from unified results/wisdom/ store, falling back to legacy wisdom-ir.json if present."""
    store_ir = wisdom.load_ir_from_store(repo_root)
    if store_ir is not None:
        return store_ir
    legacy = repo_root / "theories/becoming/results/data/wisdom-ir.json"
    if legacy.is_file():
        return json.loads(legacy.read_text(encoding="utf-8"))
    return None


def inputs(repo_root: Path = ROOT) -> list[Path]:
    """Input paths read by wisdom_ir.render() for research.py's input snapshot."""
    ir_files = wisdom.ir_input_paths(repo_root)
    if ir_files:
        out = list(ir_files)
        try:
            source = wisdom.load_ir_from_store(repo_root)
        except (OSError, ValueError, KeyError, TypeError):
            source = None
    else:
        ir = repo_root / "theories/becoming/results/data/wisdom-ir.json"
        if not ir.is_file():
            return []
        out = [ir]
        try:
            source = json.loads(ir.read_bytes())
        except ValueError:
            source = None
    for rel in ("theories/becoming/results/data/tests.json", "theories/becoming/results/data/tests.zh.json"):
        p = repo_root / rel
        if p.is_file():
            out.append(p)
    if source is not None and "{{" in json.dumps(source):
        out.extend(live_metrics.input_paths(repo_root))
    return list(dict.fromkeys(out))


def render(repo_root: Path = ROOT) -> tuple[dict[str, str], list[str]]:
    """Hook for `tools/research/research.py render` and `check --strict-fresh`."""
    try:
        data = load_ir(repo_root)
    except (OSError, json.JSONDecodeError, ValueError, KeyError, TypeError) as exc:
        return {}, [f"wisdom-ir: malformed source: {exc}"]
    if data is None:
        return {}, []
    outputs_abs, errors = render_all(data, repo_root=repo_root)
    if errors:
        return {}, ["wisdom-ir: " + e for e in errors]
    return {p.relative_to(repo_root).as_posix(): body for p, body in outputs_abs.items()}, []


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify and compile wisdom IR outputs.")
    parser.add_argument("--data", type=Path, default=None)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--render", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    if not (args.verify or args.render or args.check):
        args.verify = True

    if args.data is not None:
        data = json.loads(args.data.read_text(encoding="utf-8"))
    else:
        data = load_ir(ROOT)
        if data is None:
            print("ERROR: Neither results/wisdom/ir.json nor wisdom-ir.json was found.", file=sys.stderr)
            return 1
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
            if not path.is_file() or path.read_bytes() != expected.encode("utf-8"):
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
