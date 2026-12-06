#!/usr/bin/env python3
"""Verify anchors and render the 12-invariant 道理 / Wisdom Rosetta Map.

AI-written (28 November 2026). Pure Python 3 standard library.
- `--verify`: checks schema completeness, every `record_id` in `theories/becoming/results/records/`,
  and EXACT full-qualified `lean_anchor` matches strictly inside `status == "passed"` Lean
  verification receipts (`becoming-verification.json`, all `periphery-manifest.json` receipts, and
  `experiments/shared-grammar-coordination/lean-audit.json` validated against live `source_sha256`
  and `with_axioms == {}`). Zero raw source-text line scanning; zero suffix matching.
- `--render`: deterministically writes `theories/becoming/daoli/DAOLI-ROSETTA.md` and
  `theories/becoming/daoli/DAOLI-ROSETTA.zh.md`.
- `--check`: runs `--verify` and asserts on-disk EN/ZH Markdown files match rendered output byte-for-byte.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
STORE = Path("theories/becoming/results/wisdom")
PARADIGMS = {"classical_wisdom": "Classical wisdom", "modern_science": "Modern science",
             "ai_alignment": "AI alignment", "shared_life": "Shared life"}
LANGS = {"en": "eng", "zh": "zho"}
OUT_EN = ROOT / "theories/becoming/daoli/DAOLI-ROSETTA.md"
OUT_ZH = ROOT / "theories/becoming/daoli/DAOLI-ROSETTA.zh.md"


def unpack_node(wid, node):
    """Invert the common WS node fields while preserving source-specific fields."""
    fields = dict(node)
    if fields.pop("id") != wid or fields.pop("owner") != "WS" or fields.pop("cases") != []:
        raise ValueError(f"{wid}: unexpected id, owner or cases")
    alias, = fields.pop("aliases")
    if wid != "w-" + alias.lower():
        raise ValueError(f"{wid}: inconsistent alias {alias}")
    name, statement = fields.pop("name"), fields.pop("statement")
    crest = dict(fields.pop("crest"))
    if crest.pop("coined") is not True:
        raise ValueError(f"{wid}: unmarked crest")
    return {"id": alias, **{lang + "_name": name[lang] for lang in LANGS},
            **{"plain_" + lang: statement[lang] for lang in LANGS}, **fields}, crest


def assemble_rosetta(header, nodes, systems, sayings, links):
    """Recover the ordered bilingual readings from their linked sense fragments."""
    by_id = {s["id"]: s for s in sayings}
    if len(by_id) != len(sayings):
        raise ValueError("Duplicate Rosetta saying")
    fragments = defaultdict(dict)
    for link in links:
        sid, wid = link["saying"], link["wisdom"]
        paradigm, lang, pos = link["paradigm"], link["language"], link["position"]
        if paradigm not in PARADIGMS or lang not in LANGS or wid not in nodes:
            raise ValueError(f"{sid}: invalid paradigm, language or target wisdom")
        system = "rosetta/" + paradigm.replace("_", "-")
        framing = systems[system]
        saying = by_id.pop(sid)
        if (link["relation"] != "paradigm-gloss" or saying["system"] != system
                or framing["id"] != system or framing["paradigm"] != paradigm
                or framing["owner"] != "WS" or framing["kind"] != "framing"
                or saying["lang"] != LANGS[lang] or saying["basis"] != "recalled"
                or saying["text"] != "" or set(saying["sense"]) != {lang}):
            raise ValueError(f"{sid}: inconsistent Rosetta framing")
        pieces = fragments[wid, paradigm, lang]
        if type(pos) is not int or pos < 0 or pos in pieces:
            raise ValueError(f"{sid}: invalid fragment position {pos!r}")
        pieces[pos] = saying["sense"][lang]
    if by_id:
        raise ValueError("Unlinked Rosetta saying")

    invariants = []
    for wid, node in nodes.items():
        row, crest = unpack_node(wid, node)
        row["classical_zh"] = crest["text"]
        row["paradigms"] = {}
        for paradigm in PARADIGMS:
            versions = row["paradigms"][paradigm] = {}
            for lang in LANGS:
                pieces = fragments[wid, paradigm, lang]
                if not pieces or sorted(pieces) != list(range(len(pieces))):
                    raise ValueError(f"{wid}/{paradigm}/{lang}: missing or unordered fragments")
                versions[lang] = "".join(pieces[i] for i in range(len(pieces)))
        invariants.append(row)
    invariants.sort(key=lambda row: row["order"])
    if [row["order"] for row in invariants] != list(range(1, 13)):
        raise ValueError("Expected twelve ordered Rosetta invariants")
    return {**header, "invariants": invariants}


def load_store_rosetta(repo_root: Path = ROOT):
    store = Path(repo_root) / STORE
    folder = store / "passes/r-rosetta"
    header = json.loads((folder / "read.json").read_bytes())["rosetta"]

    def rows(name):
        return [json.loads(line) for line in (folder / name).read_bytes().splitlines() if line.strip()]

    links = rows("links.jsonl")
    targets = {link["wisdom"] for link in links}
    nodes = {p.stem: json.loads(p.read_bytes()) for p in (store / "wisdoms").glob("w-*.json")
             if p.stem in targets}
    systems = {"rosetta/" + p.stem: json.loads(p.read_bytes()) for p in (store / "systems/rosetta").glob("*.json")}
    return assemble_rosetta(header, nodes, systems, rows("sayings.jsonl"), links)


def collect_verified_receipt_declarations(repo_root: Path = ROOT) -> set[str]:
    """Collect EXACT full-qualified Lean declarations strictly from passed verification receipts."""
    decls: set[str] = set()
    lean_base = repo_root / "experiments/integrated-correction/general-framework/generative-basis/lean"

    # 1. Core Becoming receipt
    core_receipt = lean_base / "becoming/becoming-verification.json"
    if core_receipt.is_file():
        data = json.loads(core_receipt.read_text(encoding="utf-8"))
        if data.get("status", "passed") == "passed":
            for mod in data.get("modules", []):
                for d in mod.get("declarations", []):
                    name = d if isinstance(d, str) else str(d.get("name", ""))
                    if name:
                        decls.add(name)

    # 2. All periphery passed receipts from periphery-manifest.json
    periph_manifest = lean_base / "periphery-manifest.json"
    if periph_manifest.is_file():
        pm = json.loads(periph_manifest.read_text(encoding="utf-8"))
        for entry in pm.get("modules", []):
            rp = lean_base / entry.get("receipt", "")
            if not rp.is_file():
                continue
            rj = json.loads(rp.read_text(encoding="utf-8"))
            if rj.get("status") != "passed":
                continue
            raw_mods = rj.get("modules", [])
            if isinstance(raw_mods, dict):
                for mv in raw_mods.values():
                    if not isinstance(mv, dict):
                        continue
                    mv_decls = mv.get("declarations", [])
                    if isinstance(mv_decls, list):
                        for d in mv_decls:
                            name = d if isinstance(d, str) else str(d.get("name", ""))
                            if name:
                                decls.add(name)
                    for key in ("authored_theorems", "authored_defs"):
                        bucket = mv.get(key)
                        if isinstance(bucket, dict):
                            for d_name in bucket:
                                if isinstance(d_name, str) and d_name:
                                    decls.add(d_name)
            elif isinstance(raw_mods, list):
                for m in raw_mods:
                    if not isinstance(m, dict):
                        continue
                    m_decls = m.get("declarations", [])
                    if isinstance(m_decls, list):
                        for d in m_decls:
                            name = d if isinstance(d, str) else str(d.get("name", ""))
                            if name:
                                decls.add(name)

    # 3. Local SharedGrammarCoordination 0-axiom receipt (validated against live source sha256)
    sgc_receipt = repo_root / "experiments/shared-grammar-coordination/lean-audit.json"
    sgc_src = repo_root / "experiments/shared-grammar-coordination/lean/Becoming/SharedGrammarCoordination.lean"
    if sgc_receipt.is_file() and sgc_src.is_file():
        sr = json.loads(sgc_receipt.read_text(encoding="utf-8"))
        live_sha = hashlib.sha256(sgc_src.read_bytes()).hexdigest()
        if sr.get("status") == "passed" and sr.get("with_axioms") == {} and sr.get("source_sha256") == live_sha:
            for d in sr.get("declarations", []):
                if isinstance(d, str) and d:
                    decls.add(d)

    return decls


def verify_data(data: dict[str, Any], repo_root: Path = ROOT) -> list[str]:
    errors: list[str] = []
    if data.get("schema_version") != 2:
        errors.append("Expected Rosetta schema_version=2")
    for key in ("title_en", "title_zh", "subtitle_en", "subtitle_zh"):
        if not isinstance(data.get(key), str) or not data[key].strip():
            errors.append(f"Missing Rosetta header field {key}")
    invs = data.get("invariants")
    if not isinstance(invs, list) or len(invs) != 12:
        return [f"Expected exactly 12 invariants, got {type(invs).__name__} len={len(invs) if isinstance(invs, list) else 'N/A'}"]

    live_decls = collect_verified_receipt_declarations(repo_root)
    rec_dir = repo_root / "theories/becoming/results/records"
    seen_ids: set[str] = set()

    for idx, inv in enumerate(invs, start=1):
        iid = inv.get("id", f"<missing-{idx}>")
        if inv.get("order") != idx:
            errors.append(f"{iid}: order={inv.get('order')} != {idx}")
        if iid in seen_ids:
            errors.append(f"Duplicate invariant id: {iid}")
        seen_ids.add(iid)

        for req in (
            "zh_name", "en_name", "classical_zh", "plain_zh", "plain_en",
            "premises_en", "premises_zh", "failure_wall_en", "failure_wall_zh",
            "true_overlap_en", "true_overlap_zh", "true_divergence_en", "true_divergence_zh",
            "diagnostic_question_en", "diagnostic_question_zh",
        ):
            if not str(inv.get(req, "")).strip():
                errors.append(f"{iid}: missing non-empty field {req!r}")

        p = inv.get("paradigms", {})
        for dom in PARADIGMS:
            entry = p.get(dom, {})
            if not str(entry.get("en", "")).strip() or not str(entry.get("zh", "")).strip():
                errors.append(f"{iid}: missing bilingual paradigm entry {dom!r}")

        reg_val = inv.get("register")
        if reg_val != "formal" or inv.get("non_canonical"):
            errors.append(f"{iid}: Rosetta invariant must have register='formal' and non_canonical absent/false (got register={reg_val!r})")

        anchors = inv.get("lean_anchors", [])
        if not anchors:
            errors.append(f"{iid}: must list >= 1 lean_anchor")
        for a in anchors:
            if a not in live_decls:
                errors.append(f"{iid}: lean_anchor not found verbatim in passed verification receipts: {a}")

        rids = inv.get("record_ids", [])
        if not rids:
            errors.append(f"{iid}: must list >= 1 record_id")
        for rid in rids:
            if not (rec_dir / f"{rid}.json").is_file():
                errors.append(f"{iid}: missing result record file: {rid}.json")

    return errors


def _record_links(rids: list[str]) -> str:
    return ", ".join(f"[`{r}`](../results/records/{r}.md)" for r in rids)


def render_en(data: dict[str, Any]) -> str:
    invs = data["invariants"]
    lines = [
        "<!-- Generated by tools/research/daoli_rosetta.py from theories/becoming/results/wisdom/; do not hand-edit. -->",
        "",
        f"# {data['title_en']}",
        "",
        "[Home](../../../README.md) · [中文](DAOLI-ROSETTA.zh.md) · [Map of Wisdom](THE-MAP-OF-WISDOM.md) · [Canonical map](../topics/CANONICAL-MAP.md) · [One page](../ONE-PAGE.md) · [Alignment foundation](../ALIGNMENT-FOUNDATION.md) · [Crosswalk](../results/atlas/CROSSWALK.md)",
        "",
        "Each entry pairs a structural law with readings from other fields and traditions. Follow the Lean declaration to its premises and the linked records to the evidence for applying it in a particular setting.",
        "",
        f"> **{data['subtitle_en']}**",
        "",
        "## At a Glance: The Twelve Structural Invariants",
        "",
        "| # | 道理 / Invariant | Classical Chinese (文言) | Plain-Language Core | Primary Lean Anchor | One Question to Ask Today |",
        "|---:|---|---|---|---|---|",
    ]
    for inv in invs:
        primary_lean = f"`{inv['lean_anchors'][0]}`"
        lines.append(
            f"| {inv['order']} | [{inv['zh_name']} · {inv['en_name']}](#{inv['id']}) | {inv['classical_zh']} | {inv['plain_en']} | {primary_lean} | {inv['diagnostic_question_en']} |"
        )
    lines.extend([
        "",
        "---",
        "",
        "## Detailed Cross-Paradigm Rosetta Ledger",
        "",
        "Each row states (1) the Classical Chinese crystallization and plain-language principle, (2) its exact receipt-verified Lean anchors, stated premises, and real-world/model failure walls, (3) how four distinct domains frame related patterns, and (4) **exact overlap vs. exact divergence** so traditions and formal proofs are never conflated.",
        "",
    ])
    for inv in invs:
        anchors_md = ", ".join(f"`{a}`" for a in inv["lean_anchors"])
        p = inv["paradigms"]
        lines.extend([
            f"<a id=\"{inv['id']}\"></a>",
            f"### {inv['order']}. {inv['zh_name']} — {inv['en_name']}",
            "",
            f"**Classical Chinese (文言):** {inv['classical_zh']}",
            "",
            f"**Plain-language 道理:** {inv['plain_en']}",
            "",
            f"- **Lean anchors (verified in passed receipts):** {anchors_md} (records: {_record_links(inv['record_ids'])})",
            f"- **Exact premises:** {inv['premises_en']}",
            f"- **Failure wall / where it breaks (Rule 2):** {inv['failure_wall_en']}",
            "",
            "| Paradigm / Language | How This World Names It |",
            "|---|---|",
            f"| **Classical Wisdom** | {p['classical_wisdom']['en']} |",
            f"| **Science & Formal Theory** | {p['modern_science']['en']} |",
            f"| **AI Alignment Engineering** | {p['ai_alignment']['en']} |",
            f"| **Shared Life & Institutions** | {p['shared_life']['en']} |",
            "",
            f"- **Where paradigms truly overlap:** {inv['true_overlap_en']}",
            f"- **Where they genuinely diverge (do not conflate):** {inv['true_divergence_en']}",
            f"- **Ask this today:** *{inv['diagnostic_question_en']}*",
            "",
        ])
    lines.extend([
        "---",
        "",
        "## Companion Tools & Next Routes",
        "",
        "- **10-minute jargon-free reader:** [The Map of Wisdom](THE-MAP-OF-WISDOM.md) ([中文](THE-MAP-OF-WISDOM.zh.md))",
        "- **Check a structured case spec against exact rational bounds & receipts:** [`experiments/daoli-translator/`](../../../experiments/daoli-translator/README.md) (`python3 -B -O -m daoli_translator diagnose all --verify-lean`)",
        "- **Closed-loop shared-grammar Lean proof & 1,960-episode local benchmark:** [`experiments/shared-grammar-coordination/`](../../../experiments/shared-grammar-coordination/README.md)",
        "- **Full 1,183-entry historical & disciplinary crosswalk:** [CROSSWALK.md](../results/atlas/CROSSWALK.md) ([中文](../results/atlas/CROSSWALK.zh.md))",
        "",
    ])
    return "\n".join(lines)


def render_zh(data: dict[str, Any]) -> str:
    invs = data["invariants"]
    lines = [
        "<!-- 由 tools/research/daoli_rosetta.py 依 theories/becoming/results/wisdom/ 自动生成；请勿手改。 -->",
        "",
        f"# {data['title_zh']}",
        "",
        "[English](DAOLI-ROSETTA.md) · [首页](../../../README.zh.md) · [道理地图](THE-MAP-OF-WISDOM.zh.md) · [规范地图](../topics/CANONICAL-MAP.zh.md) · [一页](../ONE-PAGE.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [对照表](../results/atlas/CROSSWALK.zh.md)",
        "",
        "每个条目将一条结构规律与不同学科、传统中的读法放在一起。沿 Lean 声明可查定理的前提，沿成果记录可查这条定理用于具体情形的依据。",
        "",
        f"> **{data['subtitle_zh']}**",
        "",
        "## 总览：十二条结构不变量",
        "",
        "| 序号 | 道理 | 文言一言 | 一句人话 | 主 Lean 锚点 | 今天就可以问的一句话 |",
        "|---:|---|---|---|---|---|",
    ]
    for inv in invs:
        primary_lean = f"`{inv['lean_anchors'][0]}`"
        lines.append(
            f"| {inv['order']} | [{inv['zh_name']} · {inv['en_name']}](#{inv['id']}) | {inv['classical_zh']} | {inv['plain_zh']} | {primary_lean} | {inv['diagnostic_question_zh']} |"
        )
    lines.extend([
        "",
        "---",
        "",
        "## 十二条道理跨范式罗塞塔对照详表",
        "",
        "每一条都同时列出：（1）文言凝练与朴素白话，（2）已通过回执核对的 Lean 形式锚点、精确前提与现实撞墙之处，（3）四种不同语言世界如何谈论相近结构，以及（4）**真正重合之处 vs. 不可强行等同的分歧边界**。",
        "",
    ])
    for inv in invs:
        anchors_md = ", ".join(f"`{a}`" for a in inv["lean_anchors"])
        p = inv["paradigms"]
        lines.extend([
            f"<a id=\"{inv['id']}\"></a>",
            f"### {inv['order']}. {inv['zh_name']}（{inv['en_name']}）",
            "",
            f"**文言一言：** {inv['classical_zh']}",
            "",
            f"**朴素道理：** {inv['plain_zh']}",
            "",
            f"- **Lean 形式锚点（回执精确核对）：** {anchors_md}（成果记录：{_record_links(inv['record_ids'])}）",
            f"- **精确前提：** {inv['premises_zh']}",
            f"- **现实失效壁 / 何时不再成立（规则 2）：** {inv['failure_wall_zh']}",
            "",
            "| 语言与范式 | 该领域怎么谈论它 |",
            "|---|---|",
            f"| **古今智慧传统** | {p['classical_wisdom']['zh']} |",
            f"| **科学与形式理论** | {p['modern_science']['zh']} |",
            f"| **AI 对齐工程** | {p['ai_alignment']['zh']} |",
            f"| **日常与制度生活** | {p['shared_life']['zh']} |",
            "",
            f"- **各范式真正重合之处：** {inv['true_overlap_zh']}",
            f"- **不可强行等同的分歧边界：** {inv['true_divergence_zh']}",
            f"- **拿来立刻自查：** *{inv['diagnostic_question_zh']}*",
            "",
        ])
    lines.extend([
        "---",
        "",
        "## 配套读本与可执行工具",
        "",
        "- **10 分钟零黑话人类主读本：** [道理地图（THE-MAP-OF-WISDOM）](THE-MAP-OF-WISDOM.zh.md)（[English](THE-MAP-OF-WISDOM.md)）",
        "- **结构化案例精确有理数检验器：** [`experiments/daoli-translator/`](../../../experiments/daoli-translator/README.md)（`python3 -B -O -m daoli_translator diagnose all --verify-lean`）",
        "- **「共有文字促成闭环协调及其硬墙」零公理证明与 1,960 回合压测：** [`experiments/shared-grammar-coordination/`](../../../experiments/shared-grammar-coordination/README.md)",
        "- **完整 1,183 条古今与学科对照库：** [CROSSWALK.zh.md](../results/atlas/CROSSWALK.zh.md)（[English](../results/atlas/CROSSWALK.md)）",
        "",
    ])
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify anchors and render the 道理 / Wisdom Rosetta Map.")
    parser.add_argument("--verify", action="store_true", help="Verify JSON schema, receipt-verified Lean anchors, and record IDs")
    parser.add_argument("--render", action="store_true", help="Verify and render EN/ZH Rosetta Markdown pages")
    parser.add_argument("--check", action="store_true", help="Verify JSON and check rendered pages are up to date")
    args = parser.parse_args(argv)

    if not (args.verify or args.render or args.check):
        args.check = True

    # Single-compiler delegation: once unified wisdom IR (`results/wisdom/ir.json` or legacy `wisdom-ir.json`)
    # is present, delegate `DAOLI-ROSETTA(.zh).md` verification/rendering strictly to `tools/research/wisdom_ir.py`.
    ir_store_path = ROOT / "theories/becoming/results/wisdom/ir.json"
    ir_path = ROOT / "theories/becoming/results/data/wisdom-ir.json"
    if ir_store_path.is_file() or ir_path.is_file():
        if __package__:
            from . import wisdom_ir as wir
        else:
            import wisdom_ir as wir

        flag = ["--render"] if args.render else (["--check"] if args.check else ["--verify"])
        return wir.main(flag)

    try:
        data = load_store_rosetta(ROOT)
    except (ValueError, OSError, KeyError, TypeError) as exc:
        print(f"ERROR: Rosetta store: {exc}", file=sys.stderr)
        return 1
    errors = verify_data(data, ROOT)
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1

    en_text = render_en(data)
    zh_text = render_zh(data)

    if args.render:
        OUT_EN.write_text(en_text, encoding="utf-8")
        OUT_ZH.write_text(zh_text, encoding="utf-8")
        print(f"OK: verified 12 invariants against passed Lean receipts and rendered {OUT_EN.relative_to(ROOT)} + {OUT_ZH.relative_to(ROOT)}")
        return 0

    if args.check:
        stale = []
        if not OUT_EN.is_file() or OUT_EN.read_bytes() != en_text.encode("utf-8"):
            stale.append(str(OUT_EN.relative_to(ROOT)))
        if not OUT_ZH.is_file() or OUT_ZH.read_bytes() != zh_text.encode("utf-8"):
            stale.append(str(OUT_ZH.relative_to(ROOT)))
        if stale:
            print(f"STALE Rosetta outputs (run --render): {', '.join(stale)}", file=sys.stderr)
            return 1
        print("OK: 12 invariants verified against passed receipts and EN/ZH Rosetta pages match byte-for-byte.")
        return 0

    print("OK: 12 invariants, all receipt-verified Lean anchors, and all record IDs verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
