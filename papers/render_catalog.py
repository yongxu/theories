#!/usr/bin/env python3
"""Deterministic generator and freshness checker for `papers/CATALOG.json` and `papers/README.md` (`-B -O`-safe).

Eliminates merge-train hotspots on `CATALOG.json` and `papers/README.md`:
each paper directory declares its own metadata in `papers/<slug>/paper.json`
(omitting `series_number` for new unnumbered papers so concurrent branches never collide).
Running `python3 -B -O papers/render_catalog.py --write` deterministically assigns sequential
numbers, regenerates `CATALOG.json`, and updates the generated table block in `papers/README.md`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

DEFAULT_PAPERS_DIR = Path(__file__).resolve().parent
SCHEMA_VERSION = "1.0.0"
COLLECTION_NAME = "Mapping Wisdom (道理) Paper Collection"
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"

BEGIN_MARKER = "<!-- BEGIN GENERATED PAPER CATALOG -->"
END_MARKER = "<!-- END GENERATED PAPER CATALOG -->"

CATALOG_KEY_ORDER = (
    "id",
    "series_number",
    "title",
    "language",
    "row",
    "status",
    "directory",
    "manuscripts",
    "manifest_kind",
    "manifest",
    "verifier",
    "branch",
    "commit",
    "notes",
)

REQUIRED_FIELDS = (
    "title",
    "language",
    "row",
    "status",
    "manuscripts",
    "manifest_kind",
    "manifest",
    "verifier",
    "notes",
)


def _strip_empty_readme(text: str) -> str:
    return text.strip() + "\n"


def load_paper_specs(papers_dir: Path) -> list[dict]:
    """Load declarative paper specs from `papers/*/paper.json`."""
    specs: list[dict] = []
    for pjson in sorted(papers_dir.glob("*/paper.json")):
        raw = json.loads(pjson.read_text(encoding="utf-8"))
        items = raw["papers"] if isinstance(raw, dict) and isinstance(raw.get("papers"), list) else [raw]
        default_dir = f"papers/{pjson.parent.name}"
        for item in items:
            if not isinstance(item, dict):
                raise ValueError(f"{pjson}: expected JSON object entry, got {type(item).__name__}")
            rec = dict(item)
            rec.setdefault("directory", default_dir)
            for field in REQUIRED_FIELDS:
                if field not in rec or rec[field] in (None, ""):
                    raise ValueError(f"{pjson}: missing required field {field!r}")
            specs.append(rec)
    if not specs:
        raise ValueError(f"no */paper.json specs found under {papers_dir}")
    return specs


def resolve_papers(specs: list[dict]) -> list[dict]:
    """Resolve pinned and auto-numbered papers deterministically."""
    pinned: list[dict] = []
    unnumbered: list[dict] = []
    seen_numbers: set[int] = set()

    for raw in specs:
        rec = dict(raw)
        num = rec.get("series_number")
        if num is None:
            unnumbered.append(rec)
        else:
            if not isinstance(num, int) or num <= 0:
                raise ValueError(f"Invalid series_number {num!r} in {rec.get('directory')}")
            if num in seen_numbers:
                raise ValueError(f"Duplicate pinned series_number: {num}")
            seen_numbers.add(num)
            if not rec.get("id") or rec.get("id") == "auto":
                rec["id"] = f"paper{num}"
            pinned.append(rec)

    next_num = max(seen_numbers, default=0) + 1
    unnumbered.sort(
        key=lambda e: (
            str(e.get("row", "")),
            str(e.get("directory", "")),
            str(e.get("title", "")),
        )
    )
    resolved: list[dict] = list(pinned)
    for offset, rec in enumerate(unnumbered):
        num = next_num + offset
        rec["series_number"] = num
        if not rec.get("id") or rec.get("id") == "auto":
            rec["id"] = f"paper{num}"
        resolved.append(rec)

    resolved.sort(key=lambda e: (int(e["series_number"]), str(e["id"])))
    seen_ids: set[str] = set()
    for rec in resolved:
        pid = str(rec["id"])
        if pid in seen_ids:
            raise ValueError(f"Duplicate resolved paper id: {pid}")
        seen_ids.add(pid)
    return resolved


def build_catalog_dict(
    resolved: list[dict],
    *,
    collection_name: str = COLLECTION_NAME,
    toolchain: str = TOOLCHAIN,
) -> dict:
    catalog_papers: list[dict] = []
    for rec in resolved:
        entry: dict = {}
        for key in CATALOG_KEY_ORDER:
            if key in rec and rec[key] is not None:
                entry[key] = rec[key]
        catalog_papers.append(entry)
    return {
        "schema_version": SCHEMA_VERSION,
        "collection_name": collection_name,
        "toolchain": toolchain,
        "papers": catalog_papers,
    }


def _format_readme_title(rec: dict) -> str:
    custom = rec.get("readme_title")
    if isinstance(custom, str) and custom.strip():
        return custom.strip()
    title = str(rec["title"]).strip()
    lang = str(rec.get("language", "")).lower()
    if lang == "zh":
        return f"**{title}**"
    return f"*{title}*"


def _format_location(rec: dict) -> str:
    status = str(rec.get("status", ""))
    manuscripts = rec.get("manuscripts") or []
    ms0 = str(manuscripts[0]) if manuscripts else str(rec.get("directory", ""))
    if status == "on_main":
        rel = ms0[len("papers/"):] if ms0.startswith("papers/") else ms0
        return f"[{rel}]({rel})"
    branch = rec.get("branch")
    if isinstance(branch, str) and branch.strip():
        return f"`{branch.strip()}`"
    return f"`{ms0}`"


def render_readme_block(resolved: list[dict]) -> str:
    nums = [int(r["series_number"]) for r in resolved]
    min_n, max_n = min(nums), max(nums)
    on_main_count = sum(1 for r in resolved if r.get("status") == "on_main")
    by_num = {int(r["series_number"]): r for r in resolved}
    flagship_notes = (
        (3, "全栈主干（内嵌建模、自盲捕获与双防火墙综合）"),
        (15, "对齐总答卷（开放接口存续与五大未解硬墙）"),
        (19, "可运行护轨（零公理运行时与微秒级 WASM 引擎）"),
        (12, "物理/量子桥（波粒互补、不确定性与热力学信息损失）"),
    )
    lines = [
        BEGIN_MARKER,
        "## 零、推荐核心入口（4 篇旗舰论文）",
        "",
        "| 编号 | 论文题目 | 入门定位 | 本地入口 |",
        "|---|---|---|---|",
    ]
    for fnum, frole in flagship_notes:
        rec = by_num.get(fnum)
        if rec is None:
            continue
        lines.append(
            f"| **Paper {fnum}** | {_format_readme_title(rec)} | {frole} | {_format_location(rec)} |"
        )
    lines += [
        "",
        f"## 一、论文总目录（Papers {min_n}–{max_n}）",
        "",
        "| 编号 | 论文题目 | 语言 | 核心议题 | 队列 / 状态 | 本地目录或分支位置 | 自动化核查入口 |",
        "|---|---|---|---|---|---|---|",
    ]
    for rec in resolved:
        num = rec["series_number"]
        title_cell = _format_readme_title(rec)
        lang_cell = str(rec["language"]).upper()
        topics_cell = str(rec.get("core_topics") or rec.get("notes") or "").strip().replace("\n", " ")
        row_prefix = str(rec.get("readme_row") or f"`{rec['row']}`")
        queue_cell = f"{row_prefix} · **`{rec['status']}`**"
        loc_cell = _format_location(rec)
        check_cell = f"`{rec['verifier']}` + `papers/verify_collection.py --gate`"
        lines.append(
            f"| **Paper {num}** | {title_cell} | {lang_cell} | {topics_cell} | {queue_cell} | {loc_cell} | {check_cell} |"
        )
    lines.append("")
    if on_main_count == len(resolved):
        lines.append(
            f"*(注：Papers {min_n}–{max_n} 现已全部登记于总目（由 `papers/*/paper.json` + `papers/render_catalog.py` 自动生成）；"
            f"`papers/verify_collection.py --gate` 会自动校验全部 {len(resolved)} 篇论文与绑定收据。)*"
        )
    else:
        lines.append(
            f"*(注：共登记 {len(resolved)} 篇论文，其中 `on_main` {on_main_count} 篇；由 `papers/*/paper.json` + `papers/render_catalog.py` 自动生成。)*"
        )
    lines.append(END_MARKER)
    return "\n".join(lines)


DEFAULT_README_HEADER = """# 道理 / 智慧地图论文集（Mapping Wisdom Paper Collection）

> **本地工作区说明（`AGENTS.md` 规则 7）：** 本论文集及全部配套核查工具仅保存在本地 Mac 上，未推送、未投稿、未外发。所有机器注册元数据位于 [CATALOG.json](CATALOG.json)（由 `papers/*/paper.json` 经 [render_catalog.py](render_catalog.py) 自动生成），防 Lean 重构总控检查位于 [verify_collection.py](verify_collection.py)。

本目录汇集围绕 **道理 / 智慧地图（Mapping Wisdom）** 撰写的学术论文系列。所有论文均严格遵守 **3 Strata + 2 Firewalls + 1 Orthogonal Plane** 认识论纪律，并以当前仓库 `Lean v4.30.0-rc2` 的 SHA-256 绑定验证收据（零 `sorryAx`）为形式背书。

---

"""


def inject_readme_block(existing_readme: str | None, block: str) -> str:
    if not existing_readme:
        return DEFAULT_README_HEADER + block + "\n"
    if BEGIN_MARKER in existing_readme and END_MARKER in existing_readme:
        pre, _, rest = existing_readme.partition(BEGIN_MARKER)
        _, _, post = rest.partition(END_MARKER)
        return _strip_empty_readme(pre + block + post)
    pattern = re.compile(r"^## 一、论文总目录.*?(?=\n---\n)", re.MULTILINE | re.DOTALL)
    if pattern.search(existing_readme):
        updated = pattern.sub(block, existing_readme, count=1)
        return _strip_empty_readme(updated)
    return _strip_empty_readme(existing_readme.rstrip() + "\n\n" + block)


def render_collection(papers_dir: Path, *, write: bool) -> dict:
    specs = load_paper_specs(papers_dir)
    resolved = resolve_papers(specs)

    catalog_path = papers_dir / "CATALOG.json"
    readme_path = papers_dir / "README.md"

    existing_catalog = {}
    if catalog_path.is_file():
        existing_catalog = json.loads(catalog_path.read_text(encoding="utf-8"))

    catalog_obj = build_catalog_dict(
        resolved,
        collection_name=str(existing_catalog.get("collection_name") or COLLECTION_NAME),
        toolchain=str(existing_catalog.get("toolchain") or TOOLCHAIN),
    )
    rendered_catalog = json.dumps(catalog_obj, ensure_ascii=False, indent=2) + "\n"
    existing_readme = readme_path.read_text(encoding="utf-8") if readme_path.is_file() else None
    rendered_readme = inject_readme_block(existing_readme, render_readme_block(resolved))

    catalog_current = (
        catalog_path.read_text(encoding="utf-8") == rendered_catalog
        if catalog_path.is_file()
        else False
    )
    readme_current = (existing_readme == rendered_readme) if existing_readme is not None else False

    if write:
        if not catalog_current:
            catalog_path.write_text(rendered_catalog, encoding="utf-8")
        if not readme_current:
            readme_path.write_text(rendered_readme, encoding="utf-8")

    return {
        "papers_dir": str(papers_dir),
        "paper_count": len(resolved),
        "ids": [r["id"] for r in resolved],
        "catalog_in_sync": catalog_current,
        "readme_in_sync": readme_current,
        "up_to_date": catalog_current and readme_current,
        "wrote": write and (not catalog_current or not readme_current),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help="write CATALOG.json and update README.md")
    mode.add_argument("--check", action="store_true", help="verify CATALOG.json and README.md match */paper.json")
    parser.add_argument(
        "--papers-dir",
        default=str(DEFAULT_PAPERS_DIR),
        help="papers directory path (default: directory containing render_catalog.py)",
    )
    args = parser.parse_args(argv)
    try:
        res = render_collection(Path(args.papers_dir).expanduser().resolve(), write=args.write)
    except ValueError as exc:
        print(json.dumps({"error": str(exc)}, ensure_ascii=False, indent=2), file=sys.stderr)
        return 1
    print(json.dumps(res, ensure_ascii=False, indent=2))
    if args.check and not res["up_to_date"]:
        print(
            "Stale paper catalog: run `python3 -B -O papers/render_catalog.py --write`.",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
