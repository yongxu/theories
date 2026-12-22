#!/usr/bin/env python3
"""Auto-generate and verify `formal/INDEX.md` from `formal/layers.toml` + disk + ledgers.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert` statements).
Usage:
  python3 -B formal/scripts/sync_formal_docs.py --write
  python3 -B formal/scripts/sync_formal_docs.py --check
"""
from __future__ import annotations

import argparse
import importlib
import json
import os
import re
import sys
import tomllib
from collections import defaultdict
from pathlib import Path

if __package__:
    from .check_anchor_registry import LeanIndex
else:
    from check_anchor_registry import LeanIndex

INDEX_REL = "formal/INDEX.md"
LAYERS_REL = "formal/layers.toml"
BRIDGES_LEDGER_REL = "wen/spec/bridges_ledger.json"
# Receipt sets of the independent checker, each shown under its own tag.
NANODA_RECEIPTS = {
    "nanoda-v1": "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json",
    "nanoda-v2": "empirical/mirror/nanoda-receipts-v2/alignment_boundary_receipts.json",
    "nanoda-v3": "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json",
}
COUNT_MARKER_FILES = ("README.md", "docs/README.md", "docs/LOOP.md")
STATUS_HEADER_RE = re.compile(r"STATUS\s+\d{4}-\d{2}-\d{2}:\s*(RETRACTED|NARROWED)\b")
COUNT_MARKER_RE = re.compile(r"(<!-- auto:([a-z_]+) -->)([^<]*)(<!-- /auto:\2 -->)")


def scan_status_header(raw_text: str) -> str | None:
    """Return 'retracted' or 'narrowed' if the first 30 lines carry a STATUS header."""
    head = "\n".join(raw_text.splitlines()[:30])
    match = STATUS_HEADER_RE.search(head)
    return match.group(1).lower() if match else None


def compute_doc_counts(repo_root: Path) -> dict[str, int]:
    """Compute deterministic repository counts used by front-door auto-sync markers."""
    papers_dir = repo_root / "docs" / "papers"
    primary_papers = (
        sum(1 for p in papers_dir.iterdir() if p.is_dir()) if papers_dir.is_dir() else 0
    )

    dao_dir = repo_root / "formal" / "Dao"
    subns: set[tuple[str, str]] = set()
    if dao_dir.is_dir():
        for dirpath, dirnames, filenames in os.walk(dao_dir):
            dirnames[:] = sorted(d for d in dirnames if d != ".lake")
            for fname in sorted(filenames):
                if not fname.endswith(".lean"):
                    continue
                rel = (Path(dirpath) / fname).relative_to(dao_dir).with_suffix("")
                parts = rel.parts
                if parts[0] in ("Test", "Tools"):
                    continue
                if len(parts) >= 3:
                    subns.add((parts[0], parts[1]))

    bridges_file = repo_root / BRIDGES_LEDGER_REL
    zero_axiom_bridges = 0
    stable_bridges = 0
    if bridges_file.is_file():
        bdata = json.loads(bridges_file.read_text(encoding="utf-8"))
        bridges = bdata.get("bridges", [])
        if isinstance(bridges, list):
            for entry in bridges:
                if not isinstance(entry, dict):
                    continue
                axs = entry.get("axioms", [])
                if isinstance(axs, list) and all(
                    isinstance(a, dict) and not a.get("axioms") for a in axs
                ):
                    zero_axiom_bridges += 1
        stable_list = bdata.get("stable_list", [])
        if isinstance(stable_list, list):
            stable_bridges = len(stable_list)

    return {
        "primary_papers": primary_papers,
        "sub_namespaces": len(subns),
        "zero_axiom_bridges": zero_axiom_bridges,
        "stable_bridges": stable_bridges,
    }


def _apply_count_markers(text: str, counts: dict[str, int]) -> tuple[str, list[str]]:
    unknown: list[str] = []

    def repl(match: re.Match[str]) -> str:
        open_tag, key, _old_val, close_tag = match.groups()
        if key not in counts:
            unknown.append(key)
            return match.group(0)
        return f"{open_tag}{counts[key]}{close_tag}"

    return COUNT_MARKER_RE.sub(repl, text), unknown


def sync_count_markers(repo_root: Path) -> list[str]:
    counts = compute_doc_counts(repo_root)
    updated: list[str] = []
    for rel in COUNT_MARKER_FILES:
        path = repo_root / rel
        if not path.is_file():
            continue
        old_text = path.read_text(encoding="utf-8")
        new_text, unknown = _apply_count_markers(old_text, counts)
        if unknown:
            raise ValueError(f"{rel}: unknown auto-count marker(s): {sorted(set(unknown))}")
        if new_text != old_text:
            path.write_text(new_text, encoding="utf-8")
            updated.append(rel)
    return updated


def check_count_markers(repo_root: Path) -> list[str]:
    counts = compute_doc_counts(repo_root)
    errors: list[str] = []
    for rel in COUNT_MARKER_FILES:
        path = repo_root / rel
        if not path.is_file():
            continue
        old_text = path.read_text(encoding="utf-8")
        new_text, unknown = _apply_count_markers(old_text, counts)
        if unknown:
            errors.append(
                f"{rel}:1: unknown auto-count marker(s): {sorted(set(unknown))}"
            )
            continue
        if new_text != old_text:
            errors.append(
                f"{rel}:1: stale auto-count marker(s) (run sync_formal_docs.py --write)"
            )
    return errors


def _match_prefix(mod_name: str, prefixes: list[str]) -> str | None:
    best: str | None = None
    for p in prefixes:
        if mod_name == p or mod_name.startswith(p + "."):
            if best is None or len(p) > len(best):
                best = p
    return best


def _load_pin_tags(repo_root: Path) -> tuple[set[str], dict[str, list[str]]]:
    bridge_paths: set[str] = set()
    bridges_file = repo_root / BRIDGES_LEDGER_REL
    if bridges_file.is_file():
        data = json.loads(bridges_file.read_text(encoding="utf-8"))
        sha_map = data.get("dao_sources_sha256", {})
        if isinstance(sha_map, dict):
            bridge_paths.update(sha_map.keys())

    nanoda_tags: dict[str, list[str]] = defaultdict(list)
    for tag, rel in NANODA_RECEIPTS.items():
        nanoda_file = repo_root / rel
        if not nanoda_file.is_file():
            continue
        if tag == "nanoda-v3":
            # Use the existing offline verifier. A successful run on an old
            # dependency closure is evidence about that snapshot only.
            root = str(Path(__file__).resolve().parents[2])
            if root not in sys.path:
                sys.path.insert(0, root)
            verifier = importlib.import_module("empirical.mirror.nanoda-receipts-v3.generate_receipts")
            bundle = verifier.load_bundle(nanoda_file)
            tree = verifier.Tree(repo_root)
            eligible = set(verifier.strict_modules(repo_root)) | set(verifier.OPTIONAL_MATHLIB_MODULES)
            same_toolchain = bundle["tools"]["lean_toolchain"] == verifier._toolchain(repo_root)
            for entry in bundle["modules"]:
                if entry["status"] != verifier.VERIFIED:
                    continue
                mod = entry["module"]
                current = same_toolchain and mod in eligible and not verifier.entry_problem(entry, tree)
                path = "formal/" + mod.replace(".", "/") + ".lean"
                nanoda_tags[path].append(tag if current else f"{tag}-stale")
            continue
        data = json.loads(nanoda_file.read_text(encoding="utf-8"))
        for entry in data.get("modules", []):
            if entry.get("status") in ("DUAL_KERNEL_VERIFIED", "VERIFIED"):
                nanoda_tags["formal/" + entry["module"].replace(".", "/") + ".lean"].append(tag)
    return bridge_paths, nanoda_tags


def generate_index(repo_root: Path) -> str:
    formal_dir = repo_root / "formal"
    dao_dir = formal_dir / "Dao"
    layers_path = formal_dir / "layers.toml"
    with layers_path.open("rb") as f:
        layers = tomllib.load(f)

    policy = layers.get("policy", {})
    zero_prefixes = list(policy.get("zero_axiom_prefixes", []))
    exclude_zero = list(policy.get("exclude_zero_axiom", []))
    quarantined = set(policy.get("quarantined_modules", []))
    zero_modules = set(policy.get("zero_axiom_modules", []))
    legacy_exempt = set(policy.get("legacy_inj_eq_exempt", []))
    prefix_tiers: dict[str, str] = dict(policy.get("prefix_tiers", {}))
    contracts = list(layers.get("declaration_contracts", []))

    rank_by_prefix: dict[str, tuple[int, str]] = {}
    for entry in layers.get("ranks", []):
        rnum = int(entry["rank"])
        rname = str(entry["name"])
        for p in entry.get("prefixes", []):
            rank_by_prefix[p] = (rnum, rname)
    all_rank_prefixes = list(rank_by_prefix.keys())
    test_prefixes = list(layers.get("test", {}).get("prefixes", ["Dao.Test"]))
    tools_prefixes = list(layers.get("tools", {}).get("prefixes", ["Dao.Tools"]))

    bridge_paths, nanoda_tags = _load_pin_tags(repo_root)

    lean_files: list[Path] = []
    if dao_dir.exists():
        for dirpath, dirnames, filenames in os.walk(dao_dir):
            dirnames[:] = sorted(d for d in dirnames if d != ".lake")
            for fname in sorted(filenames):
                if fname.endswith(".lean"):
                    lean_files.append(Path(dirpath) / fname)

    records: list[dict[str, object]] = []
    # A declaration may keep its namespace when its implementation moves.
    # Link a contract to the defining file, not the longest module-like prefix.
    index = LeanIndex()
    for path in sorted(lean_files):
        index.parse_file(repo_root, path)
    contracts_by_file: dict[str, list[dict[str, object]]] = defaultdict(list)
    for contract in contracts:
        source = index.decls.get(contract["name"])
        if source:
            contracts_by_file[source[1]].append(contract)

    for path in sorted(lean_files):
        rel_repo = path.relative_to(repo_root).as_posix()
        rel_formal = path.relative_to(formal_dir)
        mod_name = ".".join(rel_formal.with_suffix("").parts)
        parts = mod_name.split(".")
        is_test = _match_prefix(mod_name, test_prefixes) is not None
        is_tool = _match_prefix(mod_name, tools_prefixes) is not None
        rp = _match_prefix(mod_name, all_rank_prefixes)

        if is_test:
            rank_label = "Test"
            sort_rank = 10
            sub_ns = "—"
            ax_tier = "Audit driver"
            life_tier = "tooling"
        elif is_tool:
            rank_label = "Tools"
            sort_rank = 11
            sub_ns = "—"
            ax_tier = "CLI tool"
            life_tier = "tooling"
        elif rp is not None:
            rnum, rname = rank_by_prefix[rp]
            rank_label = f"R{rnum} {rname}"
            sort_rank = rnum
            barrel = len(parts) == 2 or mod_name in index.barrels
            sub_ns = "(barrel)" if barrel else ("(flat)" if len(parts) == 3 else parts[2])
            if mod_name in quarantined:
                ax_tier = "0-ax strict (quarantined)"
                life_tier = "quarantined"
            elif mod_name in exclude_zero:
                ax_tier = "Meta (std 3-ax)"
                life_tier = prefix_tiers.get(_match_prefix(mod_name, list(prefix_tiers.keys())) or "", "extension")
            elif (
                _match_prefix(mod_name, zero_prefixes) is not None
                or mod_name in zero_modules
            ):
                ax_tier = "0-ax legacy `.injEq`" if mod_name in legacy_exempt else "0-ax strict `#[]`"
                tier_key = _match_prefix(mod_name, list(prefix_tiers.keys())) or ""
                life_tier = prefix_tiers.get(tier_key, "extension")
            else:
                ax_tier = "Mathlib 3-ax"
                tier_key = _match_prefix(mod_name, list(prefix_tiers.keys())) or ""
                life_tier = prefix_tiers.get(tier_key, "extension")
        else:
            rank_label = "Unclassified"
            sort_rank = 99
            sub_ns = "—"
            ax_tier = "UNCLASSIFIED"
            life_tier = "unknown"

        mod_contracts = contracts_by_file.get(rel_repo, [])
        if mod_contracts:
            by_kind: dict[str, int] = defaultdict(int)
            for c in mod_contracts:
                by_kind[str(c.get("kind", "contract"))] += 1
            contract_str = ", ".join(f"{v}× `{k}`" for k, v in sorted(by_kind.items()))
        else:
            contract_str = "—"

        status_tag = scan_status_header(path.read_text(encoding="utf-8", errors="replace"))
        tags: list[str] = []
        if mod_name in quarantined:
            tags.append("`quarantined`")
        if status_tag is not None:
            tags.append(f"`{status_tag}`")
        tags.extend(f"`{tag}`" for tag in nanoda_tags.get(rel_repo, ()))
        if rel_repo in bridge_paths:
            tags.append("`bridge-pinned`")
        tags_str = ", ".join(tags) if tags else "—"

        records.append({
            "sort_key": (sort_rank, 0 if sub_ns == "(barrel)" else 1, mod_name),
            "mod": mod_name,
            "link": path.relative_to(formal_dir).as_posix(),
            "rank": rank_label,
            "sub_ns": sub_ns,
            "ax_tier": ax_tier,
            "contracts": contract_str,
            "life_tier": life_tier,
            "tags": tags_str,
            "quarantined": mod_name in quarantined,
            "status_tag": status_tag,
        })

    records.sort(key=lambda r: r["sort_key"])  # type: ignore[arg-type,return-value]

    # Tally summaries strictly from generated records.
    total_files = len(records)
    n_strict = sum(1 for r in records if r["ax_tier"] == "0-ax strict `#[]`")
    n_legacy = sum(1 for r in records if r["ax_tier"] == "0-ax legacy `.injEq`")
    n_mathlib = sum(1 for r in records if r["ax_tier"] == "Mathlib 3-ax")
    n_quar = sum(1 for r in records if r["quarantined"])
    n_spine = sum(1 for r in records if r["life_tier"] == "spine")
    n_ext = sum(1 for r in records if r["life_tier"] == "extension")
    n_tooling = sum(1 for r in records if r["life_tier"] == "tooling")
    n_retracted = sum(1 for r in records if r["status_tag"] == "retracted")
    n_narrowed = sum(1 for r in records if r["status_tag"] == "narrowed")
    nanoda_counts = ", ".join(
        f"`{sum(1 for r in records if f'`{tag}`' in str(r['tags']))}` `{tag}`" for tag in NANODA_RECEIPTS
    )
    n_bridge = sum(1 for r in records if "`bridge-pinned`" in str(r["tags"]))

    lines: list[str] = [
        "# Formal Module Index (`formal/INDEX.md`)",
        "",
        "> **AUTO-GENERATED — DO NOT EDIT BY HAND.**",
        "> Generated by `python3 -B formal/scripts/sync_formal_docs.py --write` from",
        "> `formal/layers.toml`, `formal/Dao/**/*.lean`, `wen/spec/bridges_ledger.json`, and",
        "> the receipt files under `empirical/mirror/nanoda-receipts-v*/`. The v1/v2 pins are historical.",
        "> `nanoda-v3` counts only verified proof objects bound to the current source, imports and",
        "> build inputs. `nanoda-v3-stale` marks earlier evidence excluded from that count.",
        "> Verified by `formal/scripts/check_architecture.py`.",
        "",
        "## Summary",
        "",
        f"- Total `.lean` files under `formal/Dao/`: `{total_files}`",
        f"- Axiom tiers: `{n_strict}` strict `#[]`, `{n_legacy}` legacy `.injEq` exempt, `{n_mathlib}` Mathlib 3-ax, `{n_quar}` quarantined strict `#[]`",
        f"- Lifecycle tiers: `{n_spine}` `spine`, `{n_ext}` `extension`, `{n_quar}` `quarantined`, `{n_tooling}` `tooling`",
        f"- Status headers (`STATUS YYYY-MM-DD`): `{n_retracted}` `retracted`, `{n_narrowed}` `narrowed`",
        f"- External pins: {nanoda_counts}, `{n_bridge}` `bridge-pinned`",
        f"- Declaration-level contracts (`[[declaration_contracts]]`): `{len(contracts)}`",
        "",
        "## Quarantined Evidence (Tier 3)",
        "",
        "| Module | Axiom Tier | Lifecycle | Tags |",
        "|---|---|---|---|",
    ]
    for r in records:
        if r["quarantined"]:
            lines.append(
                f"| [`{r['mod']}`]({r['link']}) | {r['ax_tier']} | {r['life_tier']} | {r['tags']} |"
            )

    lines.extend([
        "",
        "## All Modules",
        "",
        "| Module | Rank | Sub-namespace | Axiom Tier | Contracts | Lifecycle | Pin Tags |",
        "|---|---|---|---|---|---|---|",
    ])
    for r in records:
        lines.append(
            f"| [`{r['mod']}`]({r['link']}) | {r['rank']} | {r['sub_ns']} | {r['ax_tier']} "
            f"| {r['contracts']} | {r['life_tier']} | {r['tags']} |"
        )

    lines.extend([
        "",
        "## Declaration-Level Contracts (`[[declaration_contracts]]`)",
        "",
        "| Declaration | Max Axioms | Kind |",
        "|---|---|---|",
    ])
    for c in contracts:
        max_ax = c.get("max_axioms", [])
        max_str = "`#[]`" if not max_ax else "`[" + ", ".join(str(a) for a in max_ax) + "]`"
        label = f"`{c['name']}`"
        if source := index.decls.get(c["name"]):
            label = f"[{label}]({source[1].removeprefix('formal/')})"
        lines.append(f"| {label} | {max_str} | `{c.get('kind', '')}` |")

    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true", help=f"Write {INDEX_REL}")
    mode.add_argument("--check", action="store_true", help=f"Verify {INDEX_REL} is up to date")
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    out_path = repo_root / INDEX_REL
    expected = generate_index(repo_root)

    if args.write:
        out_path.write_text(expected, encoding="utf-8")
        print(f"wrote {INDEX_REL} ({len(expected.splitlines())} lines)")
        updated_docs = sync_count_markers(repo_root)
        if updated_docs:
            print(f"synced count markers in {', '.join(updated_docs)}")
        return 0

    if not out_path.is_file():
        print(f"{INDEX_REL}:1: missing auto-generated index (run sync_formal_docs.py --write)", file=sys.stderr)
        return 1
    actual = out_path.read_text(encoding="utf-8")
    if actual != expected:
        print(f"{INDEX_REL}:1: stale auto-generated index (run sync_formal_docs.py --write)", file=sys.stderr)
        return 1
    marker_errors = check_count_markers(repo_root)
    if marker_errors:
        for err in marker_errors:
            print(err, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
