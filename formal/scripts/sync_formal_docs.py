#!/usr/bin/env python3
"""Auto-generate and verify `formal/INDEX.md` from `formal/layers.toml` + disk + ledgers.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert` statements).
Usage:
  python3 -B formal/scripts/sync_formal_docs.py --write
  python3 -B formal/scripts/sync_formal_docs.py --check
"""
from __future__ import annotations

import argparse
import json
import os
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
NANODA_RECEIPTS_REL = "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json"


def _match_prefix(mod_name: str, prefixes: list[str]) -> str | None:
    best: str | None = None
    for p in prefixes:
        if mod_name == p or mod_name.startswith(p + "."):
            if best is None or len(p) > len(best):
                best = p
    return best


def _load_pin_tags(repo_root: Path) -> tuple[set[str], set[str]]:
    bridge_paths: set[str] = set()
    bridges_file = repo_root / BRIDGES_LEDGER_REL
    if bridges_file.is_file():
        data = json.loads(bridges_file.read_text(encoding="utf-8"))
        sha_map = data.get("dao_sources_sha256", {})
        if isinstance(sha_map, dict):
            bridge_paths.update(sha_map.keys())

    pilot_paths: set[str] = set()
    nanoda_file = repo_root / NANODA_RECEIPTS_REL
    if nanoda_file.is_file():
        data = json.loads(nanoda_file.read_text(encoding="utf-8"))
        modules = data.get("modules", [])
        if isinstance(modules, list):
            for entry in modules:
                if isinstance(entry, dict) and isinstance(entry.get("source_path"), str):
                    pilot_paths.add(entry["source_path"])
    return bridge_paths, pilot_paths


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

    bridge_paths, pilot_paths = _load_pin_tags(repo_root)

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
                life_tier = prefix_tiers.get(tier_key, "spine")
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

        tags: list[str] = []
        if mod_name in quarantined:
            tags.append("`quarantined`")
        if rel_repo in pilot_paths:
            tags.append("`pilot-v2 frozen`")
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
        })

    records.sort(key=lambda r: r["sort_key"])  # type: ignore[arg-type,return-value]

    # Tally summaries strictly from generated records.
    total_files = len(records)
    n_strict = sum(1 for r in records if r["ax_tier"] == "0-ax strict `#[]`")
    n_legacy = sum(1 for r in records if r["ax_tier"] == "0-ax legacy `.injEq`")
    n_mathlib = sum(1 for r in records if r["ax_tier"] == "Mathlib 3-ax")
    n_quar = sum(1 for r in records if r["quarantined"])
    n_pilot = sum(1 for r in records if "`pilot-v2 frozen`" in str(r["tags"]))
    n_bridge = sum(1 for r in records if "`bridge-pinned`" in str(r["tags"]))

    lines: list[str] = [
        "# Formal Module Index (`formal/INDEX.md`)",
        "",
        "> **AUTO-GENERATED — DO NOT EDIT BY HAND.**",
        "> Generated by `python3 -B formal/scripts/sync_formal_docs.py --write` from",
        "> `formal/layers.toml`, `formal/Dao/**/*.lean`, `wen/spec/bridges_ledger.json`, and",
        "> `empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json`.",
        "> Verified by `formal/scripts/check_architecture.py`.",
        "",
        "## Summary",
        "",
        f"- Total `.lean` files under `formal/Dao/`: `{total_files}`",
        f"- Axiom tiers: `{n_strict}` strict `#[]`, `{n_legacy}` legacy `.injEq` exempt, `{n_mathlib}` Mathlib 3-ax, `{n_quar}` quarantined strict `#[]`",
        f"- External pins: `{n_pilot}` `pilot-v2 frozen`, `{n_bridge}` `bridge-pinned`",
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
        return 0

    if not out_path.is_file():
        print(f"{INDEX_REL}:1: missing auto-generated index (run sync_formal_docs.py --write)", file=sys.stderr)
        return 1
    actual = out_path.read_text(encoding="utf-8")
    if actual != expected:
        print(f"{INDEX_REL}:1: stale auto-generated index (run sync_formal_docs.py --write)", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
