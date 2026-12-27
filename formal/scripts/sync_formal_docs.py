#!/usr/bin/env python3
"""Auto-generate and verify `formal/INDEX.md` and cross-doc SSOT counters.

Pure Python 3 standard library only, safe under `python3 -B -O` (zero bare `assert` statements).
Usage:
  python3 -B formal/scripts/sync_formal_docs.py --write
  python3 -B formal/scripts/sync_formal_docs.py --check
"""
from __future__ import annotations

import argparse
import hashlib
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
    from .check_headers import main_names, title
    from .lean_source import import_lines, reexports, scrub_lean_comments_and_strings
else:
    from check_anchor_registry import LeanIndex
    from check_headers import main_names, title
    from lean_source import import_lines, reexports, scrub_lean_comments_and_strings

INDEX_REL = "formal/INDEX.md"
LAYERS_REL = "formal/layers.toml"
BRIDGES_LEDGER_REL = "wen/spec/bridges_ledger.json"
DEAD_ENDS_REL = "history/archaeology/data/dead_ends.json"
TESTS_MD_REL = "empirical/TESTS.md"
# Receipt sets of the independent checker, each shown under its own tag.
NANODA_RECEIPTS = {
    "nanoda-v1": "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json",
    "nanoda-v2": "empirical/mirror/nanoda-receipts-v2/alignment_boundary_receipts.json",
    "nanoda-v3": "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json",
}
FOURTH_RECEIPT_REL = "wen/bridges/general/nanoda_fourth_kernel_receipt.json"
COUNT_MARKER_FILES = (
    "README.md",
    "AGENTS.md",
    "docs/README.md",
    "docs/LOOP.md",
    "docs/LOOP-NOTES.md",
    "docs/THE-WHOLE-PICTURE.zh.md",
    "docs/THE-WHOLE-PICTURE.md",
    "docs/KERNEL.zh.md",
    "docs/KERNEL.md",
    "docs/TCB-ASSUMPTIONS.zh.md",
    "docs/design/ALIGNMENT-UNIFIED-SKELETON-AND-GAPS.zh.md",
    "docs/design/LINE-B-SINGLE-ARROW-STAGE0.zh.md",
    "docs/design/LIVING-INQUIRY-WHOLE-PICTURE.zh.md",
    "docs/design/TCB-THREAT-MODEL.zh.md",
    "docs/design/shengsheng-boundary/FORMAL-CLOSURE-2026-12-27.zh.md",
    "formal/README.md",
    "docs/design/shengsheng-boundary/CORE-ARCHITECTURE.zh.md",
    "docs/design/shengsheng-boundary/UNIFICATION-ARCHITECTURE.zh.md",
    "docs/design/wen-unification/IDEAL-WEN-GRAMMAR-AND-CANON-ATLAS.zh.md",
    "docs/design/wen-unification/STRUCTURES-AND-DYNAMICS-MAP.zh.md",
    "wen/bridges/README.md",
)
STATUS_HEADER_RE = re.compile(r"STATUS\s+\d{4}-\d{2}-\d{2}:\s*(RETRACTED|NARROWED)\b")
COUNT_MARKER_RE = re.compile(r"(<!-- auto:([a-z0-9_]+) -->)([^<]*)(<!-- /auto:\2 -->)")
DECL_HINT_RE = re.compile(
    r"(?m)^(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:def|theorem|lemma|abbrev|structure|inductive|class|opaque|axiom|constant|instance)\b"
)
TESTS_SUMMARY_RE = re.compile(r"There are (\d+) entries \(([^)]+)\)")
DE_NUM_RE = re.compile(r"^DE-(0[1-9]|[1-9]\d+)$", re.ASCII)


def scan_status_header(raw_text: str) -> str | None:
    """Return 'retracted' or 'narrowed' if the first 30 lines carry a STATUS header."""
    head = "\n".join(raw_text.splitlines()[:30])
    match = STATUS_HEADER_RE.search(head)
    return match.group(1).lower() if match else None


def _match_prefix(mod_name: str, prefixes: list[str]) -> str | None:
    best: str | None = None
    for p in prefixes:
        if mod_name == p or mod_name.startswith(p + "."):
            if best is None or len(p) > len(best):
                best = p
    return best


def _walk_dao_lean_files(dao_dir: Path) -> list[Path]:
    lean_files: list[Path] = []
    if dao_dir.exists():
        for dirpath, dirnames, filenames in os.walk(dao_dir):
            dirnames[:] = sorted(d for d in dirnames if d != ".lake")
            for fname in sorted(filenames):
                if fname.endswith(".lean"):
                    lean_files.append(Path(dirpath) / fname)
    return sorted(lean_files)


def _transitive_mathlib_modules(raw_by_mod: dict[str, str]) -> set[str]:
    """Return the subset of `Dao.*` modules that transitively import `Mathlib`."""
    direct_imports: dict[str, list[str]] = {}
    for mod_name, raw in raw_by_mod.items():
        imps_by_line = import_lines(scrub_lean_comments_and_strings(raw))
        direct_imports[mod_name] = [imp for imps in imps_by_line.values() for imp in imps]

    memo: dict[str, bool] = {}

    def uses_mathlib(mod_name: str, visiting: set[str]) -> bool:
        if mod_name in memo:
            return memo[mod_name]
        if mod_name in visiting:
            return False
        visiting.add(mod_name)
        found = False
        for imp in direct_imports.get(mod_name, ()):
            if imp == "Mathlib" or imp.startswith("Mathlib."):
                found = True
                break
            if imp in direct_imports and uses_mathlib(imp, visiting):
                found = True
                break
        visiting.remove(mod_name)
        memo[mod_name] = found
        return found

    return {m for m in direct_imports if uses_mathlib(m, set())}


def _compute_formal_stats(repo_root: Path) -> dict[str, int]:
    """Compute authoritative formal counts directly from `formal/layers.toml` + `formal/Dao/**/*.lean`."""
    formal_dir = repo_root / "formal"
    dao_dir = formal_dir / "Dao"
    layers_path = formal_dir / "layers.toml"
    lean_files = _walk_dao_lean_files(dao_dir)

    subns: set[tuple[str, str]] = set()
    analysis_total = 0
    for path in lean_files:
        rel = path.relative_to(dao_dir).with_suffix("")
        parts = rel.parts
        if parts[0] in ("Test", "Tools"):
            continue
        if len(parts) >= 3:
            subns.add((parts[0], parts[1]))
        if parts[0] == "Analysis" and len(parts) >= 2:
            analysis_total += 1

    stats: dict[str, int] = {
        "lean_total": len(lean_files),
        "sub_namespaces": len(subns),
        "analysis_total": analysis_total,
    }
    if not layers_path.is_file():
        return stats

    with layers_path.open("rb") as f:
        layers = tomllib.load(f)

    policy = layers.get("policy", {})
    zero_prefixes = list(policy.get("zero_axiom_prefixes", []))
    exclude_zero = set(policy.get("exclude_zero_axiom", []))
    quarantined = set(policy.get("quarantined_modules", []))
    zero_modules = set(policy.get("zero_axiom_modules", []))
    legacy_exempt = set(policy.get("legacy_inj_eq_exempt", []))
    prefix_tiers: dict[str, str] = dict(policy.get("prefix_tiers", {}))
    tier_keys = list(prefix_tiers.keys())
    standalone_analysis = list(policy.get("standalone_analysis_modules", []))
    contracts = list(layers.get("declaration_contracts", []))

    all_rank_prefixes: list[str] = []
    for entry in layers.get("ranks", []):
        all_rank_prefixes.extend(entry.get("prefixes", []))
    test_prefixes = list(layers.get("test", {}).get("prefixes", ["Dao.Test"]))
    tools_prefixes = list(layers.get("tools", {}).get("prefixes", ["Dao.Tools"]))

    n_strict = 0
    n_legacy = 0
    n_init_three = 0
    n_mathlib = 0
    n_quar = 0
    n_spine = 0
    n_ext = 0
    n_tooling = 0
    n_retracted = 0
    n_narrowed = 0

    raw_by_mod: dict[str, str] = {}
    for path in lean_files:
        rel_formal = path.relative_to(formal_dir)
        mod_name = ".".join(rel_formal.with_suffix("").parts)
        raw_by_mod[mod_name] = path.read_text(encoding="utf-8", errors="replace")
    mathlib_mods = _transitive_mathlib_modules(raw_by_mod)

    for path in lean_files:
        rel_formal = path.relative_to(formal_dir)
        mod_name = ".".join(rel_formal.with_suffix("").parts)
        is_test = _match_prefix(mod_name, test_prefixes) is not None
        is_tool = _match_prefix(mod_name, tools_prefixes) is not None
        rp = _match_prefix(mod_name, all_rank_prefixes)

        if is_test or is_tool:
            n_tooling += 1
        elif rp is not None:
            if mod_name in quarantined:
                n_quar += 1
            elif mod_name in exclude_zero:
                tier = prefix_tiers.get(_match_prefix(mod_name, tier_keys) or "", "extension")
                if tier == "spine":
                    n_spine += 1
                elif tier == "extension":
                    n_ext += 1
            else:
                if _match_prefix(mod_name, zero_prefixes) is not None or mod_name in zero_modules:
                    if mod_name in legacy_exempt:
                        n_legacy += 1
                    else:
                        n_strict += 1
                elif mod_name in mathlib_mods:
                    n_mathlib += 1
                else:
                    n_init_three += 1
                tier = prefix_tiers.get(_match_prefix(mod_name, tier_keys) or "", "extension")
                if tier == "spine":
                    n_spine += 1
                elif tier == "extension":
                    n_ext += 1

        status_tag = scan_status_header(raw_by_mod[mod_name])
        if status_tag == "retracted":
            n_retracted += 1
        elif status_tag == "narrowed":
            n_narrowed += 1

    analysis_standalone = len(standalone_analysis)
    stats.update({
        "strict_zero_ax": n_strict,
        "legacy_inj_eq_ax": n_legacy,
        "init_three_ax": n_init_three,
        "mathlib_three_ax": n_mathlib,
        "quarantined_count": n_quar,
        "spine_count": n_spine,
        "extension_count": n_ext,
        "tooling_count": n_tooling,
        "contracts_count": len(contracts),
        "retracted_count": n_retracted,
        "narrowed_count": n_narrowed,
        "analysis_standalone": analysis_standalone,
        "analysis_connected": max(0, analysis_total - analysis_standalone),
    })
    return stats


def _compute_red_card_stats(repo_root: Path) -> dict[str, int | str]:
    """Compute red-card range & count from `history/archaeology/data/dead_ends.json`."""
    de_file = repo_root / DEAD_ENDS_REL
    if not de_file.is_file():
        return {}
    data = json.loads(de_file.read_text(encoding="utf-8"))
    items = data.get("items", []) if isinstance(data, dict) else data
    if not isinstance(items, list) or not items:
        return {}
    numbered: list[tuple[int, str]] = []
    for item in items:
        if isinstance(item, dict) and isinstance(item.get("id"), str):
            m = DE_NUM_RE.fullmatch(item["id"].strip())
            if m:
                numbered.append((int(m.group(1)), item["id"].strip()))
    if not numbered:
        return {}
    numbered.sort(key=lambda pair: pair[0])
    return {
        "de_range": f"{numbered[0][1]}..{numbered[-1][1]}",
        "de_count": len(numbered),
    }


def _compute_empirical_stats(repo_root: Path) -> dict[str, int]:
    """Parse empirical trial totals dynamically from `empirical/TESTS.md` lead summary line."""
    tests_file = repo_root / TESTS_MD_REL
    if not tests_file.is_file():
        return {}
    with tests_file.open("r", encoding="utf-8", errors="replace") as fh:
        lead = "".join(fh.readline() for _ in range(25))
    m = TESTS_SUMMARY_RE.search(lead)
    if not m:
        return {}
    out: dict[str, int] = {"empirical_total": int(m.group(1))}
    breakdown = m.group(2)
    for key, label in (
        ("empirical_failed", "failed"),
        ("empirical_mixed", "mixed"),
        ("empirical_passed", "passed"),
    ):
        bm = re.search(rf"\b(\d+)\s+{re.escape(label)}\b", breakdown)
        if bm:
            out[key] = int(bm.group(1))
    return out


def _compute_fourth_receipt_stats(repo_root: Path) -> dict[str, int | str]:
    """What Wen's fourth-kernel receipt checked, and how many targets still have the source file
    it checked. For a target whose source has changed, the receipt speaks of the older file only.
    Imported files are not compared: the receipt does not record them."""
    receipt = repo_root / FOURTH_RECEIPT_REL
    if not receipt.is_file():
        return {}
    results = json.loads(receipt.read_text(encoding="utf-8"))["results"]
    current = 0
    for entry in results:
        source = repo_root / entry["source_path"]
        if source.is_file() and hashlib.sha256(source.read_bytes()).hexdigest() == entry["source_sha256"]:
            current += 1
    return {
        "fourth_receipt_decls": f"{sum(entry['checked_declarations_count'] for entry in results):,}",
        "fourth_receipt_targets": len(results),
        "fourth_receipt_current": current,
    }


def _compute_nanoda_v3_stats(repo_root: Path) -> dict[str, int]:
    """Compute `nanoda-v3` receipt counts from `strict_module_receipts.json` + `formal/layers.toml`."""
    receipt_path = repo_root / NANODA_RECEIPTS["nanoda-v3"]
    layers_path = repo_root / LAYERS_REL
    if not receipt_path.is_file() or not layers_path.is_file():
        return {}
    bundle = json.loads(receipt_path.read_text(encoding="utf-8"))
    mods = bundle.get("modules")
    if not isinstance(mods, list):
        return {}

    with layers_path.open("rb") as f:
        layers = tomllib.load(f)
    policy = layers.get("policy", {})
    zero_prefixes = list(policy.get("zero_axiom_prefixes", []))
    zero_modules = set(policy.get("zero_axiom_modules", []))
    excluded = (
        set(policy.get("exclude_zero_axiom", []))
        | set(policy.get("quarantined_modules", []))
        | set(policy.get("legacy_inj_eq_exempt", []))
    )
    prefix_tiers: dict[str, str] = dict(policy.get("prefix_tiers", {}))
    spine_set = {m for m, tier in prefix_tiers.items() if tier == "spine"}

    formal_dir = repo_root / "formal"
    strict_set: set[str] = set()
    for path in _walk_dao_lean_files(formal_dir / "Dao"):
        mod_name = ".".join(path.relative_to(formal_dir).with_suffix("").parts)
        if mod_name not in excluded and (
            mod_name in zero_modules or _match_prefix(mod_name, zero_prefixes) is not None
        ):
            strict_set.add(mod_name)

    by_mod: dict[str, dict[str, object]] = {}
    for entry in mods:
        if isinstance(entry, dict) and isinstance(entry.get("module"), str):
            by_mod[entry["module"]] = entry

    return {
        "nanoda_v3_total": len(mods),
        "nanoda_v3_verified": sum(1 for e in mods if isinstance(e, dict) and e.get("status") == "VERIFIED"),
        "nanoda_v3_import_only": sum(1 for e in mods if isinstance(e, dict) and e.get("status") == "IMPORT_ONLY"),
        "nanoda_v3_strict_verified": sum(
            1 for m in strict_set if m in by_mod and by_mod[m].get("status") == "VERIFIED"
        ),
        "nanoda_v3_strict_import_only": sum(
            1 for m in strict_set if m in by_mod and by_mod[m].get("status") == "IMPORT_ONLY"
        ),
        "nanoda_v3_spine_verified": sum(
            1 for m in spine_set if m in by_mod and by_mod[m].get("status") == "VERIFIED"
        ),
        "nanoda_v3_spine_import_only": sum(
            1 for m in spine_set if m in by_mod and by_mod[m].get("status") == "IMPORT_ONLY"
        ),
    }


def _compute_pinned_contract_stats(repo_root: Path) -> dict[str, int]:
    """Compute Tier-S / Tier-E pinned theorem counts from comparator manifests."""
    out: dict[str, int] = {}
    spine_manifest = repo_root / "formal" / "Dao" / "Test" / "spine_comparator_manifest.json"
    ext_manifest = repo_root / "formal" / "Dao" / "Test" / "extension_comparator_manifest.json"
    if spine_manifest.is_file():
        data = json.loads(spine_manifest.read_text(encoding="utf-8"))
        theorems = data.get("theorems")
        if isinstance(theorems, list):
            out["spine_pinned_count"] = len(theorems)
    if ext_manifest.is_file():
        data = json.loads(ext_manifest.read_text(encoding="utf-8"))
        theorems = data.get("theorems")
        if isinstance(theorems, list):
            out["extension_pinned_count"] = len(theorems)
    if "spine_pinned_count" in out and "extension_pinned_count" in out:
        out["total_pinned_count"] = out["spine_pinned_count"] + out["extension_pinned_count"]
    return out


def compute_doc_counts(repo_root: Path) -> dict[str, int | str]:
    """Compute deterministic repository SSOT counts/ranges used by auto-sync markers."""
    papers_dir = repo_root / "docs" / "papers"
    primary_papers = (
        sum(1 for p in papers_dir.iterdir() if p.is_dir()) if papers_dir.is_dir() else 0
    )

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

    counts: dict[str, int | str] = {
        "primary_papers": primary_papers,
        "zero_axiom_bridges": zero_axiom_bridges,
        "stable_bridges": stable_bridges,
    }
    counts.update(_compute_formal_stats(repo_root))
    counts.update(_compute_nanoda_v3_stats(repo_root))
    counts.update(_compute_pinned_contract_stats(repo_root))
    counts.update(_compute_red_card_stats(repo_root))
    counts.update(_compute_empirical_stats(repo_root))
    counts.update(_compute_fourth_receipt_stats(repo_root))
    return counts


def _apply_count_markers(text: str, counts: dict[str, int | str]) -> tuple[str, list[str]]:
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
        for lineno, line in enumerate(old_text.splitlines(), start=1):
            for match in COUNT_MARKER_RE.finditer(line):
                _, key, got_val, _ = match.groups()
                if key not in counts:
                    errors.append(f"{rel}:{lineno}: unknown auto marker 'auto:{key}'")
                    continue
                expected_val = str(counts[key])
                if got_val != expected_val:
                    errors.append(
                        f"{rel}:{lineno}: auto:{key} drift "
                        f"(expected={expected_val!r}, got={got_val!r}; run sync_formal_docs.py --write)"
                    )
    return errors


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
            eligible = set(verifier.strict_modules(repo_root)) | set(verifier.permitted_mathlib_modules(repo_root))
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


def _title_cell(raw: str) -> str:
    """A module's title for one table cell, without the module path some old headers repeat."""
    text = re.sub(r"\s*\(`Dao\.[^)]*\)", "", title(raw) or "—")
    return text.replace("|", "/")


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
    tier_keys = list(prefix_tiers.keys())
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
    lean_files = _walk_dao_lean_files(dao_dir)

    # Read each .lean file once; only invoke LeanIndex.parse_file on files that can define
    # a declared contract (keeps --check well under 1s while staying exact even across moves).
    contract_leaf_names = {c["name"].rsplit(".", 1)[-1] for c in contracts}
    raw_by_path: dict[Path, str] = {}
    raw_by_mod: dict[str, str] = {}
    barrels: set[str] = set()
    index = LeanIndex()
    for path in lean_files:
        raw = path.read_text(encoding="utf-8", errors="replace")
        raw_by_path[path] = raw
        rel_formal = path.relative_to(formal_dir)
        mod_name = ".".join(rel_formal.with_suffix("").parts)
        raw_by_mod[mod_name] = raw
        parts = mod_name.split(".")
        if len(parts) == 2:
            barrels.add(mod_name)
        elif not DECL_HINT_RE.search(raw):
            if reexports(scrub_lean_comments_and_strings(raw)):
                barrels.add(mod_name)
        if contract_leaf_names and any(leaf in raw for leaf in contract_leaf_names):
            index.parse_file(repo_root, path)
    mathlib_mods = _transitive_mathlib_modules(raw_by_mod)

    contracts_by_file: dict[str, list[dict[str, object]]] = defaultdict(list)
    for contract in contracts:
        source = index.decls.get(contract["name"])
        if source:
            contracts_by_file[source[1]].append(contract)

    records: list[dict[str, object]] = []
    for path in lean_files:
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
            barrel = len(parts) == 2 or mod_name in barrels
            sub_ns = "(barrel)" if barrel else ("(flat)" if len(parts) == 3 else parts[2])
            if mod_name in quarantined:
                ax_tier = "0-ax strict (quarantined)"
                life_tier = "quarantined"
            elif mod_name in exclude_zero:
                ax_tier = "Meta (std 3-ax)"
                life_tier = prefix_tiers.get(_match_prefix(mod_name, tier_keys) or "", "extension")
            elif (
                _match_prefix(mod_name, zero_prefixes) is not None
                or mod_name in zero_modules
            ):
                ax_tier = "0-ax legacy `.injEq`" if mod_name in legacy_exempt else "0-ax strict `#[]`"
                tier_key = _match_prefix(mod_name, tier_keys) or ""
                life_tier = prefix_tiers.get(tier_key, "extension")
            else:
                ax_tier = "Mathlib 3-ax" if mod_name in mathlib_mods else "Init 3-ax"
                tier_key = _match_prefix(mod_name, tier_keys) or ""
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

        status_tag = scan_status_header(raw_by_path[path])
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
            "sort_key": (sort_rank, {"(barrel)": 0, "Kernel": 1, "(flat)": 2}.get(sub_ns, 3), mod_name),
            "mod": mod_name,
            "link": path.relative_to(formal_dir).as_posix(),
            "rank": rank_label,
            "sub_ns": sub_ns,
            "ax_tier": ax_tier,
            "contracts": contract_str,
            "life_tier": life_tier,
            "title": _title_cell(raw_by_path[path]),
            "mains": ", ".join(f"`{name}`" for name in main_names(raw_by_path[path])) or "—",
            "tags": tags_str,
            "quarantined": mod_name in quarantined,
            "status_tag": status_tag,
        })

    records.sort(key=lambda r: r["sort_key"])  # type: ignore[arg-type,return-value]

    # Tally summaries strictly from generated records.
    total_files = len(records)
    n_strict = sum(1 for r in records if r["ax_tier"] == "0-ax strict `#[]`")
    n_legacy = sum(1 for r in records if r["ax_tier"] == "0-ax legacy `.injEq`")
    n_meta = sum(1 for r in records if r["ax_tier"] == "Meta (std 3-ax)")
    n_init_three = sum(1 for r in records if r["ax_tier"] == "Init 3-ax")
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
        f"- Axiom tiers: `{n_strict}` strict `#[]`, `{n_legacy}` legacy `.injEq` exempt, `{n_meta}` Meta (std 3-ax), `{n_init_three}` Init 3-ax, `{n_mathlib}` Mathlib 3-ax, `{n_quar}` quarantined strict `#[]`, `{n_tooling}` tooling (audit/CLI)",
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
        "Titles and main theorems are read from each file's header. A dash under *Main theorem* means",
        "that the header does not name one yet.",
    ])
    group = None
    for r in records:
        if (r["rank"], r["sub_ns"]) != group:
            group = (r["rank"], r["sub_ns"])
            where = {"(barrel)": "import lists", "(flat)": "top level", "—": ""}.get(str(r["sub_ns"]), str(r["sub_ns"]))
            lines.extend([
                "",
                f"### {r['rank']}" + (f" · {where}" if where else ""),
                "",
                "| Module | Title | Main theorem | Axiom Tier | Contracts | Lifecycle | Pin Tags |",
                "|---|---|---|---|---|---|---|",
            ])
        lines.append(
            f"| [`{r['mod']}`]({r['link']}) | {r['title']} | {r['mains']} | {r['ax_tier']} "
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
    mode.add_argument("--write", action="store_true", help=f"Write {INDEX_REL} and sync auto markers")
    mode.add_argument("--check", action="store_true", help=f"Verify {INDEX_REL} and all SSOT auto markers")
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

    errors: list[str] = []
    if not out_path.is_file():
        errors.append(f"{INDEX_REL}:1: missing auto-generated index (run sync_formal_docs.py --write)")
    else:
        actual = out_path.read_text(encoding="utf-8")
        if actual != expected:
            errors.append(f"{INDEX_REL}:1: stale auto-generated index (run sync_formal_docs.py --write)")
    errors.extend(check_count_markers(repo_root))
    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
