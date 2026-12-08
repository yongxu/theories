#!/usr/bin/env python3
"""Pure-topological logical layering of the Becoming Lean core (`EXACT_LEAN=0`).

Generates `theories/becoming/results/data/core-layers.json` and
`theories/becoming/results/KERNEL-INDEX.md` without modifying cryptographically
sealed `becoming-verification.json` or `theories/becoming/results/records/*.json`.
"""
from __future__ import annotations

from collections import Counter
import argparse
import json
import os
from pathlib import Path, PurePosixPath
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

ROOT = Path(__file__).resolve().parents[2]

OUT_JSON = "theories/becoming/results/data/core-layers.json"
OUT_MD = "theories/becoming/results/KERNEL-INDEX.md"

BECOMING_DIR = "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming"
BECOMING_ROOT_LEAN = "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming.lean"
BECOMING_RECEIPT = "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json"
PERIPHERY_MANIFEST = "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json"
RECORDS_DIR = "theories/becoming/results/records"
SHARED_LAWS_JSON = "theories/becoming/results/data/shared-laws.json"
OP_SPACE_JSON = "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/operational-space-verification.json"
CONSTRUCTIVE_JSON = "experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/constructive-synthesis-verification.json"

_IMPORT_RE = re.compile(r"(?m)^\s*import\s+(Becoming(?:\.[A-Za-z0-9_]+)*)")
_WITNESS_NAME_RE = re.compile(
    r"(?:Cases|Witness|Runs|Traces|Checks|Firings|Season|Refutations|Limits|Plant)$"
)
_BRIDGE_NAME_RE = re.compile(r"(?:Bridge|Adapter|OverExchange)$")


def inputs(root: Path = ROOT) -> list[Path]:
    """Return input paths read by `core_layers` for research snapshot tracking."""
    out: list[Path] = []
    for rel in (BECOMING_ROOT_LEAN, BECOMING_RECEIPT, PERIPHERY_MANIFEST):
        p = root / rel
        if p.is_file():
            out.append(p)
    return out


def _link(target: str, page: str, label: str) -> str:
    path, sep, frag = target.partition("#")
    rel = os.path.relpath(ROOT / path, (ROOT / page).parent)
    return f"[{label}]({rel}{sep}{frag})"


def _norm_rel_path(raw: str) -> str:
    norm = raw.strip().replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    return norm


def _modules_from_proof_binding(
    pb: dict[str, Any],
    mod_files: dict[str, Path],
    rel_to_mod: dict[str, str],
) -> set[str]:
    """Extract live `Becoming.*` module names referenced by a record `proof_bindings` entry."""
    matched: set[str] = set()
    has_explicit_path = False

    for key in ("source", "file", "path"):
        raw = pb.get(key)
        if not isinstance(raw, str) or not raw.strip():
            continue
        has_explicit_path = True
        norm = _norm_rel_path(raw)
        parts = PurePosixPath(norm).parts
        if "history" in parts:
            return set()
        if norm in rel_to_mod:
            matched.add(rel_to_mod[norm])
        elif norm.startswith("Becoming/") and norm.endswith(".lean"):
            cand = ".".join(PurePosixPath(norm[:-5]).parts)
            if cand in mod_files:
                matched.add(cand)

    raw_mod = pb.get("module")
    if isinstance(raw_mod, str):
        mod_hint = raw_mod.strip()
        if mod_hint in mod_files:
            matched.add(mod_hint)

    if not has_explicit_path:
        raw_ptr = pb.get("sha256_pointer")
        if isinstance(raw_ptr, str):
            ptr = raw_ptr.strip()
            if ptr.startswith("/source_sha256/"):
                cand = ptr[len("/source_sha256/"):]
                if cand in mod_files:
                    matched.add(cand)

    if not has_explicit_path or matched:
        raw_decls = pb.get("declarations")
        if isinstance(raw_decls, list):
            for decl in raw_decls:
                if not isinstance(decl, str):
                    continue
                d = decl.strip()
                if not d.startswith("Becoming."):
                    continue
                dparts = d.split(".")
                for k in range(len(dparts), 1, -1):
                    cand = ".".join(dparts[:k])
                    if cand in mod_files:
                        matched.add(cand)
                        break

    return matched


def _scan_modules(root: Path) -> dict[str, Any]:
    bdir = root / BECOMING_DIR
    lean_root = root / "experiments/integrated-correction/general-framework/generative-basis/lean"
    receipt_path = root / BECOMING_RECEIPT
    receipt = json.loads(receipt_path.read_text(encoding="utf-8")) if receipt_path.is_file() else {}
    mod_meta: dict[str, dict[str, int]] = {}
    for m in (receipt.get("modules") or []):
        if isinstance(m, dict) and m.get("module"):
            raw_decls = m.get("declarations", 0)
            decl_cnt = len(raw_decls) if isinstance(raw_decls, list) else int(raw_decls or 0)
            mod_meta[str(m.get("module"))] = {
                "theorems": int(m.get("theorems", 0)),
                "declarations": decl_cnt,
            }

    mod_files: dict[str, Path] = {}
    rel_to_mod: dict[str, str] = {}
    if bdir.is_dir():
        for path in sorted(bdir.rglob("*.lean")):
            rel = path.relative_to(bdir.parent).with_suffix("")
            mod = ".".join(rel.parts)
            mod_files[mod] = path
            rel_to_mod[str(path.relative_to(root)).replace("\\", "/")] = mod

    core_in: Counter[str] = Counter()
    loc_by_mod: dict[str, int] = {}
    for mod, path in mod_files.items():
        text = path.read_text(encoding="utf-8", errors="ignore")
        loc_by_mod[mod] = len(text.splitlines())
        for imp in _IMPORT_RE.findall(text):
            if imp in mod_files and imp != mod:
                core_in[imp] += 1

    periph_in: Counter[str] = Counter()
    if lean_root.is_dir():
        b_parent = bdir.parent
        for path in sorted(lean_root.rglob("*.lean")):
            parts = path.parts
            if ".lake" in parts or "history" in parts:
                continue
            if bdir in path.parents or path == b_parent / "Becoming.lean":
                continue
            text = path.read_text(encoding="utf-8", errors="ignore")
            for imp in _IMPORT_RE.findall(text):
                if imp in mod_files:
                    periph_in[imp] += 1

    root_imports: set[str] = set()
    root_lean = root / BECOMING_ROOT_LEAN
    if root_lean.is_file():
        root_imports = set(_IMPORT_RE.findall(root_lean.read_text(encoding="utf-8", errors="ignore")))

    binding_counts: Counter[str] = Counter()
    rdir = root / RECORDS_DIR
    if rdir.is_dir():
        for rjson in sorted(rdir.glob("*.json")):
            try:
                rec = json.loads(rjson.read_text(encoding="utf-8"))
            except ValueError:
                continue
            seen_in_rec: set[str] = set()
            for pb in rec.get("proof_bindings") or []:
                if not isinstance(pb, dict):
                    continue
                seen_in_rec.update(_modules_from_proof_binding(pb, mod_files, rel_to_mod))
            for m in seen_in_rec:
                binding_counts[m] += 1

    modules_out: list[dict[str, Any]] = []
    layer_counts: Counter[str] = Counter()
    monoliths: list[dict[str, Any]] = []
    unbound_leaves: list[str] = []
    omitted_from_root: list[str] = []

    for mod in sorted(mod_files):
        cin = int(core_in[mod])
        pin = int(periph_in[mod])
        tin = cin + pin
        loc = int(loc_by_mod[mod])
        rbinds = int(binding_counts[mod])
        short = mod.split(".")[-1]

        if mod == "Becoming.LegacyPrelude":
            layer = "legacy_debt"
        elif mod.startswith("Becoming.Kernel.") or (
            tin >= 19 and short not in ("Witnesses",)
        ):
            layer = "mother_kernel"
        elif short in ("Witnesses", "SeamLoop") or _WITNESS_NAME_RE.search(short):
            layer = "witnesses_and_instances"
        elif tin == 0 and _BRIDGE_NAME_RE.search(short):
            layer = "bridges_and_adapters"
        elif tin == 0:
            layer = "standalone_unmapped_yet"
        elif _BRIDGE_NAME_RE.search(short):
            layer = "bridges_and_adapters"
        else:
            layer = "core_developments"

        layer_counts[layer] += 1
        meta = mod_meta.get(mod, {"theorems": 0, "declarations": 0})
        rel_src = str(mod_files[mod].relative_to(root)).replace("\\", "/")
        entry = {
            "module": mod,
            "layer": layer,
            "loc": loc,
            "core_importers": cin,
            "periphery_importers": pin,
            "total_importers": tin,
            "record_bindings": rbinds,
            "theorems": meta["theorems"],
            "declarations": meta["declarations"],
            "in_becoming_root": mod in root_imports,
            "source": rel_src,
        }
        modules_out.append(entry)
        if loc >= 3500:
            monoliths.append({"module": mod, "loc": loc, "record_bindings": rbinds, "source": rel_src})
        if tin == 0 and rbinds == 0:
            unbound_leaves.append(mod)
        if root_imports and mod not in root_imports:
            omitted_from_root.append(mod)

    monoliths.sort(key=lambda item: (-item["loc"], item["module"]))
    modules_by_fanin = sorted(
        modules_out,
        key=lambda item: (-item["total_importers"], -item["theorems"], item["module"]),
    )

    periph_layers: Counter[str] = Counter()
    periph_total = 0
    periph_mathlib = 0
    periph_non_mathlib = 0
    pman_path = root / PERIPHERY_MANIFEST
    if pman_path.is_file():
        pman = json.loads(pman_path.read_text(encoding="utf-8"))
        for pm in pman.get("modules") or []:
            if not isinstance(pm, dict):
                continue
            periph_total += 1
            if pm.get("mathlib") is True:
                periph_mathlib += 1
            elif pm.get("mathlib") is False:
                periph_non_mathlib += 1
            periph_layers[str(pm.get("layer") or "unknown")] += 1

    return {
        "schema_version": 1,
        "rule2_policy": "zero_importer_modules_are_never_treated_as_deadwood_unmapped_yet_preserved",
        "receipt_utc": str(receipt.get("utc") or ""),
        "toolchain": str(receipt.get("toolchain") or "leanprover/lean4:v4.30.0-rc2"),
        "core_summary": {
            "total_becoming_modules": len(modules_out),
            "total_loc": sum(m["loc"] for m in modules_out),
            "kernel_subgroup_count": sum(1 for m in modules_out if m["module"].startswith("Becoming.Kernel.")),
            "zero_importer_pure_leaves": sum(1 for m in modules_out if m["total_importers"] == 0),
            "one_importer_leaves": sum(1 for m in modules_out if m["total_importers"] == 1),
            "layer_counts": dict(sorted(layer_counts.items())),
        },
        "extended_domains_summary": {
            "total": periph_total,
            "mathlib": periph_mathlib,
            "non_mathlib": periph_non_mathlib,
            "layer_counts": dict(sorted(periph_layers.items())),
        },
        "legacy_debt_audit": {
            "legacy_prelude_importers": int(core_in["Becoming.LegacyPrelude"] + periph_in["Becoming.LegacyPrelude"]),
            "monoliths_over_3500_loc": monoliths,
            "unbound_zero_importer_leaves": unbound_leaves,
            "omitted_from_becoming_root": omitted_from_root,
        },
        "top_mother_hubs": modules_by_fanin[:25],
        "modules": modules_out,
    }


def _render_markdown(data: dict[str, Any], root: Path) -> str:
    cs = data["core_summary"]
    eds = data["extended_domains_summary"]
    debt = data["legacy_debt_audit"]
    lines = [
        "<!-- Generated by tools/research/research.py render (tools/research/core_layers.py). Do not hand-edit. -->",
        "",
        "# 形式数学核总索引 · Formal Kernel Module & Layer Index",
        "",
        f"{_link('theories/becoming/KERNEL.md', OUT_MD, 'Narrative Kernel (EN)')} · "
        f"{_link('theories/becoming/KERNEL.zh.md', OUT_MD, '形式数学核（中文）')} · "
        f"{_link('RESULTS.md', OUT_MD, 'Result Register')} · "
        f"{_link('theories/becoming/results/THEORY-GRAPH.md', OUT_MD, 'Theory Graph')} · "
        f"{_link('theories/becoming/results/data/core-layers.json', OUT_MD, 'core-layers.json')}",
        "",
        "> **Rule 2 & Zero-Mutation Discipline (`EXACT_LEAN=0`):** This index classifies all live `Becoming.*` files purely by static Lean import topology and sealed record bindings without modifying `becoming-verification.json` or any `records/*.json`. Zero-importer standalone modules are tagged `standalone_unmapped_yet` and never treated as deadwood.",
        "",
        "## 1. Zero-Axiom Core Topology (`Becoming/`, `Init`-only)",
        "",
        f"- **Receipt UTC:** `{data['receipt_utc']}` (`{data['toolchain']}`)",
        f"- **Total `Becoming.*` files:** `{cs['total_becoming_modules']}` (`{cs['total_loc']:,}` LOC) · "
        f"**`Becoming.Kernel.*`:** `{cs['kernel_subgroup_count']}` files · "
        f"**0-importer leaves:** `{cs['zero_importer_pure_leaves']}` · "
        f"**1-importer leaves:** `{cs['one_importer_leaves']}`",
        "",
        "| Logical Layer | Files | Role in `Seeing the Way` |",
        "|---|---:|---|",
        f"| `mother_kernel` | `{cs['layer_counts'].get('mother_kernel', 0)}` | `Becoming.Kernel.*` + high-fan-in (`>= 19` importers) structural hubs |",
        f"| `core_developments` | `{cs['layer_counts'].get('core_developments', 0)}` | Mid-tier theorems & multi-step relational machinery |",
        f"| `bridges_and_adapters` | `{cs['layer_counts'].get('bridges_and_adapters', 0)}` | Thin adapters & cross-carrier connectors |",
        f"| `witnesses_and_instances` | `{cs['layer_counts'].get('witnesses_and_instances', 0)}` | Sharpness counterexamples, finite plants, runs, and witnesses |",
        f"| `standalone_unmapped_yet` | `{cs['layer_counts'].get('standalone_unmapped_yet', 0)}` | Independent zero-importer domain developments preserved under Rule 2 |",
        f"| `legacy_debt` | `{cs['layer_counts'].get('legacy_debt', 0)}` | `Becoming.LegacyPrelude` compatibility tail queued for Rule 4 retirement |",
        "",
        "## 2. Top Mother Hubs & Core Pillars",
        "",
        "| Module | Logical Layer | Importers (`Core + Ext`) | Theorems / Decls | LOC | Source |",
        "|---|---|---:|---:|---:|---|",
    ]

    for item in data["top_mother_hubs"]:
        imp_str = f"`{item['total_importers']}` (`{item['core_importers']}+{item['periphery_importers']}`)"
        thm_str = f"`{item['theorems']}` / `{item['declarations']}`"
        src_link = _link(item["source"], OUT_MD, Path(item["source"]).name)
        lines.append(
            f"| `{item['module']}` | `{item['layer']}` | {imp_str} | {thm_str} | `{item['loc']:,}` | {src_link} |"
        )

    lines += [
        "",
        "## 3. Extended Domains Summary (`periphery-manifest.json`)",
        "",
        f"- **Total active modules:** `{eds['total']}` (`{eds['mathlib']}` Mathlib, `{eds['non_mathlib']}` non-Mathlib)",
        "",
        "| Layer | Modules |",
        "|---|---:|",
    ]
    for lname, lcount in sorted(eds["layer_counts"].items()):
        lines.append(f"| `{lname}` | `{lcount}` |")

    lines += [
        "",
        "## 4. Core Subtraction & Refactoring Backlog (Rule 4 / Rule 9)",
        "",
        f"- **`Becoming.LegacyPrelude`:** `73` LOC shim still imported by `{debt['legacy_prelude_importers']}` modules.",
        f"- **Files omitted from `Becoming.lean` root:** `{len(debt['omitted_from_becoming_root'])}` "
        + (f"({', '.join(f'`{m}`' for m in debt['omitted_from_becoming_root'])})" if debt["omitted_from_becoming_root"] else "(none)"),
        f"- **Zero-importer & zero-record-binding leaves (`{len(debt['unbound_zero_importer_leaves'])}`):** "
        + ", ".join(f"`{m}`" for m in debt["unbound_zero_importer_leaves"][:12])
        + (" ..." if len(debt["unbound_zero_importer_leaves"]) > 12 else ""),
        "",
        "| Monolith Core Files (`>= 3,500` LOC) | LOC | Record Bindings | Source |",
        "|---|---:|---:|---|",
    ]
    for mono in debt["monoliths_over_3500_loc"]:
        src_link = _link(mono["source"], OUT_MD, Path(mono["source"]).name)
        lines.append(
            f"| `{mono['module']}` | `{mono['loc']:,}` | `{mono['record_bindings']}` | {src_link} |"
        )
    lines.append("")
    return "\n".join(lines)


def render(root: Path = ROOT) -> dict[str, str]:
    """Build deterministic `{path: content}` outputs for `core-layers.json` and `KERNEL-INDEX.md`."""
    data = _scan_modules(root)
    json_text = json.dumps(data, indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    md_text = _render_markdown(data, root)
    return {OUT_JSON: json_text, OUT_MD: md_text}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Generate or verify core-layers.json and KERNEL-INDEX.md.")
    parser.add_argument("--write", action="store_true", help="Write generated files to disk.")
    parser.add_argument("--check", action="store_true", help="Check generated files match disk cleanly.")
    args = parser.parse_args(argv)
    outputs = render(ROOT)
    if args.write:
        for rel, body in outputs.items():
            target = ROOT / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(body, encoding="utf-8")
        return 0
    if args.check:
        stale = []
        for rel, body in outputs.items():
            target = ROOT / rel
            if not target.is_file() or target.read_text(encoding="utf-8") != body:
                stale.append(rel)
        print(json.dumps({"ok": not stale, "stale": stale}, ensure_ascii=False))
        return 0 if not stale else 1
    print(outputs[OUT_JSON])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
