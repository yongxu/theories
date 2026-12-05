"""Unified Lean verification receipt loader supporting all repository receipt schemas (`-B -O`-safe)."""
from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Iterable

sys.dont_write_bytecode = True

from . import lean


def extract_receipt_decls(
    data: dict,
    *,
    errors: list[str] | None = None,
    label: str = "receipt",
    rel_path: str = "",
) -> dict[str, tuple[str, list[str]]]:
    """Extract `full_name -> (kind, sorted_axioms)` from list- or dict-shaped `modules`."""
    dmap: dict[str, tuple[str, list[str]]] = {}
    sorry_hits = 0
    mods = data.get("modules")

    if isinstance(mods, list):
        for mod in mods:
            if not isinstance(mod, dict):
                continue
            if mod.get("kernel_checked") is False and errors is not None:
                errors.append(
                    f"[{label}] Receipt {rel_path} kernel_checked=False on {mod.get('module')}"
                )
            ax_deps = mod.get("axiom_dependencies") or {}
            decls = mod.get("declarations")
            if isinstance(decls, list) and decls:
                for d in decls:
                    name = str(d["name"])
                    axs = d.get("axioms") if d.get("axioms") is not None else ax_deps.get(name, [])
                    norm_axs = sorted(str(a) for a in axs)
                    if any("sorry" in a.lower() for a in norm_axs):
                        sorry_hits += 1
                    dmap[name] = (str(d["kind"]), norm_axs)
            else:
                # `cga-lean-verification.json` style: `authored_declarations` / `theorems` + `axiom_dependencies`
                for name, axs in ax_deps.items():
                    norm_axs = sorted(str(a) for a in axs)
                    if any("sorry" in a.lower() for a in norm_axs):
                        sorry_hits += 1
                    dmap[str(name)] = ("theorem", norm_axs)
                for name in mod.get("theorems") or []:
                    if str(name) not in dmap:
                        axs = ax_deps.get(str(name), [])
                        norm_axs = sorted(str(a) for a in axs)
                        if any("sorry" in a.lower() for a in norm_axs):
                            sorry_hits += 1
                        dmap[str(name)] = ("theorem", norm_axs)
    elif isinstance(mods, dict):
        for _mod_key, mod in mods.items():
            if not isinstance(mod, dict):
                continue
            if mod.get("kernel_checked") is False and errors is not None:
                errors.append(
                    f"[{label}] Receipt {rel_path} kernel_checked=False on {_mod_key}"
                )
            authored = mod.get("authored")
            if isinstance(authored, dict):
                for name, info in authored.items():
                    if isinstance(info, dict):
                        norm_axs = sorted(str(a) for a in info.get("axioms", []))
                        if any("sorry" in a.lower() for a in norm_axs):
                            sorry_hits += 1
                        dmap[str(name)] = (str(info.get("kind", "theorem")), norm_axs)
            for name, axs in (mod.get("authored_theorems") or {}).items():
                norm_axs = sorted(str(a) for a in axs)
                if any("sorry" in a.lower() for a in norm_axs):
                    sorry_hits += 1
                dmap[str(name)] = ("theorem", norm_axs)
            for name, axs in (mod.get("authored_defs") or {}).items():
                norm_axs = sorted(str(a) for a in axs)
                if any("sorry" in a.lower() for a in norm_axs):
                    sorry_hits += 1
                dmap[str(name)] = ("def", norm_axs)

    if sorry_hits > 0 and errors is not None:
        errors.append(f"[{label}] Receipt {rel_path} reports {sorry_hits} sorryAx")
    return dmap


def load_receipt(
    rel_receipt_from_repo: str,
    *,
    repo_root: Path,
    lean_root: Path,
    expected_sha256: str | None = None,
    expected_toolchain: str = lean.EXPECTED_TOOLCHAIN,
    require_flags: Iterable[str] = (),
    check_sources: bool = True,
    errors: list[str] | None = None,
    label: str = "receipt",
) -> tuple[dict | None, dict[str, tuple[str, list[str]]] | None]:
    """Load and validate a Lean verification receipt on disk."""
    errs = errors if errors is not None else []
    rpath = repo_root / rel_receipt_from_repo
    if not rpath.is_file():
        errs.append(f"[{label}] Missing receipt file: {rel_receipt_from_repo}")
        return None, None

    if expected_sha256 is not None:
        actual_sha = lean.sha256_file(rpath)
        if actual_sha != expected_sha256:
            errs.append(
                f"[{label}] Receipt {rel_receipt_from_repo} SHA-256 mismatch: got {actual_sha}, expected {expected_sha256}"
            )

    data = json.loads(rpath.read_text(encoding="utf-8"))
    if data.get("status") != "passed":
        errs.append(
            f"[{label}] Receipt {rel_receipt_from_repo} status={data.get('status')!r} != 'passed'"
        )
    tc = data.get("toolchain")
    if expected_toolchain and tc and tc != expected_toolchain:
        errs.append(
            f"[{label}] Receipt {rel_receipt_from_repo} toolchain={tc!r} != {expected_toolchain!r}"
        )
    for flag in require_flags:
        if data.get(flag) is not True:
            errs.append(
                f"[{label}] Receipt {rel_receipt_from_repo} missing required flag {flag}=True"
            )

    if check_sources:
        sp = data.get("source_paths")
        sh = data.get("source_sha256")
        if isinstance(sp, dict) and sp and isinstance(sh, dict) and sh:
            for k, rel_src in sp.items():
                src_path = lean_root / rel_src
                if not src_path.is_file():
                    cand = repo_root / rel_src
                    src_path = cand if cand.is_file() else src_path
                if not src_path.is_file():
                    errs.append(
                        f"[{label}] Receipt {rel_receipt_from_repo} missing source {rel_src}"
                    )
                else:
                    got_sha = lean.sha256_file(src_path)
                    if got_sha != sh.get(k):
                        errs.append(
                            f"[{label}] Receipt {rel_receipt_from_repo} SHA-256 mismatch on {rel_src}"
                        )
        elif isinstance(data.get("modules"), dict):
            checked_any = False
            for mkey, mod in data["modules"].items():
                if not isinstance(mod, dict):
                    continue
                rel_src = mod.get("file")
                exp_msha = mod.get("sha256")
                if isinstance(rel_src, str) and isinstance(exp_msha, str):
                    checked_any = True
                    cand = lean_root / rel_src
                    if not cand.is_file():
                        # Some receipts store module path relative to package dir rather than lean_root
                        cand2 = rpath.parent / rel_src
                        cand = cand2 if cand2.is_file() else cand
                    if not cand.is_file():
                        errs.append(
                            f"[{label}] Receipt {rel_receipt_from_repo} missing module source {rel_src} ({mkey})"
                        )
                    else:
                        got_sha = lean.sha256_file(cand)
                        if got_sha != exp_msha:
                            errs.append(
                                f"[{label}] Receipt {rel_receipt_from_repo} SHA-256 mismatch on {rel_src}"
                            )
            if not checked_any:
                errs.append(
                    f"[{label}] Receipt {rel_receipt_from_repo} missing source_paths/source_sha256"
                )
        elif isinstance(data.get("modules"), list):
            checked_any = False
            for mod in data["modules"]:
                if not isinstance(mod, dict):
                    continue
                rel_src = mod.get("source_path")
                exp_msha = mod.get("source_sha256")
                if isinstance(rel_src, str) and isinstance(exp_msha, str):
                    checked_any = True
                    cand = repo_root / rel_src
                    if not cand.is_file():
                        cand = lean_root / rel_src
                    if not cand.is_file():
                        errs.append(
                            f"[{label}] Receipt {rel_receipt_from_repo} missing source {rel_src}"
                        )
                    else:
                        got_sha = lean.sha256_file(cand)
                        if got_sha != exp_msha:
                            errs.append(
                                f"[{label}] Receipt {rel_receipt_from_repo} SHA-256 mismatch on {rel_src}"
                            )
            if not checked_any:
                errs.append(
                    f"[{label}] Receipt {rel_receipt_from_repo} missing source_paths/source_sha256"
                )
        else:
            errs.append(
                f"[{label}] Receipt {rel_receipt_from_repo} missing source_paths/source_sha256"
            )

    dmap = extract_receipt_decls(
        data, errors=errs, label=label, rel_path=rel_receipt_from_repo
    )
    return data, dmap
