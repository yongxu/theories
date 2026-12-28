#!/usr/bin/env python3
"""Structural integrity gate for monotonic Lean module registries.

Checks that:
1. ``wen/atlas/dynamics_catalog.json`` (``modules`` list of module-name strings) and
   ``empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`` (``modules`` list
   of objects carrying ``module``) do NOT silently drop any live, non-quarantined ``.lean``
   module under ``formal/Dao/`` that is absent from ``history/archaeology/data/lean_retired.json``.
2. ``total_leaf_modules == len(modules)`` in ``wen/atlas/dynamics_catalog.json`` (exact int).

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(zero bare ``assert`` statements, zero floating-point logic).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

DYNAMICS_CATALOG_REL: str = "wen/atlas/dynamics_catalog.json"
STRICT_RECEIPTS_REL: str = "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json"
RETIRED_LEDGER_REL: str = "history/archaeology/data/lean_retired.json"

_WHOLE_MODULE_RETIRED_RE: re.Pattern[str] = re.compile(
    r"^(?:\./)?formal/(Dao/[A-Za-z0-9_./-]+)\.lean$"
)


def _git(repo_root: Path, args: list[str], *, timeout_s: int = 15) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(repo_root), *args],
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )


def _split_diff_range(repo_root: Path, diff_range: str) -> tuple[str, str | None, str | None]:
    if "..." in diff_range:
        parts = diff_range.split("...", 1)
        left, right = parts[0].strip(), parts[1].strip()
        if not left or not right:
            return "", None, f"invalid_diff_range:{diff_range}"
        mb = _git(repo_root, ["merge-base", left, right])
        if mb.returncode != 0 or not mb.stdout.strip():
            return "", None, f"merge_base_failed:{diff_range}"
        return mb.stdout.strip(), right, None
    if ".." in diff_range:
        parts = diff_range.split("..", 1)
        left, right = parts[0].strip(), parts[1].strip()
        if not left or not right:
            return "", None, f"invalid_diff_range:{diff_range}"
        return left, right, None
    return "", None, f"invalid_diff_range:{diff_range}"


def _read_json_at_ref(
    repo_root: Path,
    ref: str | None,
    rel_path: str,
) -> tuple[dict[str, Any] | None, bool, str | None]:
    """Return ``(payload, exists, error)``.

    When ``ref`` is ``None``, reads from the working tree.
    """
    if ref is None:
        fp = repo_root / rel_path
        if not fp.is_file():
            return None, False, None
        try:
            data = json.loads(fp.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            return None, True, f"json_read_error:{rel_path}:{exc}"
        if not isinstance(data, dict):
            return None, True, f"json_not_object:{rel_path}"
        return data, True, None

    proc = _git(repo_root, ["show", f"{ref}:{rel_path}"])
    if proc.returncode != 0:
        err = proc.stderr.strip()
        if (
            "does not exist" in err
            or "exists on disk, but not in" in err
            or "path '" in err and "not in" in err
        ):
            return None, False, None
        # Double-check existence with cat-file to avoid masking real git errors.
        cf = _git(repo_root, ["cat-file", "-e", f"{ref}:{rel_path}"])
        if cf.returncode != 0:
            return None, False, None
        return None, True, f"git_show_failed:{ref}:{rel_path}:{err[:160]}"
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return None, True, f"json_parse_error:{ref}:{rel_path}:{exc}"
    if not isinstance(data, dict):
        return None, True, f"json_not_object:{ref}:{rel_path}"
    return data, True, None


def _extract_catalog_modules(data: dict[str, Any], label: str) -> tuple[list[str], str | None]:
    mods = data.get("modules")
    if not isinstance(mods, list):
        return [], f"catalog_modules_not_list:{label}"
    out: list[str] = []
    for idx, entry in enumerate(mods):
        if not isinstance(entry, str) or not entry.strip():
            return [], f"catalog_module_entry_invalid:{label}:{idx}"
        out.append(entry.strip())
    return out, None


def _extract_receipt_modules(data: dict[str, Any], label: str) -> tuple[list[str], str | None]:
    mods = data.get("modules")
    if not isinstance(mods, list):
        return [], f"receipt_modules_not_list:{label}"
    out: list[str] = []
    for idx, entry in enumerate(mods):
        if not isinstance(entry, dict):
            return [], f"receipt_module_entry_not_object:{label}:{idx}"
        mod = entry.get("module")
        if not isinstance(mod, str) or not mod.strip():
            return [], f"receipt_module_name_invalid:{label}:{idx}"
        out.append(mod.strip())
    return out, None


def _extract_retired_modules(data: dict[str, Any] | None) -> set[str]:
    if data is None:
        return set()
    items = data.get("items")
    if not isinstance(items, list):
        return set()
    retired: set[str] = set()
    for item in items:
        if not isinstance(item, dict):
            continue
        former_path = item.get("former_path")
        if not isinstance(former_path, str):
            continue
        # Only whole-module retirements (exact formal/Dao/... .lean path, no #fragment or notes).
        match = _WHOLE_MODULE_RETIRED_RE.match(former_path.strip())
        if match is not None:
            retired.add(match.group(1).replace("/", "."))
    return retired


def _is_quarantined_module(module_name: str) -> bool:
    return "Quarantined" in module_name.split(".")


def _list_live_dao_modules_at_ref(
    repo_root: Path,
    ref: str | None,
) -> tuple[set[str], str | None]:
    if ref is None:
        dao_dir = repo_root / "formal" / "Dao"
        if not dao_dir.is_dir():
            return set(), None
        live: set[str] = set()
        for lean_file in dao_dir.rglob("*.lean"):
            if not lean_file.is_file():
                continue
            rel = lean_file.relative_to(repo_root / "formal").with_suffix("")
            mod = ".".join(rel.parts)
            if not _is_quarantined_module(mod):
                live.add(mod)
        return live, None

    proc = _git(repo_root, ["ls-tree", "-r", "--name-only", ref, "--", "formal/Dao"])
    if proc.returncode != 0:
        return set(), f"git_ls_tree_failed:{ref}:{proc.stderr.strip()[:160]}"
    live = set()
    for raw_line in proc.stdout.splitlines():
        line = raw_line.strip()
        if not line.startswith("formal/") or not line.endswith(".lean"):
            continue
        mod = line[len("formal/") : -len(".lean")].replace("/", ".")
        if not _is_quarantined_module(mod):
            live.add(mod)
    return live, None


def check_monotonic_registries(
    repo_root: Path,
    *,
    diff_range: str | None = None,
) -> dict[str, Any]:
    root = repo_root.resolve()
    errors: list[str] = []
    registries: dict[str, Any] = {}

    is_git = (root / ".git").exists()
    base_ref: str | None = None
    head_ref: str | None = None
    mode: str

    if diff_range is not None:
        mode = "diff-range"
        if not is_git:
            return {
                "ok": False,
                "mode": mode,
                "diff_range": diff_range,
                "errors": ["not_a_git_repository"],
                "registries": {},
            }
        base_ref, head_ref, range_err = _split_diff_range(root, diff_range)
        if range_err is not None:
            return {
                "ok": False,
                "mode": mode,
                "diff_range": diff_range,
                "errors": [range_err],
                "registries": {},
            }
    elif is_git:
        mode = "working-tree"
        head_probe = _git(root, ["rev-parse", "--verify", "HEAD"])
        if head_probe.returncode == 0:
            base_ref = "HEAD"
        else:
            base_ref = None
        head_ref = None
    else:
        mode = "static-only-no-git"
        base_ref = None
        head_ref = None

    # Always validate dynamics_catalog.json schema & total_leaf_modules == len(modules) at target.
    cat_target, cat_target_exists, cat_target_err = _read_json_at_ref(
        root, head_ref, DYNAMICS_CATALOG_REL
    )
    cat_target_mods: list[str] = []
    if cat_target_err is not None:
        errors.append(cat_target_err)
    elif cat_target_exists and cat_target is not None:
        cat_target_mods, ext_err = _extract_catalog_modules(cat_target, "target")
        if ext_err is not None:
            errors.append(ext_err)
        else:
            total_leaf = cat_target.get("total_leaf_modules")
            if type(total_leaf) is not int or total_leaf != len(cat_target_mods):
                errors.append(
                    f"dynamics_catalog_total_leaf_mismatch:total_leaf_modules={total_leaf!r}:len={len(cat_target_mods)}"
                )
            registries["dynamics_catalog"] = {
                "path": DYNAMICS_CATALOG_REL,
                "schema_field": "modules[] (str)",
                "target_count": len(cat_target_mods),
                "total_leaf_modules": total_leaf,
                "count_match": type(total_leaf) is int and total_leaf == len(cat_target_mods),
                "silent_drops": [],
                "allowed_drops": [],
            }
    else:
        registries["dynamics_catalog"] = {
            "path": DYNAMICS_CATALOG_REL,
            "exists_at_target": False,
            "silent_drops": [],
            "allowed_drops": [],
        }

    # Load strict_module_receipts.json at target.
    rec_target, rec_target_exists, rec_target_err = _read_json_at_ref(
        root, head_ref, STRICT_RECEIPTS_REL
    )
    rec_target_mods: list[str] = []
    if rec_target_err is not None:
        errors.append(rec_target_err)
    elif rec_target_exists and rec_target is not None:
        rec_target_mods, ext_err = _extract_receipt_modules(rec_target, "target")
        if ext_err is not None:
            errors.append(ext_err)
        else:
            registries["strict_module_receipts"] = {
                "path": STRICT_RECEIPTS_REL,
                "schema_field": "modules[].module (str)",
                "target_count": len(rec_target_mods),
                "silent_drops": [],
                "allowed_drops": [],
            }
    else:
        registries["strict_module_receipts"] = {
            "path": STRICT_RECEIPTS_REL,
            "exists_at_target": False,
            "silent_drops": [],
            "allowed_drops": [],
        }

    # Compare base vs target when base_ref is available.
    if base_ref is not None:
        cat_base, cat_base_exists, cat_base_err = _read_json_at_ref(
            root, base_ref, DYNAMICS_CATALOG_REL
        )
        cat_base_mods: set[str] = set()
        if cat_base_err is not None:
            errors.append(cat_base_err)
        elif cat_base_exists and cat_base is not None:
            b_list, ext_err = _extract_catalog_modules(cat_base, "base")
            if ext_err is not None:
                errors.append(ext_err)
            else:
                cat_base_mods = set(b_list)

        rec_base, rec_base_exists, rec_base_err = _read_json_at_ref(
            root, base_ref, STRICT_RECEIPTS_REL
        )
        rec_base_mods: set[str] = set()
        if rec_base_err is not None:
            errors.append(rec_base_err)
        elif rec_base_exists and rec_base is not None:
            b_list, ext_err = _extract_receipt_modules(rec_base, "base")
            if ext_err is not None:
                errors.append(ext_err)
            else:
                rec_base_mods = set(b_list)

        cat_drops = sorted(cat_base_mods - set(cat_target_mods))
        rec_drops = sorted(rec_base_mods - set(rec_target_mods))

        # Only scan formal/Dao and lean_retired.json when there are actual drops.
        if cat_drops or rec_drops:
            live_mods, live_err = _list_live_dao_modules_at_ref(root, head_ref)
            if live_err is not None:
                errors.append(live_err)
            retired_data, _, retired_err = _read_json_at_ref(
                root, head_ref, RETIRED_LEDGER_REL
            )
            if retired_err is not None:
                errors.append(retired_err)
            retired_mods = _extract_retired_modules(retired_data)

            for reg_key, drops in (
                ("dynamics_catalog", cat_drops),
                ("strict_module_receipts", rec_drops),
            ):
                silent: list[str] = []
                allowed: list[dict[str, str]] = []
                for mod in drops:
                    if _is_quarantined_module(mod):
                        allowed.append({"module": mod, "reason": "quarantined"})
                    elif mod in retired_mods:
                        allowed.append({"module": mod, "reason": "retired_in_ledger"})
                    elif mod not in live_mods:
                        allowed.append({"module": mod, "reason": "lean_file_deleted"})
                    else:
                        silent.append(mod)
                reg_info = registries.setdefault(reg_key, {})
                reg_info["base_count"] = len(
                    cat_base_mods if reg_key == "dynamics_catalog" else rec_base_mods
                )
                reg_info["silent_drops"] = silent
                reg_info["allowed_drops"] = allowed
                if silent:
                    errors.append(
                        f"{reg_key}_silent_drop:{','.join(silent)}"
                    )
        else:
            registries.setdefault("dynamics_catalog", {})["base_count"] = len(cat_base_mods)
            registries.setdefault("strict_module_receipts", {})["base_count"] = len(rec_base_mods)

    return {
        "ok": len(errors) == 0,
        "mode": mode,
        "diff_range": diff_range,
        "base_ref": base_ref,
        "head_ref": head_ref if head_ref is not None else "WORKTREE",
        "errors": errors,
        "registries": registries,
    }


def _format_text(result: dict[str, Any]) -> str:
    status = "PASS" if result["ok"] else "FAIL"
    lines = [
        f"monotonic-registries: {status} (mode={result['mode']}, base={result['base_ref']}, head={result['head_ref']})"
    ]
    for err in result["errors"]:
        lines.append(f"  ERROR: {err}")
    for key, info in result["registries"].items():
        if "target_count" in info:
            extra = ""
            if "total_leaf_modules" in info:
                extra = f", total_leaf_modules={info['total_leaf_modules']}"
            lines.append(
                f"  {key}: target={info['target_count']}{extra}, "
                f"silent_drops={len(info.get('silent_drops', []))}, "
                f"allowed_drops={len(info.get('allowed_drops', []))}"
            )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Lean module registries do not silently drop live modules."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path.cwd(),
        help="Repository root path (default: cwd).",
    )
    parser.add_argument(
        "--diff-range",
        default=None,
        help="Optional git diff range base..head (default: HEAD vs working tree).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON verdict.",
    )
    args = parser.parse_args(argv)
    if not args.repo_root.is_dir():
        print(f"error: repo root not a directory: {args.repo_root}", file=sys.stderr)
        return 2

    result = check_monotonic_registries(args.repo_root, diff_range=args.diff_range)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=False))
    else:
        print(_format_text(result))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
