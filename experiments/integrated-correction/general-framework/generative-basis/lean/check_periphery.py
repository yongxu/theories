#!/usr/bin/env python3
"""Unified manifest driver, layer auditor, and staleness checker for active Becoming modules.

Reads `periphery-manifest.json` beside this script. Supports:
  --all           Run every active module checker listed in the manifest.
  --module NAME   Run only the named module(s) (repeatable).
  --layer LAYER   Run only modules in the named layer (L0-universal, L1-L3-constructive, L2-continuous, L3-operator, bridges-domain).
  --stale-only    Run only modules whose receipt is missing, non-passed, or stale on any source/dep.
  --check-stale   Read-only audit of all manifest receipts against live file SHA-256 digests and
                  unified workspace toolchain; exits 0 iff every active receipt is `passed` with 0 stale.
  --check-tampers Read-only: exits 0 iff every checker that offers a tamper suite has a receipt saying it ran.

A run takes the selected checkers side by side (`--jobs`, three by default; 1 is one after another). A checker
waits for another selected checker only where its last receipt reads a file of that package whose bytes have
changed, so a receipt is refreshed after the receipts whose changed modules it inherits; after a change to the
core alone none waits. The Lean processes of all of them share the machine's Lean slots (`BECOMING_LEAN_SLOTS`,
in check_becoming.py). The `read_before` dependency graph is required to be an acyclic DAG; any cycle causes an immediate error.

A checker that offers `--with-tampers` runs with it wherever the receipt it replaces says the suite ran
(`--tampers keep`, the default), so a refresh does not drop tamper evidence; `--tampers all` runs every suite,
and `--tampers none` runs none and lists what it dropped.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[5]))
from tools.research.lean_receipts import normalize_sources

LEAN_ROOT = Path(__file__).resolve().parent
MANIFEST = LEAN_ROOT / "periphery-manifest.json"
TOOLCHAIN_FILE = LEAN_ROOT / "lean-toolchain"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expected_workspace_toolchain(manifest: dict) -> str | None:
    if TOOLCHAIN_FILE.is_file():
        return TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    tc = manifest.get("toolchain")
    return tc if isinstance(tc, str) and tc else None


def audit_entry(entry: dict, workspace_toolchain: str | None = None) -> dict:
    receipt_path = LEAN_ROOT / entry["receipt"]
    problems = []
    status = None
    utc = None
    entry_tc = entry.get("toolchain")
    if workspace_toolchain and entry_tc != workspace_toolchain:
        problems.append(f"manifest toolchain {entry_tc!r} != workspace {workspace_toolchain!r}")
    if not receipt_path.is_file():
        problems.append("missing receipt")
    else:
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
        try:
            data = normalize_sources(data, entry["module"], entry["source"])
        except ValueError as exc:
            problems.append(str(exc))
        status = data.get("status")
        utc = data.get("utc")
        if status != "passed":
            problems.append(f"status={status!r}")
        receipt_tc = data.get("toolchain")
        if entry_tc and receipt_tc != entry_tc:
            problems.append(f"receipt toolchain {receipt_tc!r} != manifest {entry_tc!r}")
        expected_hashes = data.get("source_sha256") or {}
        source_paths = data.get("source_paths") or {}
        own_rel = entry["source"]
        if own_rel not in source_paths.values():
            problems.append(f"own source {own_rel} missing from receipt")
        for mod, rel in source_paths.items():
            f = LEAN_ROOT / rel
            if not f.is_file():
                problems.append(f"missing {rel}")
            elif sha256(f) != expected_hashes.get(mod):
                kind = "own-source" if rel == own_rel else "dependency"
                problems.append(f"stale {kind}: {rel}")
        if "transitive_import_artifact_paths" in data or "transitive_import_artifact_sha256" in data:
            t_paths = data.get("transitive_import_artifact_paths")
            t_hashes = data.get("transitive_import_artifact_sha256")
            if not isinstance(t_paths, dict) or not isinstance(t_hashes, dict) or set(t_paths) != set(t_hashes):
                problems.append("malformed transitive_import_artifact metadata")
            else:
                for mod, rel in t_paths.items():
                    if not isinstance(rel, str):
                        problems.append(f"invalid transitive-dependency path for {mod!r}")
                        continue
                    f = LEAN_ROOT / rel
                    if not f.is_file():
                        problems.append(f"missing {rel}")
                    elif sha256(f) != t_hashes.get(mod):
                        problems.append(f"stale transitive-dependency: {rel}")
    return {
        "module": entry["module"],
        "role": entry.get("role"),
        "layer": entry.get("layer"),
        "package": entry.get("package"),
        "toolchain": entry_tc,
        "receipt": entry["receipt"],
        "status": status,
        "utc": utc,
        "stale": bool(problems),
        "problems": problems,
    }


def read_receipt(entry: dict) -> dict:
    """The entry's receipt as it stands, or {} where there is none to read."""
    path = LEAN_ROOT / entry["receipt"]
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def offers_tampers(entry: dict) -> bool:
    """Whether the entry's checker takes `--with-tampers` or has a sibling `tampers.json`."""
    path = LEAN_ROOT / entry["checker"]
    try:
        if (path.parent / "tampers.json").is_file():
            return True
        return path.is_file() and "--with-tampers" in path.read_text(encoding="utf-8")
    except OSError:
        return False


def tampers_ran(entry: dict) -> bool:
    return read_receipt(entry).get("tampers_checked") is True


def tampers_owed(entries: list[dict]) -> list[str]:
    """The modules whose checker offers a tamper suite and whose receipt does not say it ran."""
    return [e["module"] for e in entries if offers_tampers(e) and not tampers_ran(e)]


def with_tampers(entry: dict, mode: str) -> bool:
    if mode == "none" or not offers_tampers(entry):
        return False
    return mode == "all" or tampers_ran(entry)


def _top(rel: str) -> str:
    return rel.split("/", 1)[0]


def read_before(targets: list[dict]) -> dict[str, set[str]]:
    """For each target, the other targets to end before it starts. A checker needs, for each module it inherits, a
    passed receipt that binds the module's current bytes. So it waits for another target only where its last
    receipt reads a file of that target's package (that target's own source, or a file in its top folder, which is
    not its own) whose bytes have changed since: until that target ends, no receipt may bind them. Files that have
    not changed are bound already, so after a change to the core alone no target waits and all run side by side.
    A target with no receipt waits for none; what it then lacks, the second pass gives it."""
    out: dict[str, set[str]] = {}
    for a in targets:
        receipt = read_receipt(a)
        try:
            receipt = normalize_sources(receipt, a["module"], a["source"])
        except ValueError:
            # Invalid bindings are rejected by audit_entry; do not invent dependencies.
            receipt = {}
        changed = set()
        for path_key, hash_key in (
            ("source_paths", "source_sha256"),
            ("transitive_import_artifact_paths", "transitive_import_artifact_sha256"),
        ):
            paths, hashes = receipt.get(path_key), receipt.get(hash_key)
            paths, hashes = (paths if isinstance(paths, dict) else {}), (hashes if isinstance(hashes, dict) else {})
            for module, rel in paths.items():
                if not isinstance(rel, str):
                    continue
                f = LEAN_ROOT / rel
                if not f.is_file() or sha256(f) != hashes.get(module):
                    changed.add(rel)
        folders = {_top(p) for p in changed}
        out[a["module"]] = {b["module"] for b in targets if b is not a and (
            b["source"] in changed or (_top(b["source"]) in folders and _top(b["source"]) != _top(a["source"])))}
    return out


def run_checker(entry: dict, tampers: bool, env: dict) -> dict:
    checker = LEAN_ROOT / entry["checker"]
    command = [sys.executable, "-B", "-O", str(checker), *(["--with-tampers"] if tampers else [])]
    proc = subprocess.run(command, cwd=str(LEAN_ROOT), env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    last_line = proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else ""
    if proc.returncode != 0:
        print(proc.stdout, file=sys.stderr, flush=True)
    return {
        "module": entry["module"],
        "layer": entry.get("layer"),
        "checker": entry["checker"],
        "with_tampers": tampers,
        "returncode": proc.returncode,
        "output": last_line,
    }


def is_mathlib_entry(entry: dict) -> bool:
    """Whether `entry` requires Mathlib (`mathlib: false` runs on the fast Init-only lane)."""
    return entry.get("mathlib", True) is not False


def run_side_by_side(
    targets: list[dict],
    tampers: dict[str, bool],
    env: dict,
    jobs: int,
    light_jobs: int = 2,
) -> dict[str, dict]:
    """Run the targets' checkers in two lanes (`heavy` Mathlib capped by `jobs`, `light` Init-only
    capped by `light_jobs`), each after the targets it reads. Fails fast if `read_before` contains a cycle."""
    before = read_before(targets)
    by_name = {e["module"]: e for e in targets}
    heavy_cap = max(1, jobs)
    light_cap = max(1, light_jobs)
    has_light = any(not is_mathlib_entry(e) for e in targets)
    pool_workers = heavy_cap + light_cap if has_light else heavy_cap

    child_env = dict(env)
    if heavy_cap == 1 and not child_env.get("BECOMING_LEAN_THREADS"):
        child_env["BECOMING_LEAN_THREADS"] = str(max(2, min(4, (os.cpu_count() or 2) // 3)))

    left, ended, running, results = [e["module"] for e in targets], set(), {}, {}
    running_heavy = 0
    running_light = 0
    with ThreadPoolExecutor(max_workers=pool_workers) as pool:
        while left or running:
            ready = [m for m in left if before[m] <= ended]
            if not ready and not running:
                raise ValueError(f"Cyclic read_before dependency among {left}")
            ready_light = [m for m in ready if not is_mathlib_entry(by_name[m])]
            ready_heavy = [m for m in ready if is_mathlib_entry(by_name[m])]
            for m in ready_light[:max(0, light_cap - running_light)]:
                left.remove(m)
                running[pool.submit(run_checker, by_name[m], tampers[m], child_env)] = (m, False)
                running_light += 1
            for m in ready_heavy[:max(0, heavy_cap - running_heavy)]:
                left.remove(m)
                running[pool.submit(run_checker, by_name[m], tampers[m], child_env)] = (m, True)
                running_heavy += 1
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                m, is_heavy = running.pop(future)
                if is_heavy:
                    running_heavy -= 1
                else:
                    running_light -= 1
                results[m] = future.result()
                ended.add(m)
    return results


def is_compat_alias(entry: dict) -> bool:
    return entry.get("role") == "compat-alias"


def layer_counts(entries: list[dict]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for e in entries:
        layer = e.get("layer") or "unclassified"
        counts[layer] = counts.get(layer, 0) + 1
    return counts


def role_split(entries: list[dict]) -> tuple[list[dict], list[dict]]:
    """Return `(active_entries, compat_alias_entries)` preserving manifest order."""
    active = [e for e in entries if not is_compat_alias(e)]
    compat = [e for e in entries if is_compat_alias(e)]
    return active, compat


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--all", action="store_true", help="Run all active periphery checkers")
    mode.add_argument("--module", action="append", default=[], help="Run named periphery module(s)")
    mode.add_argument("--layer", action="append", default=[], help="Run modules in named layer(s)")
    mode.add_argument("--stale-only", action="store_true", help="Run only stale/missing checkers")
    mode.add_argument("--check-stale", action="store_true", help="Read-only audit of all receipts")
    mode.add_argument("--check-tampers", action="store_true",
                      help="Read-only: fail where a checker offers a tamper suite and its receipt does not say it ran")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("PERIPHERY_JOBS") or 3),
                        help="Heavy (Mathlib) checkers run at once (default 3, or PERIPHERY_JOBS); 1 runs them one after another")
    parser.add_argument("--light-jobs", type=int, default=int(os.environ.get("PERIPHERY_LIGHT_JOBS") or 2),
                        help="Lightweight (Init-only, mathlib: false) checkers run on the fast lane (default 2, or PERIPHERY_LIGHT_JOBS)")
    parser.add_argument("--tampers", choices=("keep", "all", "none"), default="keep",
                        help="keep: run a tamper suite where the receipt being replaced says it ran (default); "
                             "all: run every suite a checker offers; none: run none")
    args = parser.parse_args()

    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    entries = manifest["modules"]
    by_name = {e["module"]: e for e in entries}
    known_layers = sorted({e.get("layer") for e in entries if e.get("layer")})
    ws_tc = expected_workspace_toolchain(manifest)

    if args.check_stale:
        audits = [audit_entry(e, ws_tc) for e in entries]
        stale = [a["module"] for a in audits if a["stale"]]
        active_entries, compat_entries = role_split(entries)
        print(json.dumps({
            "toolchain": ws_tc,
            "total": len(audits),
            "active_count": len(active_entries),
            "compat_alias_count": len(compat_entries),
            "compat_alias_modules": [e["module"] for e in compat_entries],
            "layers": layer_counts(entries),
            "active_layers": layer_counts(active_entries),
            "compat_alias_layers": layer_counts(compat_entries),
            "stale_count": len(stale),
            "stale": stale,
            "tampers_owed": tampers_owed(entries),
            "modules": audits,
        }, indent=2))
        return 0 if not stale else 1

    if args.check_tampers:
        owed = tampers_owed(entries)
        print(json.dumps({
            "offer_a_tamper_suite": [e["module"] for e in entries if offers_tampers(e)],
            "tampers_owed": owed,
            "errors": [f"{m}: its checker offers --with-tampers and its receipt does not say the suite ran; "
                       "run the checker with --with-tampers (check_periphery.py --module NAME --tampers all)"
                       for m in owed],
        }, indent=2))
        return 0 if not owed else 1

    if args.all:
        targets = entries
    elif args.module:
        unknown = [m for m in args.module if m not in by_name]
        if unknown:
            print(json.dumps({"error": f"Unknown periphery module(s): {unknown}", "known": list(by_name)}), file=sys.stderr)
            return 2
        targets = [by_name[m] for m in args.module]
    elif args.layer:
        unknown_layers = [l for l in args.layer if l not in known_layers]
        if unknown_layers:
            print(json.dumps({"error": f"Unknown layer(s): {unknown_layers}", "known": known_layers}), file=sys.stderr)
            return 2
        wanted = set(args.layer)
        targets = [e for e in entries if e.get("layer") in wanted]
    else:
        targets = [e for e in entries if audit_entry(e, ws_tc)["stale"]]

    env = os.environ.copy()
    selected_names = {e["module"] for e in targets}
    tampers = {e["module"]: with_tampers(e, args.tampers) for e in targets}
    carried = [e["module"] for e in targets if offers_tampers(e) and tampers_ran(e)]
    ran = run_side_by_side(targets, tampers, env, args.jobs, light_jobs=args.light_jobs)
    first_failures = []
    results = [ran[e["module"]] for e in targets]
    failed = [r["module"] for r in results if r["returncode"] != 0]
    by_target = {e["module"]: e for e in targets}
    dropped = [m for m in carried if not tampers_ran(by_target[m])]

    post_audits = [audit_entry(e, ws_tc) for e in entries]
    stale_after = [a["module"] for a in post_audits if a["stale"]]
    selected_stale_after = [m for m in stale_after if m in selected_names]
    unrelated_stale_after = [m for m in stale_after if m not in selected_names]
    fail_on_stale = bool(stale_after) if (args.all or args.stale_only) else bool(selected_stale_after)
    fail_on_dropped = bool(dropped) and args.tampers != "none"
    active_entries, compat_entries = role_split(entries)
    print(json.dumps({
        "toolchain": ws_tc,
        "jobs": args.jobs,
        "light_jobs": args.light_jobs,
        "total": len(entries),
        "active_count": len(active_entries),
        "compat_alias_count": len(compat_entries),
        "ran": [r["module"] for r in results],
        "failed": failed,
        "failed_first_then_passed": [r["module"] for r in first_failures if r["module"] not in failed],
        "first_failures": first_failures,
        "tampers": args.tampers,
        "ran_with_tampers": [r["module"] for r in results if r["with_tampers"]],
        "tamper_evidence_dropped": dropped,
        "tampers_owed": tampers_owed(entries),
        "stale_after_count": len(stale_after),
        "stale_after": stale_after,
        "selected_stale_after": selected_stale_after,
        "unrelated_stale_after": unrelated_stale_after,
        "results": results,
    }, indent=2))
    return 0 if (not failed and not fail_on_stale and not fail_on_dropped) else 1


if __name__ == "__main__":
    raise SystemExit(main())
