#!/usr/bin/env python3
"""Shared two-tier content-addressed check runner and cache (`-B -O`-safe, stdlib-only).

Accelerates multi-session and merge-train workflows in two ways:
1. Separates fast ``inner`` checks from heavy ``seal`` checks (tamper suites, full collection gates,
   long CRN sweeps): when ``--active-tier inner`` (or ``FAST_CHECK_TIER=inner``) is active, ``seal``
   checks are skipped immediately without wasting CPU or RAM.
2. Stores passing stamps in a shared cache under ``<git-common-dir>/fast-check-cache-v1.json`` keyed
   by SHA-256 over the check name, command, Python ``-O`` flag, and every matching input file's
   content hash—so identical checks already passed by an author or verifier are reused across
   worktrees and merge trains in milliseconds. Failures are never cached.
"""
from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_TIERS = ("inner", "seal")

PRESETS: dict[str, dict] = {
    "paper-collection": {
        "tier": "seal",
        "inputs": [
            "papers/**",
            "experiments/integrated-correction/general-framework/generative-basis/lean/**/*.lean",
            "experiments/integrated-correction/general-framework/generative-basis/lean/**/*-verification.json",
        ],
        "command": [sys.executable, "-B", "-O", "papers/verify_collection.py", "--gate"],
        "description": "Full paper collection refactor-guard gate across all registered papers",
    },
    "paper-catalog-check": {
        "tier": "inner",
        "inputs": ["papers/*/paper.json", "papers/CATALOG.json", "papers/README.md", "papers/render_catalog.py"],
        "command": [sys.executable, "-B", "-O", "papers/render_catalog.py", "--check"],
        "description": "Verify papers/CATALOG.json and papers/README.md match declarative */paper.json",
    },
    "periphery-stale-audit": {
        "tier": "inner",
        "inputs": [
            "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
            "experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py",
            "experiments/integrated-correction/general-framework/generative-basis/lean/**/*.lean",
            "experiments/integrated-correction/general-framework/generative-basis/lean/**/*-verification.json",
        ],
        "command": [
            sys.executable,
            "-B",
            "-O",
            "experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py",
            "--check-stale",
        ],
        "description": "Read-only SHA-256 and toolchain audit across periphery-manifest receipts",
    },
    "cga-tampers": {
        "tier": "seal",
        "inputs": [
            "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/**/*.lean",
            "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py",
            "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/daoli-grammar-verification.json",
        ],
        "command": [
            sys.executable,
            "-B",
            "-O",
            "experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py",
        ],
        "description": "Unified DaoliGrammar Lean 4 tamper test suite",
    },
    "hard-unknowns-tampers": {
        "tier": "seal",
        "inputs": ["experiments/hard-unknowns/*.py", "tools/daoli.py"],
        "command": [
            sys.executable,
            "-B",
            "-O",
            "-m",
            "unittest",
            "discover",
            "-s",
            "experiments/hard-unknowns",
            "-p",
            "test_*_tampers.py",
        ],
        "description": "Hard-unknowns tamper resistance unit test suite",
    },
    "shared-grammar-tampers": {
        "tier": "seal",
        "inputs": ["experiments/shared-grammar-coordination/*.py"],
        "command": [
            sys.executable,
            "-B",
            "-O",
            "experiments/shared-grammar-coordination/test_shared_grammar_tampers.py",
        ],
        "description": "Shared grammar coordination tamper suite",
    },
    "daoli-wasm-inner": {
        "tier": "inner",
        "inputs": [
            "daoli-wasm/Cargo.toml",
            "daoli-wasm/crates/**",
            "daoli-wasm/cgg/**",
            "daoli-wasm/tests/**",
            "daoli-wasm/referee-py/**",
            "daoli-wasm/bridge/**",
        ],
        "command": ["node", "daoli-wasm/tests/run_all.mjs", "--tier", "inner"],
        "description": "All Rust/WASM/Node/Python inner-loop checks for daoli-wasm (skips slow Lean re-checks)",
    },
    "daoli-wasm-seal": {
        "tier": "seal",
        "inputs": ["daoli-wasm/**", "experiments/guarded-alignment-runtime/tests/test_cgg.py"],
        "command": ["node", "daoli-wasm/tests/run_all.mjs"],
        "description": "Complete 21-stage daoli-wasm + Lean zero-axiom verification seal",
    },
}


def _git_common_dir(root: Path = REPO_ROOT) -> Path:
    proc = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        cand = Path(proc.stdout.strip())
        return cand if cand.is_absolute() else (root / cand).resolve()
    return root / ".git"


def cache_path(root: Path = REPO_ROOT) -> Path:
    override = os.environ.get("FAST_CHECK_CACHE")
    if override:
        return Path(override).expanduser().resolve()
    return _git_common_dir(root) / "fast-check-cache-v1.json"


def _read_cache(path: Path) -> dict[str, dict]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("entries"), dict):
            return data["entries"]
    except (OSError, ValueError):
        pass
    return {}


def _write_cache(path: Path, entries: dict[str, dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps({"schema_version": 1, "entries": entries}, indent=2, sort_keys=True) + "\n"
    fd, tmp_name = tempfile.mkstemp(prefix=".fast-check-", suffix=".tmp", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(payload)
        os.replace(tmp_name, path)
    finally:
        if os.path.exists(tmp_name):
            try:
                os.unlink(tmp_name)
            except OSError:
                pass


def expand_inputs(patterns: list[str], root: Path = REPO_ROOT) -> list[Path]:
    matched: set[Path] = set()
    for pat in patterns:
        raw = str(pat)
        p = Path(raw)
        if not p.is_absolute():
            full_pat = str(root / raw)
        else:
            full_pat = raw
        hits = glob.glob(full_pat, recursive=True)
        for hit in hits:
            hp = Path(hit).resolve()
            if hp.is_file() and "__pycache__" not in hp.parts and hp.suffix != ".pyc":
                matched.add(hp)
            elif hp.is_dir():
                for sub in hp.rglob("*"):
                    if sub.is_file() and "__pycache__" not in sub.parts and sub.suffix != ".pyc":
                        matched.add(sub.resolve())
        if not hits and p.is_file():
            matched.add(p.resolve())
    return sorted(matched)


def compute_fingerprint(
    *,
    name: str,
    tier: str,
    command: list[str],
    input_files: list[Path],
    root: Path = REPO_ROOT,
) -> str:
    h = hashlib.sha256()
    h.update(f"name={name}\ntier={tier}\nopt={sys.flags.optimize}\n".encode("utf-8"))
    h.update(("cmd=" + json.dumps(command) + "\n").encode("utf-8"))
    h.update(f"count={len(input_files)}\n".encode("utf-8"))
    for fp in input_files:
        try:
            rel = fp.relative_to(root.resolve()).as_posix()
        except ValueError:
            rel = fp.as_posix()
        h.update(f"file={rel}\n".encode("utf-8"))
        h.update(hashlib.sha256(fp.read_bytes()).hexdigest().encode("utf-8"))
        h.update(b"\n")
    return h.hexdigest()


def run_check(
    *,
    name: str,
    tier: str,
    active_tier: str,
    inputs: list[str],
    command: list[str],
    fresh: bool = False,
    no_cache: bool = False,
    root: Path = REPO_ROOT,
) -> tuple[int, dict]:
    if active_tier == "inner" and tier == "seal":
        return 0, {
            "name": name,
            "tier": tier,
            "active_tier": active_tier,
            "status": "skipped_tier",
            "seconds": 0.0,
        }

    files = expand_inputs(inputs, root=root)
    fp = compute_fingerprint(name=name, tier=tier, command=command, input_files=files, root=root)
    cpath = cache_path(root)
    if not fresh and not no_cache:
        entries = _read_cache(cpath)
        hit = entries.get(fp)
        if isinstance(hit, dict) and hit.get("status") == "passed" and hit.get("name") == name:
            return 0, {
                "name": name,
                "tier": tier,
                "status": "reused",
                "fingerprint": fp[:16],
                "inputs_hashed": len(files),
                "cached_utc": hit.get("utc"),
                "seconds": 0.0,
            }

    began = time.monotonic()
    proc = subprocess.run(command, cwd=str(root), check=False)
    elapsed = round(time.monotonic() - began, 3)
    if proc.returncode != 0:
        return proc.returncode, {
            "name": name,
            "tier": tier,
            "status": "failed",
            "returncode": proc.returncode,
            "fingerprint": fp[:16],
            "inputs_hashed": len(files),
            "seconds": elapsed,
        }

    if not no_cache:
        entries = _read_cache(cpath)
        entries[fp] = {
            "name": name,
            "tier": tier,
            "status": "passed",
            "inputs_hashed": len(files),
            "seconds": elapsed,
            "utc": time.strftime("%Y%m%dT%H%M%SZ", time.gmtime()),
        }
        _write_cache(cpath, entries)

    return 0, {
        "name": name,
        "tier": tier,
        "status": "passed",
        "fingerprint": fp[:16],
        "inputs_hashed": len(files),
        "seconds": elapsed,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="subcommand", required=True)

    run_p = sub.add_parser("run", help="run or reuse a content-addressed check")
    run_p.add_argument("--name", required=True, help="unique check identifier")
    run_p.add_argument("--tier", choices=DEFAULT_TIERS, default="inner")
    run_p.add_argument(
        "--active-tier",
        choices=("inner", "seal", "all"),
        default=os.environ.get("FAST_CHECK_TIER", "all"),
        help="inner skips seal checks; all/seal runs everything",
    )
    run_p.add_argument("--inputs", nargs="+", required=True, help="files or globs covered by this check")
    run_p.add_argument("--fresh", action="store_true", help="ignore prior cache entry")
    run_p.add_argument("--no-cache", action="store_true", help="neither read nor write cache")
    run_p.add_argument("cmd", nargs=argparse.REMAINDER, help="command to run (prefix with --)")

    sub.add_parser("status", help="show shared fast-check cache summary")
    sub.add_parser("clear", help="remove shared fast-check cache")

    pre_p = sub.add_parser("preset", help="run a named pre-configured check preset or list presets")
    pre_p.add_argument("preset_name", nargs="?", help="preset name (omit with --list)")
    pre_p.add_argument("--list", action="store_true", help="list available built-in presets")
    pre_p.add_argument(
        "--active-tier",
        choices=("inner", "seal", "all"),
        default=os.environ.get("FAST_CHECK_TIER", "all"),
        help="inner skips seal presets; all/seal runs everything",
    )
    pre_p.add_argument("--fresh", action="store_true", help="ignore prior cache entry")
    pre_p.add_argument("--no-cache", action="store_true", help="neither read nor write cache")

    args = parser.parse_args(argv)
    cpath = cache_path(REPO_ROOT)

    if args.subcommand == "status":
        entries = _read_cache(cpath)
        print(json.dumps({"cache_path": str(cpath), "entries": len(entries)}, indent=2))
        return 0
    if args.subcommand == "clear":
        if cpath.exists():
            cpath.unlink()
        print(json.dumps({"cache_path": str(cpath), "cleared": True}, indent=2))
        return 0
    if args.subcommand == "preset":
        if args.list:
            listing = {
                k: {"tier": v["tier"], "description": v["description"], "inputs": v["inputs"]}
                for k, v in sorted(PRESETS.items())
            }
            print(json.dumps({"presets": listing}, indent=2))
            return 0
        if not args.preset_name or args.preset_name not in PRESETS:
            print(
                json.dumps(
                    {
                        "error": f"Unknown preset: {args.preset_name!r}",
                        "available": sorted(PRESETS),
                    },
                    indent=2,
                ),
                file=sys.stderr,
            )
            return 2
        spec = PRESETS[args.preset_name]
        rc, summary = run_check(
            name=f"preset:{args.preset_name}",
            tier=spec["tier"],
            active_tier=args.active_tier,
            inputs=spec["inputs"],
            command=spec["command"],
            fresh=args.fresh,
            no_cache=args.no_cache,
        )
        print(json.dumps(summary, indent=2))
        return rc

    cmd = list(args.cmd)
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        print(json.dumps({"error": "missing command after --"}), file=sys.stderr)
        return 2

    rc, summary = run_check(
        name=args.name,
        tier=args.tier,
        active_tier=args.active_tier,
        inputs=list(args.inputs),
        command=cmd,
        fresh=args.fresh,
        no_cache=args.no_cache,
    )
    print(json.dumps(summary, indent=2))
    return rc


if __name__ == "__main__":
    sys.exit(main())
