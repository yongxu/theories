#!/usr/bin/env python3
"""Single-process 3-grade Lean -> DCERT census runner (`-B -O` safe, zero bare assert).

Grades:
  1. `dual_checked`: Lean 4 + `daoli-kernel` v1.1 (`op 5`, optionally `op 6`).
  2. `lean_checked_0ax`: `0`-axiom `Init`-only in Lean 4, outside `daoli-kernel` v1.1
     with exact failure bucket in
     `{nat_depth, k_like, struct_eta, proj, nested_ind, string_lit, budget, other}`.
  3. `lean_checked_std3_cited`: `Mathlib` / `Std3` `host_lean_only` hash-pinned only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
LEAN_DIR: Path = REPO_ROOT / "experiments" / "integrated-correction" / "general-framework" / "generative-basis" / "lean"
DUMP_LEAN: Path = Path(__file__).resolve().with_name("Dump.lean")
ENCODE_MJS: Path = Path(__file__).resolve().with_name("encode.mjs")

L0_KERNEL_MODULES: tuple[str, ...] = (
    "GenerativeCore",
    "Becoming.Prelude",
    "Becoming.CoreHelpers",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.PredicateIteration",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.FiniteCounting",
)

FLAGSHIP_L1_MODULES: tuple[str, ...] = (
    "Becoming.FinitePrefixFirewall",
    "Becoming.EvaluativeIndependence",
    "Becoming.PremiseRecognition",
    "Becoming.OplaxHistory",
    "Becoming.DoubleKernel",
    "Becoming.ClosedCapture",
    "Becoming.OpenComposition",
    "Becoming.EndogenousTurning",
    "Becoming.MasterSpine",
)

OBJECT_DSL_MODULES: tuple[str, ...] = (
    "DaoliDSL.Object",
)

FAILURE_BUCKETS: tuple[str, ...] = (
    "nat_depth",
    "k_like",
    "struct_eta",
    "proj",
    "nested_ind",
    "string_lit",
    "budget",
    "other",
)

STD3_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})


def resolve_node_bin() -> str:
    pinned = Path("/opt/homebrew/Cellar/node/23.11.0/bin/node")
    if pinned.is_file() and os.access(pinned, os.X_OK):
        return str(pinned)
    found = shutil.which("node")
    if found:
        return found
    raise RuntimeError("Node 23+ is required for encode.mjs")


def resolve_lean_bin() -> str:
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    raise RuntimeError("lean binary not found on PATH or ~/.elan/bin/lean")


def resolve_lean_path(lean_dir: Path = LEAN_DIR) -> str:
    """Resolve LEAN_PATH from local .lake or git common-dir main .lake without cloning."""
    candidates: list[Path] = []
    local_lake = lean_dir / ".lake"
    if (local_lake / "build" / "lib" / "lean").is_dir():
        candidates.append(local_lake)
    else:
        proc = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "--git-common-dir"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            git_common = Path(proc.stdout.strip())
            if not git_common.is_absolute():
                git_common = (REPO_ROOT / git_common).resolve()
            main_root = git_common.parent
            main_lake = (
                main_root
                / "experiments"
                / "integrated-correction"
                / "general-framework"
                / "generative-basis"
                / "lean"
                / ".lake"
            )
            if (main_lake / "build" / "lib" / "lean").is_dir():
                candidates.append(main_lake)
    if not candidates:
        raise RuntimeError("No built .lake/build/lib/lean found in worktree or main repo")
    lake_root = candidates[0]
    entries: list[str] = [str(lake_root / "build" / "lib" / "lean")]
    pkg_dir = lake_root / "packages"
    if pkg_dir.is_dir():
        for p in sorted(pkg_dir.iterdir()):
            lib_dir = p / ".lake" / "build" / "lib" / "lean"
            if lib_dir.is_dir():
                entries.append(str(lib_dir))
    return os.pathsep.join(entries)


def run_dump_lean(
    modules: list[str] | tuple[str, ...],
    *,
    decls: list[str] | None = None,
    use_twins: bool = True,
    include_helpers: bool = False,
    str_cap: int = 0,
    timeout: int = 180,
) -> dict[str, Any]:
    lean_bin = resolve_lean_bin()
    lean_path = resolve_lean_path(LEAN_DIR)
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["LEAN_PATH"] = lean_path

    cmd: list[str] = [lean_bin, "--run", str(DUMP_LEAN)]
    if decls:
        cmd.extend([modules[0], *decls])
    else:
        cmd.extend(["--modules", ",".join(modules)])
    if not use_twins:
        cmd.append("--no-twins")
    if include_helpers:
        cmd.append("--include-helpers")
    if str_cap > 0:
        cmd.extend(["--str-cap", str(str_cap)])

    proc = subprocess.run(
        cmd,
        cwd=str(LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Dump.lean failed (rc={proc.returncode}): {proc.stderr.strip()[:500]}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines:
        raise RuntimeError(f"Dump.lean produced empty output: {proc.stderr.strip()[:500]}")
    return json.loads(lines[-1])


def _json_dumps_iterative(obj: Any) -> str:
    """Iterative compact JSON encoder immune to Python recursion depth limits."""
    parts: list[str] = []
    # Stack holds tuples: (kind, val) where kind in {"emit", "str"}
    stack: list[tuple[str, Any]] = [("emit", obj)]
    while stack:
        kind, val = stack.pop()
        if kind == "raw":
            parts.append(val)
        elif val is None:
            parts.append("null")
        elif isinstance(val, bool):
            parts.append("true" if val else "false")
        elif isinstance(val, int):
            parts.append(str(val))
        elif isinstance(val, str):
            parts.append(json.dumps(val, ensure_ascii=False))
        elif isinstance(val, list):
            if not val:
                parts.append("[]")
            else:
                parts.append("[")
                stack.append(("raw", "]"))
                for idx in range(len(val) - 1, -1, -1):
                    stack.append(("emit", val[idx]))
                    if idx > 0:
                        stack.append(("raw", ","))
        elif isinstance(val, dict):
            if not val:
                parts.append("{}")
            else:
                parts.append("{")
                stack.append(("raw", "}"))
                items_list = list(val.items())
                for idx in range(len(items_list) - 1, -1, -1):
                    k, v = items_list[idx]
                    stack.append(("emit", v))
                    stack.append(("raw", json.dumps(str(k), ensure_ascii=False) + ":"))
                    if idx > 0:
                        stack.append(("raw", ","))
        else:
            parts.append(json.dumps(val, ensure_ascii=False))
    return "".join(parts)


class EncodeServer:
    """Persistent stdio client for `tools/lean_to_dcert/encode.mjs --server`."""

    def __init__(self) -> None:
        node = resolve_node_bin()
        self.proc = subprocess.Popen(
            [node, str(ENCODE_MJS), "--server"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )

    def __enter__(self) -> EncodeServer:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def request(self, payload: dict[str, Any]) -> dict[str, Any]:
        if self.proc.stdin is None or self.proc.stdout is None:
            raise RuntimeError("EncodeServer pipes closed")
        self.proc.stdin.write(_json_dumps_iterative(payload) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            err = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"EncodeServer exited unexpectedly: {err[:400]}")
        return json.loads(line)

    def close(self) -> None:
        if self.proc.poll() is None:
            try:
                if self.proc.stdin:
                    self.proc.stdin.close()
                self.proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                self.proc.terminate()
                self.proc.wait(timeout=3)
        for stream in (self.proc.stdin, self.proc.stdout, self.proc.stderr):
            if stream is not None:
                try:
                    stream.close()
                except OSError:
                    pass


def _module_source_hash(module_name: str) -> str | None:
    rel_parts = module_name.split(".")
    candidates = [
        LEAN_DIR / "becoming" / Path(*rel_parts).with_suffix(".lean"),
        LEAN_DIR / "operational-space" / Path(*rel_parts).with_suffix(".lean"),
        LEAN_DIR / "constructive-synthesis" / Path(*rel_parts).with_suffix(".lean"),
        LEAN_DIR / "compiler-target" / Path(*rel_parts).with_suffix(".lean"),
    ]
    for c in candidates:
        if c.is_file():
            return hashlib.sha256(c.read_bytes()).hexdigest()
    return None


def _classify_failure_bucket(
    dump_decls: dict[str, dict[str, Any]],
    target: str,
    res: dict[str, Any],
) -> str:
    if res.get("reject_bucket") in FAILURE_BUCKETS:
        return str(res["reject_bucket"])
    code = str(res.get("code") or "")
    detail = str(res.get("detail") or "")
    if code == "E-LIMIT:DEPTH" or "LimitDepth" in detail:
        return "nat_depth"
    if code.startswith("E-LIMIT:"):
        return "budget"
    if "string_lit" in detail:
        return "string_lit"
    if "nested_ind" in detail or "mutual_ind" in detail:
        return "nested_ind"
    if "proj" in detail:
        return "proj"
    if code == "E-KERNEL-TYPE-MISMATCH" or "TypeMismatch" in detail:
        # Check closure for HEq vs structure/Prod usage
        visited: set[str] = set()
        stack = [target]
        saw_heq = False
        saw_prod_or_proj = False
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            if cur in ("HEq", "eq_of_heq"):
                saw_heq = True
            if cur in ("Prod", "PProd") or "_proj_" in cur:
                saw_prod_or_proj = True
            item = dump_decls.get(cur)
            if item:
                for dep in item.get("deps") or ():
                    if dep not in visited:
                        stack.append(dep)
        if saw_heq:
            return "k_like"
        if saw_prod_or_proj:
            return "struct_eta"
    return "other"


def run_census_on_dump(
    dump: dict[str, Any],
    *,
    export_lean: bool = False,
    budget: dict[str, int] | None = None,
) -> dict[str, Any]:
    decls_list = dump.get("decls") or []
    by_name: dict[str, dict[str, Any]] = {d["name"]: d for d in decls_list}
    targets: list[str] = list(dump.get("targets") or [])

    grade_counts: dict[str, int] = {
        "dual_checked": 0,
        "lean_checked_0ax": 0,
        "lean_checked_std3_cited": 0,
    }
    bucket_counts: dict[str, int] = {b: 0 for b in FAILURE_BUCKETS}
    per_module: dict[str, dict[str, Any]] = {}
    items: list[dict[str, Any]] = []
    source_hashes: dict[str, str] = {}

    for m in dump.get("modules") or ():
        h = _module_source_hash(m)
        if h is not None:
            source_hashes[m] = h

    with EncodeServer() as srv:
        info_resp = srv.request({"action": "info"})
        kernel_info = info_resp.get("info", {})
        ok_decls = [d for d in decls_list if d.get("ok") is not False]
        srv.request(
            {
                "action": "set_dump",
                "dump": {
                    "goal_source": dump.get("goal_source", "lean-exported"),
                    "decls": ok_decls,
                },
            }
        )

        for t in targets:
            decl = by_name.get(t, {})
            mod_name = str(decl.get("module") or "Unknown")
            mod_row = per_module.setdefault(
                mod_name,
                {
                    "module": mod_name,
                    "source_sha256": source_hashes.get(mod_name) or _module_source_hash(mod_name),
                    "total_targets": 0,
                    "dual_checked": 0,
                    "lean_checked_0ax": 0,
                    "lean_checked_std3_cited": 0,
                    "failure_buckets": {b: 0 for b in FAILURE_BUCKETS},
                },
            )
            mod_row["total_targets"] += 1

            axioms = list(decl.get("axioms") or [])
            if decl.get("ok") is False and axioms and all(a in STD3_AXIOMS for a in axioms):
                grade = "lean_checked_std3_cited"
                grade_counts[grade] += 1
                mod_row[grade] += 1
                items.append(
                    {
                        "name": t,
                        "module": mod_name,
                        "grade": grade,
                        "execution_class": "host_lean_only",
                        "axioms": axioms,
                        "source_sha256": mod_row["source_sha256"],
                    }
                )
                continue

            if decl.get("ok") is False:
                bucket = decl.get("reject_bucket")
                if bucket not in FAILURE_BUCKETS:
                    bucket = "other"
                grade = "lean_checked_0ax"
                grade_counts[grade] += 1
                mod_row[grade] += 1
                bucket_counts[bucket] += 1
                mod_row["failure_buckets"][bucket] += 1
                items.append(
                    {
                        "name": t,
                        "module": mod_name,
                        "grade": grade,
                        "failure_bucket": bucket,
                        "reason": decl.get("reject_reason"),
                        "axioms": axioms,
                    }
                )
                continue

            # Check closure for missing/rejected deps without allocating per-target copies.
            seen: set[str] = set()
            stack = [t]
            missing_dep: str | None = None
            rejected_dep: dict[str, Any] | None = None
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                seen.add(cur)
                cd = by_name.get(cur)
                if cd is None:
                    missing_dep = cur
                    break
                if cd.get("ok") is False:
                    rejected_dep = cd
                    break
                for dep in cd.get("deps") or ():
                    if dep not in seen:
                        stack.append(dep)

            if missing_dep is not None:
                grade = "lean_checked_0ax"
                grade_counts[grade] += 1
                mod_row[grade] += 1
                bucket_counts["other"] += 1
                mod_row["failure_buckets"]["other"] += 1
                items.append(
                    {
                        "name": t,
                        "module": mod_name,
                        "grade": grade,
                        "failure_bucket": "other",
                        "reason": f"missing_dep:{missing_dep}",
                    }
                )
                continue

            if rejected_dep is not None:
                dep_ax = list(rejected_dep.get("axioms") or [])
                if dep_ax and all(a in STD3_AXIOMS for a in dep_ax):
                    grade = "lean_checked_std3_cited"
                    grade_counts[grade] += 1
                    mod_row[grade] += 1
                    items.append(
                        {
                            "name": t,
                            "module": mod_name,
                            "grade": grade,
                            "execution_class": "host_lean_only",
                            "axioms": dep_ax,
                            "source_sha256": mod_row["source_sha256"],
                        }
                    )
                else:
                    bucket = rejected_dep.get("reject_bucket")
                    if bucket not in FAILURE_BUCKETS:
                        bucket = "other"
                    grade = "lean_checked_0ax"
                    grade_counts[grade] += 1
                    mod_row[grade] += 1
                    bucket_counts[bucket] += 1
                    mod_row["failure_buckets"][bucket] += 1
                    items.append(
                        {
                            "name": t,
                            "module": mod_name,
                            "grade": grade,
                            "failure_bucket": bucket,
                            "reason": f"dep_rejected:{rejected_dep['name']}:{rejected_dep.get('reject_reason')}",
                        }
                    )
                continue

            req = {
                "action": "verify_target",
                "target": t,
                "export_lean": export_lean,
                "budget": budget or {},
            }
            res = srv.request(req)
            if res.get("ok"):
                grade = "dual_checked"
                grade_counts[grade] += 1
                mod_row[grade] += 1
                items.append(
                    {
                        "name": t,
                        "module": mod_name,
                        "grade": grade,
                        "stratum": res.get("stratum"),
                        "sha256": res.get("sha256"),
                        "steps": res.get("steps"),
                        "closure_size": res.get("closure_size"),
                        "cert_len": res.get("cert_len"),
                        "twins": res.get("twins") or [],
                        "goal_source": res.get("goal_source", "lean-exported"),
                    }
                )
            else:
                bucket = _classify_failure_bucket(by_name, t, res)
                grade = "lean_checked_0ax"
                grade_counts[grade] += 1
                mod_row[grade] += 1
                bucket_counts[bucket] += 1
                mod_row["failure_buckets"][bucket] += 1
                items.append(
                    {
                        "name": t,
                        "module": mod_name,
                        "grade": grade,
                        "failure_bucket": bucket,
                        "code": res.get("code"),
                        "detail": res.get("detail"),
                    }
                )

    return {
        "schema_version": "lean-dcert-census-v1",
        "goal_source": dump.get("goal_source", "lean-exported"),
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "kernel_info": kernel_info,
        "modules": list(dump.get("modules") or []),
        "totals": {
            "targets": len(targets),
            **grade_counts,
            "failure_buckets": bucket_counts,
        },
        "per_module": sorted(per_module.values(), key=lambda r: r["module"]),
        "items": items,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="census",
        description="Run single-process 3-grade Lean -> DCERT census.",
    )
    parser.add_argument(
        "--preset",
        choices=("l0", "l0+l1", "sample", "object"),
        default="l0",
        help="Module preset when --modules is omitted.",
    )
    parser.add_argument("--modules", help="Comma-separated Lean module names.")
    parser.add_argument("--dump-json", type=Path, help="Reuse existing Dump.lean JSON file.")
    parser.add_argument("--out", type=Path, help="Write JSON census receipt to path.")
    parser.add_argument("--export-lean", action="store_true", help="Also exercise op 6 roundtrip Lean 4 export.")
    parser.add_argument("--no-twins", action="store_true", help="Disable twin substitutions.")
    parser.add_argument("--include-std3-sample", action="store_true", help="Include OperationalSpace.Base Std3 cited check.")
    parser.add_argument("--max-steps", type=int, default=None, help="Optional kernel max_steps cap per target.")
    parser.add_argument("--max-traversals", type=int, default=None, help="Optional kernel max_traversals cap per target.")
    parser.add_argument("--max-branches", type=int, default=None, help="Optional kernel max_level_branches cap per target.")
    args = parser.parse_args(argv)

    if args.dump_json:
        dump = json.loads(args.dump_json.read_text(encoding="utf-8"))
    else:
        if args.modules:
            mods = [m.strip() for m in args.modules.split(",") if m.strip()]
        elif args.preset == "l0":
            mods = list(L0_KERNEL_MODULES)
        elif args.preset == "l0+l1":
            mods = list(L0_KERNEL_MODULES) + list(FLAGSHIP_L1_MODULES)
        elif args.preset == "object":
            mods = list(OBJECT_DSL_MODULES)
        else:
            mods = ["Becoming.Kernel.Modal", "Becoming.Kernel.DissipativeOpen", "Becoming.FinitePrefixFirewall"]
        dump = run_dump_lean(mods, use_twins=not args.no_twins)

    budget: dict[str, int] = {}
    if args.max_steps is not None:
        budget["max_steps"] = args.max_steps
    if args.max_traversals is not None:
        budget["max_traversals"] = args.max_traversals
    if args.max_branches is not None:
        budget["max_level_branches"] = args.max_branches
    receipt = run_census_on_dump(dump, export_lean=args.export_lean, budget=budget or None)

    if args.include_std3_sample:
        std3_dump = run_dump_lean(["OperationalSpace.Base"], decls=["OperationalSpace.OperationalChannel.baseDist_dpi"])
        std3_receipt = run_census_on_dump(std3_dump, export_lean=False)
        receipt["std3_sample"] = std3_receipt["items"]
        receipt["totals"]["lean_checked_std3_cited"] += std3_receipt["totals"]["lean_checked_std3_cited"]
        receipt["totals"]["targets"] += std3_receipt["totals"]["targets"]
        receipt["per_module"].extend(std3_receipt["per_module"])

    text = json.dumps(receipt, indent=2, ensure_ascii=False)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
