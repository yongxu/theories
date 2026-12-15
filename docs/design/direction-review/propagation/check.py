#!/usr/bin/env python3
"""Compile and audit this investigation, with isolated outputs and one Lean worker."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
REPO = REVIEW.parents[2]
FORMAL = REPO / "formal"
LANES = {"pulse": HERE, **{x: HERE / x for x in (
    "relay", "geometry", "dimension", "network", "gravity", "curvature",
    "optics", "charts", "examples", "echoes", "winding", "targets", "carriers")}}
BORROWED = (REVIEW / "causal-order", REVIEW / "formed-dependence/neighbors",
            REVIEW / "formed-dependence/return")
IMPORT = re.compile(r"^import\s+([.\w]+)\s*$", re.MULTILINE)


def dependencies() -> Path:
    # A linked checkout can reuse pinned external packages. Compile all
    # Dao and design modules from the running checkout, never from main's oleans.
    common = subprocess.check_output(
        ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
        cwd=REPO, text=True).strip()
    for base in (FORMAL, Path(common).parent / "formal"):
        if not (base / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib").is_dir():
            continue
        files = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
        if all((base / f).read_bytes() == (FORMAL / f).read_bytes() for f in files):
            return base / ".lake/packages"
    raise SystemExit("Build the pinned Mathlib dependencies under formal/ first.")


def plan(lanes: list[str]) -> dict[str, Path]:
    sources = {"ProofAudit": REVIEW / "ProofAudit.lean"}
    for folder in (*BORROWED, *LANES.values()):
        for path in folder.glob("*.lean"):
            if path.stem in sources:
                raise SystemExit(f"Ambiguous import {path} and {sources[path.stem]}")
            sources[path.stem] = path

    ordered: dict[str, Path] = {}
    active: set[str] = set()

    def visit(name: str) -> None:
        if name in ordered or name.split(".")[0] in {"Mathlib", "Lean", "Init"}:
            return
        if name in active:
            raise SystemExit(f"Circular dependency at {name}")
        active.add(name)
        if name.startswith("Dao."):
            src = FORMAL.joinpath(*name.split(".")).with_suffix(".lean")
        else:
            src = sources[name]
        for dep in IMPORT.findall(src.read_text()):
            visit(dep)
        active.remove(name)
        ordered[name] = src

    for lane in lanes:
        folder = LANES[lane]
        audit, = folder.glob("Audit*.lean")
        listed = re.findall(r"`(\w+)", audit.read_text())
        files = {p.stem for p in folder.glob("*.lean") if p != audit}
        if sorted(listed) != sorted(files):
            raise SystemExit(f"Audit mismatch in {lane} {set(listed) ^ files}")
        visit(audit.stem)
        if not files <= ordered.keys():
            raise SystemExit(f"Unreachable files in {lane} {files - ordered.keys()}")
    return ordered


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=LANES, action="append")
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    order = plan(args.only or list(LANES))
    if args.plan:
        print(" ".join(order))
        return
    packages = dependencies()
    with tempfile.TemporaryDirectory(prefix="propagation-") as directory:
        out = Path(directory)
        libs = [out, *sorted(packages.glob("*/.lake/build/lib/lean"))]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
        for name, src in order.items():
            root = FORMAL if name.startswith("Dao.") else src.parent
            obj = out.joinpath(*name.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            print(f"Checking {src.relative_to(REPO)}", flush=True)
            subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", root,
                            "-o", obj, src], check=True, cwd=FORMAL, env=env)
    print(f"Verified {len(order)} modules including dependencies and audits.")


if __name__ == "__main__":
    main()
