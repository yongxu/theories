#!/usr/bin/env python3
"""Build changed or new modules in scratch, sharing the checker's cache.

usage: python3 -B scratch_build.py TREE [MODULE ...]

TREE holds the modules a session changed or added, at their package paths
(`Becoming/Foo.lean` for `Becoming.Foo`; a module the checker finds by file name, such as
`GenerativeCore`, at TREE's top level). Every other module comes from this checkout.
MODULE names the modules to build and audit; by default every module in TREE.

The import closure is compiled in dependency order with the checker's Lean (`LEAN`, else
`elan which lean` in the package folder, else elan's default path), toolchain and steps:
they come from the checker's own plan (`check_becoming.lean_plan`) and run through its
runner (`check_becoming.lean_step`), concurrently as in the checker (`BECOMING_JOBS`), each
Lean process in one of the machine's slots. A step whose inputs match a step that passed is
restored from the shared cache instead of run; a step that passes (exit 0, no error or
warning) is stored there, so the landing run and other sessions reuse it. Each named module,
once compiled, has its declarations' axioms printed and, if the checker checks it, its
theorems' statements; a named module of the core closure is compiled again from Lean's
prelude with the modules it imports, as the checker does. Every such step is the checker's
own, so the checker reuses it. This is a working build, not a receipt: nothing is retained,
and the environment audit and the controls run only in the checker. Writes only into
TREE/.build and the cache.

A build's products go to a folder of its own in the cache (`scratch/<tree>-<digest>`), up to
0.9 GiB of copies of step products the cache also holds. Each build removes the folders
beside its own that no build has written for `BECOMING_SCRATCH_KEEP_HOURS` (12; a negative
value removes none): a later build of that tree restores them from the cache in seconds.
On 30 November 2026, with none ever removed, 255 of them held 41 GiB.
"""
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import threading
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_becoming as cb  # noqa: E402

# Seconds allowed for each Lean run; a heavily loaded machine may need more.
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "1800"))


def overlay(tree):
    """The modules in TREE by name, read from their paths below it (skipping hidden/.build dirs)."""
    found = {}
    for root, dirs, files in os.walk(tree):
        dirs[:] = sorted(d for d in dirs if not d.startswith("."))
        for fname in sorted(files):
            if not fname.endswith(".lean"):
                continue
            path = Path(root) / fname
            relative = path.relative_to(tree)
            found[".".join(relative.with_suffix("").parts)] = path
    return found


def _default_build_dir(tree: Path) -> Path:
    """Place scratch .olean/driver products in external cache rather than polluting working trees."""
    digest = hashlib.sha256(str(tree).encode("utf-8")).hexdigest()[:16]
    return cb.CACHE / "scratch" / f"{tree.name}-{digest}"


# Hours a scratch folder is kept after its last write.
SCRATCH_KEEP_HOURS = float(os.environ.get("BECOMING_SCRATCH_KEEP_HOURS", "12"))


def prune_scratch(root: Path, keep: Path, hours: float = SCRATCH_KEEP_HOURS, now: float | None = None) -> list:
    """Remove the scratch folders in `root`, other than `keep`, that nothing has written for `hours`,
    and return their names. A folder's last write is the newest of its own and its top entries' times."""
    if hours < 0 or not root.is_dir():
        return []
    now = time.time() if now is None else now
    removed = []
    for item in sorted(os.scandir(root), key=lambda entry: entry.name):
        path = Path(item.path)
        if not item.is_dir(follow_symlinks=False) or path == keep:
            continue
        try:
            last = max([item.stat(follow_symlinks=False).st_mtime,
                        *(entry.stat(follow_symlinks=False).st_mtime for entry in os.scandir(path))])
        except OSError:
            continue
        if now - last >= hours * 3600:
            shutil.rmtree(path, ignore_errors=True)
            removed.append(item.name)
    return removed


def _parse_args(argv):
    parser = argparse.ArgumentParser(
        description="Build changed or new Becoming modules in scratch, sharing check_becoming's step cache.",
    )
    parser.add_argument("--tree", dest="tree_flag", help="Existing overlay directory containing .lean files")
    parser.add_argument("--build-dir", dest="build_dir", help="Explicit build output directory (default: external cache)")
    parser.add_argument("--module", dest="modules_flag", action="append", default=[], help="Module name to build (repeatable)")
    parser.add_argument("positional", nargs="*", help="Legacy positional form: TREE [MODULE ...]")
    args = parser.parse_args(argv)
    if args.tree_flag is not None:
        tree_raw = args.tree_flag
        modules = list(args.modules_flag) + list(args.positional)
    else:
        if not args.positional:
            parser.error("supply an existing overlay directory via --tree DIR or positional TREE")
        tree_raw = args.positional[0]
        modules = list(args.modules_flag) + list(args.positional[1:])
    return tree_raw, modules, args.build_dir


def main(argv=None):
    tree_raw, req_modules, build_dir_arg = _parse_args(sys.argv[1:] if argv is None else argv)
    tree = Path(tree_raw).expanduser().resolve()
    if not tree.is_dir():
        print(
            json.dumps(
                {
                    "error": f"overlay tree does not exist or is not a directory: {tree_raw}",
                    "resolved_tree": str(tree),
                },
                ensure_ascii=False,
                indent=2,
            ),
            file=sys.stderr,
        )
        return 2
    mine = overlay(tree)
    targets = req_modules or sorted(mine)
    if not targets:
        print(
            json.dumps(
                {"error": "no modules to build in overlay tree", "tree": str(tree)},
                ensure_ascii=False,
                indent=2,
            ),
            file=sys.stderr,
        )
        return 2
    index = cb.module_index()
    for name, path in mine.items():
        index[name] = [path]
    order = cb.closure(index, targets)
    sources = {name: index[name][0].read_bytes() for name in order}
    # The checker's Lean: `LEAN`, `elan which lean` in the package folder, or the default path.
    command, binary, _ = cb.resolve_lean()
    tc = getattr(cb, "TOOLCHAIN", cb.audit_support.TOOLCHAIN)
    context = [tc, cb.audit_support.digest(binary.read_bytes())]
    keys = cb.module_keys(context, sources, order)
    build = Path(build_dir_arg).expanduser().resolve() if build_dir_arg else _default_build_dir(tree)
    origin = {"utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
              "retained": "scratch build, not retained: " + str(tree)}
    report = {"tree": str(tree), "build_dir": str(build), "modules": len(order), "ran": [], "reused": 0, "unclean": [], "audits": {},
              "seconds": {}}
    if not build_dir_arg:  # only the cache's own scratch folders, never a folder the caller named
        report["scratch_folders_removed"] = len(prune_scratch(build.parent, build))
    registries = {name: cb.declarations(sources[name]) for name in targets}
    # Named modules the checker's core closure holds (with TREE's modules in place) are compiled from the
    # prelude too, each with the modules it imports.
    core = set(cb.closure(index, cb.CORE))
    plan, files = cb.lean_plan(context, sources, keys, registries, order, audited=targets,
                               signed=[name for name in targets if name in cb.CHECKED],
                               prelude=cb.closure(index, [name for name in targets if name in core]))
    labels = [step.log[:-4] for step in plan]

    lock = threading.Lock()

    class Failed(Exception):
        pass

    def checked(step):
        """Restore a passed step or run it; a step that fails stops the build, one with an error or
        warning in its log is reported and not stored."""
        def action():
            label = step.log[:-4]
            outcome = cb.lean_step(command, step, build, origin, TIMEOUT)
            with lock:
                if outcome.reused_from:
                    report["reused"] += 1
                    return outcome.output
                report["ran"].append(label)
                report["seconds"][label] = outcome.seconds
                if not outcome.passed:
                    print(outcome.output[-8000:], file=sys.stderr)
                if outcome.returncode != 0:
                    raise Failed(label)
                if not outcome.passed:
                    report["unclean"].append(label)
            return outcome.output
        return action

    cb.write_files(build, files)
    # Steps run concurrently as in the checker (`BECOMING_JOBS`), each once the compiles of the
    # modules it imports have passed; an audit waits for its module's compile.
    tasks = {step.task: (step.needs, checked(step)) for step in plan}
    try:
        outputs = cb.run_graph(tasks)
    except Failed as failure:
        report["failed"] = str(failure)
    report["ran"].sort(key=labels.index)
    report["unclean"].sort(key=labels.index)
    report["seconds"] = {label: report["seconds"][label] for label in report["ran"]}
    if "failed" in report:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 1
    missing_audits = []
    for name in targets:
        registry, output = registries[name], outputs["audit " + name]
        axioms = {}
        for item in registry:
            full = item["name"]
            if "'" + full + "' does not depend on any axioms" in output:
                continue
            match = re.search(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^]]*)\]", output)
            if match:
                axioms[full] = [a.strip() for a in match[1].split(",") if a.strip()]
            else:
                axioms[full] = ["not reported"]
                missing_audits.append(full)
        report["audits"][name] = {
            "theorems": sum(item["kind"] == "theorem" for item in registry),
            "declarations": len(registry), "with_axioms": axioms}
    if missing_audits:
        report["missing_audits"] = missing_audits
    print(json.dumps(report, ensure_ascii=False, indent=2))
    if report["unclean"] or missing_audits:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
