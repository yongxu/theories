#!/usr/bin/env python3
"""Run the axiom audit of `Dao.Test.Axioms` on every module that needs no Mathlib.

`formal/Dao/Test/Axioms.lean` imports the Mathlib-backed folders too, so it needs the whole build
(the formal-axioms job of ci.yml). This script gives the quicker answer for the rest: it lists the modules from
`formal/layers.toml` and the files on disk, writes a small Lean driver that imports all of them,
and calls the same sweep (`Dao.Test.Audit.audit`) with the same policy.

    cd formal/core-isolated && lake build DaoCore DaoZeroAxiomDomains DaoAudit && cd ../..
    python3 -B -O formal/scripts/audit_isolated.py

Covered: every module of the zero-axiom prefixes, `Dao.Core.Meta`, and the quarantined modules.
Not covered: the Mathlib-backed folders, their declaration contracts, and the `@[pillar]` and
`@[refines]` checks in the second half of `Axioms.lean`. The run prints what it leaves out.

Python 3.11+ standard library only; safe under `python3 -B -O`.
"""
from __future__ import annotations

import argparse
import copy
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from check_architecture import render_policy_spec  # noqa: E402
from lean_source import import_lines, scrub_lean_comments_and_strings  # noqa: E402

PASS_RE = re.compile(r"sweep PASS: strictZero=(\d+).*?quarantined=(\d+).*?contracts=(\d+), modules=(\d+)\.")
ALLOWED_OUTSIDE = ("Init", "Lean", "Std")


def under(module: str, prefix: str) -> bool:
    return module == prefix or module.startswith(prefix + ".")


def covered_modules(formal: Path, policy: dict) -> list[str]:
    """Zero-axiom modules, `Dao.Core.Meta` and quarantined modules, as they are on disk."""
    prefixes = policy["zero_axiom_prefixes"]
    quarantined = set(policy.get("quarantined_modules", []))
    on_disk = {
        ".".join(p.relative_to(formal).with_suffix("").parts) for p in (formal / "Dao").rglob("*.lean")
    }
    if gone := sorted(quarantined - on_disk):
        raise ValueError(f"quarantined modules have no source file: {gone}")
    empty = [p for p in prefixes if not any(under(m, p) for m in on_disk)]
    if empty or not prefixes:
        raise ValueError(f"no source file under these zero-axiom prefixes: {empty or 'none listed'}")
    return sorted(quarantined | {m for m in on_disk if any(under(m, p) for p in prefixes)})


def check_closed(formal: Path, modules: list[str]) -> None:
    """The set must import only itself and Lean, or the isolated package could not build it."""
    known = set(modules)
    for module in modules:
        source = (formal / Path(*module.split("."))).with_suffix(".lean").read_text(encoding="utf-8")
        for names in import_lines(scrub_lean_comments_and_strings(source)).values():
            for name in names:
                if name not in known and not any(under(name, p) for p in ALLOWED_OUTSIDE):
                    raise ValueError(f"{module} imports {name}, which is outside the isolated package")


def split_contracts(layers: dict, modules: list[str]) -> tuple[list[dict], list[str]]:
    inside, outside = [], []
    for contract in layers.get("declaration_contracts", []):
        if any(contract["name"].startswith(m + ".") for m in modules):
            inside.append(contract)
        else:
            outside.append(contract["name"])
    return inside, outside


def make_driver(layers: dict, modules: list[str], contracts: list[dict]) -> str:
    selected = copy.deepcopy(layers)
    selected["declaration_contracts"] = contracts
    imports = "\n".join(f"import {m}" for m in ("Dao.Test.Audit", *modules))
    return f"{imports}\nopen Dao.Test.Audit\n{render_policy_spec(selected)}"


def read_result(returncode: int, output: str, modules: int, contracts: int) -> str | None:
    """Why the sweep does not count as passed, or None. An exit code alone is not enough."""
    if returncode != 0:
        return f"the audit failed (exit {returncode})"
    said = PASS_RE.search(output)
    if said is None:
        return "the audit printed no PASS line"
    strict, _, saw_contracts, saw_modules = (int(x) for x in said.groups())
    if strict == 0:
        return "the audit looked at no strict declaration"
    if (saw_modules, saw_contracts) != (modules, contracts):
        return (f"the audit saw {saw_modules} modules and {saw_contracts} contracts, "
                f"expected {modules} and {contracts}")
    return None


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--formal", type=Path, default=HERE.parent)
    parser.add_argument("--lean-path", type=Path,
                        help="read compiled modules from here instead of the isolated package")
    parser.add_argument("--print-driver", action="store_true", help="print the Lean driver and stop")
    args = parser.parse_args(argv)
    formal = args.formal.resolve()
    try:
        layers = tomllib.loads((formal / "layers.toml").read_text(encoding="utf-8"))
        modules = covered_modules(formal, layers["policy"])
        check_closed(formal, modules)
        contracts, left_out = split_contracts(layers, modules)
        driver = make_driver(layers, modules, contracts)
    except (OSError, ValueError, KeyError) as exc:
        print(f"isolated-axiom-audit: FAIL: {exc}", file=sys.stderr)
        return 1
    if args.print_driver:
        print(driver)
        return 0
    env = dict(os.environ)
    if args.lean_path:
        env["LEAN_PATH"] = str(args.lean_path.resolve())
        env["ELAN_TOOLCHAIN"] = (formal / "lean-toolchain").read_text(encoding="utf-8").strip()
        cmd, cwd = ["lean", "--stdin"], formal
    else:
        cmd, cwd = ["lake", "env", "lean", "--stdin"], formal / "core-isolated"
    try:
        run = subprocess.run(cmd, cwd=cwd, env=env, input=driver, text=True, capture_output=True, check=False)
    except OSError as exc:
        print(f"isolated-axiom-audit: FAIL: cannot run {cmd[0]}: {exc}", file=sys.stderr)
        return 1
    output = run.stdout + run.stderr
    if why := read_result(run.returncode, output, len(modules), len(contracts)):
        print(output[-6000:], file=sys.stderr)
        print(f"isolated-axiom-audit: FAIL: {why}", file=sys.stderr)
        return 1
    print(PASS_RE.search(output)[0])
    print(f"isolated-axiom-audit: PASS ({len(modules)} modules, {len(contracts)} contracts)")
    print("Left to Dao.Test.Axioms: Mathlib-backed modules, pillar and refines checks, "
          f"and {len(left_out)} contracts: {', '.join(left_out) or 'none'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
