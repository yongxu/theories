#!/usr/bin/env python3
"""Tamper suite wrapper for `ScaleIrreducibility` (`tampers.json`)."""
from __future__ import annotations

import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
for path_str in (str(LEAN_ROOT), str(HERE)):
    if path_str not in sys.path:
        sys.path.insert(0, path_str)

import check_scale_irreducibility as chk  # noqa: E402
import module_checker as mc  # noqa: E402


def main() -> None:
    target = "ScaleIrreducibility"
    result = mc.run_tamper_suite(
        HERE / "tampers.json",
        here=HERE,
        package_modules=list(chk.SUBMODULES) + [target],
        zero_axiom_modules=chk.ZERO_AXIOM_MODULES,
        isolation_rules=chk.ISOLATION_RULES,
        target=target,
        mathlib=True,
        extra_roots=chk.EXTRA_ROOTS,
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
