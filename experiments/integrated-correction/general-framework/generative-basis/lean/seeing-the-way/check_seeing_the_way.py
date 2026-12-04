#!/usr/bin/env python3
"""SeeingTheWay wrapper (calls `module_checker.run_package_check`, supports `--with-tampers`).

Machine-checks Row JD1 («见道») strictly 0-axiom L1 modules with strict allowlist & syntax-sugar
inventory. Does not certify natural-language correspondence or empirical alignment beyond the model.
"""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))

import module_checker as mc  # noqa: E402

SCOPE = (
    "SeeingTheWay (Row JD1, «见道», strictly 0-axiom L1 in Chinese glyph × math notation; zero Mathlib, "
    "zero L2/L3; depends only on Init, Becoming.*, ReflectiveCaptureAndOpenFuture, and inherited Std via GenerativeCore): "
    "Glyphs, MindAndContext, SelectionAndShift, NonDualityAndWay, FirewallsAndWitnesses, and import-only root SeeingTheWay. "
    "Outside the formalism: empirical correspondence, finite-sample Rule 2 walls, and natural-language interpretation."
)

SUBMODULES = [
    "SeeingTheWay.Glyphs",
    "SeeingTheWay.MindAndContext",
    "SeeingTheWay.SelectionAndShift",
    "SeeingTheWay.NonDualityAndWay",
    "SeeingTheWay.FirewallsAndWitnesses",
]

ZERO_AXIOM_MODULES = frozenset(SUBMODULES + ["SeeingTheWay"])

ISOLATION_RULES = {
    "allowed_import_exact": (
        "GenerativeCore", "InquirySufficiency", "RelationalRenewal",
        "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
        "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory",
        "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks",
        "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture",
        "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses",
    ),
    "allowed_import_prefixes": ("SeeingTheWay.", "Becoming."),
    "allowed_inherited_external": ("Std",),
    "allowed_std_importers": ("GenerativeCore",),
    "ban_metaprogramming": True,
    "allow_unscoped_notation": False,
    "check_kernel_imports": True,
    "allowed_syntax_sugar": {},
}


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target="SeeingTheWay",
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=False,
        allowed_axioms=mc.ZERO_AXIOMS,
        zero_axiom_modules=ZERO_AXIOM_MODULES,
        isolation_rules=ISOLATION_RULES,
        layer="L1-L3-constructive",
        package="BecomingConstructive",
        allow_unreceipted_deps=True,
        argv=argv,
    )


if __name__ == "__main__":
    main()
