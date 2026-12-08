#!/usr/bin/env python3
"""Check the consolidated `Representation` package (`Representation` + `Perron` + `PerronGap` + `PerronPrimitive` + `PerronIrreducible`) via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "Representation"
SUBMODULES = [
    "Representation",
    "Representation.Perron",
    "Representation.PerronGap",
    "Representation.PerronPrimitive",
    "Representation.PerronIrreducible",
]
RECEIPT = HERE / "representation-verification.json"
RETAINED = HERE / "representation-checks"

SCOPE = (
    "Consolidated real-valued time, continuous amounts, normed-ring web rates, and Perron-Frobenius theory "
    "(`Representation`, `Representation.Perron`, `Representation.PerronGap`, `Representation.PerronPrimitive`, "
    "`Representation.PerronIrreducible`). Representation: courses with summable rates balance across every reading, "
    "unboundedness of separated novelty, held/damped loop and web rate thresholds (closing the norm-vs-rate gap "
    "with non-normal transient amplification wall), and balance passing to expectations. Perron: sup-norm rate bounds, "
    "falling left weightings as Willems storage certifying viability kernels, positive eigenvectors and Perron root for "
    "positive and primitive nonnegative matrices. PerronGap & PerronPrimitive: spread contraction (1 - n delta)^t "
    "(and block contraction (1 - n delta)^floor(t/k)), common ratio convergence (w . x)/(w . v), strict eigenvalue "
    "modulus gap, generalized eigenspace simplicity at rho, Doeblin total-variation contraction, and 2x2 countermodels "
    "(identity, swap, upper-triangular). PerronIrreducible: irreducibility, return period h via Frobenius gcd, "
    "peripheral spectrum {rho omega : omega^h = 1}, cyclic vertex labeling, equivalence of primitivity with "
    "irreducibility and period one (or rho as sole peripheral eigenvalue), characteristic-polynomial simplicity "
    "of the Perron root (`perron_charpoly_simple_root`), and reducible `2x2` identity double-root wall "
    "(`perron_reducible_double_root_wall`). Limitations: open here are cyclic block permutation form, "
    "general reducible matrices, and Gelfand's formula without a positive eigenvector; correspondence to actual "
    "physical/biological systems is not checked."
)


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target=TARGET,
        submodules=SUBMODULES,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer="bridges-domain",
        package="BecomingBridges",
        isolation_rules={
            "allowed_syntax_sugar": {
                "Representation.PerronIrreducible": (
                    "_private.Representation.PerronIrreducible.0.Becoming.Representation.PerronIrreducible._aux_Representation_PerronIrreducible___unexpand_Becoming_Representation_rate_1",
                    "_private.Representation.PerronIrreducible.0.Becoming.Representation.PerronIrreducible.termA",
                    "_private.Representation.PerronIrreducible.0.Becoming.Representation.PerronIrreducible._aux_Representation_PerronIrreducible___macroRules__private_Representation_PerronIrreducible_0_Becoming_Representation_PerronIrreducible_termA_1",
                    "_private.Representation.PerronIrreducible.0.Becoming.Representation.PerronIrreducible.termρ",
                    "_private.Representation.PerronIrreducible.0.Becoming.Representation.PerronIrreducible._aux_Representation_PerronIrreducible___macroRules__private_Representation_PerronIrreducible_0_Becoming_Representation_PerronIrreducible_termρ_1",
                ),
            },
        },
        expect_empty_root_barrel=False,
        multi_root=True,
        tampers_file=HERE / "tampers.json",
        argv=argv,
    )


if __name__ == "__main__":
    main()
