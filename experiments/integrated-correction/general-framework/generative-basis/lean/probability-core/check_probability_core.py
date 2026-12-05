#!/usr/bin/env python3
"""Check `ProbabilityCore` via `module_checker.run_package_check`."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'ProbabilityCore'
SUBMODULES = [
    'ProbabilityCore.FiniteProbKrylov',
    'ProbabilityCore.DonskerVaradhan',
    'ProbabilityCore.RelativeEntropyDPI',
    'ProbabilityCore.ClassicalRecovery',
]
SCOPE = 'Consolidated Layer-1a finite probability, Krylov stabilization, Donsker-Varadhan risk-sensitivity, relative entropy DPI, canonical binary/classical Pinsker, and quantitative Bayesian Petz recovery (`ProbabilityCore`). What is not proved here (Rule 2): continuous-measure spaces, non-commutative von Neumann Petz recovery, or empirical calibration of priors/kernels.'


def main(argv: list[str] | None = None) -> None:
    mc.run_package_check(
        target=TARGET,
        submodules=SUBMODULES,
        here=HERE,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='L2-continuous',
        package='BecomingMath',
        isolation_rules={'allow_private': True},
        expect_empty_root_barrel=True,
        argv=argv,
    )


if __name__ == "__main__":
    main()
