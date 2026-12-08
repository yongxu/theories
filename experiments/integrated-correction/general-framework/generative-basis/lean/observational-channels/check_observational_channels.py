#!/usr/bin/env python3
"""Check `ObservationalChannels` via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'ObservationalChannels'
SUBMODULES = [
    'ObservationalChannels.ObservationalFidelity',
    'ObservationalChannels.ClassicalL2',
    'ObservationalChannels.SureSafety',
    'ObservationalChannels.BlackwellEquivalence',
]
SCOPE = 'Consolidated Layer-2 observational channels, TV blindness floors, 3-way multi-query separation, Dobrushin contraction, Krylov survival distinguishability, Gaussian sequential aliasing walls, interface confusability bits, classical L2 readout/CHSH/broadcasting/option-value models, and Blackwell experiment equivalence (`ObservationalChannels`). What is not proved here (Rule 2): empirical identification of transition kernels or noise variances from finite runs.'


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
        expect_empty_root_barrel=True,
        argv=argv,
    )


if __name__ == "__main__":
    main()
