#!/usr/bin/env python3
"""Check `RealDynamics` via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'RealDynamics'
SUBMODULES = [
    'RealDynamics.OperationalDichotomy',
    'RealDynamics.FrobeniusResidual',
    'RealDynamics.ContinuousLyapunovLaSalle',
    'RealDynamics.ContinuousSoftmaxAttention',
]
SCOPE = 'Consolidated Layer-2 real-valued alignment dynamics, regime band convergence over NNReal, 2x2 moving-feature eigenspace bounds, operational residual pass-through dichotomy, matrix Frobenius residual geometry, continuous-time LaSalle invariance and Yoshizawa converse Lyapunov theorems, and continuous softmax attention collapse/pass-through/suffocation dynamics (`RealDynamics`). What is not proved here (Rule 2): empirical Lipschitz/inertia/temperature/logit-gap identification or non-convex SGD trajectory convergence (in ConstructiveSynthesis).'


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
