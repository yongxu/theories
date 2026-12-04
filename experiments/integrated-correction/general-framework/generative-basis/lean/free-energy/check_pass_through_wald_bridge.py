#!/usr/bin/env python3
"""Check `PassThroughWaldBridge` via `module_checker.run_module_check`."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'PassThroughWaldBridge'
RECEIPT = HERE / 'pass-through-wald-bridge-verification.json'
RETAINED = HERE / 'pass-through-wald-bridge-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'Domain bridge joining RealDynamics.OperationalDichotomy, ConstructiveSynthesis.WaldChernoffDetection, ProbabilityCore.ClassicalRecovery (Pinsker), and FreeEnergyReals (`PassThroughWaldBridge`). What is not proved here (Rule 2): non-finite channels, continuous-time clocks, or empirical calibration of mixing weights.'


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='bridges-domain',
        package='BecomingBridges',
    )


if __name__ == "__main__":
    main()
