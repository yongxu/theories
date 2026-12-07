#!/usr/bin/env python3
"""Check the periphery module on slowing down before a condition's own end (supports --with-tampers).

`SlowingDown` imports Mathlib's variance, covariance, independence, derivatives and limits, and no
core module, so it is compiled with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
`~/repos/生生不息`). Module resolution, declaration scanning and passed-receipt
matching are those of the core checker. Every other module in the closure must
match a passed receipt. The module's own declarations may depend on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), through Mathlib; the receipt reports
each declaration's axioms, and any other axiom (`sorryAx` among them) fails the run.
The core does not import this module. Lean steps are reused as in the core checker,
keyed also by the Mathlib revision, and run concurrently (`BECOMING_JOBS`);
`BECOMING_FRESH=1` runs every step. As in the core checker, the run folder keeps the
receipt, the drivers and logs of the steps that ran, and a copy of each file `main` does
not hold byte for byte."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'SlowingDown'
RECEIPT = HERE / 'slowing-down-verification.json'
RETAINED = HERE / 'slowing-down-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "Over the reals: one step of a deviation about a rest, the return multiplier a times the deviation plus noise independent of it with finite variance, has variance a^2 Var Y + Var E and covariance a Var Y with the deviation now; where the variance stays the same across the step and a^2 < 1 it is Var E / (1 - a^2), and the lag-1 autocorrelation is a; the stationary variance rises strictly with a on [0, 1) and tends to infinity as a rises to one. At the fold step x + h (m - x^2) with rest sqrt m the multiplier (the step's derivative at the rest) is 1 - 2 h sqrt m: it tends to one as the margin m goes to zero, the variance rises strictly as the margin shrinks and tends to infinity, and m = ((1 - a) / (2 h))^2. At logistic renewal under a proportional draw, rest K (1 - q / r), the multiplier is 1 - h (r - q) = 1 - h r x* / K, the level is K (1 - a) / (h r), and as the draw rises to the renewal rate the variance rises strictly and tends to infinity. A dependent's need enters neither statistic, so no reading of the margin to it from the multiplier is right for every need, and with the need measured the margin is read exactly (by construction). That a measured condition's fluctuations are such a linearized step with independent noise, and stationary, are correspondences, not checked. Bridge to Becoming.RegimeMargin: safe discrete regime headroom (Meets/Keeps, H + y <= x_0 <= hi) joins non-ending discrete runs (RegimeMargin.holds) with sub-unit transcritical multipliers (drawnMultiplier in [0, 1)), while below-threshold discrete collapse (RegimeMargin.ends_iff_below) pairs with need_not_read."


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
        tampers_file=HERE / 'slowing_down_tampers.json',
    )


if __name__ == "__main__":
    main()
