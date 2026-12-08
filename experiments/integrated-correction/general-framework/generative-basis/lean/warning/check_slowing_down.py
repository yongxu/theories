#!/usr/bin/env python3
"""Check the consolidated `SlowingDown` package (`SlowingDown` + `FoldBifurcation`) via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "SlowingDown"
SUBMODULES = [
    "SlowingDown",
    "FoldBifurcation",
]
RECEIPT = HERE / "slowing-down-verification.json"
RETAINED = HERE / "slowing-down-checks"

SCOPE = (
    "Over the reals: one step of a deviation about a rest, the return multiplier a times the deviation plus noise "
    "independent of it with finite variance, has variance a^2 Var Y + Var E and covariance a Var Y with the deviation "
    "now; where the variance stays the same across the step and a^2 < 1 it is Var E / (1 - a^2), and the lag-1 "
    "autocorrelation is a; the stationary variance rises strictly with a on [0, 1) and tends to infinity as a rises to "
    "one. At the fold step x + h (m - x^2) with rest sqrt m the multiplier (the step's derivative at the rest) is "
    "1 - 2 h sqrt m: it tends to one as the margin m goes to zero, the variance rises strictly as the margin shrinks "
    "and tends to infinity, and m = ((1 - a) / (2 h))^2. At logistic renewal under a proportional draw, rest K (1 - q / r), "
    "the multiplier is 1 - h (r - q) = 1 - h r x* / K, the level is K (1 - a) / (h r), and as the draw rises to the "
    "renewal rate the variance rises strictly and tends to infinity. A dependent's need enters neither statistic, so no "
    "reading of the margin to it from the multiplier is right for every need, and with the need measured the margin is "
    "read exactly (by construction). Bridge to Becoming.RegimeMargin: safe discrete regime headroom (Meets/Keeps, "
    "H + y <= x_0 <= hi) joins non-ending discrete runs (RegimeMargin.holds) with sub-unit transcritical multipliers "
    "(drawnMultiplier in [0, 1)), while below-threshold discrete collapse (RegimeMargin.ends_iff_below) pairs with "
    "need_not_read. FoldBifurcation: at the fold step x + h (m - x^2), its derivative at every point is 1 - 2 h x; "
    "for h != 0 the rests are exactly the x with x^2 = m, none for m < 0 and sqrt m and -sqrt m for m >= 0, meeting at "
    "m = 0; for h > 0 and m > 0 the rest sqrt m has multiplier 1 - 2 h sqrt m, of absolute value below one exactly when "
    "h sqrt m < 1, and -sqrt m has multiplier 1 + 2 h sqrt m; one step brings every x with 0 < h (x + sqrt m) < 2, "
    "other than sqrt m, strictly closer to sqrt m, and for h > 0 takes every x below sqrt m, other than -sqrt m, "
    "strictly farther from -sqrt m; for h sqrt m < 1 every run from within an explicit radius of sqrt m stays there, "
    "contracts geometrically and converges to sqrt m; for h > 0 and m < 0 each step on [-sqrt(-m), sqrt(-m)] falls by "
    "between h (-m) and 2 h (-m), so the run from sqrt(-m) is not below -sqrt(-m) at any n <= 1 / (h sqrt(-m)) and is "
    "below it at some n <= 2 / (h sqrt(-m)) + 1. Limitations: no global basin of sqrt m is stated, the fold's normal "
    "form is not shown to be generic among smooth families, and that a measured condition follows such a linearized or "
    "fold step with independent stationary noise is a correspondence, not checked."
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
        layer="L2-continuous",
        package="BecomingMath",
        expect_empty_root_barrel=False,
        multi_root=True,
        tampers_file=HERE / "tampers.json",
        argv=argv,
    )


if __name__ == "__main__":
    main()
