#!/usr/bin/env python3
"""Check the periphery module on continuous-real alignment and multi-scale bridges (supports --with-tampers).

`AlignmentReals` imports the core's `Becoming.PacedStock`, `Becoming.AdaptiveLoops`, and
`Becoming.MultiScaleViability` together with Mathlib's reals, geometric sums, floors, limits,
matrices, and pseudo-metric spaces, so it is compiled with Lean 4.30.0-rc2 against the installed
Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`); the core's closure is compiled
with the same toolchain. Module resolution, declaration scanning, and passed-receipt matching
are those of the core checker. Every other module in the closure must match a passed receipt. The
module's own declarations may depend only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), through Mathlib; the receipt reports each declaration's axioms,
and any other axiom (`sorryAx` among them) fails the run. Every declaration must be named and
non-private (`not scan["private"] and not scan["unnamed_instances"]`), with no `lemma`, `class`,
or proof escapes. The core does not import this module. Lean steps are reused as in the core
checker, keyed also by the Mathlib revision, run concurrently (`BECOMING_JOBS`), and bounded by
`core.lean_slot()`."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'AlignmentReals'
RECEIPT = HERE / 'alignment-reals-verification.json'
RETAINED = HERE / 'alignment-reals-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = "On AlignmentReals, over Mathlib's reals, bridging Becoming.PacedStock, Becoming.AdaptiveLoops, and Becoming.MultiScaleViability: (1) policy inertia lag headroom penalty over ℝ (exponential weight convergence, unshifted and shifted geometric excess-draw bounds, closed-form stock trajectory, sufficiency and strict breach vs Becoming.PacedStock.pace_margin_feasibility_window, and Phase 2 witness); (2) finite-distribution Markov survival and reverse-Markov / spike upper bounds, exact product-law survival recurrence over Fin n → Bool, bridge to Becoming.PacedStock.unrecoverable_cadence_impossibility and RegimeMargin.falls_within, and Phase 2 spike/delay witnesses; (3) continuous MetricLaxSim contraction tube over pseudo-metric spaces (direct Viability.Kernel over ℝ and discretized Nat SlackDist rounding bridge invoking Becoming.lax_kernel_of_certificate directly, plus strict-margin δ-existence corollary); and (4) linear function-approximation feature-leakage hysteresis with an explicit Becoming.AdaptiveLoops.OpenLoop / jointProcess instantiation contrasting ρ = 0 (certified Viability.Kernel via assume_guarantee_joint_kernel) against ρ = 4/5 (step-18 crash violating warn_margin)."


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
        layer='L2-continuous',
        package='BecomingMath',
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
