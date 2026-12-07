#!/usr/bin/env python3
"""Check the unified Mathlib periphery module `BecomingReals` (supports --with-tampers).

AI-written (Wave U5, November 2026).

`BecomingReals` imports all nine Mathlib periphery modules (`AlignmentReals`, `FreeEnergyReals`,
`ExpectedFreeEnergyReals`, `CellsUnderNoise`, `LinearBlankets`, `EntropyProduction`, `RegimeReals`,
`Representation`, `SlowingDown`) together with their transitive `Becoming.*` core closures, so it
is compiled with Lean 4.30.0-rc2 against the installed Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default
`~/repos/生生不息`); the core's closure is compiled with the same toolchain. Module resolution,
declaration scanning, and exact JSON passed-receipt matching are those of the core checker. Every
other module in the closure must match a passed receipt. The module's own declarations may depend
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), through Mathlib;
the receipt reports each declaration's axioms, and any other axiom (`sorryAx` among them) fails the
run. Every declaration must be named and non-private (`not scan["private"] and not
scan["unnamed_instances"]`), with no `lemma`, `class`, market-word declaration names, or proof
escapes. The core does not import this module. `BECOMING_OUT=<dir>` writes the run folder and
receipt outside the repository. Lean steps are reused as in the core checker, keyed also by the
Mathlib revision, run concurrently (`BECOMING_JOBS`), and bounded by `core.lean_slot()`."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'BecomingReals'
RECEIPT = HERE / 'becoming-reals-verification.json'
RETAINED = HERE / 'becoming-reals-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'On BecomingReals, unifying all nine Mathlib periphery modules (AlignmentReals, FreeEnergyReals, ExpectedFreeEnergyReals, CellsUnderNoise, LinearBlankets, EntropyProduction, RegimeReals, Representation, SlowingDown): (1) metricSlack_stationaryVariance_bridge and slowingDown_inertia_regime_collapse joining iterated AR(1) variance, AlignmentReals.metricSlack, SlowingDown.stationaryVariance / drawnMultiplier / drawn_level_read / need_not_read, AlignmentReals.inertia_lag_headroom_penalty, and Becoming.RegimeMargin.Drawn.falls_of_below via Real.toNNReal; (2) finiteLawOfMeasure_exergy_fluctuation_survival joining finite probability measures to AlignmentReals.FiniteLaw, EntropyProduction.ExpectedDissipatesOn.of_exergy, expected_takers_within, Representation.expected_balance, AlignmentReals.markov_survival_sufficient, EntropyProduction.gain_probability_le, and AlignmentReals.spike_threshold_survival_upper; (3) gibbs_minimizes_freeEnergy_exchangeable joining gibbsWeight, FreeEnergy.posterior, ExpectedFreeEnergy.softmax, FreeEnergy.minimizes_iff_posterior, CellsUnderNoise.Exchangeable / marginal_eq / distinct_le, and ExpectedFreeEnergy.seeking_blind_to_split; (4) linear_blanket_vs_fa_leakage_and_damped_runaway joining LinearBlankets.euler iterates, 1D SlowingDown.drawnMultiplier specialization, Representation.rate / vanishes_iff / unbounded_of_one_lt, ‖LinearBlankets.Autonomous.emA ^ 4‖ < 1 and rate < 1 under the L_∞ operator norm (LocalMatrixOpNorm over Mathlib.Analysis.Normed.Lp.PiLp) contrasted with LinearBlankets.Autonomous.em_loses_internal_external, precision_zero_of_footnote13, mode_unread_iff, and AlignmentReals linear-FA tabular invariance vs leakage hysteresis; and (5) becoming_reals_cross_module_witness combining concrete numerical witnesses across all nine imported periphery modules.'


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
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
