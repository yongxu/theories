#!/usr/bin/env python3
"""Check the Mathlib periphery module `SurvivalDistinguishability` (supports --with-tampers).

AI-written (24 November 2026).

`SurvivalDistinguishability` imports `Becoming.OplaxHistory` (plus its transitive `Becoming.*`
core closure) and Mathlib linear algebra, compiled with Lean 4.30.0-rc2 against the pinned
Mathlib (`SYSTEMS_MATHLIB_PROJECT`, default `~/repos/生生不息`). Every transitive dependency must
already match a passed receipt. The module's own declarations may depend only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`, `private`,
unnamed `instance`s, `lemma`, `class`, or forbidden market words in declaration names."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'SurvivalDistinguishability'
RECEIPT = HERE / 'survival-distinguishability-verification.json'
RETAINED = HERE / 'survival-distinguishability-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'On SurvivalDistinguishability over Mathlib ℝ joined to Becoming.OplaxHistory: (1) finite-state mode-indexed survival vectors survVec and stepOp; (2) Krylov stabilization theorem survival_indistinguishable_iff_le_card_pred showing all-word survival equivalence holds iff length <= Fintype.card S - 1 words agree; (3) 1-mode sharpness witness countdown_attains_card_pred on Fin (n + 1) for every n >= 1; (4) 3-state 2-mode negative control three_state_mode_switch_counterexample separating [false, true] where all constant [false]*k and [true]*k sequences agree; and (5) finite sub-stochastic operator c2Op over Becoming.OplaxHistory.C2CoupledAlignmentWitness separating same-observation states finInPhase and finAntiPhase at length 1 <= card - 1, and (6) shared FiniteKrylov foundation delegation plus FiberLumpable observable-horizon reduction survival_indistinguishable_iff_le_obs_pred.'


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
