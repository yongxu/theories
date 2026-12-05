#!/usr/bin/env python3
"""Check the Mathlib periphery foundation module `FiniteProbKrylov`.

AI-written (Wave 1, 24 November 2026).

`FiniteProbKrylov` depends only on Mathlib and Lean 4.30.0-rc2 (`SYSTEMS_MATHLIB_PROJECT`,
default `~/repos/生生不息`). Every declaration must depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`, `private`, unnamed
`instance`s, `lemma`, `class`, or forbidden market words in declaration names."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'FiniteProbKrylov'
RECEIPT = HERE / 'finite-prob-krylov-verification.json'
RETAINED = HERE / 'finite-prob-krylov-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'On FiniteProbKrylov over Mathlib ℝ: (1) shared finite probability carrier FinDist, diracDist, pushforward, total-variation metric tvDist (with tvDist_eq_zero_iff, triangle, and data-processing tvDist_pushforward_le), query-image massOutside, optimal_query_tv_floor, and empty_source_infeasible; (2) shared arbitrary-seed Krylov stabilization stepOp, stepLinearMap, wordVec, survVec, krylovSub_stabilizes_before_rank for arbitrary K-invariant finite-dimensional subspaces W, and Fintype.card S - 1 specialization; and (3) exact FiberLumpable observable-horizon compression survival_indistinguishable_iff_le_obs_pred plus lumpable_obs_horizon_one_witness (non-trivial for substochastic weights; normalized rows always satisfy survVec = 1).'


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
        allow_empty_target=True,
    )


if __name__ == "__main__":
    main()
