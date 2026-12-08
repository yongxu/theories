#!/usr/bin/env python3
"""Check the consolidated `ProbabilisticLearning` package via `module_checker.run_package_check` (supports --with-tampers)."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = "ProbabilisticLearning"
SUBMODULES = [
    "ProbabilisticLearning.Agnostic",
    "ProbabilisticLearning.UpdatesKeepFree",
    "ProbabilisticLearning.Hedge",
    "ProbabilisticLearning.PosteriorConcentration",
]
RECEIPT = HERE / "probabilistic-learning-verification.json"
RETAINED = HERE / "probabilistic-learning-checks"

SCOPE = (
    "Consolidated finite-class risk, feature-span linear updates, full-information expert regret, and posterior "
    "concentration (`ProbabilisticLearning`). Agnostic: finite-class uniform deviation and excess risk of empirical "
    "minimizers for independent bounded losses, with a copied-draw countermodel. UpdatesKeepFree: feature-span updates "
    "preserve orthogonal scores, and shared prediction-based updates retain the initial query gap with a sharp "
    "residual-norm bound. Hedge: full-information exponential weights bound mixed and expected private-draw regret "
    "against each expert, including on a deterministic predictor's diagonal. PosteriorConcentration: positive-prior "
    "rivals with separating observation laws lose posterior weight in probability at an affinity-power rate under "
    "independent draws. Limitations: agnostic and concentration bounds apply only under independent draws (failing on "
    "copied draws), Hedge assumes bounded losses in [0, 1] and full-information feedback, and only point-null "
    "KT e-processes are proved here; empirical correspondence to real learners is outside the Lean proofs (Rule 2)."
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
        layer="bridges-domain",
        package="BecomingBridges",
        expect_empty_root_barrel=True,
        tampers_file=HERE / "tampers.json",
        argv=argv,
    )


if __name__ == "__main__":
    main()
