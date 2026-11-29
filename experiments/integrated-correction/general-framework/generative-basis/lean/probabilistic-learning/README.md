# Probabilistic learning

The four modules extend the discrete learning results over Mathlib. Each checker compiles its imports and audits the axioms of every declaration. The root `ProbabilisticLearning.lean` imports the four modules. Each submodule has its own manifest entry and receipt; the root carries none. Their upstream imports include `ConstructiveSynthesis.VilleSupermartingale`, `ConstructiveSynthesis.NonStationarySGDTracking`, `OperationalSpace.DonskerVaradhan` and `ExpectedFreeEnergyReals`.

| Module | Result |
| --- | --- |
| [Agnostic](ProbabilisticLearning/Agnostic.lean) | Finite-class uniform deviation and excess risk of empirical minimizers for independent bounded losses, with a copied-draw counterexample. |
| [UpdatesKeepFree](ProbabilisticLearning/UpdatesKeepFree.lean) | Feature-span updates preserve orthogonal scores. Shared prediction-based updates retain the initial query gap, with a sharp residual-norm bound. |
| [Hedge](ProbabilisticLearning/Hedge.lean) | Full-information exponential weights bound mixed and expected private-draw regret against each expert, including on a deterministic predictor’s diagonal. |
| [PosteriorConcentration](ProbabilisticLearning/PosteriorConcentration.lean) | For finite model and observation spaces, n independent draws from a positive-prior truth and ε > 0, the chance that the truth’s posterior is at most 1−ε is bounded by Σᵢ≠ⱼ √(prior odds)·affinityⁿ/√ε. This tends to zero when every positive-prior rival has a different law (`posterior_tail_le`, `posterior_tail_tends_to_zero`). When all laws coincide the posterior equals the prior with probability one (`tied_posterior_eq_prior_prob_one`). |

From the Lean workspace, run `python3 -B check_periphery.py --module ProbabilisticLearning.Agnostic`, substituting any of the four module names. The repository gate schedules these runs.
