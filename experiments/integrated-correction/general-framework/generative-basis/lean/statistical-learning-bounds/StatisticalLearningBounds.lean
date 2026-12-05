import StatisticalLearningBounds.VCRademacher
import StatisticalLearningBounds.PACBayes
import StatisticalLearningBounds.BanditBlindness
import StatisticalLearningBounds.ImplicitBias

/-!
# Statistical Learning Bounds Root Umbrella (`StatisticalLearningBounds`)

Frontier F1 (Row WF0) import-only root barrel uniting:
- `StatisticalLearningBounds.VCRademacher` (Sauer–Shelah, signed Rademacher / Massart bound,
  VC expected & high-probability uniform convergence, Wall A + `Becoming.FreeMass.shattering_wall`).
- `StatisticalLearningBounds.PACBayes` (Catoni high-probability PAC-Bayes bound via
  `ProbabilityCore.DonskerVaradhan` + `ProbabilisticLearning.Agnostic`, Gibbs posterior optimality
  & uniqueness, Wall B zero-support & vanishing-prior blowup).
- `StatisticalLearningBounds.BanditBlindness` (finite discrete adaptive bandit transcripts,
  modal blindness refutation, finite Pinsker, adaptive KL chain rule, `WaldChernoff.binary_kl_dpi`
  join, `Ω(√T)` minimax lower bound, Explore-Then-Commit upper bound, active-probe widening
  separation via `Becoming.Kernel.Modal.widening_refines_separates`, Wall C linear regret).
- `StatisticalLearningBounds.ImplicitBias` (minimum-norm interpolant span characterization,
  genuine finite-sample Gram cocoercivity on feature span, GD linear convergence, two-layer
  variational `ℓ₂`-to-`ℓ₁` identity & strict separation, Wall D off-span initialization via
  `ProbabilisticLearning.UpdatesKeepFree.trajectory_keeps_orthogonal`).
-/
