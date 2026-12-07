import StatisticalLearningBounds.VCRademacher
import StatisticalLearningBounds.PACBayes
import StatisticalLearningBounds.BanditBlindness
import StatisticalLearningBounds.ImplicitBias
import StatisticalLearningBounds.UniformStability
import StatisticalLearningBounds.AlmostSureConsistency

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
- `StatisticalLearningBounds.UniformStability` (replace-one uniform stability expected gap via
  coordinate-swap symmetry, inductive McDiarmid bounded-difference concentration, Bousquet–Elisseeff
  high-probability generalization bound, `λ`-ridge regularized ERM `O(L²/(λm))` stability, and
  Wall E unstable lookup memorizer vs. `0`-stable constant learner).
- `StatisticalLearningBounds.AlmostSureConsistency` (infinite product `streamDraws`, prefix
  projection, countable finite-VC uniform tail bound, Borel–Cantelli almost-sure uniform
  convergence & approximate ERM consistency, and Wall F infinite-VC memorizer failure).
-/
