import OperationalSpace.InfiniteDim
import ProbabilityCore.ClassicalRecovery

/-!
# Deprecated Re-Export: Infinite-Dimensional `ℓ¹(ℕ)` DPI & Classical Recovery (`OpenFrontier.InfiniteDimAndRecovery`)

Deprecated compatibility shim:
- §1–2 (dimension-free `PositiveContractiveMap`, dual order-unit contraction, and `ℓ¹(ℕ)` Markov
  kernel base-norm DPI) moved downward to `OperationalSpace.InfiniteDim`.
- §3 (classical `FinDist`/`FinKernel` equivalence, canonical Pinsker, and quantitative Bayesian
  transpose / Petz `ε`-recovery with redundant premise binders removed) moved downward to
  `ProbabilityCore.ClassicalRecovery`.
-/

namespace OpenFrontier.InfiniteDimAndRecovery

export OperationalSpace.InfiniteDim (
  PositiveContractiveMap PositiveUnitMap.toPositiveContractiveMap general_baseSeminorm_dpi
  general_baseDist_dpi OrderUnitElement dual_orderUnit_contraction_dpi
  abs_eval_le_orderUnitNorm_baseSeminorm abs_pullback_diff_le_baseDist L1Seq l1Unit l1BaseNormSpace
  l1_baseSeminorm_eq_tsum l1_baseSeminorm_eq_lp_norm l1_isSeparated l1BaseNormSpace_infinite_dim
  NatMarkovKernel NatMarkovKernel.toChannel l1_nat_infinite_dim_operational_dpi
  l1_nat_infinite_dim_tsum_dpi
)

export ProbabilityCore.ClassicalRecovery (
  binary_pinsker_ineq classical_pinsker_divergence petzBayesKernel petzBayesKernel_apply_pos
  petzBayesRecovery petzBayesRecovery_fixes_prior petz_kl_chain_ineq
  petz_approximate_recovery_bound petz_zero_kl_loss_exact chi2Div chi2_bounds_l1_sq
  epsilon_passthrough_stability
)

end OpenFrontier.InfiniteDimAndRecovery
