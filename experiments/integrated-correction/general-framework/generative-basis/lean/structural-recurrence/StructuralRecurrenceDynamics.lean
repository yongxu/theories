import StructuralRecurrenceDynamics.ReservePhaseTransition
import StructuralRecurrenceDynamics.RiskSensitiveRecurrence

/-!
# StructuralRecurrenceDynamics — Mathlib Quantitative Companion (`L2`, Row `SR3-L2`)

AI-written (Row `SR3-L2`, 7 December 2026). Import-only root barrel exposing:
- `StructuralRecurrenceDynamics.ReservePhaseTransition`: real-valued `OperationalSpace.Willems`
  reserve/drawdown open systems (`realReserveComp`, `realDrawdownComp`, `targetGapComp`),
  `bilateral_draw_renewal_phase_transition` (`draw ≤ renew` viable linear-recurrence phase +
  `StructuralRecurrence.ClassUnceasing` vs `renew + δ ≤ draw` finite-time breach via
  `RelDissipative.run_dissipation_telescope` + Archimedean ceiling bound),
  `exponential_headroom_recovery` (via `RelDissipative.storage_exp_decay_run`), and
  `cyclic_plural_renewal_small_gain_phase_transition` (`nNode_small_gain_certifies_kernel` vs
  `small_gain_gt_one_escapes_parametric`).
- `StructuralRecurrenceDynamics.RiskSensitiveRecurrence`: `ProbabilityCore.DonskerVaradhan` +
  `GenerativeViability.ContinuousFEPBridge` quantitative margin chain (`riskSensitive_margin_chain`),
  KL-shifted drawdown bound (`kl_shifted_drawdown_bound` via `dv_gap_eq_kl`), mean-safe vs
  tail-collapse `θ` regime split (`theta_regime_split_mean_safe_tail_collapse` + concrete `Bool`
  witness `theta_regime_split_bool_witness`), and `θ → +∞` recovery of `L1` `totalBurden`
  (`riskSensitive_atTop_recovers_l1_totalBurden`).

Not proved and outside this package (Rule 2 limitations): empirical correspondence of parameters on
real biological, neural, or institutional substrates; eternal safety certification from finite logs
(`NEVER_CERTIFIED_BY_FINITE_LOGS` / `验 ⊭`); or normative obligations from dynamics (`独 ⊭`).
-/
