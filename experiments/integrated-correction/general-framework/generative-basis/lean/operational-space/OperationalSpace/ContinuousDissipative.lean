import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
# Continuous-Time Dissipativity & Grönwall Storage Bounds (`OperationalSpace.ContinuousDissipative`)

Promoted from `OpenConcern.ReplicatorThresholds` (Stage 1C): pure Mathlib continuous-time
storage monotonicity and Grönwall affine-drift bounds over closed real intervals `Icc a b`
with zero downstream domain dependencies (`OpenConcern`, `OpenOntology`, or `L3`).

Scope & Limitations:
- Proves weak antotonicity of continuous/differentiable scalar storage under nonpositive net
  supply (`storage_antitone_of_supply_nonpos`), weighted multi-component storage with inter-component
  transfers (`weighted_storage_antitone`), and signed scalar Grönwall upper bounds under right
  derivatives (`storage_le_gronwallBound`).
- What is not proved: existence/uniqueness of solutions to general vector-field ODEs (handled
  by Picard–Lindelöf in downstream domain modules) or empirical verification that an actual system's
  supply rate satisfies the differential inequality on an observed interval (Rule 2).
-/

namespace OperationalSpace.ContinuousDissipative

open Set

/-- A differentiable storage with nonpositive instantaneous supply decreases weakly. -/
theorem storage_antitone_of_supply_nonpos {a b : ℝ} {V supply : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b)) (hd : DifferentiableOn ℝ V (Ioo a b))
    (hflow : ∀ t ∈ Ioo a b, deriv V t ≤ supply t)
    (hnet : ∀ t ∈ Ioo a b, supply t ≤ 0) :
    AntitoneOn V (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
  · simpa only [interior_Icc] using hd
  · rw [interior_Icc]
    exact fun t ht => (hflow t ht).trans (hnet t ht)

/-- Nonnegative storage weights allow transfers of supply between components.
Only the weighted net supply has to be nonpositive. -/
theorem weighted_storage_antitone {ι : Type*} [Fintype ι] {a b : ℝ}
    (w : ι → ℝ) (V rate supply : ι → ℝ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i t, t ∈ Icc a b → HasDerivAt (V i) (rate i t) t)
    (hflow : ∀ i t, t ∈ Ioo a b → rate i t ≤ supply i t)
    (hnet : ∀ t ∈ Ioo a b, ∑ i, w i * supply i t ≤ 0) :
    AntitoneOn (fun t => ∑ i, w i * V i t) (Icc a b) := by
  have hsum (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun z => ∑ i, w i * V i z) (∑ i, w i * rate i t) t :=
    HasDerivAt.fun_sum fun i _ => (hd i t ht).const_mul (w i)
  apply storage_antitone_of_supply_nonpos (HasDerivAt.continuousOn hsum)
    (fun t ht => (hsum t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt) _ hnet
  intro t ht
  rw [(hsum t (Ioo_subset_Icc_self ht)).deriv]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hflow i t ht) (hw i)

/-- Signed scalar storage under affine drift, with a right derivative at the initial time. -/
theorem storage_le_gronwallBound {a b K ε : ℝ} {V rate : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt V (rate t) (Ici t) t)
    (hflow : ∀ t ∈ Ico a b, rate t ≤ K * V t + ε) :
    ∀ t ∈ Icc a b, V t ≤ gronwallBound (V a) K ε (t - a) :=
  le_gronwallBound_of_liminf_deriv_right_le hc
    (fun t ht _ hr => (hd t ht).liminf_right_slope_le hr) le_rfl hflow

end OperationalSpace.ContinuousDissipative
