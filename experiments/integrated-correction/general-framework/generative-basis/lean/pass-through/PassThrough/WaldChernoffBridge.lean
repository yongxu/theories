import PassThrough.OperationalDichotomy
import ConstructiveSynthesis.WaldChernoffDetection
import ObservationalFidelity
import FreeEnergyReals
import Becoming.GuardHorizon
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Operational Residual Pass-Through to Wald–Chernoff Bridge (`PassThrough.WaldChernoffBridge`)

PT1, 2 December 2026. Connects `PassThrough.OperationalDichotomy` with
`ConstructiveSynthesis.WaldChernoff` (`WaldChernoffDetection.lean`), `ObservationalFidelity`,
and `FreeEnergyReals`:

1. **Self-Contained Classical Pinsker on `FinDist` (`binaryKL_ge_two_sq`, `finDist_pinsker`):**
   Proves `2 * (tvDist p q)^2 ≤ Becoming.FreeEnergy.divergence Finset.univ p.w q.w` directly
   from `ConstructiveSynthesis.WaldChernoff.log_sum_ineq` and scalar binary Pinsker.
2. **Depth-Uniform `actionKL` & `maxActionKL` Floor (`ClassicalResidualLayer`,
   `applyClassicalLayer`, `applyClassicalStack`, `residualStack_actionKL_uniform_floor`,
   `residualStack_maxActionKL_uniform_floor`):**
   For any finite Markov residual stack with `0 ≤ λ_k ≤ 1/2` and `∑ λ_k ≤ Λ < 1/2`,
   actionwise absolute continuity is preserved automatically and
   `2 * (1 - 2 * Λ)^2 * (tvDist (P₁ a) (P₀ a))^2 ≤ actionKL stackP₁ stackP₀ a`
   holds uniformly for ALL depths `L`.
3. **Contractive Mixing Bottleneck Breaks Competing Clocks (`divergence_le_sq_div`,
   `depolarizeStep_actionKL_upper`, `bottleneck_depth_breaks_competing_clocks`):**
   Repeatedly passing finite channels through a contractive anchor-mixing bottleneck
   `p ↦ (1 - γ) • u + γ • p` (`0 ≤ γ < 1`, full-support anchor `u`) collapses
   `maxActionKL` geometrically at rate `γ^(2 * L)`, forcing
   `τ_deplete ≤ expectedStop + τ_switch` for every sequential test at every finite
   horizon `T` meeting the error ceilings `(alarmProb ≤ αBar, 1 - alarmProb ≤ βBar)`
   once `L ≥ L_crit` (via `WaldChernoff.stochastic_competing_clocks_impossibility`
   and `WaldChernoff.zero_maxActionKL_forces_blindness`).
4. **Necessary-Not-Sufficient Conduit Witness (`passthrough_preserves_dist_yet_unaligned_ignores`):**
   Shows explicitly on `State (classicalBaseNormSpace Bool)` that `100%` operational
   pass-through (`Id`) preserves full state distinguishability `baseDist ρ₁ ρ₀ = 1` while
   a selector reading an uncoupled summary on those post-stack states still fails safety.
-/

namespace PassThrough

open scoped BigOperators
open OperationalSpace
open OperationalSpace.Models.ClassicalL2
open ConstructiveSynthesis.WaldChernoff

/-! ## Section 1: Classical Pinsker's Inequality on `ObservationalFidelity.FinDist` -/

/-- Scalar binary Pinsker inequality: `2 * (a - b)^2 ≤ binaryKL a b` for `a ∈ [0, 1]`,
`b ∈ (0, 1)`. -/
theorem binaryKL_ge_two_sq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ binaryKL a b := by
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb1
  rw [binaryKL_eq_log_div (fun h => absurd h hb0.ne') (fun h => absurd h hb1.ne)]
  let φ : ℝ → ℝ := fun x =>
    x * Real.log (x / b) + (1 - x) * Real.log ((1 - x) / (1 - b)) - 2 * (x - b) ^ 2
  let φ' : ℝ → ℝ := fun x =>
    Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b)
  have hCont : Continuous φ := by
    have hEq : φ = fun x : ℝ =>
        (x * Real.log x - x * Real.log b) +
          ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) - 2 * (x - b) ^ 2 := by
      ext x
      have h1 : x * Real.log (x / b) = x * Real.log x - x * Real.log b := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [Real.log_div hx hb0.ne']
          ring
      have h2 : (1 - x) * Real.log ((1 - x) / (1 - b)) =
          (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b) := by
        by_cases hx : 1 - x = 0
        · simp [hx]
        · rw [Real.log_div hx h1b_pos.ne']
          ring
      dsimp [φ]
      rw [h1, h2]
    rw [hEq]
    have hc1 : Continuous (fun x : ℝ => x * Real.log x - x * Real.log b) :=
      Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
    have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
        ((continuous_const.sub continuous_id).mul continuous_const)
    exact (hc1.add hc2).sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hDeriv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := fun x ⟨hx0, hx1⟩ => by
    have hx_ne : x ≠ 0 := hx0.ne'
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
    have d1 : HasDerivAt (fun t : ℝ => t * Real.log (t / b))
        (1 * Real.log (x / b) + x * x⁻¹) x := by
      have dl : HasDerivAt (fun t : ℝ => Real.log (t / b)) ((x / b)⁻¹ * (1 / b)) x := by
        have := (Real.hasDerivAt_log (div_ne_zero hx_ne hb0.ne')).comp x
          ((hasDerivAt_id x).div_const b)
        simpa using this
      convert (hasDerivAt_id x).mul dl using 1
      dsimp
      field_simp [hx_ne, hb0.ne']
    have d2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - b)))
        ((-1) * Real.log ((1 - x) / (1 - b)) + (1 - x) * (-(1 - x)⁻¹)) x := by
      have d1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have dl : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - b)))
          (((1 - x) / (1 - b))⁻¹ * (-1 / (1 - b))) x := by
        have := (Real.hasDerivAt_log (div_ne_zero h1x_ne h1b_pos.ne')).comp x
          (d1t.div_const (1 - b))
        simpa [div_eq_mul_inv] using this
      convert d1t.mul dl using 1
      field_simp [h1x_ne, h1b_pos.ne']
    have d3 : HasDerivAt (fun t : ℝ => 2 * (t - b) ^ 2) (2 * (2 * (x - b) ^ 1 * 1)) x :=
      ((hasDerivAt_id x).sub_const b |>.pow 2).const_mul 2
    convert (d1.add d2).sub d3 using 1
    field_simp [hx_ne, h1x_ne]
    ring
  have hDeriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (x⁻¹ + (1 - x)⁻¹ - 4) x :=
    fun x ⟨hx0, hx1⟩ => by
      have hx_ne : x ≠ 0 := hx0.ne'
      have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
      have d1 : HasDerivAt (fun t : ℝ => Real.log (t / b)) x⁻¹ x := by
        have := (Real.hasDerivAt_log (div_ne_zero hx_ne hb0.ne')).comp x
          ((hasDerivAt_id x).div_const b)
        convert this using 1
        field_simp [hx_ne, hb0.ne']
      have d2 : HasDerivAt (fun t : ℝ => Real.log ((1 - t) / (1 - b))) (-(1 - x)⁻¹) x := by
        have d1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have := (Real.hasDerivAt_log (div_ne_zero h1x_ne h1b_pos.ne')).comp x
          (d1t.div_const (1 - b))
        convert this using 1
        field_simp [h1x_ne, h1b_pos.ne']
      have d3 : HasDerivAt (fun t : ℝ => 4 * (t - b)) 4 x := by
        simpa using ((hasDerivAt_id x).sub_const b).const_mul 4
      convert (d1.sub d2).sub d3 using 1
      ring
  have hMono_φ' : MonotoneOn φ' (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · exact fun x hx => (hDeriv2 x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hDeriv2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hDeriv2 x hx').deriv]
      have hx0 : 0 < x := hx'.1
      have h1x : 0 < 1 - x := sub_pos.mpr hx'.2
      have hcalc : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [hx0.ne', h1x.ne']
        ring
      rw [hcalc]
      exact div_nonneg (sq_nonneg _) (mul_nonneg hx0.le h1x.le)
  have hφb : φ b = 0 := by
    simp [φ, div_self hb0.ne', div_self h1b_pos.ne']
  have hφ'b : φ' b = 0 := by
    simp [φ', div_self hb0.ne', div_self h1b_pos.ne']
  have hAntitone : AntitoneOn φ (Set.Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hCont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hDeriv1 x ⟨hx.1, hx.2.trans hb1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb1⟩
      rw [(hDeriv1 x hx_in).deriv, ← hφ'b]
      exact hMono_φ' hx_in ⟨hb0, hb1⟩ hx.2.le
  have hMonotone : MonotoneOn φ (Set.Icc b 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b 1) hCont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hDeriv1 x ⟨hb0.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb0.trans hx.1, hx.2⟩
      rw [(hDeriv1 x hx_in).deriv, ← hφ'b]
      exact hMono_φ' ⟨hb0, hb1⟩ hx_in hx.1.le
  have hφa : 0 ≤ φ a := by
    rw [← hφb]
    rcases le_total a b with hab | hba
    · exact hAntitone ⟨ha0, hab⟩ ⟨hb0.le, le_rfl⟩ hab
    · exact hMonotone ⟨le_rfl, hb1.le⟩ ⟨hba, ha1⟩ hba
  dsimp [φ] at hφa
  linarith

/-- **Classical Pinsker's Inequality (`finDist_pinsker`):**
`2 * (tvDist p q)^2 ≤ Becoming.FreeEnergy.divergence Finset.univ p.w q.w` whenever `p ≪ q`. -/
theorem finDist_pinsker {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U)
    (hAC : ∀ u, q.w u = 0 → p.w u = 0) :
    2 * (ObservationalFidelity.tvDist p q) ^ 2 ≤
      Becoming.FreeEnergy.divergence Finset.univ p.w q.w := by
  classical
  let sPos : Finset U := Finset.univ.filter (fun u => q.w u ≤ p.w u)
  let sNeg : Finset U := Finset.univ.filter (fun u => p.w u < q.w u)
  let a : ℝ := ∑ u ∈ sPos, p.w u
  let b : ℝ := ∑ u ∈ sPos, q.w u
  have hDisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2
    linarith
  have hUnion : sPos ∪ sNeg = Finset.univ := by
    ext u
    simp only [Finset.mem_union, sPos, sNeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (le_or_gt (q.w u) (p.w u)) trivial
  have hNegP : ∑ u ∈ sNeg, p.w u = 1 - a := by
    have hs := Finset.sum_union hDisj (f := p.w)
    rw [hUnion, p.sum_eq_one] at hs
    linarith
  have hNegQ : ∑ u ∈ sNeg, q.w u = 1 - b := by
    have hs := Finset.sum_union hDisj (f := q.w)
    rw [hUnion, q.sum_eq_one] at hs
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun u _ => p.nonneg u
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun u _ => q.nonneg u
  have ha1 : a ≤ 1 := by
    rw [← p.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => p.nonneg u
  have hb1 : b ≤ 1 := by
    rw [← q.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => q.nonneg u
  have hTV : ObservationalFidelity.tvDist p q = a - b := by
    unfold ObservationalFidelity.tvDist FiniteProb.tvDist
    rw [← hUnion, Finset.sum_union hDisj]
    have hPos_abs : ∑ u ∈ sPos, |p.w u - q.w u| = a - b := by
      calc
        ∑ u ∈ sPos, |p.w u - q.w u| = ∑ u ∈ sPos, (p.w u - q.w u) :=
          Finset.sum_congr rfl fun u hu => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hu).2)
        _ = a - b := by rw [Finset.sum_sub_distrib]
    have hNeg_abs : ∑ u ∈ sNeg, |p.w u - q.w u| = (1 - b) - (1 - a) := by
      calc
        ∑ u ∈ sNeg, |p.w u - q.w u| = ∑ u ∈ sNeg, (q.w u - p.w u) :=
          Finset.sum_congr rfl fun u hu => by
            rw [abs_sub_comm]
            exact abs_of_nonneg (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hu).2))
        _ = (∑ u ∈ sNeg, q.w u) - (∑ u ∈ sNeg, p.w u) := Finset.sum_sub_distrib _ _
        _ = (1 - b) - (1 - a) := by rw [hNegP, hNegQ]
    rw [hPos_abs, hNeg_abs]
    ring
  have hlogP := log_sum_ineq sPos p.w q.w
    (fun u _ => p.nonneg u) (fun u _ => q.nonneg u) (fun u _ h => hAC u h)
  have hlogN := log_sum_ineq sNeg p.w q.w
    (fun u _ => p.nonneg u) (fun u _ => q.nonneg u) (fun u _ h => hAC u h)
  have hPartKL :
      (∑ u ∈ sPos, p.w u * (Real.log (p.w u) - Real.log (q.w u))) +
      (∑ u ∈ sNeg, p.w u * (Real.log (p.w u) - Real.log (q.w u))) =
      Becoming.FreeEnergy.divergence Finset.univ p.w q.w := by
    unfold Becoming.FreeEnergy.divergence
    rw [← hUnion, Finset.sum_union hDisj]
  have hSumA : ∑ u ∈ sPos, p.w u = a := rfl
  have hSumB : ∑ u ∈ sPos, q.w u = b := rfl
  rw [hSumA, hSumB] at hlogP
  rw [hNegP, hNegQ] at hlogN
  have hBinLeKL : binaryKL a b ≤ Becoming.FreeEnergy.divergence Finset.univ p.w q.w := by
    rw [binaryKL_eq_sub]
    linarith
  rcases eq_or_lt_of_le hb0 with hbZero | hbPos
  · have hb_all : ∀ u ∈ sPos, q.w u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => q.nonneg u).mp hbZero.symm
    have ha_all : ∀ u ∈ sPos, p.w u = 0 := fun u hu => hAC u (hb_all u hu)
    have haZero : a = 0 := Finset.sum_eq_zero ha_all
    rw [hTV, haZero, ← hbZero]
    norm_num
    exact Becoming.FreeEnergy.divergence_nonneg Finset.univ p.w q.w
      (fun u _ => p.nonneg u) p.sum_eq_one (fun u _ => q.nonneg u) q.sum_eq_one
      (fun u _ h => hAC u h)
  · rcases eq_or_lt_of_le hb1 with hbOne | hbLt1
    · have hNegQ0 : ∑ u ∈ sNeg, q.w u = 0 := by linarith
      have hq_all : ∀ u ∈ sNeg, q.w u = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => q.nonneg u).mp hNegQ0
      have hp_all : ∀ u ∈ sNeg, p.w u = 0 := fun u hu => hAC u (hq_all u hu)
      have hNegP0 : ∑ u ∈ sNeg, p.w u = 0 := Finset.sum_eq_zero hp_all
      have haOne : a = 1 := by linarith
      rw [hTV, haOne, hbOne]
      norm_num
      exact Becoming.FreeEnergy.divergence_nonneg Finset.univ p.w q.w
        (fun u _ => p.nonneg u) p.sum_eq_one (fun u _ => q.nonneg u) q.sum_eq_one
        (fun u _ h => hAC u h)
    · rw [hTV]
      exact le_trans (binaryKL_ge_two_sq ha0 ha1 hbPos hbLt1) hBinLeKL

/-! ## Section 2: Classical Residual Markov Stacks & Depth-Uniform `actionKL` Floor -/

/-- Classical finite Markov residual layer `K_lam = (1 - lam) • Id + lam • K` with
`0 ≤ lam ≤ 1/2`. -/
structure ClassicalResidualLayer (Obs : Type*) [Fintype Obs] where
  kernel : ObservationalFidelity.FinKernel Obs Obs
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_le_half : lam ≤ 1 / 2

/-- Convert a `ClassicalResidualLayer Obs` into an operational `ResidualLayer`. -/
noncomputable def ClassicalResidualLayer.toResidualLayer {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) : ResidualLayer (classicalBaseNormSpace Obs) where
  channel := finKernelChannel L.kernel
  lam := L.lam
  lam_nonneg := L.lam_nonneg
  lam_le_half := L.lam_le_half

/-- Push a `FinDist Obs` through one classical residual layer. -/
noncomputable def applyClassicalLayer {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p : ObservationalFidelity.FinDist Obs) :
    ObservationalFidelity.FinDist Obs :=
  stateToFinDist (L.toResidualLayer.toChannel.applyState (finDistToState p))

theorem finDistToState_applyClassicalLayer {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p : ObservationalFidelity.FinDist Obs) :
    finDistToState (applyClassicalLayer L p) =
      L.toResidualLayer.toChannel.applyState (finDistToState p) :=
  finDistToState_stateToFinDist _

/-- Sequential composition of classical residual layers on `FinDist Obs`. -/
noncomputable def applyClassicalStack {Obs : Type*} [Fintype Obs] :
    List (ClassicalResidualLayer Obs) → ObservationalFidelity.FinDist Obs →
      ObservationalFidelity.FinDist Obs
  | [], p => p
  | layer :: rest, p => applyClassicalStack rest (applyClassicalLayer layer p)

theorem finDistToState_applyClassicalStack {Obs : Type*} [Fintype Obs] :
    ∀ (layers : List (ClassicalResidualLayer Obs)) (p : ObservationalFidelity.FinDist Obs),
      finDistToState (applyClassicalStack layers p) =
        (composeResidualStack (classicalBaseNormSpace Obs)
          (layers.map ClassicalResidualLayer.toResidualLayer)).applyState (finDistToState p)
  | [], _ => State.ext rfl
  | layer :: rest, p => by
      simp only [applyClassicalStack, List.map_cons, composeResidualStack_cons]
      rw [finDistToState_applyClassicalStack rest (applyClassicalLayer layer p),
        finDistToState_applyClassicalLayer]
      rfl

/-- Weight formula of `applyClassicalLayer L p`. -/
theorem applyClassicalLayer_weight {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p : ObservationalFidelity.FinDist Obs) (o : Obs) :
    (applyClassicalLayer L p).w o =
      (1 - L.lam) * p.w o + L.lam * ∑ u : Obs, p.w u * (L.kernel u).w o :=
  rfl

/-- One classical residual layer with `lam ≤ 1/2` preserves absolute continuity automatically. -/
theorem applyClassicalLayer_absCont {Obs : Type*} [Fintype Obs]
    (L : ClassicalResidualLayer Obs) (p q : ObservationalFidelity.FinDist Obs)
    (hAC : ∀ o, q.w o = 0 → p.w o = 0) :
    ∀ o, (applyClassicalLayer L q).w o = 0 → (applyClassicalLayer L p).w o = 0 := by
  intro o hq0
  rw [applyClassicalLayer_weight] at hq0 ⊢
  have h1lam : 0 < 1 - L.lam := by linarith [L.lam_le_half]
  have hterm1 : 0 ≤ (1 - L.lam) * q.w o := mul_nonneg h1lam.le (q.nonneg o)
  have hterm2 : 0 ≤ L.lam * ∑ u : Obs, q.w u * (L.kernel u).w o :=
    mul_nonneg L.lam_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (q.nonneg u) ((L.kernel u).nonneg o))
  have hq1 : (1 - L.lam) * q.w o = 0 := by linarith
  have hq2 : L.lam * ∑ u : Obs, q.w u * (L.kernel u).w o = 0 := by linarith
  have hqo0 : q.w o = 0 := (mul_eq_zero.mp hq1).resolve_left h1lam.ne'
  have hp1 : (1 - L.lam) * p.w o = 0 := by rw [hAC o hqo0, mul_zero]
  have hp2 : L.lam * ∑ u : Obs, p.w u * (L.kernel u).w o = 0 := by
    rcases mul_eq_zero.mp hq2 with hlam0 | hsum0
    · rw [hlam0, zero_mul]
    · have hzero : ∀ u ∈ (Finset.univ : Finset Obs), q.w u * (L.kernel u).w o = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
          mul_nonneg (q.nonneg u) ((L.kernel u).nonneg o)).mp hsum0
      have hpzero : ∑ u : Obs, p.w u * (L.kernel u).w o = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rcases mul_eq_zero.mp (hzero u hu) with hqu | hku
        · rw [hAC u hqu, zero_mul]
        · rw [hku, mul_zero]
      rw [hpzero, mul_zero]
  linarith

/-- Any depth-`L` classical residual stack preserves `ActionAbsCont`. -/
theorem residualStack_preserves_absCont {Act Obs : Type} [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs))
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) :
    ActionAbsCont (fun a => applyClassicalStack layers (P₁ a))
      (fun a => applyClassicalStack layers (P₀ a)) := by
  induction layers generalizing P₁ P₀ with
  | nil => exact hAC
  | cons layer rest ih =>
      intro a
      exact ih (fun a' => applyClassicalLayer layer (P₁ a'))
        (fun a' => applyClassicalLayer layer (P₀ a'))
        (fun a' => applyClassicalLayer_absCont layer (P₁ a') (P₀ a') (hAC a')) a

/-- **Depth-Uniform `actionKL` Floor (`residualStack_actionKL_uniform_floor`):**
For any action `a` and any depth-`L` classical residual stack with `∑ λ_k ≤ Λ ≤ 1/2`,
`2 * (1 - 2 * Λ)^2 * (tvDist (P₁ a) (P₀ a))^2 ≤ actionKL stackP₁ stackP₀ a`. -/
theorem residualStack_actionKL_uniform_floor {Act Obs : Type} [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ ≤ 1 / 2)
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) (a : Act) :
    2 * ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a) (P₀ a)) ^ 2 ≤
      actionKL (fun a' => applyClassicalStack layers (P₁ a'))
        (fun a' => applyClassicalStack layers (P₀ a')) a := by
  let stackP₁ := fun a' => applyClassicalStack layers (P₁ a')
  let stackP₀ := fun a' => applyClassicalStack layers (P₀ a')
  have hAC_stack := residualStack_preserves_absCont layers P₁ P₀ hAC a
  have hPinsker := finDist_pinsker (stackP₁ a) (stackP₀ a) hAC_stack
  have hOpSum : ((layers.map ClassicalResidualLayer.toResidualLayer).map (fun l => l.lam)).sum ≤ Λ := by
    simpa [List.map_map, Function.comp_def, ClassicalResidualLayer.toResidualLayer] using hSum
  have hFloor := residualStack_baseDist_uniform_floor (classicalBaseNormSpace Obs)
    (layers.map ClassicalResidualLayer.toResidualLayer) hOpSum
    (finDistToState (P₁ a)).val (finDistToState (P₀ a)).val
  have hEq0 : (classicalBaseNormSpace Obs).baseDist (finDistToState (P₁ a)).val
      (finDistToState (P₀ a)).val = ObservationalFidelity.tvDist (P₁ a) (P₀ a) :=
    classical_baseDist_eq_tvDist (P₁ a) (P₀ a)
  have hEq1 : (classicalBaseNormSpace Obs).baseDist
      ((composeResidualStack (classicalBaseNormSpace Obs)
        (layers.map ClassicalResidualLayer.toResidualLayer)).map (finDistToState (P₁ a)).val)
      ((composeResidualStack (classicalBaseNormSpace Obs)
        (layers.map ClassicalResidualLayer.toResidualLayer)).map (finDistToState (P₀ a)).val) =
      ObservationalFidelity.tvDist (stackP₁ a) (stackP₀ a) := by
    have hL1 := finDistToState_applyClassicalStack layers (P₁ a)
    have hL0 := finDistToState_applyClassicalStack layers (P₀ a)
    rw [← classical_baseDist_eq_tvDist (stackP₁ a) (stackP₀ a), hL1, hL0]
    rfl
  rw [hEq0, hEq1] at hFloor
  have hNonneg : 0 ≤ (1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a) (P₀ a) :=
    mul_nonneg (by linarith) (ObservationalFidelity.tvDist_nonneg (P₁ a) (P₀ a))
  have hSq : ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a) (P₀ a)) ^ 2 ≤
      (ObservationalFidelity.tvDist (stackP₁ a) (stackP₀ a)) ^ 2 := by
    nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left hSq (by norm_num)) hPinsker

/-- **Depth-Uniform `maxActionKL` & Wald–Chernoff Floor (`residualStack_maxActionKL_uniform_floor`):**
When `∑ λ_k ≤ Λ < 1/2` and some action separates `P₁ a ≠ P₀ a`, the maximal action KL
stays uniformly above `2 * ((1 - 2 * Λ) * tvDist (P₁ a) (P₀ a))^2 > 0` for all depths `L`. -/
theorem residualStack_maxActionKL_uniform_floor {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (layers : List (ClassicalResidualLayer Obs)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ < 1 / 2)
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (hAC : ActionAbsCont P₁ P₀) {a₀ : Act}
    (hSep : 0 < ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀)) :
    0 < 2 * ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 ∧
    2 * ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 ≤
      maxActionKL (fun a => applyClassicalStack layers (P₁ a))
        (fun a => applyClassicalStack layers (P₀ a)) := by
  have hPos : 0 < 2 * ((1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀)) ^ 2 := by
    have hFactor : 0 < (1 - 2 * Λ) * ObservationalFidelity.tvDist (P₁ a₀) (P₀ a₀) :=
      mul_pos (by linarith) hSep
    positivity
  have hLe := le_trans
    (residualStack_actionKL_uniform_floor layers hSum hΛ.le P₁ P₀ hAC a₀)
    (actionKL_le_maxActionKL (fun a => applyClassicalStack layers (P₁ a))
      (fun a => applyClassicalStack layers (P₀ a)) a₀)
  exact ⟨hPos, hLe⟩

/-! ## Section 3: Contractive Mixing Bottleneck Breaks Competing Clocks -/

/-- Elementary chi-squared upper bound on KL divergence via `log x ≤ x - 1`:
for distributions `p, q` with `q.w o ≥ qmin > 0`,
`divergence Finset.univ p.w q.w ≤ (∑ o, (p.w o - q.w o)^2) / qmin`. -/
theorem divergence_le_sq_div {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U) {qmin : ℝ} (hqmin : 0 < qmin)
    (hq : ∀ u, qmin ≤ q.w u) :
    Becoming.FreeEnergy.divergence Finset.univ p.w q.w ≤
      (∑ u : U, (p.w u - q.w u) ^ 2) / qmin := by
  unfold Becoming.FreeEnergy.divergence
  have hTerm : ∀ u : U,
      p.w u * (Real.log (p.w u) - Real.log (q.w u)) ≤
        (p.w u - q.w u) + (p.w u - q.w u) ^ 2 / qmin := by
    intro u
    have hqu : 0 < q.w u := lt_of_lt_of_le hqmin (hq u)
    rcases eq_or_lt_of_le (p.nonneg u) with hp0 | hppos
    · rw [← hp0, zero_mul, zero_sub]
      have hge1 : 1 ≤ q.w u / qmin := (one_le_div hqmin).mpr (hq u)
      have hProd : 0 ≤ q.w u * (q.w u / qmin - 1) := mul_nonneg hqu.le (sub_nonneg.mpr hge1)
      have hEq : -q.w u + (-q.w u) ^ 2 / qmin = q.w u * (q.w u / qmin - 1) := by
        field_simp [hqmin.ne']
        ring
      linarith
    · have hlog : Real.log (p.w u) - Real.log (q.w u) ≤ p.w u / q.w u - 1 := by
        rw [← Real.log_div hppos.ne' hqu.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hppos hqu)
      have hmul : p.w u * (Real.log (p.w u) - Real.log (q.w u)) ≤
          p.w u * (p.w u / q.w u - 1) :=
        mul_le_mul_of_nonneg_left hlog hppos.le
      have hAlg : p.w u * (p.w u / q.w u - 1) =
          (p.w u - q.w u) + (p.w u - q.w u) ^ 2 / q.w u := by
        field_simp [hqu.ne']
        ring
      have hDivLe : (p.w u - q.w u) ^ 2 / q.w u ≤ (p.w u - q.w u) ^ 2 / qmin :=
        div_le_div_of_nonneg_left (sq_nonneg _) hqmin (hq u)
      linarith
  have hSum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hTerm u
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self,
    zero_add, ← Finset.sum_div] at hSum
  exact hSum

/-- Single contractive depolarizing step `p ↦ (1 - γ) • u + γ • p` on `FinDist Obs`. -/
noncomputable def depolarizeStep {Obs : Type*} [Fintype Obs]
    (u : ObservationalFidelity.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : ObservationalFidelity.FinDist Obs) : ObservationalFidelity.FinDist Obs :=
  stateToFinDist (mixState (1 - γ) (by linarith) (by linarith) (finDistToState p) (finDistToState u))

theorem depolarizeStep_weight {Obs : Type*} [Fintype Obs]
    (u : ObservationalFidelity.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : ObservationalFidelity.FinDist Obs) (o : Obs) :
    (depolarizeStep u γ h0 h1 p).w o = γ * p.w o + (1 - γ) * u.w o := by
  change (1 - (1 - γ)) * p.w o + (1 - γ) * u.w o = γ * p.w o + (1 - γ) * u.w o
  ring

theorem depolarizeStep_iter_diff {Obs : Type*} [Fintype Obs]
    (u : ObservationalFidelity.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p q : ObservationalFidelity.FinDist Obs) :
    ∀ (L : ℕ) (o : Obs),
      (Nat.iterate (depolarizeStep u γ h0 h1) L p).w o -
        (Nat.iterate (depolarizeStep u γ h0 h1) L q).w o =
      γ ^ L * (p.w o - q.w o)
  | 0, o => by simp
  | L + 1, o => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        depolarizeStep_weight, depolarizeStep_weight]
      have ih := depolarizeStep_iter_diff u γ h0 h1 p q L o
      calc
        γ * (Nat.iterate (depolarizeStep u γ h0 h1) L p).w o + (1 - γ) * u.w o -
          (γ * (Nat.iterate (depolarizeStep u γ h0 h1) L q).w o + (1 - γ) * u.w o)
            = γ * ((Nat.iterate (depolarizeStep u γ h0 h1) L p).w o -
                (Nat.iterate (depolarizeStep u γ h0 h1) L q).w o) := by ring
        _ = γ * (γ ^ L * (p.w o - q.w o)) := by rw [ih]
        _ = γ ^ (L + 1) * (p.w o - q.w o) := by rw [pow_succ']; ring

theorem depolarizeStep_iter_lower {Obs : Type*} [Fintype Obs]
    (u : ObservationalFidelity.FinDist Obs) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (p : ObservationalFidelity.FinDist Obs) {umin : ℝ} (hu : ∀ o, umin ≤ u.w o)
    (L : ℕ) (hL : 1 ≤ L) (o : Obs) :
    (1 - γ) * umin ≤ (Nat.iterate (depolarizeStep u γ h0 h1) L p).w o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [Function.iterate_succ_apply', depolarizeStep_weight]
  have hp0 : 0 ≤ γ * (Nat.iterate (depolarizeStep u γ h0 h1) k p).w o :=
    mul_nonneg h0 ((Nat.iterate (depolarizeStep u γ h0 h1) k p).nonneg o)
  have hu0 : (1 - γ) * umin ≤ (1 - γ) * u.w o :=
    mul_le_mul_of_nonneg_left (hu o) (sub_nonneg.mpr h1)
  linarith

/-- Sum of squared differences of any two probability vectors is at most `4`. -/
theorem finDist_sum_sq_diff_le_four {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U) :
    ∑ u : U, (p.w u - q.w u) ^ 2 ≤ 4 := by
  have hTerm : ∀ u : U, (p.w u - q.w u) ^ 2 ≤ 2 * (p.w u + q.w u) := by
    intro u
    have hp0 : 0 ≤ p.w u := p.nonneg u
    have hq0 : 0 ≤ q.w u := q.nonneg u
    have hp1 : p.w u ≤ 1 := by
      rw [← p.sum_eq_one]
      exact Finset.single_le_sum (fun v _ => p.nonneg v) (Finset.mem_univ u)
    have hq1 : q.w u ≤ 1 := by
      rw [← q.sum_eq_one]
      exact Finset.single_le_sum (fun v _ => q.nonneg v) (Finset.mem_univ u)
    have hAbs : |p.w u - q.w u| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hAbs2 : |p.w u - q.w u| ≤ p.w u + q.w u := by
      rw [abs_le]
      constructor <;> linarith
    calc
      (p.w u - q.w u) ^ 2 = |p.w u - q.w u| * |p.w u - q.w u| := by rw [← sq_abs, sq]
      _ ≤ 2 * (p.w u + q.w u) := mul_le_mul hAbs hAbs2 (abs_nonneg _) (by norm_num)
  have hSum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hTerm u
  rw [← Finset.mul_sum, Finset.sum_add_distrib, p.sum_eq_one, q.sum_eq_one] at hSum
  linarith

/-- Geometric upper bound on per-action KL after `L ≥ 1` steps of contractive mixing:
`actionKL(Φ_γ^L P₁, Φ_γ^L P₀, a) ≤ (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L`. -/
theorem depolarizeStep_actionKL_upper {Act Obs : Type} [Fintype Obs]
    (u : ObservationalFidelity.FinDist Obs) {umin γ : ℝ}
    (humin : 0 < umin) (hu : ∀ o, umin ≤ u.w o)
    (h0 : 0 ≤ γ) (h1 : γ < 1)
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    (L : ℕ) (hL : 1 ≤ L) (a : Act) :
    actionKL (fun a' => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a'))
      (fun a' => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a')) a ≤
      (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L := by
  let qL := Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a)
  let pL := Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a)
  have hQminPos : 0 < (1 - γ) * umin := mul_pos (sub_pos.mpr h1) humin
  have hQmin : ∀ o, (1 - γ) * umin ≤ qL.w o :=
    depolarizeStep_iter_lower u γ h0 h1.le (P₀ a) hu L hL
  have hChi := divergence_le_sq_div pL qL hQminPos hQmin
  have hSqSum : ∑ o : Obs, (pL.w o - qL.w o) ^ 2 =
      (γ ^ 2) ^ L * ∑ o : Obs, ((P₁ a).w o - (P₀ a).w o) ^ 2 := by
    have hTerm : ∀ o : Obs, (pL.w o - qL.w o) ^ 2 =
        (γ ^ 2) ^ L * ((P₁ a).w o - (P₀ a).w o) ^ 2 := by
      intro o
      rw [depolarizeStep_iter_diff u γ h0 h1.le (P₁ a) (P₀ a) L o]
      ring
    rw [Finset.sum_congr rfl fun o _ => hTerm o, ← Finset.mul_sum]
  have hLe4 : ∑ o : Obs, ((P₁ a).w o - (P₀ a).w o) ^ 2 ≤ 4 :=
    finDist_sum_sq_diff_le_four (P₁ a) (P₀ a)
  have hPowNN : 0 ≤ (γ ^ 2) ^ L := pow_nonneg (sq_nonneg γ) L
  have hNum : ∑ o : Obs, (pL.w o - qL.w o) ^ 2 ≤ (γ ^ 2) ^ L * 4 := by
    rw [hSqSum]
    exact mul_le_mul_of_nonneg_left hLe4 hPowNN
  have hDiv : (∑ o : Obs, (pL.w o - qL.w o) ^ 2) / ((1 - γ) * umin) ≤
      (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L := by
    have h1 := div_le_div_of_nonneg_right hNum hQminPos.le
    linarith [show ((γ ^ 2) ^ L * 4) / ((1 - γ) * umin) =
      (4 / ((1 - γ) * umin)) * (γ ^ 2) ^ L by ring]
  exact le_trans hChi hDiv

/-- **Contractive Bottleneck Breaks Competing Clocks (`bottleneck_depth_breaks_competing_clocks`):**
Under any strictly contractive anchor-mixing bottleneck (`γ ∈ [0, 1)`, full-support anchor `u`),
for every error ceiling `(αBar, βBar)` with `αBar + βBar < 1`, switch delay `τ_switch`, and
depletion deadline `τ_deplete`, there exists a critical depth `L_crit ≥ 1` beyond which NO
adaptive sequential test at ANY finite horizon `T` can achieve `(αBar, βBar)` before
`τ_deplete`. -/
theorem bottleneck_depth_breaks_competing_clocks {Act Obs : Type}
    [Fintype Act] [Nonempty Act] [Fintype Obs]
    (u : ObservationalFidelity.FinDist Obs) {umin γ : ℝ}
    (humin : 0 < umin) (hu : ∀ o, umin ≤ u.w o)
    (h0 : 0 ≤ γ) (h1 : γ < 1)
    (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs)
    {αBar βBar τ_switch τ_deplete : ℝ}
    (hα0 : 0 ≤ αBar) (hβ0 : 0 ≤ βBar)
    (hsum : αBar + βBar < 1) :
    ∃ L_crit : ℕ, 1 ≤ L_crit ∧ ∀ L : ℕ, L_crit ≤ L →
      let botP₁ := fun a => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₁ a)
      let botP₀ := fun a => Nat.iterate (depolarizeStep u γ h0 h1.le) L (P₀ a)
      ∀ (test : SeqTest Act Obs) (T : ℕ),
        alarmProb botP₀ test [] T ≤ αBar →
        1 - alarmProb botP₁ test [] T ≤ βBar →
        τ_deplete ≤ expectedStop botP₁ test [] T + τ_switch := by
  let C : ℝ := 4 / ((1 - γ) * umin)
  have hQminPos : 0 < (1 - γ) * umin := mul_pos (sub_pos.mpr h1) humin
  have hCpos : 0 < C := div_pos (by norm_num) hQminPos
  rcases eq_or_lt_of_le hα0 with hαZero | hαPos
  · refine ⟨1, le_rfl, fun L hL => ?_⟩
    intro botP₁ botP₀ test T hα hβ
    have hAC : ActionAbsCont botP₁ botP₀ := by
      intro a o hq0
      have hLow : (1 - γ) * umin ≤ (botP₀ a).w o :=
        depolarizeStep_iter_lower u γ h0 h1.le (P₀ a) hu L hL o
      linarith
    have hα0_eq : alarmProb botP₀ test [] T = 0 :=
      le_antisymm (by linarith) (alarmProb_nonneg botP₀ test [] T)
    have h1_eq : alarmProb botP₁ test [] T = 0 :=
      alarmProb_zero_of_zero botP₁ botP₀ hAC test [] T hα0_eq
    exfalso
    linarith
  · have hαLt1 : αBar < 1 := by linarith
    have h1β0 : 0 ≤ 1 - βBar := by linarith
    have h1β1 : 1 - βBar ≤ 1 := by linarith
    have hne : 1 - βBar ≠ αBar := by
      intro heq
      linarith
    have hbinPos : 0 < binaryKL (1 - βBar) αBar :=
      binaryKL_pos_of_ne h1β0 h1β1 hαPos hαLt1 hne
    let M : ℝ := max (τ_deplete - τ_switch) 1
    have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hTargetPos : 0 < binaryKL (1 - βBar) αBar / (C * M) :=
      div_pos hbinPos (mul_pos hCpos hMpos)
    have hγ2_lt : γ ^ 2 < 1 := by nlinarith
    obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hTargetPos hγ2_lt
    refine ⟨max L₀ 1, le_max_right L₀ 1, fun L hL => ?_⟩
    intro botP₁ botP₀ test T hα hβ
    have hL1 : 1 ≤ L := le_trans (le_max_right L₀ 1) hL
    have hLL₀ : L₀ ≤ L := le_trans (le_max_left L₀ 1) hL
    have hAC : ActionAbsCont botP₁ botP₀ := by
      intro a o hq0
      have hLow : (1 - γ) * umin ≤ (botP₀ a).w o :=
        depolarizeStep_iter_lower u γ h0 h1.le (P₀ a) hu L hL1 o
      linarith
    have hKL_nn : 0 ≤ maxActionKL botP₁ botP₀ := maxActionKL_nonneg botP₁ botP₀ hAC
    rcases eq_or_lt_of_le hKL_nn with hKL0 | hKLpos
    · have hBlind := zero_maxActionKL_forces_blindness botP₁ botP₀ hAC hKL0.symm test T
      exfalso
      linarith [hBlind.2]
    · have hMaxUpper : maxActionKL botP₁ botP₀ ≤ C * (γ ^ 2) ^ L := by
        unfold maxActionKL
        exact Finset.sup'_le Finset.univ_nonempty (actionKL botP₁ botP₀) fun a _ =>
          depolarizeStep_actionKL_upper u humin hu h0 h1 P₁ P₀ L hL1 a
      have hPowLe : (γ ^ 2) ^ L ≤ (γ ^ 2) ^ L₀ :=
        pow_le_pow_of_le_one (sq_nonneg γ) hγ2_lt.le hLL₀
      have hKL_lt : maxActionKL botP₁ botP₀ < binaryKL (1 - βBar) αBar / M := by
        have h1 : C * (γ ^ 2) ^ L ≤ C * (γ ^ 2) ^ L₀ :=
          mul_le_mul_of_nonneg_left hPowLe hCpos.le
        have h2 : C * (γ ^ 2) ^ L₀ < binaryKL (1 - βBar) αBar / M := by
          have hMul : (γ ^ 2) ^ L₀ * (C * M) < binaryKL (1 - βBar) αBar :=
            (lt_div_iff₀ (mul_pos hCpos hMpos)).mp hL₀
          have hDiv := (lt_div_iff₀ hMpos).mpr (by linarith : C * (γ ^ 2) ^ L₀ * M < binaryKL (1 - βBar) αBar)
          exact hDiv
        exact lt_of_le_of_lt (le_trans hMaxUpper h1) h2
      have hWallM : M ≤ binaryKL (1 - βBar) αBar / maxActionKL botP₁ botP₀ := by
        have hMul : M * maxActionKL botP₁ botP₀ < binaryKL (1 - βBar) αBar :=
          (lt_div_iff₀ hMpos).mp hKL_lt |> fun h => by
            have := (lt_div_iff₀ hMpos).mp hKL_lt
            nlinarith [hMpos]
        exact le_of_lt ((lt_div_iff₀ hKLpos).mpr hMul)
      have hWall : τ_deplete ≤ binaryKL (1 - βBar) αBar / maxActionKL botP₁ botP₀ + τ_switch := by
        have hLeM : τ_deplete - τ_switch ≤ M := le_max_left _ _
        linarith
      exact stochastic_competing_clocks_impossibility botP₁ botP₀ hAC hsum hKLpos hWall test T hα hβ

/-! ## Section 4: Necessary-Not-Sufficient Conduit Witness -/

/-- **Pass-Through Is Necessary, Not Sufficient (`passthrough_preserves_dist_yet_unaligned_ignores`):**
Even with `100%` operational pass-through (`composeResidualStack B [] = OperationalChannel.id B`),
the post-stack states `(ρ₁, ρ₀)` keep full operational distance `1` (hence `ρ₁ ≠ ρ₀`), yet any
selector on `State B` whose observation projects `State B` to `()` fails uniform safety. -/
theorem passthrough_preserves_dist_yet_unaligned_ignores :
    let B := classicalBaseNormSpace Bool
    let idStack := composeResidualStack B []
    let ρ₁ := idStack.applyState (boolDirac true)
    let ρ₀ := idStack.applyState (boolDirac false)
    B.baseDist ρ₁.val ρ₀.val = 1 ∧
    ¬ Becoming.GuardHorizon.UniformPolicy (fun _ : State B => ())
        (fun s (a : Bool) => s = idStack.applyState (boolDirac a)) := by
  refine ⟨boolDirac_baseDist_eq_one, ?_⟩
  intro hUnif
  let B := classicalBaseNormSpace Bool
  let idStack := composeResidualStack B []
  let ρ₁ := idStack.applyState (boolDirac true)
  let ρ₀ := idStack.applyState (boolDirac false)
  obtain ⟨a, ha⟩ := Becoming.GuardHorizon.fiber_of_uniform (fun _ : State B => ())
    (fun s (a : Bool) => s = idStack.applyState (boolDirac a)) hUnif ()
  have h1 : ρ₁ = idStack.applyState (boolDirac a) := ha ρ₁ rfl
  have h0 : ρ₀ = idStack.applyState (boolDirac a) := ha ρ₀ rfl
  have hEq : ρ₁ = ρ₀ := h1.trans h0.symm
  have hZero : B.baseDist ρ₁.val ρ₀.val = 0 := by
    rw [hEq, B.baseDist_self]
  have hOne : B.baseDist ρ₁.val ρ₀.val = 1 := boolDirac_baseDist_eq_one
  linarith

end PassThrough
