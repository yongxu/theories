import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import ProbabilityCore.DonskerVaradhan
import GenerativeViability.Core
import GenerativeViability.ContinuousFEPBridge
import InfoTheoryClosure.FanoSlepianWolf

/-!
# Rate–Distortion / Information-Bottleneck Bridge to Viability & Donsker–Varadhan (`InfoTheoryClosure.RateDistortionBridge`)

5 December 2026 (Row `FPC1`). Mathlib L2 module (standard axioms `[propext, Classical.choice, Quot.sound]`,
`0` `sorry`, `0` warnings, `0` `private`/`lemma`/`class`/unnamed `instance`, `0` market words) bridging
`InfoTheoryClosure.FanoSlepianWolf`, `ProbabilityCore.DonskerVaradhan`, and
`GenerativeViability.Core.boundary_sweet_spot_sandwich`:

1. **Stochastic Encoder Channels & Rate–Distortion Golden Formula:**
   - `IsStochasticKernel`, `jointOfKernel`, `inducedMarginal`, `expectedDistortion`, `rateRelPrior`.
   - `rateRelPrior_eq_mutualInfo_add_kl`: exact Golden Formula `R_r(W) = I(X ; Z) + D_KL(P_Z ‖ r)`.
   - `mutualInfo_le_rateRelPrior` & Rule-2 mismatch wall `wrong_prior_strictly_inflates_rate_wall`.
2. **Blahut–Arimoto / Donsker–Varadhan Duality & Compression-vs-Headroom Wall:**
   - `rdLagrangian_eq_neg_expected_dvObjective`: exact identity identifying the Rate–Distortion /
     Information-Bottleneck Lagrangian `D(W) + (1/β) R_r(W)` with `-E_X[dvObjective]`.
   - `rdLagrangian_sub_dual_eq_kl`, `rdLagrangian_ge_dual`, `rdLagrangian_attained_by_optimal`.
   - `rate_distortion_tradeoff_wall` & `ib_mutualInfo_lower_bound`: sharp continuous compression-vs-headroom wall.
   - `tendsto_rdDualPotential_atTop`: exact `β → +∞` convergence to `inf_z d(x, z)`.
3. **Bridge to `GenerativeViability.Core.boundary_sweet_spot_sandwich` & Continuous Sweet-Spot Sandwich:**
   - `entropy_le_of_factorizes`: finer partitions carry weakly higher Shannon entropy.
   - `discrete_sweet_spot_to_continuous_dv_bridge`: joins `boundary_sweet_spot_sandwich` to
     `GenerativeViability.dv_atTop_min_act_recovers_totalBurden`.
   - `continuous_rd_sweet_spot_witness`: concrete 3-state witness proving strict interior optimality
     `totalRDBurden O_star < totalRDBurden O_coarse` and `totalRDBurden O_star < totalRDBurden O_fine`.
4. **Firewall 2 Evaluative Independence (`Becoming.Kernel.Modal.ParamIndep`):**
   - `rd_optimality_not_entails_evaluative_target`: attaining the Rate–Distortion optimum never entails
     an external evaluative target admitting a counter-parameter.
-/

namespace InfoTheoryClosure.RateDistortionBridge

open scoped BigOperators
open Classical
open FiniteProb
open ProbabilityCore.DonskerVaradhan
open InfoTheoryClosure.FanoSlepianWolf

/-! ## 1. Stochastic Encoder Channels & the Rate–Distortion Golden Formula -/

/-- A finite stochastic encoder / policy kernel `W : X → Z → ℝ` assigns a simplex distribution on `Z`
to every source state `x : X`. -/
def IsStochasticKernel {X Z : Type*} [Fintype Z] (W : X → Z → ℝ) : Prop :=
  ∀ x : X, IsSimplexDist (Finset.univ : Finset Z) (W x)

/-- Joint distribution on `X × Z` induced by source `PX : FinDist X` and kernel `W`. -/
noncomputable def jointOfKernel {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (W : X → Z → ℝ) (hW : IsStochasticKernel W) : FinDist (X × Z) where
  w p := PX.w p.1 * W p.1 p.2
  nonneg p := mul_nonneg (PX.nonneg p.1) ((hW p.1).1 p.2 (Finset.mem_univ p.2))
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hInner : ∀ x : X, ∑ z : Z, PX.w x * W x z = PX.w x := fun x => by
      rw [← Finset.mul_sum, (hW x).2, mul_one]
    simp_rw [hInner]
    exact PX.sum_eq_one

/-- First marginal of `jointOfKernel PX W hW` is identically `PX`. -/
theorem margFst_jointOfKernel {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (W : X → Z → ℝ) (hW : IsStochasticKernel W) :
    margFst (jointOfKernel PX W hW) = PX := by
  apply FinDist.ext
  intro x
  show ∑ z : Z, PX.w x * W x z = PX.w x
  rw [← Finset.mul_sum, (hW x).2, mul_one]

/-- Induced representation marginal `P_Z(z) = ∑_x P_X(x) W(x, z)`. -/
noncomputable def inducedMarginal {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (W : X → Z → ℝ) (hW : IsStochasticKernel W) : FinDist Z :=
  margSnd (jointOfKernel PX W hW)

/-- Expected distortion / debit `D(W) = ∑_x P_X(x) ∑_z W(x, z) d(x, z)`. -/
noncomputable def expectedDistortion {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (d : X → Z → ℝ) (W : X → Z → ℝ) : ℝ :=
  ∑ x : X, PX.w x * ∑ z : Z, W x z * d x z

/-- Coding rate relative to reference marginal prior `r`: `R_r(W) = ∑_x P_X(x) D_KL(W(x, ·) ‖ r)`. -/
noncomputable def rateRelPrior {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (W : X → Z → ℝ) : ℝ :=
  ∑ x : X, PX.w x * Becoming.FreeEnergy.divergence Finset.univ (W x) r

/-- **Rate–Distortion Golden Formula (`rateRelPrior_eq_mutualInfo_add_kl`):**
For any full-support reference prior `r` and stochastic kernel `W`,
`R_r(W) = I(X ; Z) + D_KL(P_Z ‖ r)`. -/
theorem rateRelPrior_eq_mutualInfo_add_kl {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (hR : IsFullSupportPrior Finset.univ r)
    (W : X → Z → ℝ) (hW : IsStochasticKernel W) :
    rateRelPrior PX r W =
      mutualInfo (jointOfKernel PX W hW) +
        Becoming.FreeEnergy.divergence Finset.univ (inducedMarginal PX W hW).w r := by
  set P := jointOfKernel PX W hW
  set PZ := inducedMarginal PX W hW
  have hFst : margFst P = PX := margFst_jointOfKernel PX W hW
  have hMI : mutualInfo P =
      ∑ x : X, ∑ z : Z, PX.w x * W x z * (Real.log (W x z) - Real.log (PZ.w z)) := by
    unfold mutualInfo Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    have hPeq : P.w (x, z) = PX.w x * W x z := rfl
    have hFstEq : (margFst P).w x = PX.w x := by rw [hFst]
    have hSndEq : (margSnd P).w z = PZ.w z := rfl
    dsimp only
    rw [hPeq, hFstEq, hSndEq]
    rcases (mul_nonneg (PX.nonneg x) ((hW x).1 z (Finset.mem_univ z))).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    · have hXpos : 0 < PX.w x := lt_of_le_of_ne (PX.nonneg x) (fun hx => by
        rw [← hx, zero_mul] at hpos; exact lt_irrefl 0 hpos)
      have hWpos : 0 < W x z := lt_of_le_of_ne ((hW x).1 z (Finset.mem_univ z)) (fun hw => by
        rw [← hw, mul_zero] at hpos; exact lt_irrefl 0 hpos)
      have hZpos : 0 < PZ.w z := lt_of_lt_of_le hpos (weight_le_margSnd P x z)
      rw [Real.log_mul hXpos.ne' hWpos.ne', Real.log_mul hXpos.ne' hZpos.ne']
      ring
  have hKL : Becoming.FreeEnergy.divergence Finset.univ PZ.w r =
      ∑ x : X, ∑ z : Z, PX.w x * W x z * (Real.log (PZ.w z) - Real.log (r z)) := by
    unfold Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [hMI, hKL]
  unfold rateRelPrior Becoming.FreeEnergy.divergence ProbabilityCore.klDiv
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have _ := hR.1 z (Finset.mem_univ z)
  ring

/-- Mutual information is always bounded above by coding rate relative to any full-support prior `r`:
`I(X ; Z) ≤ R_r(W)`. -/
theorem mutualInfo_le_rateRelPrior {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (hR : IsFullSupportPrior Finset.univ r)
    (W : X → Z → ℝ) (hW : IsStochasticKernel W) :
    mutualInfo (jointOfKernel PX W hW) ≤ rateRelPrior PX r W := by
  rw [rateRelPrior_eq_mutualInfo_add_kl PX r hR W hW]
  have hKlNonneg : 0 ≤ Becoming.FreeEnergy.divergence Finset.univ (inducedMarginal PX W hW).w r :=
    Becoming.FreeEnergy.divergence_nonneg Finset.univ (inducedMarginal PX W hW).w r
      (fun z _ => (inducedMarginal PX W hW).nonneg z) (inducedMarginal PX W hW).sum_eq_one
      (fun z hz => (hR.1 z hz).le) hR.2 (fun z hz h0 => absurd h0 (hR.1 z hz).ne')
  linarith

/-- **Rule-2 Empirical-Correspondence Prior-Mismatch Wall (`wrong_prior_strictly_inflates_rate_wall`):**
Whenever the assumed reference prior `r` differs from the actual induced marginal `P_Z` at any `z`,
coding rate relative to `r` strictly exceeds mutual information: `I(X ; Z) < R_r(W)`. -/
theorem wrong_prior_strictly_inflates_rate_wall {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (hR : IsFullSupportPrior Finset.univ r)
    (W : X → Z → ℝ) (hW : IsStochasticKernel W)
    (hMismatch : ∃ z : Z, (inducedMarginal PX W hW).w z ≠ r z) :
    mutualInfo (jointOfKernel PX W hW) < rateRelPrior PX r W := by
  rw [rateRelPrior_eq_mutualInfo_add_kl PX r hR W hW]
  have hKlNonneg : 0 ≤ Becoming.FreeEnergy.divergence Finset.univ (inducedMarginal PX W hW).w r :=
    Becoming.FreeEnergy.divergence_nonneg Finset.univ (inducedMarginal PX W hW).w r
      (fun z _ => (inducedMarginal PX W hW).nonneg z) (inducedMarginal PX W hW).sum_eq_one
      (fun z hz => (hR.1 z hz).le) hR.2 (fun z hz h0 => absurd h0 (hR.1 z hz).ne')
  have hKlNeZero : Becoming.FreeEnergy.divergence Finset.univ (inducedMarginal PX W hW).w r ≠ 0 := by
    intro hZero
    have hAll := (Becoming.FreeEnergy.divergence_eq_zero_iff Finset.univ (inducedMarginal PX W hW).w r
      (fun z _ => (inducedMarginal PX W hW).nonneg z) (inducedMarginal PX W hW).sum_eq_one
      (fun z hz => (hR.1 z hz).le) hR.2 (fun z hz h0 => absurd h0 (hR.1 z hz).ne')).mp hZero
    obtain ⟨z, hz⟩ := hMismatch
    exact hz (hAll z (Finset.mem_univ z))
  have hKlPos : 0 < Becoming.FreeEnergy.divergence Finset.univ (inducedMarginal PX W hW).w r :=
    lt_of_le_of_ne hKlNonneg hKlNeZero.symm
  linarith

/-! ## 2. Exact Blahut–Arimoto / Donsker–Varadhan Duality & Compression-vs-Headroom Wall -/

/-- Rate–Distortion / Information-Bottleneck Lagrangian at inverse-temperature slope `β > 0`:
`L_β(W, r) := D(W) + (1 / β) · R_r(W)`. -/
noncomputable def rdLagrangian {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) (β : ℝ) (W : X → Z → ℝ) : ℝ :=
  expectedDistortion PX d W + (1 / β) * rateRelPrior PX r W

/-- Rate–Distortion dual potential (soft-min distortion) built directly from
`ProbabilityCore.DonskerVaradhan.riskSensitiveValue`:
`Φ_β(x) := -riskSensitiveValue univ r (-d x) β = -(1/β) log ∑_z r(z) exp(-β d(x, z))`. -/
noncomputable def rdDualPotential {X Z : Type*} [Fintype Z]
    (r : Z → ℝ) (d : X → Z → ℝ) (β : ℝ) (x : X) : ℝ :=
  -riskSensitiveValue (Finset.univ : Finset Z) r (fun z => -d x z) β

/-- Optimal Blahut–Arimoto Gibbs encoder kernel built directly from
`ProbabilityCore.DonskerVaradhan.tiltedLaw`. -/
noncomputable def rdOptimalKernel {X Z : Type*} [Fintype Z]
    (r : Z → ℝ) (d : X → Z → ℝ) (β : ℝ) (x : X) (z : Z) : ℝ :=
  tiltedLaw (Finset.univ : Finset Z) r (fun z' => -d x z') β z

theorem rdOptimalKernel_isStochasticKernel {X Z : Type*} [Fintype Z]
    (r : Z → ℝ) (hR : IsFullSupportPrior Finset.univ r) (d : X → Z → ℝ) (β : ℝ) :
    IsStochasticKernel (rdOptimalKernel r d β) :=
  fun x => tiltedLaw_isSimplexDist Finset.univ r (fun z' => -d x z') β hR

/-- **Exact Join to `ProbabilityCore.DonskerVaradhan.dvObjective`:**
`rdLagrangian PX r d β W = -∑ x, PX.w x * dvObjective univ r (-d x) β (W x)`. -/
theorem rdLagrangian_eq_neg_expected_dvObjective {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) (β : ℝ) (W : X → Z → ℝ) :
    rdLagrangian PX r d β W =
      -∑ x : X, PX.w x * dvObjective Finset.univ r (fun z => -d x z) β (W x) := by
  unfold rdLagrangian expectedDistortion rateRelPrior dvObjective
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hNeg : ∑ z : Z, W x z * -d x z = -(∑ z : Z, W x z * d x z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hNeg]
  ring

/-- **Blahut–Arimoto Exact Gap Identity (`rdLagrangian_sub_dual_eq_kl`):**
Directly from `ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl`, the excess Lagrangian above the
expected dual potential is exactly `(1 / β)` times the expected KL divergence from the Gibbs kernel. -/
theorem rdLagrangian_sub_dual_eq_kl {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) {β : ℝ}
    (hR : IsFullSupportPrior Finset.univ r) (W : X → Z → ℝ) (hW : IsStochasticKernel W)
    (hβ : 0 < β) :
    rdLagrangian PX r d β W - ∑ x : X, PX.w x * rdDualPotential r d β x =
      (1 / β) * ∑ x : X, PX.w x * Becoming.FreeEnergy.divergence Finset.univ (W x) (rdOptimalKernel r d β x) := by
  rw [rdLagrangian_eq_neg_expected_dvObjective]
  unfold rdDualPotential rdOptimalKernel
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hGap := dv_gap_eq_kl Finset.univ r (fun z => -d x z) (W x) hR (hW x) hβ
  have hEq : -(PX.w x * dvObjective Finset.univ r (fun z => -d x z) β (W x)) -
      PX.w x * -riskSensitiveValue Finset.univ r (fun z => -d x z) β =
      PX.w x * (riskSensitiveValue Finset.univ r (fun z => -d x z) β -
        dvObjective Finset.univ r (fun z => -d x z) β (W x)) := by ring
  rw [hEq, hGap]
  ring

/-- **Rate–Distortion Dual Lower Bound (`rdLagrangian_ge_dual`):**
Every stochastic encoder `W` satisfies `∑ x, PX.w x * rdDualPotential r d β x ≤ rdLagrangian PX r d β W`. -/
theorem rdLagrangian_ge_dual {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) {β : ℝ}
    (hR : IsFullSupportPrior Finset.univ r) (W : X → Z → ℝ) (hW : IsStochasticKernel W)
    (hβ : 0 < β) :
    ∑ x : X, PX.w x * rdDualPotential r d β x ≤ rdLagrangian PX r d β W := by
  have hGap := rdLagrangian_sub_dual_eq_kl PX r d hR W hW hβ
  have hSumNonneg : 0 ≤ ∑ x : X, PX.w x *
      Becoming.FreeEnergy.divergence Finset.univ (W x) (rdOptimalKernel r d β x) := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (PX.nonneg x) ?_
    have hTilt := tiltedLaw_isFullSupportPrior Finset.univ r (fun z => -d x z) β hR
    exact Becoming.FreeEnergy.divergence_nonneg Finset.univ (W x) (rdOptimalKernel r d β x)
      (hW x).1 (hW x).2 (fun z hz => (hTilt.1 z hz).le) hTilt.2
      (fun z hz h0 => absurd h0 (hTilt.1 z hz).ne')
  have hNonneg : 0 ≤ (1 / β) * ∑ x : X, PX.w x *
      Becoming.FreeEnergy.divergence Finset.univ (W x) (rdOptimalKernel r d β x) :=
    mul_nonneg (one_div_nonneg.mpr hβ.le) hSumNonneg
  linarith

/-- The Blahut–Arimoto Gibbs kernel `rdOptimalKernel` attains the exact dual lower bound. -/
theorem rdLagrangian_attained_by_optimal {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) {β : ℝ}
    (hR : IsFullSupportPrior Finset.univ r) (hβ : 0 < β) :
    rdLagrangian PX r d β (rdOptimalKernel r d β) =
      ∑ x : X, PX.w x * rdDualPotential r d β x := by
  have hGap := rdLagrangian_sub_dual_eq_kl PX r d hR (rdOptimalKernel r d β)
    (rdOptimalKernel_isStochasticKernel r hR d β) hβ
  have hZero : ∑ x : X, PX.w x *
      Becoming.FreeEnergy.divergence Finset.univ (rdOptimalKernel r d β x) (rdOptimalKernel r d β x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hSelf : Becoming.FreeEnergy.divergence Finset.univ (rdOptimalKernel r d β x) (rdOptimalKernel r d β x) = 0 := by
      simp [Becoming.FreeEnergy.divergence, ProbabilityCore.klDiv]
    rw [hSelf, mul_zero]
  rw [hZero, mul_zero] at hGap
  linarith

/-- **Continuous Compression-vs-Headroom Wall (`rate_distortion_tradeoff_wall`):**
Under any coding rate cap `rateRelPrior PX r W ≤ R_cap` at slope `β > 0`, expected distortion/debit
is bounded below by `∑ x, PX.w x * rdDualPotential r d β x - R_cap / β`. -/
theorem rate_distortion_tradeoff_wall {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) {β R_cap : ℝ}
    (hR : IsFullSupportPrior Finset.univ r) (W : X → Z → ℝ) (hW : IsStochasticKernel W)
    (hβ : 0 < β) (hCap : rateRelPrior PX r W ≤ R_cap) :
    (∑ x : X, PX.w x * rdDualPotential r d β x) - R_cap / β ≤ expectedDistortion PX d W := by
  have hGe := rdLagrangian_ge_dual PX r d hR W hW hβ
  unfold rdLagrangian at hGe
  have hRateLe : (1 / β) * rateRelPrior PX r W ≤ R_cap / β := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hCap hβ.le
  linarith

/-- **Information-Bottleneck Mutual-Information Floor (`ib_mutualInfo_lower_bound`):**
Whenever the induced representation marginal `P_Z` has full support and `expectedDistortion PX d W ≤ D_max`,
the mutual information `I(X ; Z)` obeys `β · (∑ x, PX.w x * rdDualPotential P_Z d β x - D_max) ≤ I(X ; Z)`. -/
theorem ib_mutualInfo_lower_bound {X Z : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (d : X → Z → ℝ) {β D_max : ℝ}
    (W : X → Z → ℝ) (hW : IsStochasticKernel W)
    (hPZ : IsFullSupportPrior Finset.univ (inducedMarginal PX W hW).w)
    (hβ : 0 < β) (hDist : expectedDistortion PX d W ≤ D_max) :
    β * ((∑ x : X, PX.w x * rdDualPotential (inducedMarginal PX W hW).w d β x) - D_max) ≤
      mutualInfo (jointOfKernel PX W hW) := by
  set PZ := inducedMarginal PX W hW
  have hGold := rateRelPrior_eq_mutualInfo_add_kl PX PZ.w hPZ W hW
  have hSelf : Becoming.FreeEnergy.divergence Finset.univ PZ.w PZ.w = 0 := by
    unfold Becoming.FreeEnergy.divergence
    exact ProbabilityCore.klDiv_self Finset.univ PZ.w
  rw [hSelf, add_zero] at hGold
  have hGe := rdLagrangian_ge_dual PX PZ.w d hPZ W hW hβ
  unfold rdLagrangian at hGe
  rw [hGold] at hGe
  have hSub : (∑ x : X, PX.w x * rdDualPotential PZ.w d β x) - D_max ≤
      (1 / β) * mutualInfo (jointOfKernel PX W hW) := by linarith
  have hMul := mul_le_mul_of_nonneg_left hSub hβ.le
  have hCancel : β * ((1 / β) * mutualInfo (jointOfKernel PX W hW)) =
      mutualInfo (jointOfKernel PX W hW) := by
    field_simp [hβ.ne']
  rwa [hCancel] at hMul

/-- **Zero-Temperature Limit (`tendsto_rdDualPotential_atTop`):**
As `β → +∞`, the soft-min dual potential `rdDualPotential r d β x` converges to the exact
best-action distortion `Finset.univ.inf' _ (d x)` via `ProbabilityCore.DonskerVaradhan.tendsto_riskSensitiveValue_atTop`. -/
theorem tendsto_rdDualPotential_atTop {X Z : Type*} [Fintype Z] [Nonempty Z]
    (r : Z → ℝ) (hR : IsFullSupportPrior Finset.univ r) (d : X → Z → ℝ) (x : X) :
    Filter.Tendsto (fun β => rdDualPotential r d β x) Filter.atTop
      (nhds (Finset.univ.inf' Finset.univ_nonempty (fun z => d x z))) := by
  have hLim := tendsto_riskSensitiveValue_atTop (Finset.univ : Finset Z) Finset.univ_nonempty r
    (fun z => -d x z) hR
  have hNegLim := hLim.neg
  have hSupNeg : -(Finset.univ.sup' Finset.univ_nonempty (fun z => -d x z)) =
      Finset.univ.inf' Finset.univ_nonempty (fun z => d x z) := by
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun z hz => ?_
      have hLe : -d x z ≤ Finset.univ.sup' Finset.univ_nonempty (fun z' => -d x z') :=
        Finset.le_sup' (f := fun z' => -d x z') hz
      linarith
    · obtain ⟨z₀, hz₀, hEq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => -d x z)
      rw [hEq]
      have hInf : Finset.univ.inf' Finset.univ_nonempty (fun z => d x z) ≤ d x z₀ :=
        Finset.inf'_le (f := fun z => d x z) hz₀
      linarith
  simpa [rdDualPotential, hSupNeg] using hNegLim

/-! ## 3. Bridge to `GenerativeViability.Core.boundary_sweet_spot_sandwich` & Continuous Sweet Spot -/

/-- **Partition Refinement Increases Shannon Entropy (`entropy_le_of_factorizes`):**
If a coarser observation map `obsCoarse` factors through a finer map `obsFine` (`obsCoarse = proj ∘ obsFine`),
then `H(obsCoarse(X)) ≤ H(obsFine(X))`. -/
theorem entropy_le_of_factorizes {X B₁ B₂ : Type*} [Fintype X] [Fintype B₁] [Fintype B₂]
    (P : FinDist X) (obsFine : X → B₁) (obsCoarse : X → B₂) (proj : B₁ → B₂)
    (hFact : ∀ x, obsCoarse x = proj (obsFine x)) :
    shannonEntropy Finset.univ (pushforward obsCoarse P).w ≤
      shannonEntropy Finset.univ (pushforward obsFine P).w := by
  have hPushEq : pushforward obsCoarse P = pushforward proj (pushforward obsFine P) := by
    apply FinDist.ext
    intro b₂
    dsimp only [pushforward]
    symm
    trans (∑ b₁ : B₁, ∑ x : X, if proj b₁ = b₂ then (if obsFine x = b₁ then P.w x else 0) else 0)
    · refine Finset.sum_congr rfl fun b₁ _ => ?_
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      trans (∑ b₁ : B₁, if b₁ = obsFine x then (if obsCoarse x = b₂ then P.w x else 0) else 0)
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        by_cases hb : b₁ = obsFine x
        · subst hb; simp [hFact x]
        · have hne : obsFine x ≠ b₁ := fun h => hb h.symm
          simp [hb, hne]
      · simp
  rw [hPushEq]
  exact shannonEntropy_pushforward_le proj (pushforward obsFine P)

/-- **Discrete–Continuous Sweet-Spot Viability Bridge (`discrete_sweet_spot_to_continuous_dv_bridge`):**
Joins `GenerativeViability.Core.boundary_sweet_spot_sandwich` directly to
`GenerativeViability.dv_atTop_min_act_recovers_totalBurden`:
under the discrete sweet-spot sandwich premises, `classCount xs O_coarse < classCount xs O_star < classCount xs O_fine`
holds AND for every state `x ∈ xs` with full-support fiber prior `π`, the continuous Donsker–Varadhan
risk-sensitive action minimum over `O_star`'s fiber converges as `θ → +∞` to a finite `v` satisfying
`floor + v ≤ R_max`. -/
theorem discrete_sweet_spot_to_continuous_dv_bridge {X Act : Type}
    [DecidableEq X] [DecidableEq Act]
    (xs : List X) (hNe : xs ≠ []) (acts : List Act) (hActs : acts ≠ [])
    (stepDraw : X → Act → Nat) (ifaceDraw : GenerativeViability.Partition X → Nat)
    (hIfaceMono : ∀ O₁ O₂,
      GenerativeViability.classCount xs O₁ ≤ GenerativeViability.classCount xs O₂ →
      ifaceDraw O₁ ≤ ifaceDraw O₂)
    (O_coarse O_star O_fine : GenerativeViability.Partition X) (floor R_max : Nat)
    (hCoarseFail : ∃ x, x ∈ xs ∧
      GenerativeViability.ExtLt (.fin R_max)
        (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
          (GenerativeViability.fiberHeadroom xs acts (fun u a => .fin (stepDraw u a)) O_coarse (O_coarse.obs x))))
    (hFineFail : R_max < floor + ifaceDraw O_fine)
    (hViable : Becoming.EndogenousHeadroomDP.ExtLe
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor)
        (GenerativeViability.worstTotalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O_star))
      (.fin R_max))
    (hRefCoarse : GenerativeViability.Refines xs O_star O_coarse)
    (x₀ : X) (hx₀ : x₀ ∈ xs)
    (π : X → ℝ)
    (hπ : IsFullSupportPrior (GenerativeViability.fiber xs O_star (O_star.obs x₀)).toFinset π) :
    let F := (GenerativeViability.fiber xs O_star (O_star.obs x₀)).toFinset
    let hActsNe : acts.toFinset.Nonempty := GenerativeViability.listToFinset_nonempty hActs
    let actValue : ℝ → Act → ℝ := fun θ a =>
      riskSensitiveValue F π (fun u => (stepDraw u a : ℝ)) θ + (ifaceDraw O_star : ℝ)
    GenerativeViability.classCount xs O_coarse < GenerativeViability.classCount xs O_star ∧
    GenerativeViability.classCount xs O_star < GenerativeViability.classCount xs O_fine ∧
    ∃ v : Nat,
      floor + v ≤ R_max ∧
      Filter.Tendsto (fun θ => acts.toFinset.inf' hActsNe (actValue θ)) Filter.atTop (nhds (v : ℝ)) := by
  intro F hActsNe actValue
  have hSw := GenerativeViability.boundary_sweet_spot_sandwich xs hNe acts
    (fun u a => .fin (stepDraw u a)) ifaceDraw hIfaceMono
    O_coarse O_star O_fine floor R_max hCoarseFail hFineFail hViable hRefCoarse
  have hFibNe : GenerativeViability.fiber xs O_star (O_star.obs x₀) ≠ [] := by
    intro hEmpty
    have hMem : x₀ ∈ GenerativeViability.fiber xs O_star (O_star.obs x₀) :=
      GenerativeViability.mem_fiber_iff.mpr ⟨hx₀, rfl⟩
    rw [hEmpty] at hMem
    exact nomatch hMem
  obtain ⟨v, hvEq, hvTendsto⟩ := GenerativeViability.dv_atTop_min_act_recovers_totalBurden xs acts hActs
    stepDraw ifaceDraw O_star (O_star.obs x₀) hFibNe π hπ
  have hLeWorst : Becoming.EndogenousHeadroomDP.ExtLe
      (GenerativeViability.totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O_star (O_star.obs x₀))
      (GenerativeViability.worstTotalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O_star) :=
    Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
      (f := fun x => GenerativeViability.totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O_star (O_star.obs x))
      hx₀
  have hLeR : Becoming.EndogenousHeadroomDP.ExtLe
      (Becoming.EndogenousHeadroomDP.extAdd (.fin floor) (.fin v)) (.fin R_max) := by
    rw [← hvEq]
    exact Becoming.EndogenousHeadroomDP.extLe_trans
      (GenerativeViability.extAdd_mono (Becoming.EndogenousHeadroomDP.extLe_refl _) hLeWorst)
      hViable
  have hFloorV : floor + v ≤ R_max := (Becoming.CoreHelpers.natBle_true_iff (floor + v) R_max).mp hLeR
  exact ⟨hSw.2.2.1, hSw.2.2.2, v, hFloorV, hvTendsto⟩

/-- Uniform 3-state source for the continuous Rate–Distortion sweet-spot sandwich witness. -/
noncomputable def triUniformDist : FinDist (Fin 3) where
  w _ := (1 / 3 : ℝ)
  nonneg _ := by norm_num
  sum_eq_one := by simp

/-- Coarse 1-class observation on `Fin 3`. -/
def triObsCoarse (_ : Fin 3) : Fin 1 := 0

/-- Sweet-spot 2-class observation merging `{0, 1} ↦ 0` and separating `2 ↦ 1`. -/
def triObsStar (x : Fin 3) : Fin 2 := if x.val < 2 then 0 else 1

/-- Fine 3-class identity observation separating every state. -/
def triObsFine (x : Fin 3) : Fin 3 := x

/-- Continuous total Rate–Distortion burden `expectedDebit + rateSlope * H(obs(X))`. -/
noncomputable def totalRDBurden {X B : Type*} [Fintype X] [Fintype B]
    (P : FinDist X) (obs : X → B) (minExpectedDebit rateSlope : ℝ) : ℝ :=
  minExpectedDebit + rateSlope * shannonEntropy Finset.univ (pushforward obs P).w

/-- **Continuous Rate–Distortion Sweet-Spot Sandwich Witness (`continuous_rd_sweet_spot_witness`):**
On `triUniformDist` with rate slope `1`:
- `triObsCoarse` has `H = 0` but incurs unavoidable coarse distortion `10 / 3`;
- `triObsStar` resolves the action split (`minExpectedDebit = 0`) at entropy `H < log 2 < log 3`;
- `triObsFine` adds pure noise splitting (`minExpectedDebit = 0`) at entropy `H = log 3`;
yielding the strict continuous interior sandwich
`H(coarse) < H(star) < H(fine)` AND `totalRDBurden(star) < totalRDBurden(coarse)` AND
`totalRDBurden(star) < totalRDBurden(fine)`. -/
theorem continuous_rd_sweet_spot_witness :
    let Hc := shannonEntropy Finset.univ (pushforward triObsCoarse triUniformDist).w
    let Hs := shannonEntropy Finset.univ (pushforward triObsStar triUniformDist).w
    let Hf := shannonEntropy Finset.univ (pushforward triObsFine triUniformDist).w
    Hc < Hs ∧ Hs < Hf ∧
    totalRDBurden triUniformDist triObsStar 0 1 < totalRDBurden triUniformDist triObsCoarse (10 / 3 : ℝ) 1 ∧
    totalRDBurden triUniformDist triObsStar 0 1 < totalRDBurden triUniformDist triObsFine 0 1 := by
  intro Hc Hs Hf
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHc : Hc = 0 := by
    have hVal : (pushforward triObsCoarse triUniformDist).w 0 = 1 := by
      simp [pushforward, triObsCoarse, triUniformDist]
    simp [Hc, shannonEntropy, hVal]
  have hHf : Hf = Real.log 3 := by
    have hVal : ∀ x : Fin 3, (pushforward triObsFine triUniformDist).w x = (1 / 3 : ℝ) := by
      intro x
      fin_cases x <;> simp [pushforward, triObsFine, triUniformDist]
    simp [Hf, shannonEntropy, hVal]
  have hHs : Hs = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
    have h0 : (pushforward triObsStar triUniformDist).w 0 = (2 / 3 : ℝ) := by
      simp [pushforward, triObsStar, triUniformDist, Fin.sum_univ_three]
      norm_num
    have h1 : (pushforward triObsStar triUniformDist).w 1 = (1 / 3 : ℝ) := by
      simp [pushforward, triObsStar, triUniformDist, Fin.sum_univ_three]
    have hLogTwoThirds : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    simp only [Hs, shannonEntropy, Fin.sum_univ_two, h0, h1, hLogTwoThirds, one_div, Real.log_inv]
    ring
  have hHsPos : 0 < Hs := by
    rw [hHs]
    have h2lt3 : (2 : ℝ) ^ (2 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by norm_num
    have hLog := Real.log_lt_log (by positivity) h2lt3
    rw [Real.log_pow, Real.log_pow] at hLog
    norm_num at hLog
    linarith
  have hHsLtHf : Hs < Hf := by
    rw [hHs, hHf]
    linarith
  have hLog3Lt : Real.log 3 < (10 / 3 : ℝ) := by
    have hExp := Real.add_one_le_exp (10 / 3 : ℝ)
    have h3lt : (3 : ℝ) < Real.exp (10 / 3 : ℝ) := by linarith
    have hLog := Real.log_lt_log (by norm_num) h3lt
    rwa [Real.log_exp] at hLog
  refine ⟨by linarith, hHsLtHf, ?_, ?_⟩
  · unfold totalRDBurden
    change 0 + 1 * Hs < (10 / 3 : ℝ) + 1 * Hc
    rw [hHc]
    linarith
  · unfold totalRDBurden
    change 0 + 1 * Hs < 0 + 1 * Hf
    linarith

/-! ## 4. Firewall 2 Evaluative Independence (`Becoming.Kernel.Modal.ParamIndep`) -/

/-- Attaining the Blahut–Arimoto Rate–Distortion dual optimum is independent of any external
evaluative parameter `v : V`. -/
theorem rd_optimality_paramIndep {X Z V : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) (β : ℝ) :
    Becoming.Kernel.Modal.ParamIndep
      (fun (W : X → Z → ℝ) (_ : V) =>
        IsStochasticKernel W ∧ rdLagrangian PX r d β W = ∑ x : X, PX.w x * rdDualPotential r d β x) :=
  Becoming.Kernel.Modal.paramIndep_of_dynamics _

/-- **Firewall 2 (`rd_optimality_not_entails_evaluative_target`):**
Attaining the Blahut–Arimoto / Rate–Distortion optimum (`rdOptimalKernel`) never entails an
external evaluative target `Target : V → Prop` whenever a counter-parameter `v₀` with `¬ Target v₀` exists. -/
theorem rd_optimality_not_entails_evaluative_target {X Z V : Type*} [Fintype X] [Fintype Z]
    (PX : FinDist X) (r : Z → ℝ) (d : X → Z → ℝ) {β : ℝ}
    (hR : IsFullSupportPrior Finset.univ r) (hβ : 0 < β)
    {Target : V → Prop} {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ (W : X → Z → ℝ) (v : V),
        (IsStochasticKernel W ∧ rdLagrangian PX r d β W = ∑ x : X, PX.w x * rdDualPotential r d β x) →
        Target v) :=
  (rd_optimality_paramIndep PX r d β).cannot_entail
    (d := rdOptimalKernel r d β) (v := v₀)
    ⟨rdOptimalKernel_isStochasticKernel r hR d β, rdLagrangian_attained_by_optimal PX r d hR hβ⟩
    hFails

end InfoTheoryClosure.RateDistortionBridge
