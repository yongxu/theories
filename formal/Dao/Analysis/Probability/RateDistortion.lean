import Dao.Analysis.Probability.Coding

/-!
# What does compression cost when the reference law is fixed?

**Main theorem.** `rateSplit`: the expected relative entropy rate against an arbitrary reference `r` equals mutual information plus the marginal divergence `klDiv (pushKernel W μ) r`.

The marginal law of the output minimizes the expected relative entropy. A different
reference charges exactly one extra marginal KL. For a fixed reference the optimal
distortion penalty is attained by a Gibbs encoder. Changing the distortion table
changes the question. No asymptotic coding or block-length claim is made here.

The proofs use the finite Donsker–Varadhan identity and require domination only on
source letters with positive mass. Empty output bins are allowed.
-/

namespace Dao.Analysis.Probability.RateDistortion

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding

variable {X Z : Type*} [Fintype X] [Fintype Z]
noncomputable section

/-- Cost relative to a specified output law, in nats per input. Its interpretation
as a rate requires `AbsCont (pushKernel W μ) r`. -/
def rate (μ : FinDist X) (W : FinKernel X Z) (r : FinDist Z) : ℝ :=
  ∑ x, μ.w x * klDiv (W x) r

def distortion (μ : FinDist X) (W : FinKernel X Z) (d : X → Z → ℝ) : ℝ :=
  ∑ x, μ.w x * ∑ z, (W x).w z * d x z

def gibbs (r : FinDist Z) (d : X → Z → ℝ) (β : ℝ) : FinKernel X Z :=
  fun x => tiltedLaw r (fun z => -d x z) β

def potential (μ : FinDist X) (r : FinDist Z) (d : X → Z → ℝ) (β : ℝ) : ℝ :=
  ∑ x, μ.w x * -riskSensitiveValue r (fun z => -d x z) β

theorem supportedRows {μ : FinDist X} {W : FinKernel X Z} {r : FinDist Z}
    (h : AbsCont (pushKernel W μ) r) {x : X} (hx : μ.w x ≠ 0) : AbsCont (W x) r := by
  intro z hz
  have he := weightLeMargSnd (jointOfKernel μ W) x z
  rw [margSndJointOfKernel, h z hz] at he
  exact (mul_eq_zero.mp (le_antisymm he ((jointOfKernel μ W).nonneg _))).resolve_left hx

/-- Exact excess over the optimal value, including rows with zero source mass. -/
theorem gibbsGap (μ : FinDist X) (W : FinKernel X Z) (r : FinDist Z)
    (d : X → Z → ℝ) {β : ℝ} (hβ : 0 < β) (hr : AbsCont (pushKernel W μ) r) :
    distortion μ W d + (1 / β) * rate μ W r - potential μ r d β =
      (1 / β) * ∑ x, μ.w x * klDiv (W x) (gibbs r d β x) := by
  unfold distortion rate potential gibbs
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : μ.w x = 0
  · simp [hx]
  have h := dvIdentity r (W x) (fun z => -d x z) hβ (supportedRows hr hx)
  simp only [dvObjective, mul_neg, Finset.sum_neg_distrib] at h
  linear_combination -μ.w x * h

theorem lowerBound (μ : FinDist X) (W : FinKernel X Z) (r : FinDist Z)
    (d : X → Z → ℝ) {β : ℝ} (hβ : 0 < β) (hr : AbsCont (pushKernel W μ) r) :
    potential μ r d β ≤ distortion μ W d + (1 / β) * rate μ W r := by
  rw [← sub_nonneg, gibbsGap μ W r d hβ hr]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  by_cases hx : μ.w x = 0
  · simp [hx]
  exact mul_nonneg (μ.nonneg x) (klDivNonneg _ _
    (absContTiltedLaw (supportedRows hr hx) (fun z => -d x z) β))

theorem gibbsAttains (μ : FinDist X) (r : FinDist Z) (d : X → Z → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    distortion μ (gibbs r d β) d + (1 / β) * rate μ (gibbs r d β) r =
      potential μ r d β := by
  have h : AbsCont (pushKernel (gibbs r d β) μ) r := by
    intro z hz
    simp [pushKernel, gibbs, tiltedLaw, hz]
  rw [← sub_eq_zero, gibbsGap μ _ r d hβ h]
  simp [klDivSelf]

/-- A fixed reference can overcharge an encoder. This identity is algebraic even for
the total real logarithm. Use `rateOptimalIff` for its information-theoretic meaning. -/
theorem rateSplit (μ : FinDist X) (W : FinKernel X Z) (r : FinDist Z) :
    rate μ W r = mutualInfo (jointOfKernel μ W) + klDiv (pushKernel W μ) r := by
  rw [← rateMatched μ W]
  unfold rate klDiv klDivFinset
  simp only [Finset.mul_sum]
  rw [show (∑ z, (pushKernel W μ).w z *
        (Real.log ((pushKernel W μ).w z) - Real.log (r.w z))) =
      ∑ x, ∑ z, μ.w x * (W x).w z *
        (Real.log ((pushKernel W μ).w z) - Real.log (r.w z)) from by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x z => μ.w x * (W x).w z *
        (Real.log ((pushKernel W μ).w z) - Real.log (r.w z)))]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem rateOptimalIff (μ : FinDist X) (W : FinKernel X Z) (r : FinDist Z)
    (hr : AbsCont (pushKernel W μ) r) :
    mutualInfo (jointOfKernel μ W) ≤ rate μ W r ∧
    (rate μ W r = mutualInfo (jointOfKernel μ W) ↔ pushKernel W μ = r) := by
  rw [rateSplit]
  exact ⟨le_add_of_nonneg_right (klDivNonneg _ _ hr),
    add_eq_left.trans (klDivEqZeroIff _ _ hr)⟩

/-- In particular one may use the actual output law even when some symbols are unused. -/
theorem distortionFloor (μ : FinDist X) (W : FinKernel X Z) (d : X → Z → ℝ)
    {β cap : ℝ} (hβ : 0 < β) (hcap : mutualInfo (jointOfKernel μ W) ≤ cap) :
    potential μ (pushKernel W μ) d β - cap / β ≤ distortion μ W d := by
  have h := lowerBound μ W (pushKernel W μ) d hβ (fun _ h => h)
  rw [rateSplit, klDivSelf, add_zero, one_div_mul_eq_div] at h
  linarith [div_le_div_of_nonneg_right hcap hβ.le]

end

end Dao.Analysis.Probability.RateDistortion
