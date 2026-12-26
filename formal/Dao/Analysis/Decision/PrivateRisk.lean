import Dao.Analysis.Decision.ActionValue

/-!
# How much costly action can a rare private return explain?

**Main theorem.** `feeBound`: under prior event-probability cap `ε` and action cost `c ≤ M`, the actor's expected private information gain is bounded by both `(M - c) * ε` and `(M - c) * c / M`.

The actor assigns messages the prior law `μ` and assigns the exceptional event
conditional probability `p s` at message `s`. Only the prior probability of the
event is capped. Its dependence on the message is unrestricted.

Choosing `true` costs `c` even when the event fails to occur. Choosing `false`
is the zero baseline. The bound concerns the actor's expected private payoff.
Observed frequencies alone do not supply the beliefs or the payoff bound.
-/

namespace Dao.Analysis.Decision.PrivateRisk

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Decision.ActionValue

variable {S : Type*} [Fintype S]

/-- The constraint on the actor's beliefs before receiving the message. -/
def Admissible (μ : FinDist S) (ε : ℝ) (p : S → ℝ) : Prop :=
  (∀ s, p s ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ s, μ.w s * p s) ≤ ε

/-- Weighted net benefit of acting, given conditional expected gross benefit `g`. -/
noncomputable def net (μ : FinDist S) (c : ℝ) (g : S → ℝ) (s : S) : ℝ :=
  μ.w s * (g s - c)

/-- Even if gross benefits fall short of the cap and the rule incurs expected
regret up to `η`, its expected cost cannot exceed the return budget plus `η`. -/
theorem costLeOfRegret (μ : FinDist S) (r : S → Bool)
    {c M ε η : ℝ} {p g : S → ℝ} (hM : 0 ≤ M) (hp : Admissible μ ε p)
    (hg : ∀ s, g s ≤ M * p s)
    (hreg : value 0 (net μ c g) - score 0 (net μ c g) r ≤ η) :
    c * (pushMap r μ).w true ≤ M * ε + η := by
  have htotal : score 0 (net μ c g) r + c * (pushMap r μ).w true ≤
      M * ∑ s, μ.w s * p s := by
    simp only [score, Pi.zero_apply, net, pushMap]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    split
    · calc
        μ.w s * (g s - c) + c * μ.w s = μ.w s * g s := by ring
        _ ≤ μ.w s * (M * p s) := mul_le_mul_of_nonneg_left (hg s) (μ.nonneg s)
        _ = _ := mul_left_comm _ _ _
    · rw [mul_zero, add_zero]
      exact mul_nonneg hM (mul_nonneg (μ.nonneg s) (hp.1 s).1)
  have hv : 0 ≤ value 0 (net μ c g) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  linarith only [hv, hreg, htotal.trans (mul_le_mul_of_nonneg_left hp.2 hM)]

/-- Suppose acting returns exactly `M` in the exceptional event and zero otherwise,
before costs. The expected cost bound is then sufficient as well as necessary.
The witness puts probability `c / M` on the event where the rule acts, making
both choices optimal there. This uses permission to break ties in favor of acting. -/
theorem existsOptimalIff (μ : FinDist S) (r : S → Bool)
    {c M ε : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    (∃ p, Admissible μ ε p ∧
      score 0 (net μ c (fun s => M * p s)) r = value 0 (net μ c (fun s => M * p s))) ↔
      c * (pushMap r μ).w true ≤ M * ε := by
  have hM := hc.trans_le hcM
  constructor
  · rintro ⟨p, hp, hopt⟩
    simpa only [add_zero] using
      costLeOfRegret μ r (c := c) (η := 0) (g := fun s => M * p s) hM.le hp
        (fun _ => le_rfl) (sub_nonpos.mpr hopt.symm.le)
  · intro h
    let p := fun s => if r s then c / M else 0
    have hbreak : M * (c / M) = c := mul_div_cancel₀ c hM.ne'
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · intro s
      unfold p
      split
      · exact ⟨div_nonneg hc.le hM.le, (div_le_one hM).mpr hcM⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · apply (mul_le_mul_iff_right₀ hM).mp
      refine le_trans ?_ h
      simp only [pushMap, p, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mul_left_comm]
      split
      · rw [hbreak, mul_comm]
      · simp
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Pi.zero_apply, net, p]
      split
      · simp [hbreak]
      · have hcost : μ.w s * (0 - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (μ.nonneg s) (sub_nonpos.mpr hc.le)
        rw [mul_zero, max_eq_left hcost]

/-- What is the most a self-interested decision maker could pay *before*
seeing a message, if both actions are also possible without the message?
The message only changes information about the exceptional event. -/
noncomputable def informationGain (μ : FinDist S) (p : S → ℝ) (M c : ℝ) : ℝ :=
  value 0 (net μ c (fun s => M * p s)) -
    max 0 (M * (∑ s, μ.w s * p s) - c)

theorem feeBound (μ : FinDist S) {c M ε : ℝ} {p : S → ℝ}
    (hc : 0 ≤ c) (hcM : c ≤ M) (hp : Admissible μ ε p) :
    informationGain μ p M c ≤ (M-c)*ε ∧
    M * informationGain μ p M c ≤ (M-c)*c := by
  let P := ∑ s, μ.w s * p s
  have h : value 0 (net μ c (fun s => M * p s)) ≤ (M-c)*P := by
    unfold value P
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    change max 0 (μ.w s * (M * p s - c)) ≤ _
    apply max_le
    · exact mul_nonneg (sub_nonneg.mpr hcM) (mul_nonneg (μ.nonneg s) (hp.1 s).1)
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg s)
      linarith only [mul_nonneg hc (sub_nonneg.mpr (hp.1 s).2)]
  have left : informationGain μ p M c ≤ (M-c)*P :=
    (sub_le_self _ (le_max_left _ _)).trans h
  have right : informationGain μ p M c ≤ (M-c)*P - (M*P-c) :=
    sub_le_sub h (le_max_right _ _)
  refine ⟨left.trans (mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr hcM)), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left left hc,
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hcM)]

/-- Sharpness is an envelope, not a claim that any available channel is
perfect. The two messages here disclose the exceptional event exactly. -/
theorem feeAttained {c M ε : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M)
    (hM : 0 < M) (he : 0 ≤ ε) :
    ∃ (μ : FinDist Bool) (p : Bool → ℝ), Admissible μ ε p ∧
      informationGain μ p M c = (M-c) * min ε (c/M) := by
  let z := min ε (c/M)
  have zlo : 0 ≤ z := le_min he (div_nonneg hc hM.le)
  have zhi : z ≤ 1 := (min_le_right _ _).trans ((div_le_one hM).mpr hcM)
  have cap : M*z ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right _ _)
  let μ : FinDist Bool := {
    w := fun b => if b then z else 1-z
    nonneg := by intro b; cases b <;> simp <;> linarith
    sumEqOne := by simp }
  let p := fun b : Bool => if b then (1 : ℝ) else 0
  have mass : (∑ b, μ.w b * p b) = z := by simp [μ, p]
  refine ⟨μ, p, ⟨?_, mass.le.trans (min_le_left _ _)⟩, ?_⟩
  · intro b
    cases b <;> simp [p]
  · rw [informationGain, mass, max_eq_left (sub_nonpos.mpr cap), sub_zero, value,
      Fintype.sum_bool]
    change max 0 (z * (M * 1 - c)) + max 0 ((1-z)*(M * 0 - c)) = (M-c)*z
    rw [mul_one, mul_zero, max_eq_right (mul_nonneg zlo (sub_nonneg.mpr hcM)),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr zhi)
          (sub_nonpos.mpr hc)), add_zero, mul_comm]

end Dao.Analysis.Decision.PrivateRisk
