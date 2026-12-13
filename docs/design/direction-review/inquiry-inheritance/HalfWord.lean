import «inquiry-inheritance».TwoQuestions

/-!
# One question when a reader can soften the proposed forecast

Keep the three equally likely models, the single sign observation and
the future score of TwoQuestions. Change only the allowed deliveries.
Besides −v, 0 and v, the reader can send −s v and s v. The same fixed
scale s is available on both branches. The fee is for reading once,
in units of expected improvement in signed squared loss.

All scores below are exact. For probability forecasts one would restrict
the outputs to [−1,1]. The quadratic identities also cover larger scales.
-/

namespace HalfWord
open PaidQuestions
noncomputable section

inductive Word
  | old (c : Choice)
  | scaled (positive : Bool)

def forecast (s v : ℝ) : Word → ℝ
  | .old c => code c * v
  | .scaled b => side b * s * v

def gain (s v m : ℝ) (w : Word) :=
  2 * forecast s v w * m - (forecast s v w)^2

def net (s : ℝ) (u : Setting) (v fee : ℝ) (f : Bool → Word) :=
  (∑ y, (∑ h, first u.val y h) *
    gain s v (Worth.answer (first u.val y) (mean v)) (f y)) - fee

theorem oldNet (s : ℝ) (u : Setting) (v fee : ℝ) (f : Bool → Choice) :
    net s u v fee (fun y => .old (f y)) = one u v f - fee := rfl

/-- Even with the wider menu, before asking, zero is optimal. -/
theorem before (s v : ℝ) :
    gain s v (Worth.moment prior.w (mean v)) (.old 1) = 0 ∧
    ∀ w, gain s v (Worth.moment prior.w (mean v)) w ≤ 0 := by
  have hm : Worth.moment prior.w (mean v) = 0 := by
    norm_num [Worth.moment, prior, mean, code, Fin.sum_univ_succ]
  rw [hm]
  constructor
  · simp [gain, forecast, code]
  · intro w
    simp only [gain, mul_zero, zero_sub]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- The posterior mean is ±strength u times v. -/
def strength (u : ℝ) := (32/75) * |u|
def edge (s u : ℝ) := 2 * |s| * strength u - s^2

/-- A nonpositive edge selects zero. With a positive edge, a negative
setting reverses the observed sign for a positive scale. -/
def send (s u : ℝ) (y : Bool) : Word :=
  if 0 < edge s u then .scaled (decide (0 ≤ s * side y * u)) else .old 1

private theorem absSide (y : Bool) : |side y| = 1 := by
  cases y <;> norm_num [side]

private theorem aligned (a : ℝ) : side (decide (0 ≤ a)) * a = |a| := by
  by_cases h : 0 ≤ a
  · simp [side, h, abs_of_nonneg h]
  · simp [side, h, abs_of_neg (lt_of_not_ge h)]

private theorem formula (s u v : ℝ) (y b : Bool) :
    gain s v (Worth.answer (first u y) (mean v)) (.scaled b) =
      ((64/75) * (side b * (s * side y * u)) - s^2) * v^2 := by
  rw [posteriorMean]
  cases b <;> cases y <;> norm_num [gain,forecast,side] <;> ring

/-- Either sign leads to the same best conditional gain. This also
covers zero target, zero query and zero scale. -/
theorem conditional (s : ℝ) (u : Setting) (v : ℝ) (y : Bool) :
    gain s v (Worth.answer (first u.val y) (mean v)) (send s u.val y) =
      max 0 (edge s u.val) * v^2 ∧
    ∀ w, gain s v (Worth.answer (first u.val y) (mean v)) w ≤
      max 0 (edge s u.val) * v^2 := by
  constructor
  · unfold send
    split
    · rename_i positive
      rw [formula, aligned, abs_mul, abs_mul, absSide, max_eq_right positive.le]
      unfold edge strength
      ring
    · rename_i nonpos
      rw [max_eq_left (le_of_not_gt nonpos)]
      simp [gain, forecast, code]
  · intro w
    cases w with
    | old c =>
      change win v (Worth.answer (first u.val y) (mean v)) c ≤ _
      exact (oneBound u v y c).trans
        ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)).trans
          (mul_nonneg (le_max_left ..) (sq_nonneg _)))
    | scaled b =>
      have h : side b * (s * side y * u.val) ≤ |s| * |u.val| := by
        apply le_trans (le_abs_self _)
        simp only [abs_mul,absSide,one_mul,mul_one,le_refl]
      rw [formula]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply le_trans _ (le_max_right 0 _)
      unfold edge strength
      linarith only [h]

theorem optimum (s : ℝ) (u : Setting) (v fee : ℝ) :
    net s u v fee (send s u.val) = max 0 (edge s u.val) * v^2 - fee ∧
    ∀ f, net s u v fee f ≤ max 0 (edge s u.val) * v^2 - fee := by
  constructor
  · rw [net, Fintype.sum_bool, marginal, marginal,
      (conditional s u v true).1, (conditional s u v false).1]
    ring
  · intro f
    rw [net, Fintype.sum_bool, marginal, marginal]
    linarith only [(conditional s u v true).2 (f true),
      (conditional s u v false).2 (f false)]

/-- Price at which asking strictly beats the best action before asking. -/
theorem buyIff (s : ℝ) (u : Setting) (v fee : ℝ) (hf : 0 ≤ fee) :
    (∃ f, 0 < net s u v fee f) ↔ fee < edge s u.val * v^2 := by
  obtain ⟨winner, upper⟩ := optimum s u v fee
  constructor
  · rintro ⟨f, improvement⟩
    have positive := improvement.trans_le (upper f)
    rcases le_total 0 (edge s u.val) with h | h
    · rw [max_eq_right h] at positive
      exact sub_pos.mp positive
    · rw [max_eq_left h, zero_mul] at positive
      exact (hf.not_gt (sub_pos.mp positive)).elim
  · intro h
    refine ⟨send s u.val, ?_⟩
    rw [winner]
    exact sub_pos.mpr (h.trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))

private theorem halfEdge (u : ℝ) :
    edge (1/2) u = (32/75)*|u| - 1/4 := by
  rw [edge, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), strength]
  ring

theorem halfValue (u : Setting) (v fee : ℝ) :
    net (1/2) u v fee (send (1/2) u.val) =
      max 0 ((32/75)*|u.val| - 1/4) * v^2 - fee ∧
    ∀ f, net (1/2) u v fee f ≤ max 0 ((32/75)*|u.val| - 1/4) * v^2 - fee := by
  rw [← halfEdge]
  exact optimum _ _ _ _

theorem halfBuyIff (u : Setting) (v fee : ℝ) (hf : 0 ≤ fee) :
    (∃ f, 0 < net (1/2) u v fee f) ↔ fee < ((32/75)*|u.val| - 1/4) * v^2 := by
  rw [← halfEdge]
  exact buyIff _ _ _ _ hf

theorem freeHalfIff (u : Setting) (v : ℝ) :
    (∃ f, 0 < net (1/2) u v 0 f) ↔ 75/128 < |u.val| ∧ v ≠ 0 := by
  rw [halfBuyIff _ _ _ le_rfl]
  constructor
  · intro h
    have edgePos := pos_of_mul_pos_left h (sq_nonneg _)
    have valuePos := pos_of_mul_pos_right h edgePos.le
    exact ⟨by linarith only [edgePos], sq_pos_iff.mp valuePos⟩
  · rintro ⟨h,ne⟩
    exact mul_pos (by linarith only [h]) (sq_pos_iff.mpr ne)

/-- If the scale can be selected for the given setting, one additional
magnitude is enough to realize the continuous posterior-mean value.
The scale is chosen before seeing the sign. -/
theorem bestScale (u : Setting) (v fee : ℝ) :
    net (strength u.val) u v fee (send (strength u.val) u.val) =
      Worth.value prior (mean u.val) (mean v) - fee ∧
    ∀ s f, net s u v fee f ≤ Worth.value prior (mean u.val) (mean v) - fee := by
  have hs : 0 ≤ strength u.val := mul_nonneg (by norm_num) (abs_nonneg _)
  have equation (s : ℝ) : edge s u.val =
      (strength u.val)^2 - (|s| - strength u.val)^2 := by
    unfold edge
    linarith only [sq_abs s]
  have price : Worth.value prior (mean u.val) (mean v) = (strength u.val)^2 * v^2 := by
    rw [ideal, strength, mul_pow (32/75 : ℝ), sq_abs]
    ring
  rw [price]
  constructor
  · rw [(optimum _ _ _ _).1, equation, abs_of_nonneg hs, sub_self,
      zero_pow (by decide), sub_zero, max_eq_right (sq_nonneg _)]
  · intro s f
    refine ((optimum s u v fee).2 f).trans ?_
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [equation]
    exact max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

end
#print axioms oldNet
#print axioms before
#print axioms conditional
#print axioms optimum
#print axioms buyIff
#print axioms halfValue
#print axioms halfBuyIff
#print axioms freeHalfIff
#print axioms bestScale
end HalfWord
