import MeterAngle

/-!
# Which unknown future question justifies changing the next probe?

Normalize both advantages by the same positive factor (1-2q)/8.
One normalized term falls with q, the other rises. Their ratio
determines the entire comparison for nontrivial question mixtures.
-/

namespace QuestionThreshold

open NoisyTrials CarrierFrame ComparisonOptimum MeterAngle
open StrategyFrontier StoredFrontier
noncomputable section

def top (x : ℝ) := 3 - 2/(1+x)^2
def bottom (x : ℝ) := radius x/(1+x)
def loss (x : ℝ) := 2 - top x / bottom x
def extra (q : ℝ) := Real.sqrt (8+(t q)^2) - 2 - t q
def crossing (q x : ℝ) := extra q / (extra q + 2*loss x)

variable {x y q v w : ℝ}

private theorem between (h : x ∈ Set.Icc (0:ℝ) (1/3)) :
    1 ≤ (1+x)^2 ∧ (1+x)^2 ≤ 16/9 := by
  have l := h.1
  exact ⟨one_le_pow₀ (by linarith),
    by nlinarith only [l,h.2,mul_nonneg l (sub_nonneg.mpr h.2)]⟩

theorem pos (h : x ∈ Set.Icc (0:ℝ) (1/3)) : 0 < top x ∧ top x < 2 := by
  have p : 0 < (1+x)^2 := lt_of_lt_of_le zero_lt_one (between h).1
  unfold top
  have a : 2/(1+x)^2 < 3 := (div_lt_iff₀ p).mpr (by linarith only [(between h).1])
  have b : 1 < 2/(1+x)^2 := (lt_div_iff₀ p).mpr (by linarith only [(between h).2])
  constructor <;> linarith only [a,b]

theorem grows (a : x ∈ Set.Icc (0:ℝ) (1/3)) (b : y ∈ Set.Icc (0:ℝ) (1/3))
    (l : x < y) : y-x < top y - top x := by
  have p := between a
  have r := between b
  have k : (1+x)^2 * (1+y)^2 ≤ 16/9 * (16/9) :=
    mul_le_mul p.2 r.2 (sq_nonneg _) (by norm_num)
  have ix : 0 < 1+x := by linarith [a.1]
  have iy : 0 < 1+y := by linarith [b.1]
  have m : (1+x)^2 * (1+y)^2 < 2*(2+x+y) := by linarith only [k,a.1,b.1]
  have v := mul_lt_mul_of_pos_left m (sub_pos.mpr l)
  unfold top
  field_simp
  linarith only [v]

theorem bottomEq (h : 0 ≤ x) : (bottom x)^2 = 1+2*x^3/(1+x)^2 := by
  unfold bottom
  rw [div_pow,radiusSq h]
  field_simp

theorem base (h : 0 ≤ x) : 1 ≤ bottom x := by
  unfold bottom
  rw [le_div_iff₀ (by positivity),one_mul]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))

theorem slower (a : x ∈ Set.Icc (0:ℝ) (1/3)) (b : y ∈ Set.Icc (0:ℝ) (1/3))
    (l : x < y) : 3*(bottom y - bottom x) ≤ y-x := by
  have bound : y^2+y*x+x^2 ≤ 1/3 := by
    have step := mul_le_mul b.2 a.2 a.1 (by norm_num)
    nlinarith only [step,mul_le_mul b.2 b.2 b.1 (by norm_num),
      mul_le_mul a.2 a.2 a.1 (by norm_num)]
  have y0 := b.1
  have x0 := a.1
  have m : 2*y^3/(1+y)^2 ≤ 2*y^3/(1+x)^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have f := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr l.le)
  have sq : (bottom y)^2 - (bottom x)^2 ≤ 2*(y-x)/3 := by
    rw [bottomEq x0,bottomEq y0]
    have d : 2*y^3/(1+x)^2-2*x^3/(1+x)^2 ≤ 2*(y-x)/3 := by
      rw [← sub_div,div_le_iff₀ (by positivity)]
      linarith only [f,mul_le_mul_of_nonneg_left (between a).1 (sub_nonneg.mpr l.le)]
    linarith only [m,d]
  have t : 2 ≤ bottom y+bottom x := by linarith only [base x0,base y0]
  apply le_of_mul_le_mul_right _ (show 0 < bottom y + bottom x by linarith)
  linarith only [sq,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr l.le)]

theorem lossPos (a : x ∈ Set.Icc (0:ℝ) (1/3)) : 0 < loss x := by
  have p := base a.1
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < bottom x)).mpr
    (by linarith only [p,(pos a).2]))

theorem lossFalls (a : x ∈ Set.Icc (0:ℝ) (1/3)) (b : y ∈ Set.Icc (0:ℝ) (1/3))
    (l : x < y) : loss y < loss x := by
  have p := base a.1
  have r := base b.1
  unfold loss
  rw [sub_lt_sub_iff_left,div_lt_div_iff₀ (by linarith : 0 < bottom x)
    (by linarith : 0 < bottom y)]
  have upper := mul_le_mul_of_nonneg_left (slower a b l) (pos a).1.le
  have small := mul_lt_mul_of_pos_right (pos a).2 (sub_pos.mpr l)
  have lower := mul_lt_mul_of_pos_right (grows a b l) (show 0 < bottom x by linarith)
  linarith only [upper,small,lower,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr l.le),l]

private theorem conjugate (q : ℝ) :
    extra q * (Real.sqrt (8+(t q)^2)+2+t q) = 8*q := by
  unfold extra t
  linear_combination Real.sq_sqrt (show 0 ≤ 8+(1-2*q)^2 by positivity)

private theorem denom (h : Rate q) : 0 < Real.sqrt (8+(t q)^2)+2+t q := by
  have k : 0 ≤ t q := by unfold t; linarith [h.2]
  positivity

theorem extraPos (h : Rate q) (k : 0 < q) : 0 < extra q := by
  apply pos_of_mul_pos_left _ (denom h).le
  rw [conjugate]
  positivity

theorem extraGrows (h : Rate q) (i : Rate v) (l : q < v) :
    extra q < extra v := by
  have u : 0 ≤ t v := by unfold t; linarith [i.2]
  have m : t v < t q := by unfold t; linarith
  have n := Real.sqrt_le_sqrt
    (add_le_add_right (pow_le_pow_left₀ u m.le 2) (8:ℝ))
  have p := extraPos i (h.1.trans_lt l)
  have k : Real.sqrt (8+(t v)^2)+2+t v ≤ Real.sqrt (8+(t q)^2)+2+t q := by
    linarith only [n,m]
  apply lt_of_mul_lt_mul_right _ (denom h).le
  linarith only [mul_le_mul_of_nonneg_left k p.le,conjugate q,conjugate v,l]

theorem inside (h : Rate q) (l : 0 < q) (p : param q x) :
    0 < crossing q x ∧ crossing q x < 1 := by
  have e := extraPos h l
  have d := lossPos p.1
  unfold crossing
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem rising (h : Rate q) (i : Rate v) (a : param q x) (b : param v y)
    (l : q < v) : crossing q x < crossing v y := by
  have p := lossPos a.1
  have r := lossPos b.1
  have f := extraPos i (h.1.trans_lt l)
  have k : 0 ≤ extra q := by
    apply nonneg_of_mul_nonneg_left _ (denom h)
    rw [conjugate]
    exact mul_nonneg (by norm_num) h.1
  unfold crossing
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (lossFalls a.1 b.1 (ordered h a b l)) f,
    mul_lt_mul_of_pos_right (extraGrows h i l) r]

theorem namePrice (h : Rate q) (p : param q x) :
    (1-q)^2 - bestName (s q) (d q) = t q * loss x / 4 := by
  have i : 0 < 1+x := by linarith [p.1.1]
  have b := rad p.1.1
  have k : 2 + t q - peak x = loss x := by
    unfold peak loss top bottom
    field_simp
    linear_combination (1+x)*p.2
  rw [MeterAngle.exact h p,← k]
  unfold value t
  ring

theorem comparisonPrice (h : Rate q) :
    height (d q) - TwoQuestions.middle q = t q * extra q / 8 := by
  have n : 0 ≤ t q := by unfold t; linarith [h.2]
  have sq : Real.sqrt ((d q)^4+4*(d q)^2) = t q * Real.sqrt (8+(t q)^2)/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [show (d q)^4 = ((d q)^2)^2 by ring,dSquare,div_pow,div_pow,mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  unfold height gain
  rw [sq,dSquare]
  unfold TwoQuestions.middle TwoQuestions.direct TwoQuestions.parity extra t
  ring

theorem scoreGap (h : Rate q) (l : 0 < q) (p : param q x) (w : ℝ) :
    joint q w - bestFixed q w =
    min ((1-w)*q*t q/2) ((t q/8)*(extra q + 2*loss x)*(w-crossing q x)) := by
  have first : joint q w - StoredFrontier.full q w = (1-w)*q*t q/2 := by
    unfold joint StoredFrontier.full TwoQuestions.middle TwoQuestions.direct TwoQuestions.parity t
    ring
  have second : joint q w - partialValue q w =
      (t q/8)*(extra q + 2*loss x)*(w-crossing q x) := by
    have nz : 0 < extra q + 2*loss x := by
      have f := extraPos h l
      have g := lossPos p.1
      positivity
    have flip : (extra q+2*loss x)*crossing q x = extra q :=
      mul_div_cancel₀ _ nz.ne'
    unfold joint partialValue
    linear_combination w*namePrice h p - (1-w)*comparisonPrice h + (t q/8)*flip
  rw [← first,← second]
  unfold bestFixed
  rcases le_total (StoredFrontier.full q w) (partialValue q w) with le|le
  · rw [max_eq_right le,min_eq_right (by linarith)]
  · rw [max_eq_left le,min_eq_left (by linarith)]

theorem order (l : 0 < q) (r : q < 1/2) (p : param q x) (u : w < 1) :
    (joint q w < bestFixed q w ↔ w < crossing q x) ∧
    (joint q w = bestFixed q w ↔ w = crossing q x) ∧
    (bestFixed q w < joint q w ↔ crossing q x < w) := by
  have k : 0 < t q := by unfold t; linarith
  have v : 0 < 1-w := by linarith
  have a : 0 < (1-w)*q*t q/2 := by positivity
  have b : 0 < (t q/8)*(extra q+2*loss x) := by
    have f := extraPos ⟨l.le,r.le⟩ l
    have g := lossPos p.1
    positivity
  have e := scoreGap ⟨l.le,r.le⟩ l p w
  rcases lt_trichotomy w (crossing q x) with lt|eq|gt
  · have d := mul_neg_of_pos_of_neg b (sub_neg.mpr lt)
    rw [min_eq_right (d.trans a).le] at e
    have h : joint q w < bestFixed q w := sub_neg.mp (e.trans_lt d)
    simp [h,h.ne,h.not_gt,lt,lt.ne,lt.not_gt]
  · have h : joint q w = bestFixed q w := by
      rw [eq,sub_self,mul_zero,min_eq_right (eq ▸ a.le)] at e
      exact sub_eq_zero.mp (eq.symm ▸ e)
    rw [h,eq]
    simp
  · have d := lt_min a (mul_pos b (sub_pos.mpr gt))
    have h : bestFixed q w < joint q w := sub_pos.mp (d.trans_eq e.symm)
    simp [h,h.ne',h.not_gt,gt,gt.ne',gt.not_gt]

#print axioms lossFalls
#print axioms rising
#print axioms scoreGap
#print axioms order

end
end QuestionThreshold
