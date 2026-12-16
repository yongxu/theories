import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What must a turn be worth?

d is the weight of one more round. An inward light is worth 1, an
outward light a, and a light committed to the next marker is spent.
This file constructs the common lottery at equal markers. Its two
outside options and every entry of the lottery are checked against
the actual action and transition functions in RoleGame.
-/

namespace RoleOptions
noncomputable section

structure Terms (d a : ℝ) : Prop where
  time : 0 ≤ d
  finite : d < 1
  cheap : 0 ≤ a
  order : a ≤ 1

def first (d : ℝ) := 1 / (1 - d * d)
def second (d : ℝ) := d * first d
def strip (d a : ℝ) := 1 + d * a
def keep (d a : ℝ) := a / (1 - d)

def Possible (d a : ℝ) := strip d a ≤ second d ∧ keep d a ≤ second d
def Interior (d a : ℝ) := strip d a < second d ∧ keep d a < second d

variable {d a : ℝ}

theorem Terms.den (h : Terms d a) : 0 < 1 - d*d :=
  sub_pos.mpr ((mul_le_of_le_one_left h.time h.finite.le).trans_lt h.finite)

theorem Terms.renew (h : Terms d a) : first d = 1 + d * second d := by
  have e : first d * (1 - d*d) = 1 := div_mul_cancel₀ _ h.den.ne'
  unfold second
  linarith

theorem Terms.total (h : Terms d a) : first d + second d = 1 / (1 - d) := by
  apply (eq_div_iff (sub_pos.mpr h.finite).ne').mpr
  have e := h.renew
  unfold second at *
  linarith

theorem Terms.bounds (h : Terms d a) :
    0 ≤ second d ∧ second d < first d ∧ 1 ≤ first d := by
  have p : 0 < first d := div_pos one_pos h.den
  have w : 0 ≤ second d := mul_nonneg h.time p.le
  exact ⟨w, mul_lt_of_lt_one_left p h.finite, by
    have := mul_nonneg h.time w
    linarith [h.renew]⟩

theorem Terms.keepIff (h : Terms d a) (c : ℝ) :
    keep d a ≤ c ↔ a + d*c ≤ c := by
  rw [keep, div_le_iff₀ (sub_pos.mpr h.finite)]
  constructor <;> intro e <;> linarith

theorem frontier (h : Terms d a) :
    Possible d a ↔ (1+d*a)*(1-d*d) ≤ d ∧ a*(1+d) ≤ d := by
  have s : second d = d / (1-d*d) := by rw [second, first, ← mul_div_assoc, mul_one]
  rw [Possible, h.keepIff, s, le_div_iff₀ h.den]
  have eq : a + d * (d / (1-d*d)) ≤ d / (1-d*d) ↔ a * (1+d) ≤ d := by
    rw [← le_sub_iff_add_le, ← one_sub_mul, ← mul_div_assoc, le_div_iff₀ h.den]
    have pos := sub_pos.mpr h.finite
    rw [show a*(1-d*d) = (1-d)*(a*(1+d)) by ring]
    exact mul_le_mul_iff_right₀ pos
  rw [eq, strip]

/-- At an equal reading both holders sample independently. i goes inward,
t invests the outer end, the remaining mass keeps the outer end. -/
def againstInner (d a c t i : ℝ) :=
  i * strip d a + (1-t-i) * (1+d*c) + t * first d

def againstOuter (d a c t : ℝ) := a + d*c + t*d*(second d-c)
def againstSave (d c t : ℝ) := (1-t) * second d + t*d*c

structure Lottery (d a c t i : ℝ) : Prop where
  paid : 0 ≤ t
  grab : 0 < i
  sum : i ≤ 1-t
  value : 0 ≤ c
  ceiling : c ≤ second d
  invests : againstSave d c t = c
  takes : againstInner d a c t i = c
  canKeep : againstOuter d a c t ≤ c
  supported : i = 1-t ∨ againstOuter d a c t = c

private def fraction (d c : ℝ) := (second d - c) / (second d - d*c)
private def edge (d a c : ℝ) :=
  let t := fraction d c
  max (againstInner d a c t (1-t) - c) (againstOuter d a c t - c)

private theorem denominator (h : Terms d a) (s : Possible d a) {c : ℝ} (hc : c ≤ second d) :
    0 < second d - d*c := by
  have z : 0 < second d := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.time h.cheap)) s.1
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hc h.time).trans_lt
    (mul_lt_of_lt_one_left z h.finite))

private theorem root (h : Terms d a) (s : Possible d a) :
    ∃ c ∈ Set.Icc 0 (second d), edge d a c = 0 := by
  have t : ContinuousOn (fraction d) (Set.Icc 0 (second d)) :=
    (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun _ hc => (denominator h s hc.2).ne'
  have e : ContinuousOn (edge d a) (Set.Icc 0 (second d)) := by
    unfold edge againstInner againstOuter
    dsimp only
    have u : ContinuousOn (fun x => 1 - fraction d x) (Set.Icc 0 (second d)) :=
      continuousOn_const.sub t
    exact (((((u.mul continuousOn_const).add ((u.sub u).mul
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))).add
      (t.mul continuousOn_const)).sub continuousOn_id)).sup
        (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
          ((t.mul continuousOn_const).mul (continuousOn_const.sub continuousOn_id))).sub
          continuousOn_id)
  have z : fraction d 0 = 1 := by
    have nz := (denominator h s h.bounds.1).ne'
    rw [fraction, mul_zero, sub_zero] at *
    exact div_self nz
  have low : 0 ≤ edge d a 0 := by
    refine le_max_of_le_left ?_
    simp only [z,againstInner]
    linarith [h.bounds.2.2]
  have high : edge d a (second d) ≤ 0 := by
    have k := (h.keepIff _).mp s.2
    simp only [edge,fraction,sub_self,zero_div,againstInner,againstOuter,max_le_iff]
    constructor <;> linarith [s.1]
  exact intermediate_value_Icc' h.bounds.1 e ⟨high,low⟩

/-- The upper envelope chooses which of the two non-investments to
equalise. This includes parameters where a two-action mix would fail. -/
theorem lottery (h : Terms d a) (s : Possible d a) :
    ∃ c t i, Lottery d a c t i := by
  obtain ⟨c,⟨lo,hi⟩,e⟩ := root h s
  let t := fraction d c
  have pos := denominator h s hi
  have paid : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) pos.le
  have upper : t ≤ 1 := (div_le_one pos).mpr
    (sub_le_sub_left (mul_le_of_le_one_left lo h.finite.le) _)
  have inv : againstSave d c t = c := by
    have v : t*(second d-d*c) = second d-c := div_mul_cancel₀ _ pos.ne'
    unfold againstSave
    linarith
  change max (againstInner d a c t (1-t)-c) (againstOuter d a c t-c) = 0 at e
  obtain ⟨u,v⟩ := max_le_iff.mp e.le
  have k : c < againstInner d a c t 0 := by
    have x := mul_nonneg paid (mul_nonneg h.time (sub_nonneg.mpr hi))
    have y : 1 + d*c > c := by
      have p := mul_le_mul_of_nonneg_left hi (sub_pos.mpr h.finite).le
      linarith [h.renew,h.bounds.2.1]
    have := congrArg (t * ·) h.renew
    unfold againstInner
    linarith
  have f : ContinuousOn (againstInner d a c t) (Set.Icc 0 (1-t)) :=
    ((continuousOn_id.mul continuousOn_const).add
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).add continuousOn_const
  rcases max_choice (againstInner d a c t (1-t)-c) (againstOuter d a c t-c) with h₁ | h₂
  · have eq := sub_eq_zero.mp (h₁.symm.trans e)
    have positive : 0 < 1-t := (sub_nonneg.mpr upper).lt_of_ne (fun z =>
      (ne_of_gt k) ((congrArg (againstInner d a c t) z).trans eq))
    exact ⟨c,t,1-t,paid,positive,le_rfl,lo,hi,inv,eq,sub_nonpos.mp v,Or.inl rfl⟩
  · obtain ⟨i,⟨low,high⟩,j⟩ :=
      intermediate_value_Icc' (sub_nonneg.mpr upper) f ⟨sub_nonpos.mp u,k.le⟩
    have positive : 0 < i := low.lt_of_ne (fun z =>
      (ne_of_gt k) ((congrArg (againstInner d a c t) z).trans j))
    exact ⟨c,t,i,paid,positive,high,lo,hi,inv,j,sub_nonpos.mp v,
      Or.inr (sub_eq_zero.mp (h₂.symm.trans e))⟩

#print axioms frontier
#print axioms lottery

end
end RoleOptions
