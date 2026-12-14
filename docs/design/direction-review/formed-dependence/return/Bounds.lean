import Balanced
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

namespace Return
open Filter Topology

variable {x : ℝ}

theorem ceiling (h : x ≤ 4) : gain x ≤ 1 := by
  have eq : 1 - gain x = (1-x)^2 * (4-x)/4 := by unfold gain; ring
  have := div_nonneg (mul_nonneg (sq_nonneg (1-x)) (sub_nonneg.mpr h)) (by norm_num : (0:ℝ) ≤ 4)
  linarith

theorem survives (p : 0 < x) (ne : x ≠ 3) : 0 < gain x :=
  div_pos (mul_pos p (sq_pos_of_ne_zero (sub_ne_zero.mpr ne.symm))) (by norm_num)

theorem increase (p : 0 < x) (l : x < 1) : x < gain x := by
  have eq : gain x - x = x * (1-x) * (5-x)/4 := by unfold gain; ring
  have : 0 < x * (1-x) * (5-x)/4 :=
    div_pos (mul_pos (mul_pos p (by linarith)) (by linarith)) (by norm_num)
  linarith

theorem strict_ceiling (l : x < 1) : gain x < 1 := by
  have eq : 1 - gain x = (1-x)^2 * (4-x)/4 := by unfold gain; ring
  have : 0 < (1-x)^2 * (4-x)/4 :=
    div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) (by norm_num)
  linarith

theorem growing (p : 0 < x) (l : x < 1) (n : Nat) :
    0 < gain^[n] x ∧ gain^[n] x < 1 := by
  induction n with
  | zero => exact ⟨p,l⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans (increase ih.1 ih.2),strict_ceiling ih.2⟩

theorem subunit (p : 0 < x) (l : x < 1) :
    Tendsto (fun n : Nat => gain^[n] x) atTop (𝓝 1) := by
  let f : Nat → ℝ := fun n => gain^[n] x
  have rise : Monotone f := monotone_nat_of_le_succ fun n => by
    have a := growing p l n
    exact (increase a.1 a.2).le.trans_eq (Function.iterate_succ_apply' gain n x).symm
  have bound : ∀ n, f n ≤ 1 := fun n => (growing p l n).2.le
  let u := ⨆ n, f n
  have limit : Tendsto f atTop (𝓝 u) :=
    tendsto_atTop_ciSup rise ⟨1,by rintro _ ⟨n,rfl⟩; exact bound n⟩
  have pos : 0 < u := p.trans_le (ge_of_tendsto limit
    (Eventually.of_forall fun n => rise (Nat.zero_le n)))
  have le : u ≤ 1 := le_of_tendsto limit (Eventually.of_forall bound)
  have cont : Continuous gain :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).div_const _
  have eq : gain u = u := by
    have a : Tendsto (fun n : Nat => gain (f n)) atTop (𝓝 (gain u)) :=
      (cont.tendsto u).comp limit
    have b : Tendsto (fun n : Nat => gain (f n)) atTop (𝓝 u) := by
      simpa only [f, Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr limit
    exact tendsto_nhds_unique a b
  have same : u = 1 := le.eq_or_lt.resolve_right (fun lt => (increase pos lt).ne eq.symm)
  rwa [same] at limit

/-- On this interval, only the exact value 3 can lose a positive direction.
No global contraction is asserted. -/
theorem converge (p : 0 < x) (h : x ≤ 4) (ne : x ≠ 3) :
    Tendsto (fun n : Nat => gain^[n] x) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have e : (fun n : Nat => gain^[n+1] x) = (fun n => gain^[n] (gain x)) := by
    funext n; exact Function.iterate_succ_apply gain n x
  rw [e]
  rcases (ceiling h).eq_or_lt with eq | lt
  · rw [eq]
    have unit (n : Nat) : gain^[n] 1 = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih]; norm_num [gain]
    simpa only [unit] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := Nat)))
  · exact subunit (survives p ne) lt

theorem extinction (p : 0 < x) (h : x ≤ 4) (n : Nat) :
    gain^[n+1] x = 0 ↔ x = 3 := by
  induction n with
  | zero =>
    rw [Function.iterate_one]
    exact ⟨fun e => by by_contra ne; exact (survives p ne).ne' e,
      by rintro rfl; norm_num [gain]⟩
  | succ n ih =>
    have interval : 0 ≤ gain^[n+1] x ∧ gain^[n+1] x ≤ 1 := by
      clear ih
      induction n with
      | zero => exact ⟨div_nonneg (mul_nonneg p.le (sq_nonneg _)) (by norm_num),ceiling h⟩
      | succ m prior =>
        rw [Function.iterate_succ_apply' gain (m+1)]
        exact ⟨div_nonneg (mul_nonneg prior.1 (sq_nonneg _)) (by norm_num),
          ceiling (prior.2.trans (by norm_num))⟩
    rw [Function.iterate_succ_apply' gain (n+1),← ih]
    constructor
    · intro eq
      exact interval.1.eq_or_lt.resolve_right (fun l =>
        (survives l (ne_of_lt (interval.2.trans_lt (by norm_num)))).ne' eq) |>.symm
    · intro e; rw [e]; norm_num [gain]

end Return
