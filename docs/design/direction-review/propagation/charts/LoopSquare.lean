import LoopStep

/-! One square of side L changes coordinate time by 4L-rL².
A final wait reaches any prescribed reading at the same spatial site. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

namespace Loop
variable [FiniteDimensional ℝ V] {e a b : V} (p : g.Basis3 e a b) (r : ℝ)

omit [FiniteDimensional ℝ V] in
theorem unit {v : V} (h : g.dot v v = 1) : ‖v‖ = 1 := by
  rw [g.square] at h
  nlinarith [norm_nonneg v]

theorem round_trip (X : V) (s L : ℝ) (l : 0 < L) :
    (frame p r).Reaches g (s,X) (s+4*L-r*L^2,X) := by
  let u := L • e
  let w := L • a
  have ae : g.dot a e = 0 := (g.sym a e).trans p.ea
  have q (t : ℝ) (Z : V) :
      (frame p r).Reaches g (t,Z) (t+L,Z+u) := by
    simpa [u,norm_smul,abs_of_pos l,unit p.ee,ae] using
      edge p r t Z u (.inr (by simp [u,ae]))
  have h (t : ℝ) (Z : V) :
      (frame p r).Reaches g (t,Z) (t+L,Z-u) := by
    simpa [u,norm_smul,abs_of_pos l,unit p.ee,ae,sub_eq_add_neg] using
      edge p r t Z (-u) (.inr (by simp [u,ae]))
  have z := (q s X).join ((edge p r _ _ (-w) (.inl (by simp [w,p.ea]))).join
    ((h _ _).join (edge p r _ _ w (.inl (by simp [w,p.ea])))))
  convert z using 1
  apply Prod.ext
  · simp only [u,w,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos l,
      unit p.aa,map_add,map_sub,map_neg,map_smul,smul_eq_mul,p.aa,p.ea,p.ee]
    ring
  change X = X + u + -w - u + w
  abel

theorem any_time (a : 1 ≤ r) (X : V) (s t : ℝ) :
    (frame p r).Reaches g (s,X) (t,X) := by
  let L := 5 + |s-t|
  have b : 5 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have c : 0 < L := by linarith
  have u : s+4*L-r*L^2 ≤ t := by
    have j : s-t ≤ L := (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg L)]
  apply (round_trip p r X s L c).join
  let v := s+4*L-r*L^2
  have q := step p r (X := X) (Y := 0) (t := t-v) v
    (by simp [sub_nonneg.mpr (show v ≤ t from u)])
    (by simp [sub_nonneg.mpr (show v ≤ t from u)])
  rw [add_zero,add_comm v,sub_add_cancel] at q
  exact q

end Loop
end
end Radar.LocalFrame
