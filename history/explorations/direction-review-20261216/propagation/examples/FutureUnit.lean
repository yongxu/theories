import FallingMeter

/-! Compare the time orientations using any future unit
observer. A common label for the time axis is unnecessary. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {v w : ℝ × V}

theorem dot_le (g : Metric V) (u z : V) :
    g.dot u z ≤ ‖u‖ * ‖z‖ := by
  nlinarith [g.polar u z,norm_add_le u z,norm_nonneg (u+z),norm_nonneg u,norm_nonneg z]

theorem timelike_future (t : g.tensor v v = 1) (h : 0 < v.1) : Future v := by
  rw [Metric.tensor_apply,g.square] at t
  unfold Future
  nlinarith [norm_nonneg v.2]

theorem against (t : g.tensor v v = 1) (h : 0 < v.1) :
    Future w ↔ 0 ≤ g.tensor w w ∧ 0 ≤ g.tensor v w := by
  have lt : ‖v.2‖ < v.1 := by
    rw [Metric.tensor_apply,g.square] at t
    nlinarith [norm_nonneg v.2]
  have bound (u : W) (i : Future u) : (v.1-‖v.2‖)*u.1 ≤ g.tensor v u := by
    rw [Metric.tensor_apply]
    linarith [dot_le g v.2 u.2,mul_le_mul_of_nonneg_left i (norm_nonneg v.2)]
  constructor
  · intro i
    exact ⟨((g.future_iff w).mp i).2,(mul_nonneg (sub_nonneg.mpr lt.le)
      ((g.future_iff w).mp i).1).trans (bound w i)⟩
  rintro ⟨n,m⟩
  apply (g.future_iff w).mpr
  refine ⟨?_,n⟩
  by_contra! z
  have d : 0 < (-w).1 := neg_pos.mpr z
  have f : Future (-w) := (g.future_iff _).mpr ⟨d.le,by
    change 0 ≤ g.tensor (-w) (-w)
    simpa using n⟩
  have s := lt_of_lt_of_le (mul_pos (sub_pos.mpr lt) d) (bound (-w) f)
  rw [map_neg] at s
  linarith

end
end Radar.Radiation
