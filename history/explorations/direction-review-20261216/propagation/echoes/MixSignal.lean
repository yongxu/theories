import Mathlib.Tactic.LinearCombination
import EchoOrder
import FlatClock

/-! A straight clock interpolates positions at the same weights
as its readings. The signal cone also respects these mixtures. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} {C R : Clock A.flat.frame p}
  {s u r v α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (one : α+β = 1)

include ha hb one in
theorem Clock.mix (free : C.Free) (i : s ∈ C.duration) (j : u ∈ C.duration) :
    (α*s+β*u) ∈ C.duration ∧
    C.pos (α*s+β*u) = α • C.pos s + β • C.pos u := by
  have m : (α*s+β*u) ∈ C.duration := C.interval i j ha hb one
  refine ⟨m,?_⟩
  have a := C.displacement free i i m
  rw [show α*s+β*u-s = β*(u-s) by linear_combination s*one,
    mul_smul,← C.displacement free i i j] at a
  rw [sub_eq_iff_eq_add.mp a,show α = 1-β by linarith,sub_smul,one_smul,smul_sub]
  abel

include ha hb one in
theorem mix_signal (free : C.Free) (turn : R.Free)
    (c₀ : s ∈ C.duration) (c₁ : u ∈ C.duration)
    (i : First (C.pos s) R r) (j : First (C.pos u) R v) :
    (α*s+β*u) ∈ C.duration ∧ (α*r+β*v) ∈ R.duration ∧
    Future (R.pos (α*r+β*v) - C.pos (α*s+β*u)) := by
  obtain ⟨a,b⟩ := Clock.mix ha hb one free c₀ c₁
  obtain ⟨d,e⟩ := Clock.mix ha hb one turn i.1 j.1
  refine ⟨a,d,?_⟩
  rw [b,e,show α • R.pos r + β • R.pos v - (α • C.pos s + β • C.pos u) =
    α • (R.pos r-C.pos s)+β • (R.pos v-C.pos u) by simp only [smul_sub]; abel]
  exact Future.mix ha hb (needed p (A := A.flat) i.2.1) (needed p (A := A.flat) j.2.1)

theorem between_weights {r t v : ℝ} (x : r < t) (y : t < v) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = 1 ∧ α*r+β*v = t := by
  have pos := sub_pos.mpr (x.trans y)
  exact ⟨(v-t)/(v-r),(t-r)/(v-r),div_nonneg (sub_nonneg.mpr y.le) pos.le,
    div_nonneg (sub_nonneg.mpr x.le) pos.le,by field_simp; ring,by field_simp; ring⟩

end
end Radar.Gradiometer
