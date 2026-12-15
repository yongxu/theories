import BoundaryRead

/-! An echo recorded on one clock. The reflection time is not read
out. Two strictly ordered replies already order their reflections. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} {F : LocalFrame (ℝ × V) (ℝ × V)}
  {s u r v j k : ℝ}

def Echo (C R : Clock F p) (s j : ℝ) :=
  s ∈ C.duration ∧ ∃ r, First (C.pos s) R r ∧ First (R.pos r) C j

theorem First.ordered {R C : Clock F p}
    (i : First (R.pos r) C j) (h : First (R.pos v) C k)
    (a : r ∈ R.duration) (b : v ∈ R.duration) (lt : j < k) : r < v := by
  by_contra! le
  have m := R.reach b a le
  exact h.2.2 _ i.1 lt (m.join i.2.1)

include p in
theorem support {z : W} (f : Future z) (n : g.tensor z z = 0) :
    ∃ v, g.dot v v = 1 ∧ reading g v z = 0 := by
  change ‖z.2‖ ≤ z.1 at f
  rw [Metric.tensor_apply,g.square] at n
  have eq : z.1 = ‖z.2‖ := by nlinarith [norm_nonneg z.2]
  by_cases k : z.2 = 0
  · exact ⟨e,p.ee,by simp [reading,Metric.tensor_apply,eq,k]⟩
  have a : g.dot (Metric.unit z.2) z.2 = ‖z.2‖ := by
    conv_lhs => rhs; rw [← Metric.recover z.2]
    rw [map_smul,g.dot_unit k,smul_eq_mul,mul_one]
  exact ⟨_,g.dot_unit k,by rw [reading,Metric.tensor_apply,one_mul,eq,a,sub_self]⟩

theorem First.latest {C R : Clock A.frame p} (f : First (C.pos s) R r)
    (i : s ∈ C.duration) (h : v ∈ R.duration) (vr : v < r)
    (m : u ∈ C.duration) (path : Future (R.pos r - C.pos u)) : u ≤ s := by
  have z := f.boundary h vr
  obtain ⟨n,a,b⟩ := support (p := p) (needed p (A := A) f.2.1) z
  rw [map_sub,sub_eq_zero] at b
  have le := nonnegative a path
  rw [map_sub,sub_nonneg] at le
  rw [b] at le
  exact le_of_not_gt fun lt => (not_lt_of_ge le) (clock_strict C a i m lt)

theorem First.earliest {C : Clock A.frame p} {x : W} (f : First x C t) (m : s ∈ C.duration)
    (path : Future (C.pos s - x)) : t ≤ s := by
  by_contra! e
  have z := f.boundary m e
  obtain ⟨n,a,b⟩ := support (p := p) (needed p (A := A) f.2.1) z
  rw [map_sub,sub_eq_zero] at b
  have le := nonnegative a path
  rw [map_sub,sub_nonneg,← b] at le
  exact (not_lt_of_ge le) (clock_strict C a m f.1 e)

end
end Radar.Gradiometer
