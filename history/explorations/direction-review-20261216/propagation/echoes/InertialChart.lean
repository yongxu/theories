import RelabelReply
import TimingErrors

/-! A scaled copy in an inertial patch would have to satisfy the
same inequalities in the original coordinates and time units. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {l m n : V} (q : g.Basis3 l m n)
  {F H : LocalFrame (ℝ × V) (ℝ × V)} {O : Overlap F H} {c : ℝ}
variable (d : Relabel O g c) {C R : Clock F p} (z y : ℝ) {s u w j k r v : ℝ}

theorem Relabel.echo (a : Echo C R s j) :
    Echo (d.moved q C z) (d.moved q R y) (c*s+z) (c*j+z) := by
  obtain ⟨i,t,h,b⟩ := a
  refine ⟨d.mem q C z i,c*t+y,?_,?_⟩
  · rw [d.position]
    exact d.first q R y (C.inside _ i) h
  · rw [d.position]
    exact d.first q C z (R.inside _ h.1) b

theorem Relabel.exchange (a : Exchange C R s u j k r v) :
    Exchange (d.moved q C z) (d.moved q R y)
      (c*s+z) (c*u+z) (c*j+z) (c*k+z) (c*r+y) (c*v+y) := by
  obtain ⟨i,t,e,f,h,b⟩ := a
  refine ⟨d.mem q C z i,d.mem q C z t,?_,?_,?_,?_⟩
  · rw [d.position]
    exact d.first q R y (C.inside _ i) e
  · rw [d.position]
    exact d.first q C z (R.inside _ e.1) f
  · rw [d.position]
    exact d.first q R y (C.inside _ t) h
  · rw [d.position]
    exact d.first q C z (R.inside _ h.1) b

variable {A : Ruler (ℝ × V)} {P : Overlap F A.flat.frame} (moved : Relabel P g c)
  (free : C.Free)

include q moved free

theorem Exchange.inertial_chart (a : Exchange C R s u j k r v)
    (sj : s < j) (uk : u < k) (rv : r < v) : (v-r)^2 ≤ (u-s)*(k-j) := by
  have lt {x y : ℝ} (h : x < y) : c*x+0 < c*y+0 :=
    add_lt_add_left (mul_lt_mul_of_pos_left h moved.positive) _
  exact (change_units (w:=0) (l:=0) c 0 0 moved.positive).1.mp
    ((moved.exchange q 0 0 a).flat_bound (moved.free q C 0 free) (lt sj) (lt uk) (lt rv))

theorem Echo.inertial_chart (turn : R.Free)
    (first : Echo C R s j) (middle : Echo C R u k) (last : Echo C R w t)
    (jk : j < k) (kt : k < t) : k-u ≤ max (j-s) (t-w) := by
  have lt {x y : ℝ} (h : x < y) : c*x+0 < c*y+0 :=
    add_lt_add_left (mul_lt_mul_of_pos_left h moved.positive) _
  exact (change_units (r:=0) (v:=0) c 0 0 moved.positive).2.mp
    (Echo.no_peak (moved.free q C 0 free) (moved.free q R 0 turn)
      (moved.echo q 0 0 first) (moved.echo q 0 0 middle) (moved.echo q 0 0 last)
      (lt jk) (lt kt))

end
end Radar.Gradiometer
