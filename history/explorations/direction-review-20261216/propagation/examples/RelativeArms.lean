import BoostPlane

/-! Two independent tidal units. A local readout consists of
the difference along the two shared arms and the sectional reading
in the plane of relative motion. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Control
variable {n a b z : ℝ × V}

structure Reading where
  difference : ℝ
  reference : ℝ

def Reading.units (r : Reading) (a : ℝ) := Reading.mk (a*r.difference) (a*r.reference)

def mismatch (u v : Reading) := v.difference*u.reference-u.difference*v.reference

theorem gains (u v : Reading) (a c : ℝ) :
    mismatch (u.units a) (v.units c) = a*c*mismatch u v := by
  simp only [mismatch,Reading.units]
  ring

variable (R : (ℝ × V) → (ℝ × V) → (ℝ × V) → ℝ × V)

def reading (g : Metric V) (v n a b : W) :=
  Reading.mk (tide R g v n-tide R g v a) (tide R g v b)

def first (g : Metric V) (v n a b : W) (u : ℝ) := (reading R g v n a b).units u

def second (g : Metric V) (v n a b : W) (w : ℝ) :=
  (reading R g (Sheet.boost v b) n a (Sheet.boost b v)).units w

theorem reduce (h : tide R g (Sheet.boost v b) (Sheet.boost b v) = tide R g v b) (u w : ℝ) :
    mismatch (first R g v n a b u) (second R g v n a b w) =
    u*w*compare R g v (Sheet.boost v b) a n*tide R g v b := by
  rw [first,second,gains,compare]
  simp only [mismatch,reading,h]
  ring

variable {e i j : V} (p : g.Basis3 e i j)

theorem independent (A : Ruler (ℝ × V)) (h : x ∈ A.region) (u w : ℝ)
    (r : Sheet.gauge g v a) (s : Sheet.gauge g v n)
    (t : Sheet.gauge g (Sheet.boost v b) a) (q : Sheet.gauge g (Sheet.boost v b) n) :
    mismatch (first (A.frame.riem p x) g v n a b u) (second (A.frame.riem p x) g v n a b w) = 0 := by
  have m := shared A.frame p h v b (5/4) (3/4) (by norm_num)
  rw [reduce _ m,flat_test p A h r s t q,mul_zero,zero_mul]

end Control
end
end Radar.Optics
