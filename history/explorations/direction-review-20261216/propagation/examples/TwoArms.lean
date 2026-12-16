import SheetControl
import Hessian

/-! For any conformal rescaling of flat spacetime the difference
between two arm readings is independent of the observer whenever
both arms are orthogonal to both unit velocities. -/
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
  (R : (ℝ × V) → (ℝ × V) → (ℝ × V) → ℝ × V)

def tide (g : Metric V) (v a : W) := g.tensor (R v a v) a

def compare (g : Metric V) (v z a n : W) :=
  (tide R g z n - tide R g z a) - (tide R g v n - tide R g v a)

variable {A : Ruler (ℝ × V)} {e i j : V} (p : g.Basis3 e i j)
  {B : (ℝ × V) → ℝ × V}

theorem arm (d : A.Gradient g B) (h : x ∈ A.region) (r : Sheet.gauge g v a) :
    tide (A.frame.riem p x) g v a =
      g.tensor (A.frame.D v B x) v - g.tensor (A.frame.D a B x) a -
      g.tensor (B x) (B x) := by
  simp only [tide,d.curvature p h,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,r.1,r.2.2.1,r.2.2.2,g.tensor_symm v a]
  ring

theorem flat_test (A : Ruler (ℝ × V)) (h : x ∈ A.region)
    (r : Sheet.gauge g v a) (s : Sheet.gauge g v n)
    (t : Sheet.gauge g z a) (q : Sheet.gauge g z n) :
    compare (A.frame.riem p x) g v z a n = 0 := by
  have d := A.gradient p
  rw [compare,arm p d h q,arm p d h t,arm p d h s,arm p d h r]
  ring

variable [FiniteDimensional ℝ V] {S : Sheet g} (s : S.Rider v) (d : S.Second b)
include s d

theorem expands (m : Potential) (M : Mass) (Λ : ℝ) (h : x ∈ S.zone)
    (e : ∀ u r : ℝ, 0 < r → m.value (u,r) = (M.make Λ).value (u,r)) :
    compare (S.curvature m x) g v (Sheet.boost v b) S.a (S.turn v) =
      27/8 * M.value (S.α x) / S.β x^3 := by
  have c := s.crosscheck m d h
  rw [S.contrast m d M Λ h e] at c
  exact c.trans (by ring)

end Control
end
end Radar.Optics
