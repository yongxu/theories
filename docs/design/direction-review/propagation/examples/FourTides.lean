import QuadraticRuler

/-! An imitator for the four earlier curvature readings. No
matter equation is imposed on the alternative geometry. -/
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

open Sheet
variable (g : Metric V) (v n b : ℝ × V) (r : Sample)

def offDiag := (16*r.ahead-34*r.main+9*r.axial)/30
def shape : Op :=
  r.main • (g.tensor v).smulRight v + (r.main-r.axial) • (g.tensor n).smulRight n -
  r.plane • (g.tensor b).smulRight b -
  offDiag r • ((g.tensor v).smulRight n + (g.tensor n).smulRight v)

theorem shape_read (u w : W) :
    g.tensor (shape g v n b r u) w =
    r.main*g.tensor v u*g.tensor v w + (r.main-r.axial)*g.tensor n u*g.tensor n w -
    r.plane*g.tensor b u*g.tensor b w -
    offDiag r*(g.tensor v u*g.tensor n w + g.tensor n u*g.tensor v w) := by
  simp only [shape,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smulRight_apply,
    map_add,map_sub,map_smul,smul_eq_mul]
  ring

theorem symmetric_shape : Symmetric g (shape g v n b r) := by
  intro u w
  rw [g.tensor_symm u,shape_read,shape_read]
  ring

variable {g v n b}

structure Frame (g : Metric V) (v n a b : W) : Prop where
  main : gauge g v a
  axial : gauge g v n
  ahead : gauge g (boost v n) a
  aside : gauge g (boost v b) a
  control : gauge g (boost v b) n
  nb : g.tensor n b = 0
  na : g.tensor n a = 0
  ab : g.tensor a b = 0
  vb : g.tensor v b = 0
  bb : g.tensor b b = -1

theorem frame {S : Sheet g} (s : S.Rider v) (d : S.Second b) (one : S.k.1 = 1) :
    Frame g v (S.turn v) S.a b := by
  obtain ⟨i,k,u,l,_⟩ := s.gauges d one
  refine ⟨i,k,u,l,s.tilt_gauge d one,?_,?_,d.pol,s.side d,d.unit⟩
  · rw [S.turn_read,d.first,d.last]
    ring
  rw [S.turn_read,S.ka,S.la]
  ring

theorem diagonal (t : Frame g v n a b) :
    let D := shape g v n b r
    g.tensor (D v) v = r.main ∧ g.tensor (D n) n = r.main-r.axial ∧
    g.tensor (D a) a = 0 ∧
    g.tensor (D (boost v n)) (boost v n) = r.ahead ∧
    g.tensor (D (boost v b)) (boost v b) = r.aside := by
  dsimp only
  simp only [shape_read]
  simp only [boost,map_add,map_smul,smul_eq_mul,t.main.1,t.axial.2.2.1,t.bb,
    t.main.2.2.2,t.axial.2.2.2,t.nb,t.na,t.ab,t.vb,g.tensor_symm v n,
    g.tensor_symm v a,g.tensor_symm b a,g.tensor_symm b v,g.tensor_symm b n,
    offDiag,Sample.plane]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end Control
end
end Radar.Optics
