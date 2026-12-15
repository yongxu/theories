import PhaseState
import NineGaps

/-! The nine directional conditions already imply the full
field equation in this class. The trace, constant and conservation
are consequences. The same coordinate two-form is source-free
for each of the admissible positive scales. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

def scale (A : Ruler (ℝ × V)) (x : W) := (A.rate x)⁻¹

theorem scale_gradient (d : A.Gradient g N) (h : x ∈ A.region) :
    Maxwell.Gradient g (scale A) x (-(A.rate x)⁻¹ • N x) := by
  have n := A.positive _ h
  refine ⟨inv_pos.mpr n,fun u => ?_⟩
  have w : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have m := ((A.smooth _ h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 w (by simp)
  have q := m.inv (by simpa using n.ne')
  convert q using 1
  simp only [scale,Function.comp_apply,zero_smul,add_zero,d.2 x h,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  field_simp

theorem universal_field [FiniteDimensional ℝ V] (p : g.Basis3 e a b) (h : x ∈ A.region) :
    FreeAt g (scale A) (field g (1,e) (0,a)) x ∧
    stress g (raised (scale A) (field g (1,e) (0,a)) x) = light A g (1,e) (0,a) x := by
  have q := beam_axes p.ee p.ea p.aa
  have m := polar_mode q.1 ((g.tensor_symm _ _).trans q.2.1)
  have i : wave g (1,e) (polar g (1,e) (0,a)) (fun _ => 1) = field g (1,e) (0,a) := by
    funext y
    simp [wave,field]
  have u := m.flat (x := x) (hasDerivAt_const (g.tensor (1,e) x) (1:ℝ))
  rw [i] at u
  have g4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  refine ⟨(u.change (scale_gradient (A.gradient p) h)).mpr (.inl g4),?_⟩
  simp [raised,scale,field,light]

namespace Illuminated
variable (t : Illuminated A p j) (nz : j ≠ 0)
include t nz

theorem curvature (h : x ∈ A.region) :
    A.frame.ricci p x = (2*(j*A.rate x^4)) • flux g (1,e) := by
  let N := A.grad e a b
  have d : A.Gradient g N := A.gradient p
  have n := (beam_axes p.ee p.ea p.aa).1
  have z : g.tensor (N x) (N x) = 0 := by rw [t.aligned d nz h]; simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,n,mul_zero]
  apply null_ricci p d h z _ n
  intro u
  rw [LocalFrame.D,A.vec h,map_smul,t.phase_rule d nz h,smul_smul]
  congr 1
  ring

theorem law :
    (A.frame.patch p).Einstein e a b (A.frame.ricci p) (light A g (1,e) (0,a)) (2*j) 0 := by
  haveI := p.finite
  intro y h
  have z : Patch.halfTrace e a b (A.frame.ricci p) y = 0 := by
    simp [Patch.halfTrace,t.curvature nz h,flux_apply,Metric.tensor_apply,p.ee,p.ea,p.eb]
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [z]
  simp [t.curvature nz h,light_value (beam_axes p.ee p.ea p.aa),smul_smul,mul_assoc]

end Illuminated
end
end Radar.Radiation
