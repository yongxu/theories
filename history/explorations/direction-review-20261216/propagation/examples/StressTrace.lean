import Electrovac
import TraceBasis

/-! A trace-free stress in four dimensions fixes the scalar part of
any Einstein–Maxwell solution, including non-null fields. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {y : U}
  {F : LocalFrame U (ℝ × V)} {B : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {e a b : V} {p : g.Basis3 e a b} {κ Λ : ℝ}

namespace Electromagnetic
variable (law : (F.patch p).Einstein e a b (F.ricci p) (fun y => stress g (B y)) κ Λ)
include law

theorem trace (i : y ∈ F.region) :
    Patch.halfTrace e a b (F.ricci p) y = 2*Λ := by
  haveI := p.finite
  let J := Patch.halfTrace e a b (F.ricci p) y
  let Q := (B y).comp (B y)
  let R : Module.End ℝ (W) := κ • Q +
    (J - Λ - κ * (LinearMap.trace ℝ (W) Q / 4)) • LinearMap.id
  have d : Module.finrank ℝ (W) = 4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  have u (v : W) : g.tensor (R v) v = F.ricci p y v v := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun (law y i) v) v
    simp only [R,J,Q,stress,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,comp_apply,smul_eq_mul] at h ⊢
    linarith
  have r : LinearMap.trace ℝ (W) R = 4*(J-Λ) := by
    simp only [R,map_add,map_smul,trace_id,d,smul_eq_mul]
    push_cast
    ring
  rw [p.trace] at r
  simp only [Metric.diagonal,u,J,Patch.halfTrace] at r
  rw [Patch.halfTrace]
  linarith

theorem ricci (i : y ∈ F.region) (v w : W) :
    F.ricci p y v w = Λ*g.tensor v w + κ*stress g (B y) v w := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (law y i) v) w
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,trace law i] at h
  linarith

end Electromagnetic
end
end Radar.Optics
