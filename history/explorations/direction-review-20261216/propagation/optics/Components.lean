import Constitutive

/-! Keeping the numerical electric and magnetic components in
each new orthonormal frame multiplies the covariant field by r².
Closedness can now fail, including in four dimensions. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {e u : V}

def matched (r : W → ℝ) (F : (ℝ × V) → (Op)) := weight F (fun y => r y ^ 2)

theorem components (g : Metric V) (n : 0 < r x) (v w : W) :
    g.tensor (matched r F x ((r x)⁻¹ • v)) ((r x)⁻¹ • w) = g.tensor (F x v) w := by
  simp only [matched,weight,LinearMap.smul_apply,map_smul,smul_eq_mul]
  have p := n.ne'
  field_simp

theorem Gradient.square_deriv (d : Gradient g r x b) (u : W) :
    HasDerivAt (fun t : ℝ => r (x+t • u)^2)
      (((2*(r x)^2) • g.tensor b) u) 0 := by
  have q := (d.2 u).pow 2
  simp only [zero_smul,add_zero] at q
  convert q using 1
  rw [LinearMap.smul_apply,smul_eq_mul]
  norm_num
  ring

variable [FiniteDimensional ℝ V]

theorem changed_components (ee : g.dot e e = 1) (eu : g.dot e u = 0)
    (uu : g.dot u u = 1) :
    ¬FreeAt g (ruler g (1,0)) (matched (ruler g (1,0)) (probe g e u)) 0 := by
  let r := ruler g (1,0)
  let F := probe g e u
  have t : FreeAt g (fun _ => 1) F 0 := screen_beam ee ((side_iff ee _).mpr eu)
  have d := ruler_at g (1,0)
  obtain ⟨_,z,P,h,w,_⟩ := t
  let Q := revised g (-(1,0)) (r 0) (F 0) P
  have l : Data g r F 0 Q := (flat_data.mp h).revise d
  have m : Closed g Q := revised_closed _ z _ w
  intro a
  have j := ((l.multiply d d.square_deriv).read d a.2.1).mp a
  have c := j.1 (1,0) (0,e) (0,u)
  have c' := m (1,0) (0,e) (0,u)
  have one : r 0 = 1 := by simp [r,ruler]
  have i : F 0 = polar g (1,e) (0,u) := at_zero _ _ _
  simp only [adjust,raised,LinearMap.add_apply,LinearMap.smul_apply,smulRight_apply,
    map_add,one,one_pow,inv_one,one_smul,i,polar_apply,map_sub,map_smul,map_neg,
    LinearMap.sub_apply,LinearMap.neg_apply,smul_eq_mul] at c
  simp only [show ruler g (1,0) 0 = 1 from one] at c
  simp [tensor_apply,eu,uu,ee,g.sym u e] at c c'
  linarith

end
end Radar.Maxwell
