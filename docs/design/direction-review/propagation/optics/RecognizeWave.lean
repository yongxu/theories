import CurvedTest

/-! The two-form need not come with a supplied polarization. A
single flux condition at each nearby event recovers a differentiable
representative. The wavefront gradient need not have unit frequency. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}
  {F : LocalFrame U (ℝ × V)} {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {K A : U → ℝ × V} {s : U → ℝ}

variable {B : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

local notation "O" => ((1,0) : ℝ × V)

theorem Levi.linear (h : Levi F g x Ω) (v : W) :
    ∃ T : Op, ∀ u, T u = Ω u v := by
  let t : Op := {
    toFun := fun u => Ω u v
    map_add' := by
      intro i j
      apply g.nondegenerate
      intro w
      simp only [map_add g.tensor,LinearMap.add_apply,h.lower,LocalFrame.koszul,
        F.bracket_add,F.bracket_add_right,map_add]
      ring
    map_smul' := by
      intro r i
      apply g.nondegenerate
      intro w
      simp only [RingHom.id_apply,map_smul g.tensor,LinearMap.smul_apply,h.lower,LocalFrame.koszul,
        F.bracket_smul,F.bracket_smul_right,map_smul,smul_eq_mul]
      ring }
  exact ⟨t,fun _ => rfl⟩

theorem Levi.realize (h : Levi F g x Ω) (d : DifferentiableAt ℝ K x) :
    ∃ L : Op, Cov F Ω x K L := by
  obtain ⟨T,t⟩ := h.linear (K x)
  exact ⟨((fderiv ℝ K x).comp (F.vec x)).toLinearMap + T,d,fun u => by
    rw [LinearMap.add_apply,t];rfl⟩

def extract (g : Metric V) (K : U → W) (B : U → (Op)) (y : U) :=
  (g.tensor (K y) O)⁻¹ • B y O

def Pure (g : Metric V) (K : U → W) (B : U → (Op)) (y : U) :=
  Skew g (B y) ∧ g.tensor (K y) O ≠ 0 ∧ g.tensor (K y) (K y) = 0 ∧
    stress g (B y) O (K y) = 0

variable [FiniteDimensional ℝ V]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem Pure.recognize (h : Pure g K B x) : g.tensor (K x) (extract g K B x) = 0 ∧
    B x = wave g K (extract g K B) x := by
  obtain ⟨w,f,n,q⟩ := h
  let r := (g.tensor (K x) O)⁻¹
  have t : Along g (r • K x) (B x) := by
    apply (light_flux w (by simp [r,f]) (by simp [n])).mp
    rw [map_smul,q,smul_zero]
  constructor
  · have z := (g.tensor_symm _ _).trans (t.cross O)
    rw [map_smul g.tensor,LinearMap.smul_apply,smul_eq_mul] at z
    rw [extract,map_smul,smul_eq_mul]
    exact z
  apply LinearMap.ext
  intro u
  rw [t.value,wave,polar_apply,extract]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,r]
  module

theorem derive (t : Levi F g x Ω) (m : Vacuum F Ω g x B) (d : Cov F Ω x K L)
    (h : ∀ᶠ y in 𝓝 x, Pure g K B y) :
    ∃ M, Cov F Ω x (extract g K B) M ∧ Vacuum F Ω g x (wave g K (extract g K B)) := by
  let C := wave g K (extract g K B)
  have z : DifferentiableAt ℝ (extract g K B) x :=
    ((slot g d.1 O).differentiableAt.inv h.self_of_nhds.2.1).smul (m.2.1 O)
  obtain ⟨P,q⟩ := t.realize z
  have e : C =ᶠ[𝓝 x] B := h.mono fun _ a => a.recognize.2.symm
  rw [show wave g K (extract g K B) = C from rfl]
  obtain ⟨_,_,R,n,l,r⟩ := m
  refine ⟨P,q,by rw [e.self_of_nhds]; exact h.self_of_nhds.1,
    smooth_wave g d.1 z, R,?_,l,r⟩
  intro u v w
  have j : (fun y => g.tensor (C y v) w) =ᶠ[𝓝 x] (fun y => g.tensor (B y v) w) :=
    e.mono fun _ y => by dsimp only; rw [y]
  rw [LocalFrame.D,j.fderiv_eq,e.self_of_nhds]
  exact n _ _ _

theorem from_flux (h : x ∈ F.region) (p : Fronts F g s K x) (t : Levi F g x Ω)
    (d : Cov F Ω x K L) (w : Round g (K x) L θ) (m : Vacuum F Ω g x B)
    (b : ∀ᶠ y in 𝓝 x, Pure g K B y) :
    OpenBeam F g s K (extract g K B) x ∧ B x = wave g K (extract g K B) x := by
  obtain ⟨M,z,j⟩ := derive t m d b
  have n := b.self_of_nhds
  have r : ∃ v, g.tensor (K x) v = 1 :=
    ⟨(g.tensor (K x) O)⁻¹ • O, by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ n.2.1]⟩
  exact ⟨⟨Ω,L,M,θ,⟨h,t,p,r,b.mono fun _ i => i.2.2.1,
    b.mono fun _ i => i.recognize.1,d,z,j⟩,w⟩,n.recognize.2⟩

end
end Radar.Optics
