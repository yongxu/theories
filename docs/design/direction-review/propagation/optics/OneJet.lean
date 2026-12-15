import ModeScreen

/-! One change of scale through a calibrated slice. A nonzero
wave tests the dimension with a time-dependent scale. The same
wave misses a nonconstant change along its phase. -/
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

def ruler (g : Metric V) (b y : W) : ℝ := (1+g.tensor b y)⁻¹

theorem ruler_at (g : Metric V) (b : W) : Gradient g (ruler g b) 0 (-b) := by
  refine ⟨by simp [ruler],fun u => ?_⟩
  have p := ((phase g b 0 u).const_add 1).inv (by simp)
  simpa [ruler] using p

theorem on_slice (g : Metric V) (u : V) : ruler g (1,0) (0,u) = 1 := by
  simp [ruler,tensor_apply]

variable [FiniteDimensional ℝ V]

theorem Mode.one_jet (t : Mode g (1,e) A) (n : A ≠ 0) :
    FreeAt g (ruler g (1,0)) (beam g (1,e) A) 0 ↔ Module.finrank ℝ V = 3 := by
  apply (beam_iff.mpr t).test (ruler_at g (1,0))
  rw [at_zero,map_neg,neg_ne_zero]
  exact t.detect n

theorem Mode.missed (t : Mode g k A) :
    FreeAt g (ruler g k) (beam g k A) 0 := by
  apply ((beam_iff.mpr t).change (ruler_at g k)).mpr
  right
  rw [at_zero,map_neg,(transverse t.1).mp t.2.2,neg_zero]

def Survives (g : Metric V) :=
  ∃ (e : V) (A : (Op)), A ≠ 0 ∧ FreeAt g (fun _ => 1) (beam g (1,e) A) 0 ∧
    FreeAt g (ruler g (1,0)) (beam g (1,e) A) 0

theorem survives_iff (g : Metric V) : Survives g ↔ Module.finrank ℝ V = 3 := by
  constructor
  · rintro ⟨e,A,n,f,s⟩
    exact ((beam_iff.mp f).one_jet n).mp s
  · intro h
    obtain ⟨e,u,w,p⟩ := of_rank (g := g) h
    have l := screen_beam p.ee ((side_iff p.ee _).mpr p.ea)
    have n : polar g (1,e) (0,u) ≠ 0 := by
      intro q
      have i := recover_mode g e u
      rw [q,LinearMap.zero_apply] at i
      have z : u = 0 := congrArg Prod.snd i.symm
      have t := p.aa
      simp [z] at t
    exact ⟨e,_,n,l,((beam_iff.mp l).one_jet n).mpr h⟩

end
end Radar.Maxwell
