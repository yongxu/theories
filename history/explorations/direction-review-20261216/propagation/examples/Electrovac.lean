import CurvedPulse
import BeamStress
import HorizonLaw

/-! One metric and one electromagnetic field on a moving frame.
Both equations use the Levi-Civita connection determined by that
frame. No additional source is inserted. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {y : U}
  {F H : LocalFrame U (ℝ × V)} {B C : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {e a b : V} (p : g.Basis3 e a b)

def axesAt (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (y : U) (u v : W) :=
  F.omega p y u v

theorem determined (F : LocalFrame U (ℝ × V)) (y : U) :
    Levi F g y (axesAt F p y) :=
  ⟨F.torsion p y,F.metric p y⟩

structure Electrovac (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    (B : U → (Op)) (κ Λ : ℝ) : Prop where
  free : ∀ y ∈ F.region, Vacuum F (axesAt F p y) g y B
  gravity : (F.patch p).Einstein e a b (F.ricci p) (fun y => stress g (B y)) κ Λ

theorem vacuum_near {Ω Ψ : (ℝ × V) → (ℝ × V) → (ℝ × V)}
    (data : Vacuum F Ω g y B) (same : C =ᶠ[𝓝 y] B)
    (frame : H.vec y = F.vec y) (conn : Ψ = Ω) :
    Vacuum H Ψ g y C := by
  obtain ⟨s,d,P,r,c,t⟩ := data
  subst Ψ
  refine ⟨by rw [same.eq_of_nhds];exact s,?_,P,?_,c,t⟩
  · intro v
    apply (d v).congr_of_eventuallyEq
    filter_upwards [same] with z eq using by rw [eq]
  intro u v w
  have eq : (fun z => g.tensor (C z v) w) =ᶠ[𝓝 y] (fun z => g.tensor (B z v) w) := by
    filter_upwards [same] with z e using by rw [e]
  rw [same.eq_of_nhds,LocalFrame.D,eq.fderiv_eq,frame]
  exact r u v w

end
end Radar.Optics
