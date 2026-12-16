import AmbientEquation

/-! Allow an arbitrary source-free field in the expanding
geometry. Neither an electric profile nor a polarization is
specified. Retain only the response on all light directions. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def electric (S : Sheet g) (A : W → (Op)) (x : W) := S.β (A x S.k)

variable [FiniteDimensional ℝ V]

def ambient (S : Sheet g) (m : Potential) (A : W → (Op)) : Model (W) V where
  frame := S.frame m
  Ω := S.Ω m
  tide := S.radial m
  Y := S.raisedRic m
  field := A

structure Interacts (S : Sheet g) (m : Potential) (A : W → (Op)) (κ : ℝ) : Prop where
  positive : 0 < κ
  free : ∀ x ∈ S.zone, Vacuum (S.frame m) (S.Ω m x) g x A
  rays : ∀ x ∈ S.zone, RayBalance g (S.raisedRic m x) (A x) κ

theorem ambient_geometry (S : Sheet g) (m : Potential) (A : W → (Op)) :
    (S.ambient m A).Geometric g := by
  intro x i
  obtain ⟨a,b,c⟩ := S.geometry m i
  refine ⟨a,fun v w => ?_,b,c⟩
  change DifferentiableAt ℝ (fun y => S.Ω m y v w) x
  simp only [S.split m]
  exact ((((S.b_smooth m i).differentiableAt (by simp)).smul_const _).add
    (((S.c_smooth m i).differentiableAt (by simp)).smul_const _)).add
    (((S.delta_smooth i).differentiableAt (by simp)).smul_const _)

theorem interacts_iff :
    S.Interacts m A κ ↔ ∃ Λ, (S.ambient m A).Solution g κ Λ := by
  rw [← Model.coupled_iff]
  exact ⟨fun h => ⟨h.positive,S.ambient_geometry m A,h.free,h.rays⟩,
    fun h => ⟨h.1,h.2.2.1,h.2.2.2⟩⟩

theorem Interacts.smooth (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    DifferentiableAt ℝ (S.electric A) x :=
  S.β.toContinuousLinearMap.differentiableAt.comp x ((h.free x i).2.1 S.k)

end Sheet
end
end Radar.Optics
