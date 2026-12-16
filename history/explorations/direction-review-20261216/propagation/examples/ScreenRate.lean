import RadialRate

/-! A sideways column changes for two reasons. Its own
input may expand, and its output may point into an expanding
direction. The Maxwell cyclic identity supplies both terms. -/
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

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

def imageSquare (g : Metric V) (A : W → (Op)) (v x : W) := g.tensor (A x v) (A x v)

theorem Interacts.image_diff (h : S.Interacts m A κ) (i : x ∈ S.zone) (v : W) :
    DifferentiableAt ℝ (imageSquare g A v) x :=
  (pair_deriv g ((h.free x i).2.1 v) ((h.free x i).2.1 v)).differentiableAt

private theorem image_rate (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (d : Read (S.frame m) (S.Ω m x) g x A T) (v : W) :
    (S.frame m).D S.k (imageSquare g A v) x = 2*g.tensor (T v S.k) (A x v) := by
  have a := (h.free x i).2.1
  have t := (Source.raise (S.levi m i) a).mp d S.k v
  rw [S.radial_parallel,S.radial_parallel,map_zero,add_zero,sub_zero] at t
  unfold imageSquare
  rw [t,g.tensor_symm _ (A x v),LocalFrame.D,(pair_deriv g (a v) (a v)).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap',LocalFrame.D]
  ring

private theorem radial_entry (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (d : Read (S.frame m) (S.Ω m x) g x A T) (v : W) (u : S.α w = 0) :
    g.tensor (T S.k v) w = S.δ x *
      (q x*g.tensor (S.P v) w - g.tensor (A x (S.P v)) w) := by
  unfold α at u
  simp only [h.radial_column i d,map_add,map_smul,map_sub,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,u,mul_zero,zero_add]

theorem Interacts.side_rate (h : S.Interacts m A κ) (i : x ∈ S.zone) (r : S.α v = 0) :
    (S.frame m).D S.k (imageSquare g A v) x =
      -2*S.δ x*(g.tensor (A x (S.P v)) (A x v) + g.tensor (S.P (A x v)) (A x v)) := by
  obtain ⟨s,_,T,d,c,_⟩ := h.free x i
  have b := signed (F := S.frame m) i (fun y j => (h.free y j).1) d
  rw [image_rate h i d,← Source.exchange b c,Source.along,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,
    Source.adjoint,g.tensor_symm v (T S.k (A x v)),radial_entry h i d v (h.screen i r),
    radial_entry h i d (A x v) r,S.sym (A x v),g.tensor_symm (A x v) (S.P v),
    s (S.P (A x v)) v]
  ring

end Sheet
end
end Radar.Optics
