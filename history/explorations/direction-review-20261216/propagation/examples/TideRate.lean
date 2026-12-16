import TransverseRates

/-! An independent geometric derivative. It follows directly
from the potential in the metric, even if no field is present. -/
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

local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)

theorem side_diff (S : Sheet g) (m : Potential) (i : x ∈ S.zone) :
    DifferentiableAt ℝ (S.sideRic m) x := by
  have d := (S.delta_smooth i).differentiableAt (by simp)
  have b := (S.b_smooth m i).differentiableAt (by simp)
  have c := (S.c_smooth m i).differentiableAt (by simp)
  exact ((b.mul d).sub ((c.mul d).const_mul _)).const_mul _

theorem side_derivative (S : Sheet g) (m : Potential) (i : x ∈ S.zone) :
    (S.frame m).D S.k (S.sideRic m) x =
      2*S.δ x*(S.baseRic m x - S.sideRic m x) := by
  have d := S.point m ((S.delta_smooth i).differentiableAt (by simp)) S.k
  have b := S.point m ((S.b_smooth m i).differentiableAt (by simp)) S.k
  have c := S.point m ((S.c_smooth m i).differentiableAt (by simp)) S.k
  have a := S.point m (S.side_diff m i) S.k
  rw [a.unique (((b.mul d).sub ((c.mul d).const_mul (S.active-1))).const_mul 2),
    S.D_delta m i,S.D_b m i,S.D_c m i]
  simp only [zero_smul,add_zero,baseRic,sideRic,weight,cross,slope,Γ,speed,
    S.R_apply,S.kk,S.lk]
  ring

theorem Interacts.geometric_rate (h : S.Interacts m A κ) (i : x ∈ S.zone) :
    (S.frame m).D S.k Z x =
      2*S.δ x*κ*((q x)^2 - imageSquare g A S.a x) := by
  rw [S.side_derivative m i,h.active i]
  unfold offset imageSquare
  ring

end Sheet
end
end Radar.Optics
