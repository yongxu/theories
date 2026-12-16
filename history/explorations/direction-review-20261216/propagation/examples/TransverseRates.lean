import ScreenRate

/-! The field commutes with the raised Ricci tensor.
Where the expanding directions have nonzero response,
a missing direction and an expanding one give different rates. -/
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

private theorem side_only (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (u : S.α v = 0) :
    g.tensor (A x (Y x v)) (A x v) =
      Z x * g.tensor (S.P (A x v)) (A x v) := by
  rw [← h.commute i v,S.lower_Ric,S.contracted,h.screen i u,S.h_apply]
  ring

theorem Interacts.missing_rate (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (n : S.Passive w) (a : Z x ≠ 0) :
    (S.frame m).D S.k (imageSquare g A w) x = 0 := by
  have b := side_only h i n.first
  rw [n.quiet,map_zero,map_zero,LinearMap.zero_apply] at b
  rw [h.side_rate i n.first,n.missing,map_zero,map_zero,LinearMap.zero_apply,
    (mul_eq_zero.mp b.symm).resolve_left a,zero_add,mul_zero]

theorem Interacts.expanding_rate (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (a : Z x ≠ 0) :
    (S.frame m).D S.k (imageSquare g A S.a) x = -4*S.δ x*imageSquare g A S.a x := by
  have b := side_only h i S.ka
  rw [S.raised_a,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at b
  rw [h.side_rate i S.ka,S.pa,← mul_left_cancel₀ a b]
  unfold imageSquare
  ring

theorem Interacts.side_comparison (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (n : S.Passive w) (a : Z x ≠ 0) :
    (S.frame m).D S.k Z x = -4*κ*S.δ x*imageSquare g A S.a x := by
  have d := h.image_diff i w
  have t := h.image_diff i S.a
  have z : (S.frame m).D S.k Z x = (S.frame m).D S.k
      (fun y => κ * imageSquare g A w y * (g.tensor w w)⁻¹ + κ * imageSquare g A S.a y) x :=
    (S.frame m).D_congr i (fun y j => by rw [h.active j,h.passive j n,div_eq_mul_inv]; rfl) _
  rw [z]
  have b := S.point m (((d.const_mul κ).mul_const (g.tensor w w)⁻¹).add (t.const_mul κ)) S.k
  have e := b.unique ((((S.point m d S.k).const_mul κ).mul_const (g.tensor w w)⁻¹).add
    ((S.point m t S.k).const_mul κ))
  rw [h.missing_rate i n a,h.expanding_rate i a] at e
  exact e.trans (by ring)

end Sheet
end
end Radar.Optics
