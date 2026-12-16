import OpenDirections

/-! In a Lorentz space a null vector orthogonal to k
is a multiple of k. A nonzero direction outside both k and l
has negative square if it is orthogonal to both. -/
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

theorem k_nonzero (S : Sheet g) : S.k ≠ 0 := by
  intro o
  have h := S.lk
  rw [o,map_zero] at h
  exact zero_ne_one h

private theorem zero_space (t : x.1 = 0) :
    g.tensor x x = -‖x.2‖^2 := by
  rw [Metric.tensor_apply,g.square,t]
  ring

private theorem zero_null (t : x.1 = 0) (a : g.tensor x x = 0) : x = 0 := by
  rw [zero_space (g := g) t,neg_eq_zero,sq_eq_zero_iff,norm_eq_zero] at a
  exact Prod.ext t a

theorem k_time (S : Sheet g) : S.k.1 ≠ 0 :=
  fun t => S.k_nonzero (zero_null t S.kk)

private theorem reduced (h : S.α v = 0) :
    g.tensor (v - (v.1/S.k.1) • S.k) (v - (v.1/S.k.1) • S.k) = g.tensor v v ∧
      (v - (v.1/S.k.1) • S.k).1 = 0 := by
  have n := S.kk
  unfold α at h n
  constructor
  · simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      h,n,g.tensor_symm v S.k]
    ring
  change v.1 - v.1/S.k.1 * S.k.1 = 0
  rw [div_mul_cancel₀ _ S.k_time,sub_self]

theorem normal_sign (h : S.α v = 0) : g.tensor v v ≤ 0 := by
  obtain ⟨e,t⟩ := reduced h
  rw [← e,zero_space t]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem along_k (h : S.α v = 0) (z : g.tensor v v = 0) : v = S.β v • S.k := by
  obtain ⟨e,t⟩ := reduced h
  have b := sub_eq_zero.mp (zero_null t (e.trans z))
  have a := congrArg S.β b
  rw [map_smul,S.lk,smul_eq_mul,mul_one] at a
  rw [a]
  exact b

theorem normal_strict (h : S.α v = 0) (l : S.β v = 0) (b : v ≠ 0) :
    g.tensor v v < 0 := by
  apply lt_of_le_of_ne (normal_sign h)
  intro z
  have a := along_k h z
  rw [l,zero_smul] at a
  exact b a

end Sheet
end
end Radar.Optics
