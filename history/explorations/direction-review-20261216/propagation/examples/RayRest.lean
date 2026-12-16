import RayDivergence

/-! Recover the derivative of the residual scalar from one
transverse direction. Its differential annihilates the wavefront. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame
open Maxwell

variable {r : U → ℝ} {k t : ℝ × V}
  (src : ∀ y ∈ F.region, F.AlongRay p y k (r y))
  (kk : g.tensor k k = 0) (tk : g.tensor t k = 1) (tt : g.tensor t t = 0)
include src kk tk

theorem complete_ray (i : x ∈ F.region) (v w : W) :
    F.ricci p x v w =
    F.ricci p x t k * g.tensor v w + r x * g.tensor k v * g.tensor k w := by
  obtain ⟨L,h⟩ := src x i
  rw [h,h,tk,kk,mul_zero,add_zero,mul_one]

include tt in
theorem side_rest (i : x ∈ F.region) (geo : ∃ c : ℝ, F.omega p x k k = c • k) (v : W)
    (hv : g.tensor k v = 0) : F.D v (fun y => F.ricci p y t k) x = 0 := by
  let T : Field U V := fun y => r y • flux g k
  have z (y : U) (_ : y ∈ F.region) (u v : W) : T y u v =
      r y * g.tensor k u * g.tensor k v := by
    simp only [T,LinearMap.smul_apply,smul_eq_mul,flux_apply,mul_assoc]
  have h {y} (j : y ∈ F.region) := complete_ray p src kk tk j
  have d : (F.patch p).Smooth T := by
    intro y j u v
    have a : DifferentiableAt ℝ r y := by
      apply (F.ricci_differentiable p _ j t t).congr_of_eventuallyEq
      filter_upwards [F.opened.mem_nhds j] with b m
      rw [h m,tt,g.tensor_symm k t,tk]
      ring
    exact a.mul_const _
  have sym : ∀ y ∈ F.region, ∀ u v, T y u v = T y v u := by
    intro y j u v
    rw [z y j,z y j]
    ring
  have law : (F.patch p).Nine e a b (F.ricci p) T 1 := by
    intro y j u
    dsimp only
    rw [h j,z y j,(p.lightlike u).2,mul_zero,zero_add,one_mul]
  have q (y : U) (j : y ∈ F.region) : F.remainder p T 1 y = F.ricci p y t k := by
    apply remainder_ray p kk (z y j)
    intro u v
    rw [h j,one_mul]
  rw [← F.D_congr i q,balance_derivative p d sym law i,side_div p z i geo v hv,mul_zero]

end LocalFrame
end
end Radar
