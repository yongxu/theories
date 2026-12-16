import RayTrace

/-! After the light tests, the part left in Einstein's equation is a
scalar. Its derivative in each direction equals the corresponding
component of the stress divergence times the coupling. -/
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

def remainder (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (T : Field U V)
    (κ : ℝ) (x : U) := Patch.halfTrace e a b (F.ricci p) x -
      Patch.residual (F.ricci p) T κ x (1,0) (1,0)

variable {T : Field U V} {κ : ℝ} (d : (F.patch p).Smooth T)
  (sym : ∀ y ∈ F.region, ∀ u v, T y u v = T y v u)
  (light : (F.patch p).Nine e a b (F.ricci p) T κ)

include d in
theorem differentiable_remainder (κ : ℝ) (i : x ∈ F.region) :
    DifferentiableAt ℝ (F.remainder p T κ) x :=
  ((F.patch p).smooth_trace e a b (F.ricci_differentiable p) i).sub
    ((F.patch p).smooth_residual κ (F.ricci_differentiable p) d _ i _ _)

include d sym light in
theorem balance_derivative (i : x ∈ F.region) (v : W) :
    F.D v (F.remainder p T κ) x = κ * (F.patch p).div e a b T x v := by
  let f := fun y => Patch.residual (F.ricci p) T κ y (1,0) (1,0)
  have e₁ (y) (h : y ∈ F.region) :
      Patch.residual (F.ricci p) T κ y = f y • g.tensor := by
    apply (p.nine _ ?_).mp
    · exact fun z => sub_eq_zero.mpr (light y h z)
    intro u v
    simp only [Patch.residual,LinearMap.sub_apply,LinearMap.smul_apply,
      F.ricci_sym p h u v,sym y h u v]
  have s := F.ricci_differentiable p
  have da := (F.patch p).smooth_trace e a b s i
  have db : DifferentiableAt ℝ f x := (F.patch p).smooth_residual κ s d _ i _ _
  have t := (F.patch p).linear_div e a b κ s d i v
  rw [(F.patch p).metric_div p e₁ i db,F.contracted_bianchi p x i] at t
  calc
    _ = (F.patch p).along (Patch.halfTrace e a b (F.ricci p)) x v -
        (F.patch p).along f x v :=
      DFunLike.congr_fun (da.hasFDerivAt.sub db.hasFDerivAt).fderiv (F.vec x v)
    _ = _ := by rw [t];ring

theorem remainder_ray {k : W} {r L : ℝ} (n : g.tensor k k = 0)
    (source : ∀ u v, T x u v = r * g.tensor k u * g.tensor k v)
    (eq : ∀ u v, F.ricci p x u v = L*g.tensor u v + κ*r*g.tensor k u*g.tensor k v) :
    F.remainder p T κ x = L := by
  rw [remainder,ray_half p n eq,Patch.residual,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,eq,source,g.clock_unit]
  ring
end LocalFrame
end
end Radar
