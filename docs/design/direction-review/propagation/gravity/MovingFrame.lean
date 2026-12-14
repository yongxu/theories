import NullForm
import Coordinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! On a connected chart use a moving orthonormal frame. The
connection coefficients are input, with metric compatibility.
Compute divergence rather than postulating its value on f times
the metric. The identification of a field as Ricci is separate. -/
namespace Radar
noncomputable section
open Filter Topology
variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : Metric V}

abbrev Field (U V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  U → Form (ℝ × V)

structure Patch (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (g : Metric V) where
  region : Set U
  opened : IsOpen region
  connected : IsPreconnected region
  frame : U → ((ℝ × V) ≃ₗ[ℝ] U)
  connection : U → ((ℝ × V) →ₗ[ℝ] (ℝ × V) →ₗ[ℝ] (ℝ × V))
  compatible : ∀ x ∈ region, ∀ u v w,
    g.tensor (connection x u v) w + g.tensor v (connection x u w) = 0

namespace Patch
variable (P : Patch U g) (e a b : V)

def Smooth (A : Field U V) :=
  ∀ x ∈ P.region, ∀ u v, DifferentiableAt ℝ (fun y => A y u v) x

def along (f : U → ℝ) (x : U) (v : ℝ × V) :=
  fderiv ℝ f x (P.frame x v)

def cov (A : Field U V) (x : U) (u v w : ℝ × V) :=
  P.along (fun y => A y v w) x u -
    A x (P.connection x u v) w - A x v (P.connection x u w)

def div (A : Field U V) (x : U) (w : ℝ × V) :=
  P.cov A x (1,0) (1,0) w - P.cov A x (0,e) (0,e) w -
    P.cov A x (0,a) (0,a) w - P.cov A x (0,b) (0,b) w

def halfTrace (R : Field U V) (x : U) :=
  (1/2:ℝ) * (R x (1,0) (1,0) - R x (0,e) (0,e) -
    R x (0,a) (0,a) - R x (0,b) (0,b))

def residual (R T : Field U V) (κ : ℝ) : Field U V := fun x => R x - κ • T x

theorem smooth_residual {R T : Field U V} (κ : ℝ) (r : P.Smooth R) (t : P.Smooth T) :
    P.Smooth (residual R T κ) := by
  intro x h u v
  exact (r x h u v).sub ((t x h u v).const_mul κ)

theorem smooth_trace {R : Field U V} (r : P.Smooth R) {x : U} (h : x ∈ P.region) :
    DifferentiableAt ℝ (halfTrace e a b R) x :=
  ((((r x h _ _).sub (r x h _ _)).sub (r x h _ _)).sub (r x h _ _)).const_mul _

theorem linear_cov {R T : Field U V} (κ : ℝ) (r : P.Smooth R) (t : P.Smooth T)
    {x : U} (h : x ∈ P.region) (u v w : ℝ × V) :
    P.cov (residual R T κ) x u v w = P.cov R x u v w - κ*P.cov T x u v w := by
  have d := ((r x h v w).hasFDerivAt.sub ((t x h v w).hasFDerivAt.const_mul κ)).fderiv
  have q : P.along (fun y => residual R T κ y v w) x u =
      P.along (fun y => R y v w) x u - κ*P.along (fun y => T y v w) x u :=
    DFunLike.congr_fun d (P.frame x u)
  simp only [cov,q]
  simp only [residual,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem linear_div {R T : Field U V} (κ : ℝ) (r : P.Smooth R) (t : P.Smooth T)
    {x : U} (h : x ∈ P.region) (w : ℝ × V) :
    P.div e a b (residual R T κ) x w = P.div e a b R x w - κ*P.div e a b T x w := by
  simp only [div,P.linear_cov κ r t h]
  ring

theorem metric_cov {A : Field U V} {f : U → ℝ}
    (equal : ∀ x ∈ P.region, A x = f x • g.tensor)
    {x : U} (h : x ∈ P.region) (df : DifferentiableAt ℝ f x) (u v w : ℝ × V) :
    P.cov A x u v w = g.tensor v w * P.along f x u := by
  have loc : (fun y => A y v w) =ᶠ[𝓝 x] (fun y => g.tensor v w * f y) := by
    filter_upwards [P.opened.mem_nhds h] with y hy
    rw [equal y hy,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  have d := ((df.hasFDerivAt.const_mul (g.tensor v w)).congr_of_eventuallyEq loc).fderiv
  have q : P.along (fun y => A y v w) x u = g.tensor v w * P.along f x u :=
    DFunLike.congr_fun d (P.frame x u)
  rw [cov,q,equal x h]
  simp only [LinearMap.smul_apply,smul_eq_mul]
  linarith [congrArg (fun z => f x*z) (P.compatible x h u v w)]

end Patch
end
end Radar
