import NineRays
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Raise a covector in the measured basis. The signs are those
of the transmission cone. -/
namespace Radar.Metric
noncomputable section
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
local notation "W" => ℝ × V

theorem nondegenerate (g : Metric V) {z w : W} (h : ∀ y, g.tensor z y = g.tensor w y) :
    z = w := by
  apply Prod.ext
  · simpa [tensor_apply] using h (1,0)
  · have q : g.dot (z.2-w.2) (z.2-w.2) = 0 := by
      have d := h (0,z.2-w.2)
      simp only [tensor_apply,mul_zero] at d
      rw [map_sub g.dot,LinearMap.sub_apply]
      linarith
    rw [g.square,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at q
    exact q

def raised (e a b : V) (f : W → ℝ) : W :=
  f (1,0) • ((1,0) : W) - f (0,e) • ((0,e) : W) -
    f (0,a) • ((0,a) : W) - f (0,b) • ((0,b) : W)

include p in
theorem Basis3.lower (f : W →ₗ[ℝ] ℝ) (w : W) :
    g.tensor (raised e a b f) w = f w := by
  rw [raised]
  conv_rhs => rw [p.expand_four w]
  simp only [map_add,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,tensor_apply,map_zero,LinearMap.zero_apply,one_mul,zero_mul]
  ring

include p in
theorem Basis3.finite : FiniteDimensional ℝ V :=
  Module.finite_of_finrank_pos (by rw [Three.rank (g := g) ⟨e,a,b,p⟩]; decide)

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : U}

include p in
theorem Basis3.linear_smooth (A : W →ₗ[ℝ] Y) {f : U → W} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => A (f y)) x := by
  haveI := p.finite
  exact A.toContinuousLinearMap.contDiff.contDiffAt.comp x h

include p in
theorem Basis3.clm_smooth {A : U → W →L[ℝ] Y}
    (smooth : ∀ u, ContDiffAt ℝ ∞ (fun y => A y u) x) : ContDiffAt ℝ ∞ A x := by
  haveI := p.finite
  let coord (w : W) := (g.tensor w).toContinuousLinearMap
  have changes (w : W) :
      ContDiffAt ℝ ∞ (fun y => (coord w).smulRight (A y w)) x := by
    exact ((ContinuousLinearMap.smulRightL ℝ (W) Y) (coord w)).contDiff.contDiffAt.comp x
      (smooth w)
  convert (((changes (1,0)).sub (changes (0,e))).sub (changes (0,a))).sub
    (changes (0,b)) using 1
  funext y
  apply ContinuousLinearMap.ext
  intro z
  change A y z = _
  conv_lhs => rw [p.expand_four z]
  simp only [map_add,map_smul]
  simp [coord,tensor_apply]

end
end Radar.Metric
