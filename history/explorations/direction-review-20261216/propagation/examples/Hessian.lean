import Lens

/-! Obtain a gradient from the rate itself. The transverse null
observations determine the trace-free part of its derivative. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

def grad (e a b : V) (x : W) := Metric.raised e a b (fderiv ℝ A.rate x)

include p in
theorem gradient : A.Gradient g (A.grad e a b) := by
  constructor
  · intro y h
    have t := (A.smooth _ h).fderiv_right (m := ∞) (by simp)
    have d (u : W) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ A.rate x u • u) y :=
      (t.clm_apply contDiffAt_const).smul contDiffAt_const
    exact (((d (1,0)).sub (d (0,e))).sub (d (0,a))).sub (d (0,b))
  · intro y _ u
    exact (p.lower (fderiv ℝ A.rate y).toLinearMap u).symm

variable {A} {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B)
include d

include p in
theorem Gradient.second (h : x ∈ A.region) (u v : W) :
    fderiv ℝ (fderiv ℝ A.rate) x u v = g.tensor (fderiv ℝ B x u) v := by
  have eq := A.flat.frame.D_congr h (f := fun y => fderiv ℝ A.rate y v)
    (g := fun y => g.tensor v (B y))
    (fun y hy => (d.2 y hy v).trans (g.tensor_symm _ _)) u
  have t := (A.smooth _ h).fderiv_right (m := ∞) (by simp)
  rw [A.flat.frame.D_fixed t,A.flat.frame.D_tensor p (d.1 _ h),
    LocalFrame.D,LocalFrame.D,A.flat.vec h,g.tensor_symm v] at eq
  simpa only [flat,one_smul] using eq

include p in
theorem Gradient.sym (h : x ∈ A.region) (u v : W) :
    g.tensor (fderiv ℝ B x u) v = g.tensor (fderiv ℝ B x v) u := by
  rw [← d.second p h,← d.second p h]
  exact (A.smooth _ h).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr le_top) u v

def traceClock (g : Metric V) (B : W → W) (x : W) :=
  g.tensor (fderiv ℝ B x (1,0)) (1,0)

theorem Gradient.scalar (h : x ∈ A.region)
    (light : ∀ i, let k := Metric.rays e a b i; A.frame.ricci p x k k = 0)
    (u : W) : fderiv ℝ B x u = traceClock g B x • u := by
  let Q := g.tensor.comp (fderiv ℝ B x).toLinearMap
  have tests : ∀ i, Q (Metric.rays e a b i) (Metric.rays e a b i) = 0 := by
    intro i
    have z := (d.focus p h _ (p.lightlike i).1 (p.lightlike i).2).symm.trans (light i)
    exact (mul_eq_zero.mp z).resolve_left (mul_pos zero_lt_two (A.positive _ h)).ne'
  have m := (p.nine Q (d.sym p h)).mp tests
  apply g.nondegenerate
  intro v
  rw [map_smul,LinearMap.smul_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun m u) v

end
end Radar.Ruler
