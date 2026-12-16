import ScalarDerivative
import Primitive

/-! Integrate the scalar derivative twice on a connected open
patch. No straight segment between two arbitrary points of the
region is assumed to stay in the patch. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

private theorem offset {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f j : (ℝ × V) → Y}
    (a : ∀ y ∈ A.region, DifferentiableAt ℝ f y)
    (b : ∀ y ∈ A.region, DifferentiableAt ℝ j y)
    (eq : ∀ y ∈ A.region, ∀ v, fderiv ℝ f y v = fderiv ℝ j y v) :
    ∃ c, ∀ y ∈ A.region, f y = c + j y := by
  have z (y) (hy : y ∈ A.region) : fderiv ℝ (fun w => f w - j w) y = 0 := by
    change fderiv ℝ (f-j) y = 0
    rw [((a y hy).hasFDerivAt.sub (b y hy).hasFDerivAt).fderiv]
    exact sub_eq_zero.mpr (ContinuousLinearMap.ext (eq y hy))
  obtain ⟨c,t⟩ := A.opened.exists_is_const_of_fderiv_eq_zero A.connected
    (f := fun w => f w - j w)
    (fun y hy => ((a y hy).sub (b y hy)).differentiableWithinAt) (fun {y} hy => z y hy)
  exact ⟨c,fun y hy => sub_eq_iff_eq_add.mp (t y hy)⟩

theorem shape (light : ∀ y ∈ A.region, ∀ i,
    let k := Metric.rays e a b i; A.frame.ricci p y k k = 0) :
    ∃ (c : ℝ) (u : W) (r : ℝ), ∀ y ∈ A.region, A.rate y = potential g u c y + r := by
  let B := A.grad e a b
  have d : A.Gradient g B := A.gradient p
  obtain ⟨c,t⟩ := d.uniform p (fun _ hy => d.scalar p hy (light _ hy))
  have m (y : W) : DifferentiableAt ℝ (profile 0 c) y := by
    change DifferentiableAt ℝ ((fun _ => (0:W)) + c • (id : (W) → W)) y
    exact (differentiableAt_const _).add (differentiableAt_id.const_smul c)
  obtain ⟨u,s⟩ := A.offset (fun y hy => (d.1 y hy).differentiableAt (by simp))
    (fun y _ => m y) (fun y hy v => (t y hy v).trans (profile_derivative 0 c y v).symm)
  have r (y) (hy : y ∈ A.region) (v : W) : fderiv ℝ A.rate y v = fderiv ℝ (potential g u c) y v := by
    rw [d.2 y hy,s y hy,(step p u c y).fderiv,Metric.Basis3.read]
    simp only [profile,zero_add]
  obtain ⟨j,v⟩ := A.offset (fun y hy => (A.smooth _ hy).differentiableAt (by simp))
    (fun y _ => (step p u c y).differentiableAt) r
  exact ⟨c,u,j,fun y hy => (v y hy).trans (add_comm _ _)⟩

end
end Radar.Ruler
