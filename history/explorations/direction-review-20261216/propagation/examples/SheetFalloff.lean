import SheetSlices
import SheetPulse

/-! The equations determine an inverse radius factor and constancy
over the other coordinates of each wavefront. This argument starts
with an arbitrary differentiable amplitude on the whole region. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable (q : (ℝ × V) → ℝ) (f : ℝ → ℝ)

def strength (x : W) := f (S.α x) * S.δ x
def leveled (x : W) := S.β x * q x

theorem leveled_diff (d : DifferentiableAt ℝ q x) :
    DifferentiableAt ℝ (S.leveled q) x :=
  (S.beta_smooth.differentiable (by simp) x).mul d

theorem leveled_rate (i : x ∈ S.zone) (d : DifferentiableAt ℝ q x) (u : W) :
    (S.frame m).D u (S.leveled q) x = S.β x*S.gradientTerm m q x u := by
  have a := S.point m (S.beta_smooth.differentiable (by simp) x) u
  have b := S.point m d u
  have eq := (S.point m (S.leveled_diff q d) u).unique (a.mul b)
  rw [S.D_radius m i] at eq
  simp only [zero_smul,add_zero] at eq
  rw [eq,gradientTerm,← S.scaled]
  change _ = S.β x*((S.frame m).D u q x + _)
  linear_combination -(q x * S.speed m x u) * S.cancels i

theorem of_free (d : ∀ z ∈ S.zone, DifferentiableAt ℝ q z)
    (law : ∀ z ∈ S.zone, S.Free m q z) :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ EqOn q (S.strength F) S.zone := by
  have c := fun z h => S.leveled_diff q (d z h)
  refine ⟨S.sectionAt (S.leveled q),S.section_diff c,?_⟩
  intro z h
  have r (y : W) (i : y ∈ S.zone) : DifferentiableAt ℝ (S.leveled q) y ∧
      ∀ v, S.α v = 0 → (S.frame m).D v (S.leveled q) y = 0 := by
    obtain ⟨t,p⟩ := ((S.source_free m q i (d y i)).mp (law y i)).1
    refine ⟨c y i,fun v j => ?_⟩
    rw [S.leveled_rate m q i (d _ i),p,j,mul_zero,mul_zero]
  rw [strength,← S.on_slices m r h,leveled,mul_comm (S.β z),mul_assoc,S.cancels h,mul_one]

theorem differentiable (h : x ∈ S.zone) (t : DifferentiableAt ℝ f (S.α x)) :
    DifferentiableAt ℝ (S.strength f) x :=
  (t.comp x (S.alpha_smooth.differentiable (by simp) x)).mul
    ((S.delta_smooth h).differentiableAt (by simp))

theorem has_profile (h : x ∈ S.zone) (t : DifferentiableAt ℝ f (S.α x)) :
    S.ProfileAt m (S.strength f) x := by
  refine ⟨deriv f (S.α x)*S.δ x,fun v => ?_⟩
  have a := S.point m (t.comp x (S.alpha_smooth.differentiable (by simp) x)) v
  have d := S.point m ((S.delta_smooth h).differentiableAt (by simp)) v
  have q := S.point m (S.differentiable f h t) v
  change (S.frame m).D v (S.strength f) x + _ = _
  rw [q.unique (a.mul d),S.D_delta m h,show f ∘ ⇑S.α = fun y => f (S.α y) from rfl,S.D_profile m t h]
  simp only [zero_smul,add_zero,strength]
  ring

theorem frees (h : x ∈ S.zone) (t : DifferentiableAt ℝ f (S.α x)) (n : S.active = 2) :
    S.Free m (S.strength f) x :=
  (S.source_free m _ h (S.differentiable f h t)).mpr ⟨S.has_profile m f h t,.inl n⟩

end Sheet
end
end Radar.Optics
