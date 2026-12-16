import OrderEither

/-! Every detour leaving a ball contains an intermediate event at the
prescribed radius. The cut may cross a join in the path. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U}

namespace LocalFrame
variable {y : U}

theorem between {R : ℝ} (f : U → ℝ) (hf : Continuous f)
    (d : F.Reaches g x y) (a : f x ≤ R) (b : R ≤ f y) :
    ∃ z, F.Reaches g x z ∧ F.Reaches g z y ∧ f z = R := by
  induction d with
  | @join x y z l r u v =>
    rcases le_total R (f y) with j|j
    · obtain ⟨w,p,q,h⟩ := u a j
      exact ⟨w,p,.join q r,h⟩
    obtain ⟨w,p,q,h⟩ := v j b
    exact ⟨w,.join l p,q,h⟩
  | segment c v i p k =>
    have h : ContinuousOn (f ∘ c) (Icc 0 1) :=
      fun t j => (hf.continuousAt.comp (p t j).continuousAt).continuousWithinAt
    obtain ⟨t,u,e⟩ := intermediate_value_Icc zero_le_one h
      (show R ∈ Icc (f (c 0)) (f (c 1)) from ⟨a,b⟩)
    exact ⟨c t,piece i p k le_rfl u.1 u.2,piece i p k u.1 u.2 le_rfl,e⟩

end LocalFrame
end
end Radar
