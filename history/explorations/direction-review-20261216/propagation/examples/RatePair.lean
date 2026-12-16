import AlignedRicci

/-! Differentiate a component that vanishes near the event.
The moving vector contributes to the result. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

theorem component_rate (i : x ∈ F.region) (v z : W) :
    F.D v (fun y => g.tensor z (A.grad p y)) x =
    g.tensor (F.omega p x v z) (A.grad p x) + g.tensor z (A.hess p x v) := by
  rw [A.hess_apply,map_add,F.D_tensor p (A.regular p i)]
  linarith only [F.metric p x v z (A.grad p x)]

theorem orthogonal (i : x ∈ F.region) (v z : W)
    (h : ∀ᶠ y in 𝓝 x, g.tensor z (A.grad p y) = 0) :
    g.tensor (F.omega p x v z) (A.grad p x) + g.tensor z (A.hess p x v) = 0 := by
  have r : (fun y => g.tensor z (A.grad p y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := h
  rw [← A.component_rate p i,D,r.fderiv_eq]
  simp

theorem stationary (x : U) (h : ∀ᶠ y in 𝓝 x, A.grad p y = 0) (v : W) :
    A.hess p x v = 0 := by
  have r : A.grad p =ᶠ[𝓝 x] fun _ => (0:W) := h
  rw [A.hess_apply,D,r.fderiv_eq,r.eq_of_nhds]
  simp

theorem uniform (h : ∀ y ∈ F.region, A.grad p y = 0) :
    ∃ c, ∀ y ∈ F.region, A.rate y = c := by
  apply (F.patch p).constant_from_gradient
  · exact fun y i => (A.smooth i).differentiableAt (by simp)
  intro y i v
  change F.D v A.rate y = 0
  rw [A.gradient p,h y i,map_zero,LinearMap.zero_apply]

end LocalFrame.Units
end
end Radar
