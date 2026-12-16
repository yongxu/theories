import OrderReturn

/-! Instead of covering the intermediate events in the target, one
may independently know that its own order intervals shrink. -/
namespace Radar.Overlap
noncomputable section
open Filter Topology Set LocalFrame
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

variable {C : Overlap F H}

theorem readable_target (C : Overlap F H) {g : Metric V}
    (s : ∀ {x y}, F.Reaches g x y → H.Reaches g (C.atPoint x) (C.atPoint y))
    (i : x ∈ F.region) (a : F.Readable g x v) :
    H.Readable g (C.atPoint x) (fderiv ℝ C.atPoint x v) := by
  obtain ⟨c,h,r,u⟩ := a
  subst x
  exact ⟨C.atPoint ∘ c,rfl,
    ((C.smooth _ i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ r,
    u.mono fun _ b => s b⟩

def Covers (C : Overlap F H) (g : Metric V) := C.Filled g ∨ H.Tight g

namespace SameOrder
variable (a : C.SameOrder g)
include a

theorem preserves (short : F.Tight g) (condition : C.Covers g) (i : x ∈ F.region)
    (v : U) (h : F.causal g x v) :
    H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v) := by
  rcases condition with cover|t
  · exact a.pushes short cover i v h
  have r := (causal_closed H g (C.atPoint x)).preimage (fderiv ℝ C.atPoint x).continuous
  exact closure_minimal (fun _ z => t.causal_of_readable (C.inside _ i)
    (readable_target C a.carry i z)) r (tangent_limit h i)

theorem at_event (short : F.Tight g) (condition : C.Covers g) (i : x ∈ F.region)
    (time : ∃ w, ‖(C.pushed x w).2‖ < (C.pushed x w).1) (v : U) :
    F.causal g x v ↔ H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v) :=
  ⟨a.preserves short condition i v,a.reflects short i time⟩

theorem same_cones (short : F.Tight g) (condition : C.Covers g) (time : C.HasTimeImage) :
    C.SameCones g := fun _ i => a.at_event short condition i (time _ i)

end SameOrder
end
end Radar.Overlap
