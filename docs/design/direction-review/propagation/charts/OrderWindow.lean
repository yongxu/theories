import OrderCone
import Conformal

/-! Send and reflect endpoint answers. All intermediates in target
intervals must be represented. A surjective comparison suffices.
There is no assumed inverse or tangent identification. -/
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

def SameOrder (C : Overlap F H) (g : Metric V) :=
  ∀ x ∈ F.region, ∀ y ∈ F.region, F.Reaches g x y ↔
    H.Reaches g (C.atPoint x) (C.atPoint y)

def Filled (C : Overlap F H) (g : Metric V) :=
  ∀ x ∈ F.region, ∀ y ∈ F.region, ∀ z, H.Reaches g (C.atPoint x) z →
    H.Reaches g z (C.atPoint y) → z ∈ C.atPoint '' F.region

theorem filled_of_onto (g : Metric V) (c : SurjOn C.atPoint F.region H.region) :
    C.Filled g := fun _ _ _ _ _ h _ => c (endpoints h).2

namespace SameOrder
variable (p : C.SameOrder g)
include p

theorem carry (path : F.Reaches g x y) : H.Reaches g (C.atPoint x) (C.atPoint y) :=
  (p _ (endpoints path).1 _ (endpoints path).2).mp path

theorem sends (short : F.Tight g) (full : C.Filled g) (i : x ∈ F.region)
    (r : F.Readable g x v) :
    H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v) := by
  obtain ⟨c,j,h,u⟩ := r
  have s : Tendsto c (𝓝[>] 0) (𝓝 x) := j ▸
    (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have diff := (C.smooth x i).differentiableAt (by simp)
  have a : HasDerivAt (C.atPoint ∘ c) (fderiv ℝ C.atPoint x v) 0 := by
    have k := diff.hasFDerivAt
    rw [← j] at k
    simpa only [j] using k.comp_hasDerivAt 0 h
  apply from_windows (C.inside _ i) (congrArg C.atPoint j) a
    (u.mono fun _ z => p.carry z)
  intro N b
  have e := diff.continuousAt.preimage_mem_nhds b
  filter_upwards [s.eventually (short x i _ e),u] with t l m
  intro z left right
  have k := (endpoints m).2
  obtain ⟨y,o,rfl⟩ := full _ i _ k _ left right
  exact l y ((p _ i _ o).mpr left) ((p _ o _ k).mpr right)

theorem pushes (short : F.Tight g) (full : C.Filled g) (i : x ∈ F.region)
    (v : U) (h : F.causal g x v) :
    H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v) := by
  have a := (causal_closed H g (C.atPoint x)).preimage (fderiv ℝ C.atPoint x).continuous
  exact closure_minimal (fun _ z => p.sends short full i z) a (tangent_limit h i)

end SameOrder
end
end Radar.Overlap
