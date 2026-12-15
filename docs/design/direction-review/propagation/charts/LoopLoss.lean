import LoopSquare

/-! Global reachability can be identical for smooth frames with
incompatible futures. This cyclic relation is not a partial order. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

namespace Loop
variable [FiniteDimensional ℝ V] {e a b : V} (p : g.Basis3 e a b) (r : ℝ)

theorem universal (h : 1 ≤ r) (x y : W) : (frame p r).Reaches g x y := by
  obtain ⟨t,e⟩ := arrival p r x.1 x.2 y.2
  exact e.join (any_time p r h _ _ y.1)

def matchEvents : Overlap (frame p 1) (frame p 2) where
  atPoint := id
  inside _ _ := trivial
  smooth _ _ := contDiffAt_id

theorem lost :
    (matchEvents p).SameOrder g ∧ (matchEvents p).Filled g ∧
      (matchEvents p).HasTimeImage ∧
      (frame p 1).causal g (0,e) (2,a) ∧ ¬ (frame p 2).causal g (0,e) (2,a) := by
  refine ⟨fun x _ y _ => iff_of_true (universal p _ le_rfl x y)
    (universal p _ one_le_two x y),fun _ _ _ _ z _ _ => ⟨z,trivial,rfl⟩,
    Overlap.HasTimeImage.of_onto _ ?_,?_⟩
  · intro x _ z
    refine ⟨z,?_⟩
    change fderiv ℝ id x z = z
    rw [fderiv_id,ContinuousLinearMap.id_apply]
  rw [permits,permits]
  norm_num [unit p.aa,p.aa,p.ee]

theorem no_cones : ¬ (matchEvents p).SameCones g := by
  intro c
  obtain ⟨_,_,_,b,l⟩ := lost p
  apply l
  have u := (c (0,e) (by trivial) (2,a)).mp b
  change (frame p 2).causal g (0,e) (fderiv ℝ id (0,e) (2,a)) at u
  rwa [fderiv_id,ContinuousLinearMap.id_apply] at u

theorem no_tight : ¬ (frame p 1).Tight g := by
  intro t
  obtain ⟨d,f,h,_⟩ := lost p
  exact no_cones p ((d.cones_iff t f).mpr h)

end Loop
end
end Radar.LocalFrame
