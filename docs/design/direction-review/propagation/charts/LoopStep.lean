import LoopFrame

/-! Every spatial straight segment can be traversed by granting
enough coordinate time. Along a main axis the cost is exact. -/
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

variable {s t : ℝ} {X Y : V}

theorem step (s : ℝ)
    (u : ‖Y‖ ≤ t - r*g.dot e X*g.dot a Y)
    (v : ‖Y‖ ≤ t - r*g.dot e (X+Y)*g.dot a Y) :
    (frame p r).Reaches g (s,X) (s+t,X+Y) := by
  let c := fun z : ℝ => (s,X) + z • (t,Y)
  have k : (frame p r).Reaches g (c 0) (c 1) := by
    refine .segment _ (fun _ => (t,Y)) (fun _ _ => trivial) ?_ ?_
    · intro z _
      simpa [c] using ((hasDerivAt_id' z).smul_const (t,Y)).const_add (s,X)
    intro z j
    rw [permits]
    change ‖Y‖ ≤ t - r * g.dot e (X + z • Y) * g.dot a Y
    rw [map_add,map_smul,smul_eq_mul]
    rw [map_add] at v
    have m : 0 ≤ 1-z := sub_nonneg.mpr j.2
    have n := j.1
    linear_combination (1-z) * u + z * v
  simpa only [c,zero_smul,add_zero,one_smul] using k

theorem edge (s : ℝ) (X Y : V) (q : g.dot e Y = 0 ∨ g.dot a Y = 0) :
    (frame p r).Reaches g (s,X) (s+(‖Y‖+r*g.dot e X*g.dot a Y),X+Y) := by
  apply step
  · linarith
  rw [map_add]
  rcases q with h|h <;> rw [h] <;> simp

theorem arrival (s : ℝ) (X Y : V) :
    ∃ t, (frame p r).Reaches g (s,X) (t,Y) := by
  let w := Y-X
  let t := ‖w‖ + max (r*g.dot e X*g.dot a w) (r*g.dot e Y*g.dot a w)
  have b : X+w = Y := by unfold w;abel
  have a := step p r (X := X) (Y := w) (t := t) s
    (by unfold t; exact le_sub_iff_add_le.mpr (add_le_add_right (le_max_left _ _) _))
    (by rw [b];unfold t;exact le_sub_iff_add_le.mpr (add_le_add_right (le_max_right _ _) _))
  exact ⟨_,b ▸ a⟩

end Loop
end
end Radar.LocalFrame
