import LaunchVelocity

/-! The entire closed future cone is determined by the endpoint
relation and the ambient differentiable structure. The testing curves
have no constraints between distinct positive times. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem causal_closed (F : LocalFrame U (W)) (g : Metric V) (x : U) :
    IsClosed {v | F.causal g x v} := by
  simp_rw [causal_iff,Future]
  exact isClosed_le (F.back x).continuous.snd.norm (F.back x).continuous.fst

theorem tangent_limit (h : F.causal g x v) (i : x ∈ F.region) :
    v ∈ closure {w | F.Readable g x w} := by
  let w := F.vec x (1,0)
  have c : Tendsto (fun t : ℝ => v + t • w) (𝓝[>] 0) (𝓝 v) := by
    have d : Continuous (fun t : ℝ => v + t • w) := by fun_prop
    simpa using (d.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply mem_closure_of_tendsto c
  filter_upwards [self_mem_nhdsWithin] with t a
  apply inside_readable i
  have e : 0 < t := a
  unfold w
  rw [map_add,map_smul,F.retract]
  change ‖(F.back x v).2 + t • (0:V)‖ < (F.back x v).1 + t * 1
  rw [smul_zero,add_zero,mul_one]
  exact lt_of_le_of_lt ((F.causal_iff g x v).mp h) (lt_add_of_pos_right _ e)

def endpointCone (reach : U → U → Prop) (x : U) : Set U :=
  closure {v | ∃ c : ℝ → U, c 0 = x ∧ HasDerivAt c v 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), reach x (c t)}

theorem Tight.recover (h : F.Tight g) (i : x ∈ F.region) :
    endpointCone (F.Reaches g) x = {v | F.causal g x v} := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ t => h.causal_of_readable i t) (causal_closed F g x)
  exact fun _ t => tangent_limit t i

end
end Radar.LocalFrame
