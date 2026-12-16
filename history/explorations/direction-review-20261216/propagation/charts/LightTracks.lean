import LightParameter
import AlongRay

/-! Even a comparison of entire local light trajectories,
forgetting the speed along them, imposes no further scale
constraint beyond agreement about the cones. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)
open Filter Topology
variable {C}

theorem SameCones.light (d : C.SameCones g) (h : x ∈ F.region) (u : W)
    (null : g.tensor u u = 0) : C.SamePath p q x u := by
  obtain ⟨r⟩ := F.free_fall p h u
  let w := fun s => C.factor g (r.pos s)
  let b := fun s => F.D (r.vel s) (C.factor g) (r.pos s)
  have pos : 0 < w 0 := by simpa [w,r.start] using d.positive h
  have dw : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt w (b s) s := by
    filter_upwards [r.moves,r.inside h] with s m a
    exact ((C.smooth_factor p a).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s m
  apply reparametrize r h pos dw
  filter_upwards [r.inside h,r.null null] with s t z using d.null_change p q t _ z

end
end Radar.Overlap
