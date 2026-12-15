import Trajectory

/-! Only the local track in the two descriptions needs to agree,
up to a change of parameter. The initial speeds need not agree. -/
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

def SamePath (x : U) (u : W) :=
  ∃ (r : F.FreeFall p x u) (v : W) (z : H.FreeFall q (C.atPoint x) v)
    (t d : ℝ → ℝ) (a : ℝ), t 0 = 0 ∧ 0 < d 0 ∧
    (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt t (d s) s) ∧ HasDerivAt d a 0 ∧
    (C.atPoint ∘ r.pos) =ᶠ[𝓝 0] (z.pos ∘ t)

variable {p q C} {u : ℝ × V}

theorem SamePath.course (r : C.SamePath p q x u) (h : x ∈ F.region) :
    C.Course p q x u := by
  obtain ⟨y,v,z,t,d,a,t0,pos,dt,dd,eq⟩ := r
  have near : Tendsto t (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [t0] using dt.self_of_nhds.continuousAt.tendsto
  have velocities : C.imageVelocity y =ᶠ[𝓝 0] d • (z.vel ∘ t) := by
    filter_upwards [C.motion y h,near.eventually z.moves,dt,eq.eventuallyEq_nhds]
      with s m n j k
    have same : C.atPoint (y.pos s) = z.pos (t s) := k.self_of_nhds
    have b := m.unique ((n.scomp s j).congr_of_eventuallyEq k)
    rw [same,← map_smul] at b
    exact (H.move (z.pos (t s))).injective b
  have initial : C.matrix x u = d 0 • v := by
    have eq' : C.imageVelocity y 0 = d 0 • z.vel (t 0) := velocities.self_of_nhds
    rwa [C.start,t0,z.initial] at eq'
  have z0 : HasDerivAt z.vel (-H.omega q (C.atPoint x) v v) (t 0) := by
    rw [t0]
    simpa only [z.initial,z.start] using z.geodesic.self_of_nhds
  have dv := (dd.smul (z0.scomp 0 dt.self_of_nhds)).congr_of_eventuallyEq velocities
  have acc := (C.acceleration q y h).self_of_nhds.unique dv
  simp only [y.start,y.initial,C.start,Function.comp_apply,t0,z.initial,initial,
    map_smul,ContinuousLinearMap.smul_apply,smul_neg] at acc
  refine ⟨a / d 0,?_⟩
  rw [initial,smul_smul,div_mul_cancel₀ _ pos.ne']
  rw [sub_eq_iff_eq_add.mp acc]
  abel

theorem Calibrated.track (c : C.Calibrated g) (p : g.Basis3 e a b) (q : g.Basis3 l m n)
    (h : x ∈ F.region) (u : W) : C.SamePath p q x u := by
  obtain ⟨r⟩ := F.free_fall p h u
  exact ⟨r,C.matrix x u,c.mapped q r h,id,fun _ => 1,0,rfl,zero_lt_one,
    Eventually.of_forall (fun s => hasDerivAt_id s),hasDerivAt_const _ _,EventuallyEq.rfl⟩

end
end Radar.Overlap
