import CrossingBall

/-! An open map at a single event and shrinking source intervals
exclude nonlocal target detours through that image neighborhood. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U}

namespace Overlap
open LocalFrame
variable {C : Overlap F H}

namespace SameOrder
variable (o : C.SameOrder g) (d : F.Tight g) (i : x ∈ F.region)
  (s : map C.atPoint (𝓝 x) = 𝓝 (C.atPoint x))
include o d i s

theorem image_windows (N : Set Z) (r : N ∈ 𝓝 (C.atPoint x)) :
    ∀ᶠ y in 𝓝 (C.atPoint x), ∀ z,
    H.Reaches g (C.atPoint x) z → H.Reaches g z y → z ∈ N := by
  have inside : C.atPoint '' F.region ∈ 𝓝 (C.atPoint x) :=
    s ▸ image_mem_map (F.opened.mem_nhds i)
  obtain ⟨R,h,a⟩ := Metric.mem_nhds_iff.mp (inter_mem r inside)
  have j : 0 < R/2 := half_pos h
  have near := (C.smooth x i).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (C.atPoint x) j)
  rw [← s,eventually_map]
  filter_upwards [F.opened.mem_nhds i,d x i _ near] with y l w
  intro z b f
  by_contra e
  have far : R/2 ≤ dist z (C.atPoint x) := by
    by_contra! q
    exact e (a (Metric.mem_ball.mpr (q.trans (half_lt_self h)))).1
  obtain ⟨t,m,n,v⟩ := between (fun t => dist t (C.atPoint x))
    (continuous_id.dist continuous_const) b (by simpa using j.le) far
  obtain ⟨u,p,rfl⟩ := (a (Metric.mem_ball.mpr (v.trans_lt (half_lt_self h)))).2
  have z : dist (C.atPoint u) (C.atPoint x) < R/2 :=
    w u ((o _ i _ p).mpr m) ((o _ p _ l).mpr (.join n f))
  exact z.ne v

theorem image_pushes (v : U) (h : F.causal g x v) :
    H.causal g (C.atPoint x) (fderiv ℝ C.atPoint x v) := by
  have r := (causal_closed H g (C.atPoint x)).preimage (fderiv ℝ C.atPoint x).continuous
  refine closure_minimal (fun _ p => ?_) r (tangent_limit h i)
  obtain ⟨c,j,a,u⟩ := readable_target C o.carry i p
  have t : Tendsto c (𝓝[>] 0) (𝓝 (C.atPoint x)) := j ▸
    (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact from_windows (C.inside _ i) j a u fun _ l => t.eventually (o.image_windows d i s _ l)

end SameOrder
end Overlap
end
end Radar
