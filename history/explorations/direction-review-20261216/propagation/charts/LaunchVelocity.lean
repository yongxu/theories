import FirstTangent

/-! Interior velocities are detected using short straight segments.
The frame may rotate, accelerate, and change rate between points. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem begins {c d : ℝ → U} (h : ∀ᶠ t in 𝓝 (0:ℝ),
    c t ∈ F.region ∧ F.causal g (c t) (d t) ∧ HasDerivAt c (d t) t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), F.Reaches g (c 0) (c t) := by
  obtain ⟨a,b,⟨l,m⟩,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have step : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b :=
    (eventually_lt_nhds m).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,step] with t u s
  have q : 0 < t := u
  have y (w) (j : w ∈ Icc (0:ℝ) 1) :
      c (w*t) ∈ F.region ∧ F.causal g (c (w*t)) (d (w*t)) ∧ HasDerivAt c (d (w*t)) (w*t) :=
    e ⟨l.trans_le (mul_nonneg j.1 q.le),
      (mul_le_of_le_one_left q.le j.2).trans_lt (show t < b from s)⟩
  have k : F.Reaches g (c (0*t)) (c (1*t)) := by
    refine .segment (fun a => c (a*t)) (fun w => t • d (w*t)) (fun w j => (y w j).1) ?_
      (fun w j => causal_scale (y w j).2.1 q.le)
    intro w j
    exact (y w j).2.2.scomp w (by simpa using (hasDerivAt_id' w).mul_const t)
  simpa only [zero_mul,one_mul] using k

theorem straight (h : ∀ᶠ y in 𝓝 x, y ∈ F.region ∧ F.causal g y v) :
    F.Readable g x v := by
  let c (t : ℝ) := x + t • v
  have r (t) : HasDerivAt c v t := by
    simpa [c] using ((hasDerivAt_id' t).smul_const v).const_add x
  have z : c 0 = x := by simp [c]
  have p : Tendsto c (𝓝 0) (𝓝 x) := by simpa only [z] using (r 0).continuousAt.tendsto
  refine ⟨c,z,r 0,?_⟩
  have t : ∀ᶠ a in 𝓝 (0:ℝ), c a ∈ F.region ∧ F.causal g (c a) v ∧ HasDerivAt c v a :=
    (p.eventually h).mono fun _ j => ⟨j.1,j.2,r _⟩
  simpa only [z] using begins (d := fun _ => v) t

theorem inside_readable (i : x ∈ F.region) (v : U)
    (lt : ‖(F.back x v).2‖ < (F.back x v).1) : F.Readable g x v := by
  have c : ContinuousAt (fun y => F.back y v) x :=
    (F.dual _ i).continuousAt.clm_apply continuousAt_const
  apply straight
  filter_upwards [F.opened.mem_nhds i,c.snd.norm.eventually_lt c.fst lt] with y j l
  exact ⟨j,(F.causal_iff g y v).mpr l.le⟩

end
end Radar.LocalFrame
