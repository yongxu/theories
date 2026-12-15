import ConeBounds
import ClockRooms

/-! Every sufficiently short segment in a common open set of
future directions can actually be traversed. No access to a tangent
vector is needed in the two endpoint tests. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

def Passes (F : LocalFrame U (W)) (g : Metric V) (x d : U) (R : ℝ) :=
  ∀ u v, dist u x < R → dist v x < R → ∀ t : ℝ, 0 < t →
    dist (t⁻¹ • (v-u)) d < R → F.Reaches g u v

theorem straight_pass {d : U} (i : x ∈ F.region) (g : Metric V)
    (live : 0 < slack (F.back x d)) :
    ∃ R : ℝ, 0 < R ∧ F.Passes g x d R := by
  have b : ContinuousAt F.back (x,d).1 := (F.dual _ i).continuousAt
  have t : ContinuousAt (@Prod.fst U U) (x,d) := continuousAt_fst
  have l : ContinuousAt (@Prod.snd U U) (x,d) := continuousAt_snd
  have k : ContinuousAt (F.back ∘ (@Prod.fst U U)) (x,d) := b.comp t
  have h : ContinuousAt (fun z : U × U => F.back z.1 z.2) (x,d) := k.clm_apply l
  have openSet : ∀ᶠ z : U × U in 𝓝 (x,d), z.1 ∈ F.region ∧ F.causal g z.1 z.2 := by
    filter_upwards [t.eventually (F.opened.mem_nhds i),
      h.snd.norm.eventually_lt h.fst (sub_pos.mp live)] with z a b
    exact ⟨a,(F.causal_iff g _ _).mpr b.le⟩
  obtain ⟨R,j,r⟩ := Metric.mem_nhds_iff.mp openSet
  refine ⟨R,j,fun u v a b t ht vel => ?_⟩
  let c := fun w : ℝ => u + w • (v-u)
  have e (w) (s : w ∈ Icc (0:ℝ) 1) : c w ∈ F.region ∧ F.causal g (c w) (v-u) := by
    have inside : c w ∈ Metric.ball x R :=
      (convex_ball _ _).add_smul_sub_mem (Metric.mem_ball.mpr a) (Metric.mem_ball.mpr b) s
    have q : (c w,t⁻¹ • (v-u)) ∈ Metric.ball (x,d) R :=
      by rw [Metric.mem_ball,Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp inside) vel
    have z := causal_scale (r q).2 ht.le
    rw [smul_inv_smul₀ ht.ne'] at z
    exact ⟨(r q).1,z⟩
  have z : F.Reaches g (c 0) (c 1) := by
    refine .segment _ (fun _ => v-u) (fun w s => (e w s).1) ?_ (fun w s => (e w s).2)
    intro w _
    simpa [c] using ((hasDerivAt_id' w).smul_const (v-u)).const_add u
  simpa [c,add_comm] using z

end
end Radar.LocalFrame

/-! A clock is read relative to a specified event. The only
regularity used here is continuity of its average velocity as
both the base event and elapsed time approach the central reading. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}
variable {f : U × ℝ → U} {r a b K R : ℝ}

def reading (f : U × ℝ → U) (y : U) (r : ℝ) := y + r • f (y,r)

def Running (F : LocalFrame U (W)) (x : U) (f : U × ℝ → U) :=
  ContinuousAt f (x,0) ∧ 0 < slack (F.back x (f (x,0)))

omit [NormedSpace ℝ U] in
theorem close_within (s : U × ℝ → Prop) (i : ∀ᶠ p in 𝓝 (x,(0:ℝ)), s p)
    (K : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y, dist y x < K*r → s (y,-r) ∧ s (y,r) := by
  obtain ⟨d,p,a⟩ := Metric.mem_nhds_iff.mp i
  have t : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun r : ℝ => K*r) := by fun_prop
    simpa using (c.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds p),
    (eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with r pr q k
  intro y b
  have e : dist y x < d := b.trans q
  have h : 0 < r := pr
  have u : dist (-r) (0:ℝ) < d := by simpa [Real.dist_eq,abs_of_pos h] using k
  have v : dist r (0:ℝ) < d := by simpa [Real.dist_eq,abs_of_pos h] using k
  exact ⟨a (Metric.mem_ball.mpr (max_lt e u)),a (Metric.mem_ball.mpr (max_lt e v))⟩

theorem reading_dist (f : U × ℝ → U) (y : U) (r : ℝ) :
    dist (reading f y r) y = |r| * ‖f (y,r)‖ := by
  rw [dist_eq_norm,reading,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]

theorem gap_estimate (p : 0 < r) (a : ℝ) {d h : U}
    (v : dist h d < a) (k : ‖u‖ < a*r) :
    dist (h + r⁻¹ • u) d < 2*a := by
  have w : dist (h+r⁻¹ • u) h < a := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg (inv_pos.mpr p).le,
      inv_mul_lt_iff₀ p,mul_comm]
    exact k
  linarith [dist_triangle (h+r⁻¹ • u) h d]

end
end Radar.LocalFrame

/-! The two clock readings enclose a whole arrival ball.
The proof uses timelike motion and continuity of the frame. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

open CausalCuts
variable {f : U × ℝ → U} {r a b K R : ℝ}

theorem Passes.bracket {d : U}
    (t : F.Passes g x d (2*a)) (p : 0 < r)
    (u : dist (reading f y (-r)) x < 2*a)
    (v : dist (reading f y r) x < 2*a)
    (w : dist z x < 2*a) (j : dist z y < a*r)
    (s : dist (f (y,-r)) d < a) (q : dist (f (y,r)) d < a) :
    F.Reaches g (reading f y (-r)) z ∧ F.Reaches g z (reading f y r) := by
  constructor
  · apply t _ _ u w r p
    rw [show z - reading f y (-r) = r • f (y,-r) + (z-y) by
      unfold reading; rw [neg_smul]; abel,smul_add,inv_smul_smul₀ p.ne']
    exact gap_estimate p a s (by rwa [← dist_eq_norm])
  apply t _ _ w v r p
  rw [show reading f y r - z = r • f (y,r) + (y-z) by unfold reading; abel,
    smul_add,inv_smul_smul₀ p.ne']
  exact gap_estimate p a q (by rwa [← dist_eq_norm,dist_comm])

theorem Passes.steps (t : F.Passes g x (f (x,0)) (2*a))
    (j : ContinuousAt f (x,0)) (pos : 0 < a) (bp : ‖f (x,0)‖ < b) (K : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y, dist y x < K*r → Step (F.Reaches g) (reading f) a b r y := by
  let good (s : U × ℝ) := dist (f s) (f (x,0)) < a ∧ ‖f s‖ < b
  have q : ∀ᶠ s in 𝓝 (x,(0:ℝ)), good s :=
    (j.eventually (Metric.ball_mem_nhds _ pos)).and (j.norm.eventually (gt_mem_nhds bp))
  have fit (C : ℝ) : ∀ᶠ r in 𝓝[>] (0:ℝ), C*r < 2*a := by
    have d : Continuous (fun r : ℝ => C*r) := by fun_prop
    exact (d.continuousAt.eventually (gt_mem_nhds (by linarith : C*0 < 2*a))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [close_within _ q K,fit (K+b),fit (K+a),self_mem_nhdsWithin]
    with r s lb la pr
  intro y l
  have p : 0 < r := pr
  obtain ⟨⟨e,i⟩,⟨m,n⟩⟩ := s y l
  have u : dist (reading f y (-r)) y < b*r := by
    rw [reading_dist,abs_neg,abs_of_pos p,mul_comm b]
    exact mul_lt_mul_of_pos_left i p
  have v : dist (reading f y r) y < b*r := by
    rw [reading_dist,abs_of_pos p,mul_comm b]
    exact mul_lt_mul_of_pos_left n p
  refine ⟨u,v,fun z h => t.bracket p ?_ ?_ ?_ h e m⟩
  · linarith [dist_triangle (reading f y (-r)) y x]
  · linarith [dist_triangle (reading f y r) y x]
  linarith [dist_triangle z y x]

end
end Radar.LocalFrame
