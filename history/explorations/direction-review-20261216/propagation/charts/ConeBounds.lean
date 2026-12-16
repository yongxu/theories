import Margin
import CutMargin
import OrderCone

/-! A small operator change tilts the two sides of the
light-cone inequality by at most twice the displacement. -/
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

def slack (w : W) := w.1 - ‖w.2‖

omit [NormedSpace ℝ V] in
theorem slack_lead (p q : W) : slack (q-p) = lead p q := rfl

omit [NormedSpace ℝ V] in
theorem first_lower (a b : W) : b.1 - ‖a-b‖ ≤ a.1 := by
  have t : ‖b.1-a.1‖ ≤ ‖a-b‖ := by
    rw [norm_sub_rev b.1 a.1]
    exact norm_fst_le (a-b)
  rw [Real.norm_eq_abs] at t
  linarith [(le_abs_self _).trans t]

omit [NormedSpace ℝ V] in
theorem second_upper (a b : W) : ‖a.2‖ ≤ ‖b.2‖ + ‖a-b‖ := by
  have t : ‖a.2-b.2‖ ≤ ‖a-b‖ := norm_snd_le (a-b)
  linarith [norm_sub_norm_le a.2 b.2]

omit [NormedSpace ℝ V] in
theorem slack_lower (a b : W) : slack b - 2*‖a-b‖ ≤ slack a := by
  unfold slack
  linarith [first_lower a b,second_upper a b]

theorem slack_scale (w : W) {s : ℝ} (p : 0 ≤ s) : slack (s • w) = s * slack w := by
  simp [slack,norm_smul_of_nonneg p,mul_sub]

theorem slack_move (w : W) (s : ℝ) : slack (w + s • ((1,0) : W)) = slack w + s := by
  simp [slack]
  ring

end
end Radar.LocalFrame

/-! The two comparisons hold uniformly in the direction.
Only the value of the frame at the center enters the final inequalities. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem frame_error (i : x ∈ F.region) {a : ℝ} (p : 0 < a) :
    ∀ᶠ y in 𝓝 x, ∀ w : W,
      ‖F.back x (F.vec y w) - w‖ ≤ a*‖w‖ ∧
      ‖F.back y (F.vec x w) - w‖ ≤ a*‖w‖ := by
  have left : ContinuousAt (fun y => (F.back x).comp (F.vec y)) x :=
    continuousAt_const.clm_comp (F.smooth _ i).continuousAt
  have right : ContinuousAt (fun y => (F.back y).comp (F.vec x)) x :=
    (F.dual _ i).continuousAt.clm_comp continuousAt_const
  have t (A : (W) →L[ℝ] (W)) (h : A ∈ Metric.ball ((F.back x).comp (F.vec x)) a) (w) :
      ‖A w - w‖ ≤ a*‖w‖ := by
    rw [Metric.mem_ball,dist_eq_norm] at h
    have v := ((A-(F.back x).comp (F.vec x)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
    rwa [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,F.retract] at v
  filter_upwards [left.eventually (Metric.ball_mem_nhds _ p),
    right.eventually (Metric.ball_mem_nhds _ p)] with y b c w using ⟨t _ b w,t _ c w⟩

theorem outer_tilt (i : x ∈ F.region) {a : ℝ} (p : 0 < a) :
    ∀ᶠ y in 𝓝 x, ∀ v, F.causal g y v →
      ‖(F.back x v).2‖ ≤ (1+a)*(F.back x v).1 := by
  have k : 0 < 2+a := by linarith
  filter_upwards [frame_error i (div_pos p k)] with y r v h
  let w := F.back y v
  have q : Future w := (F.causal_iff g y v).mp h
  have t : ‖F.back x v-w‖ ≤ a/(2+a)*‖w‖ := by
    have b := (r (F.back y v)).1
    rwa [F.onto] at b
  rw [simple_norm q,div_mul_eq_mul_div] at t
  have d := (le_div_iff₀ k).mp t
  have u := first_lower (F.back x v) w
  have l := mul_le_mul_of_nonneg_left u (by linarith : 0 ≤ 1+a)
  linarith [second_upper (F.back x v) w,show ‖w.2‖ ≤ w.1 from q]

theorem inner_tilt (i : x ∈ F.region) {a : ℝ} (p : 0 < a) :
    ∀ᶠ y in 𝓝 x, ∀ v, a*‖F.back x v‖ ≤ slack (F.back x v) → F.causal g y v := by
  filter_upwards [frame_error i (half_pos p)] with y r v h
  have t := (r (F.back x v)).2
  rw [F.onto] at t
  apply (F.causal_iff g y v).mpr
  exact sub_nonneg.mp (show 0 ≤ slack (F.back y v) by
    linarith [slack_lower (F.back y v) (F.back x v)])

end
end Radar.LocalFrame

/-! Two freely chosen endpoints. All real detours are included.
Only the outer estimate needs the order-interval condition. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

theorem Tight.outer (short : F.Tight g) (i : x ∈ F.region) {a : ℝ} (p : 0 < a) :
    ∀ᶠ v in 𝓝 x, ∀ u, F.Reaches g x u → F.Reaches g u v →
      -(a*‖F.back x (v-u)‖) ≤ slack (F.back x (v-u)) := by
  filter_upwards [short x i _ (outer_tilt (g := g) i p)] with v win u past path
  let w := F.back x (v-u)
  obtain ⟨f,h,r⟩ := supporting w.2
  let P := (1+a) • ContinuousLinearMap.fst ℝ ℝ V - f.comp (ContinuousLinearMap.snd ℝ ℝ V)
  let L := P.comp (F.back x)
  have le : L u ≤ L v := by
    apply order_scalar path (fun _ _ => L.differentiableAt)
    intro z q d s t
    rw [L.hasFDerivAt.fderiv]
    exact sub_nonneg.mpr ((h _).trans (win z (past.join q) d s t))
  have e : 0 ≤ (1+a)*w.1 - f w.2 := by
    change 0 ≤ L (v-u)
    rwa [map_sub,sub_nonneg]
  rw [r] at e
  have t : w.1 ≤ ‖w‖ := (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_fst_le w)
  change -(a*‖w‖) ≤ w.1 - ‖w.2‖
  linarith [mul_le_mul_of_nonneg_left t p.le]

theorem inner_path (i : x ∈ F.region) (g : Metric V) {a : ℝ} (p : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Metric.ball x b, ∀ v ∈ Metric.ball x b,
      a*‖F.back x (v-u)‖ ≤ slack (F.back x (v-u)) → F.Reaches g u v := by
  obtain ⟨b,j,t⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (F.opened.mem_nhds i) (inner_tilt (g := g) i p))
  refine ⟨b,j,fun u s v r h => ?_⟩
  let c := fun w : ℝ => u + w • (v-u)
  have inside (w) (k : w ∈ Icc (0:ℝ) 1) : c w ∈ Metric.ball x b :=
    (convex_ball x b).add_smul_sub_mem s r k
  have y : F.Reaches g (c 0) (c 1) := by
    refine .segment c (fun _ => v-u) (fun w k => (t (inside w k)).1) ?_
      (fun w k => (t (inside w k)).2 _ h)
    intro w _
    simpa [c] using ((hasDerivAt_id' w).smul_const (v-u)).const_add u
  simpa [c,add_comm] using y

end
end Radar.LocalFrame
