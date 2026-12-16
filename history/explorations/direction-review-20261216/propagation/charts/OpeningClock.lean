import ConeBounds
import WatchBracket

/-! The chart diameter of an entire order interval can be
bounded by the endpoint separation. The initial event is fixed. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

omit [NormedSpace ℝ V] in
theorem time_half {w : ℝ × V} (h : -((1/2:ℝ)*‖w‖) ≤ slack w) : ‖w‖ ≤ 2*w.1 := by
  rw [Prod.norm_def,Real.norm_eq_abs] at h ⊢
  unfold slack at h
  rcases le_total w.1 0 with a | a
  · rw [abs_of_nonpos a] at h ⊢
    rcases max_choice (-w.1) ‖w.2‖ with t | t <;> rw [t] at h ⊢ <;>
      linarith [norm_nonneg w.2]
  rw [abs_of_nonneg a] at h ⊢
  rcases max_choice w.1 ‖w.2‖ with t | t <;> rw [t] at h ⊢ <;> linarith

theorem Tight.diameter (h : F.Tight g) (i : x ∈ F.region) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ v in 𝓝 x, ∀ u,
      F.Reaches g x u → F.Reaches g u v → dist u x ≤ L * dist v x := by
  refine ⟨1+‖F.vec x‖*(2*‖F.back x‖),by positivity,?_⟩
  have win := h.outer i (by norm_num : 0 < (1/2:ℝ))
  filter_upwards [win,h x i _ win] with v d w
  intro u s t
  have a := time_half (w u s t x (stationary g i) s)
  have b := time_half (d u s t)
  have m : (F.back x (u-x)).1 ≤ (F.back x (v-x)).1 := by
    have z := (norm_nonneg _).trans b
    rw [map_sub,Prod.fst_sub] at z
    rw [map_sub,map_sub,Prod.fst_sub,Prod.fst_sub]
    linarith
  have up : (F.back x (v-x)).1 ≤ ‖F.back x (v-x)‖ := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_fst_le _
  have upper := up.trans ((F.back x).le_opNorm _)
  have e : ‖F.back x (u-x)‖ ≤ 2*(‖F.back x‖*‖v-x‖) := by linarith
  have l := (F.vec x).le_opNorm (F.back x (u-x))
  rw [F.onto] at l
  rw [dist_eq_norm,dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_left e (norm_nonneg (F.vec x)),norm_nonneg (v-x)]

end
end Radar.LocalFrame

/-! A single opening clock suffices to bound the whole
experiment, including devices lying off its trajectory. -/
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

theorem Running.bounds (h : F.Running x f) (i : x ∈ F.region) (s : F.Tight g) :
    ∃ a b, ClockBounds (F.Reaches g) (reading f) x a b := by
  obtain ⟨R,pos,t⟩ := straight_pass i g h.2
  obtain ⟨L,e,w⟩ := s.diameter i
  let C := ‖f (x,0)‖ + 1
  have k : ‖f (x,0)‖ < C := lt_add_one _
  have l := (norm_nonneg _).trans_lt k
  let b := C + L*C
  have u : C < b := lt_add_of_pos_right _ (mul_pos e l)
  refine ⟨R/2,b,half_pos pos,l.trans u,?_,?_⟩
  · intro K _
    have a : F.Passes g x (f (x,0)) (2*(R/2)) := by rwa [show (2:ℝ)*(R/2) = R by ring]
    exact a.steps h.1 (half_pos pos) (k.trans u) K
  have cfg : ContinuousAt (fun t : ℝ => f (x,t)) 0 :=
    h.1.comp (continuousAt_const.prodMk continuousAt_id)
  have start : ContinuousAt (reading f x) 0 :=
    continuousAt_const.add (continuousAt_id.smul cfg)
  have run : Tendsto (reading f x) (𝓝[>] 0) (𝓝 x) := by
    have y : reading f x 0 = x := by simp [reading]
    have d := start.tendsto
    rw [y] at d
    exact d.mono_left nhdsWithin_le_nhds
  filter_upwards [run.eventually w,(cfg.norm.eventually (gt_mem_nhds k)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t z p d
  intro y q r
  have tp : 0 < t := d
  have m := z y q r
  rw [reading_dist,abs_of_pos tp] at m
  have n : L*C ≤ b := le_add_of_nonneg_left l.le
  exact m.trans_lt ((show L*(t*‖f (x,t)‖) < L*C*t by
    linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left p tp) e]).trans_le
    (mul_le_mul_of_nonneg_right n tp.le))

end
end Radar.LocalFrame
