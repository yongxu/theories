import LaunchSlack

/-! The leading tolerance is two times the launch time.
Beyond that boundary, the quartic calculation determines the
next correction to the admissible neutral dilation. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set

open Expansion

def decides (F : ℝ → ℝ) (s k t M : ℝ) :=
  (k < level s → 0 ≤ gap M s t + k*t^2 → 0 < s*(F (M*t)-M*F (F t))) ∧
  (level s < k → gap M s t + k*t^2 ≤ 0 → s*(F (M*t)-M*F (F t)) < 0)

theorem around {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in samples, P z) :
    ∀ᶠ t in 𝓝[>] 0, ∀ M, |M-2| ≤ 3*t → P (t,M) := by
  obtain ⟨a,i,b,j,k⟩ := eventually_prod_iff.mp h
  obtain ⟨ε,o,m⟩ := _root_.Metric.mem_nhds_iff.mp j
  filter_upwards [i,Ioo_mem_nhdsGT (show 0 < ε/3 by positivity)] with t u v
  exact fun M z => k u (m (show M ∈ _root_.Metric.ball (2:ℝ) ε by
    rw [_root_.Metric.mem_ball,Real.dist_eq]
    exact z.trans_lt (by linarith [v.2])))

theorem on_both_sides {s : ℝ} (d : s^2 = 1) {F : ℝ → ℝ}
    (h : Tendsto (err (1+s) F) (𝓝[>] 0) (𝓝 (quartic s+1/3))) (k : ℝ) :
    ∀ᶠ p in samples, decides F s k p.1 p.2 := by
  have q := margin_at s
  have m := (edge_at d h).sub (q.const_mul k)
  rw [mul_one] at m
  have r : ∀ᶠ p in samples,
      (k < level s → 0 < edge F s p.1 p.2 - k*margin p.2 s p.1) ∧
      (level s < k → edge F s p.1 p.2 - k*margin p.2 s p.1 < 0) := by
    rcases lt_trichotomy k (level s) with a|a|a
    · filter_upwards [m.eventually (lt_mem_nhds (sub_pos.mpr a))] with p i
      exact ⟨fun _ => i,fun j => False.elim (lt_asymm a j)⟩
    · exact .of_forall fun _ => ⟨fun i => False.elim (i.ne a),fun i => False.elim (i.ne a.symm)⟩
    filter_upwards [m.eventually (gt_mem_nhds (sub_neg.mpr a))] with p i
    exact ⟨fun j => False.elim (lt_asymm j a),fun _ => i⟩
  have f := step_limit h 0 one_pos
  rw [show step F 1 0 = F by funext x;simp [step]] at f
  filter_upwards [r,early_times.eventually self_mem_nhdsWithin,speed_positive,
    q.eventually (lt_mem_nhds zero_lt_one),(f.comp early_times).eventually self_mem_nhdsWithin]
    with p i a b l u
  have z : 0 < p.1 := a
  have g := pow_pos z 2
  have e : s*(F (p.2*p.1)-p.2*F (F p.1)) =
      p.2*p.1^2*((gap p.2 s p.1+k*p.1^2)*margin p.2 s p.1+
      p.1^2*(edge F s p.1 p.2-k*margin p.2 s p.1)) := by
    rw [edge_id d F z b u]
    ring
  unfold decides
  rw [e]
  constructor
  · exact fun v w => mul_pos (mul_pos b g)
      (add_pos_of_nonneg_of_pos (mul_nonneg w (le_of_lt l)) (mul_pos g (i.1 v)))
  exact fun v w => mul_neg_of_pos_of_neg (mul_pos b g)
    (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg w (le_of_lt l))
      (mul_neg_of_pos_of_neg g (i.2 v)))

end
end Radar.Radiation.Signal.Menu
