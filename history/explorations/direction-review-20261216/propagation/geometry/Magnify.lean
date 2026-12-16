import Dilation
import Observers

/-! A closed test that respects rescaling can be checked on the raw
additive group. Use the graph of BOTH the original displacement and
its proposed report to avoid assuming linearity on real positions. -/
namespace Relay
noncomputable section
open Set Filter Topology Radar
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem magnify (a : G →+ V) {v : V} (hv : v ∈ Submodule.span ℝ (range a)) :
    ∃ x : ℕ → G, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • a (x n)) atTop (𝓝 v) := by
  obtain ⟨C,_,follow⟩ := tracks_span a hv
  choose f close using follow
  refine ⟨fun n => f n,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε pos
  have zero : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [zero.eventually (gt_mem_nhds pos),eventually_gt_atTop (0:ℕ)] with n h hn
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have eq : (n:ℝ)⁻¹ • a (f n) - v = (n:ℝ)⁻¹ • (a (f n) - (n:ℝ) • v) := by
    rw [smul_sub,inv_smul_smul₀ pn.ne']
  rw [dist_eq_norm,eq,norm_smul_of_nonneg (inv_nonneg.mpr pn.le)]
  exact (mul_le_mul_of_nonneg_left (close n) (inv_nonneg.mpr pn.le)).trans_lt
    (by rw [mul_comm,← div_eq_mul_inv]; exact h)

omit [NormedSpace ℝ V] in
theorem future_closed : IsClosed {y : ℝ × V | Future y} :=
  isClosed_le continuous_snd.norm continuous_fst

theorem future_scale {z : ℝ × V} (h : Future z) {t : ℝ} (p : 0 ≤ t) :
    Future (t • z) := by
  rw [Future,Prod.smul_snd,Prod.smul_fst,norm_smul_of_nonneg p,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h p

omit [NormedSpace ℝ V] in
theorem future_sum {z w : ℝ × V} (p : Future z) (q : Future w) : Future (z+w) :=
  (norm_add_le _ _).trans (add_le_add p q)

omit [NormedSpace ℝ V] in
theorem pointed {z : ℝ × V} (p : Future z) (q : Future (-z)) : z = 0 := by
  rw [Future,Prod.fst_neg,Prod.snd_neg,norm_neg] at q
  rw [Future] at p
  exact Prod.ext (by simpa using (show z.1 = 0 by linarith [norm_nonneg z.2]))
    (norm_eq_zero.mp (by linarith [norm_nonneg z.2]))

abbrev Graph (a : G →+ V) (b : G →+ (ℝ × V)) :=
  Submodule.span ℝ (range (a.prod b))

theorem graph_bound (a : G →+ V) (b : G →+ (ℝ × V)) (u : ℝ × V)
    (h : ∀ x, Future (‖a x‖ • u + b x))
    {z : V × (ℝ × V)} (m : z ∈ Graph a b) : Future (‖z.1‖ • u + z.2) := by
  obtain ⟨x,t⟩ := magnify (a.prod b) m
  have q := (t.fst_nhds.norm.smul (tendsto_const_nhds (x := u))).add t.snd_nhds
  apply future_closed.mem_of_tendsto q
  filter_upwards with n
  have p := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)
  show Future (‖(n:ℝ)⁻¹ • a (x n)‖ • u + (n:ℝ)⁻¹ • b (x n))
  rw [norm_smul_of_nonneg p,mul_smul,← smul_add]
  exact future_scale (h _) p

end
end Relay
