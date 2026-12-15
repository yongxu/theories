import BoundaryCuts

/-! Comparisons that do not sit on the light cone survive any
convergent resampling of their endpoints at a common scale. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V}

open Filter Topology
variable {X : Type*} {R : X → X → Prop} {f : X → ℝ × V}

def Samples (f : X → W) := ∀ x : W, ∃ a : ℕ → X,
  Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • f (a n)) atTop (𝓝 x)

theorem sign_stable {r : ℕ → ℝ} {v : ℝ} (s : Tendsto r atTop (𝓝 v)) (t : v ≠ 0) :
    ∀ᶠ n in atTop, (0 < r n ↔ 0 < v) := by
  rcases t.lt_or_gt with h|h
  · filter_upwards [s.eventually (gt_mem_nhds h)] with n a using iff_of_false
      (not_lt.mpr (le_of_lt a)) h.not_gt
  filter_upwards [s.eventually (lt_mem_nhds h)] with n a using iff_of_true a h

theorem ratio_test (read : ∀ u v, R u v ↔ Early (f u) (f v))
    {x y : ℝ × V} {u v : ℕ → X}
    (a : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • f (u n)) atTop (𝓝 x))
    (b : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • f (v n)) atTop (𝓝 y))
    (nz : lead x y ≠ 0) : ∀ᶠ n in atTop, R (u n) (v n) ↔ Early x y := by
  have d := b.sub a
  have z := sign_stable (d.fst_nhds.sub d.snd_nhds.norm) nz
  filter_upwards [z,eventually_gt_atTop (0:ℕ)] with n r h
  have hp : 0 < (n:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr h)
  simp only [← smul_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    norm_smul_of_nonneg hp.le,← mul_sub,mul_pos_iff_of_pos_left hp] at r
  exact (read _ _).trans r

end
end Radar.CausalCuts
