import ResonantChain
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Existence for every requested finite horizon. Extend the vector field
smoothly with a cutoff, then prove that the cutoff never acts. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Metric
open scoped NNReal
private abbrev State := ℝ × ℝ × ℝ
private def size (u : State) := u.1^2 + u.2.1^2 + u.2.2^2
private def gate : ContDiffBump (0:ℝ) := ⟨20,25,by norm_num,by norm_num⟩
private def field (s : ℝ) (u : State) : State :=
  gate (size u) • (2*u.2.1*u.2.2, -u.1*u.2.2, s*u.2.1-u.2.2)

private theorem smooth (s : ℝ) : ContDiff ℝ 1 (field s) := by
  have g : ContDiff ℝ 1 (fun u : State => gate (size u)) :=
    gate.contDiff.comp (show ContDiff ℝ 1 size by unfold size; fun_prop)
  exact g.smul (by fun_prop)

private theorem bounded (s : ℝ) : ∃ L : ℝ≥0, ∀ u, ‖field s u‖ ≤ L := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:State) 5).exists_bound_of_continuousOn
    (smooth s).continuous.continuousOn
  refine ⟨M.toNNReal, fun u => ?_⟩
  by_cases h : size u < 25
  · apply le_trans (hM u ?_) (Real.le_coe_toNNReal M)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp only [max_le_iff,Real.norm_eq_abs,abs_le]
    unfold size at h
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      nlinarith [sq_nonneg u.1,sq_nonneg u.2.1,sq_nonneg u.2.2]
  · have hq : gate (size u) = 0 := by
      apply gate.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact (le_of_not_gt h).trans (le_abs_self _)
    simp [field,hq]

private theorem launch {T : ℝ} (s : ℝ) (y : State) (hT : 0 ≤ T) :
    ∃ f : ℝ → State, f 0 = y ∧ ∀ t ∈ Icc (0:ℝ) T, HasDerivAt f (field s (f t)) t := by
  obtain ⟨L,hL⟩ := bounded s
  let r := L * (T+1).toNNReal
  let z : Icc (-1:ℝ) (T+1) := ⟨0,by constructor <;> linarith⟩
  obtain ⟨K,hK⟩ := (smooth s).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall y (r:ℝ)) (isCompact_closedBall y r)
  have pic : IsPicardLindelof (fun _ => field s) z y r 0 L K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, fun _ _ a _ => hL a, ?_⟩
    change (L:ℝ) * max (T+1-0) (0- -1) ≤ (r:ℝ) - ↑(0:ℝ≥0)
    simp [r, Real.coe_toNNReal _ (by linarith : 0 ≤ T+1), max_eq_left (by linarith : 1 ≤ T+1)]
  obtain ⟨f,init,rate⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f,init,fun t ht => ?_⟩
  have ht' : -1 < t ∧ t < T+1 := by constructor <;> linarith [ht.1,ht.2]
  exact (rate t ⟨ht'.1.le,ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)

/-- The energy and radius bounds apply even to the slowed equations. -/
theorem existsLive {s h b T : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hb : h^2 + 2*b^2 ≤ 10)
    (hT : 0 ≤ T) : ∃ x, From x h b ∧ Live s T x := by
  obtain ⟨f,init,rate⟩ := launch s (h,b,0) hT
  let x : Track := ⟨fun t => (f t).1,fun t => (f t).2.1,fun t => (f t).2.2⟩
  let q := fun t => gate (size (f t))
  have start : From x h b := by simp [From,x,init]
  have run : Rates s T x q := by
    intro t ht
    have z := rate t ht
    exact ⟨z.fst,z.snd.fst,z.snd.snd⟩
  refine ⟨x,start,?_⟩
  intro t ht
  have first := run.radius ht
  have loss := run.loss (fun u => gate.nonneg' _) ht
  rw [start.1,start.2.1] at first
  rw [start.2.2,start.1] at loss
  have h1 : -4 ≤ h := by nlinarith [sq_nonneg b]
  have h2 : x.h t ≤ 4 := by nlinarith [sq_nonneg (x.b t)]
  have h3 : x.c t ^ 2 ≤ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hs.1, mul_le_mul_of_nonneg_left h2 hs.1,hs.2]
  have ok : q t = 1 := by
    apply gate.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]
    change -20 ≤ x.h t^2 + x.b t^2 + x.c t^2 ∧ x.h t^2 + x.b t^2 + x.c t^2 ≤ 20
    constructor <;> nlinarith [sq_nonneg (x.b t),sq_nonneg (x.c t),sq_nonneg (x.h t)]
  simpa only [ok] using run t ht

end Music.Chain
