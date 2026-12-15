import OpenBand
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Existence on every finite horizon. The cutoff does not see q.
Both conservation inequalities force it to equal one throughout. -/
set_option autoImplicit false
noncomputable section
namespace Music.Band
open Set Metric
open scoped NNReal

private abbrev State := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ
private def size (u : State) :=
  u.1.1^2+u.1.2.1^2+u.1.2.2^2+u.2.1.1^2+u.2.1.2.1^2+u.2.1.2.2^2
private def gate : ContDiffBump (0:ℝ) := ⟨20,25,by norm_num,by norm_num⟩
private def field (u : State) : State :=
  let z := u.1.1
  let y := u.1.2.1
  let a := u.1.2.2
  let b := u.2.1.1
  let d := u.2.1.2.1
  let c := u.2.1.2.2
  gate (size u) • ((y*c,(a-z)*c,(b-y)*c),((d-a)*c,-b*c,z*y+y*a+a*b+b*d-c),c)

private theorem smooth : ContDiff ℝ 1 field := by
  have g : ContDiff ℝ 1 (fun u : State => gate (size u)) :=
    gate.contDiff.comp (show ContDiff ℝ 1 size by unfold size; fun_prop)
  unfold field
  exact g.smul (by fun_prop)

private theorem bounded : ∃ L : ℝ≥0, ∀ u, ‖field u‖ ≤ L := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:State) 5).exists_bound_of_continuousOn
    smooth.continuous.continuousOn
  refine ⟨M.toNNReal, fun u => ?_⟩
  by_cases h : size u < 25
  · let v : State := (u.1,u.2.1,0)
    have hv : v ∈ closedBall (0:State) 5 := by
      rw [mem_closedBall, dist_zero_right]
      simp only [v,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
      unfold size at h
      repeat' constructor
      all_goals nlinarith [sq_nonneg u.1.1,sq_nonneg u.1.2.1,sq_nonneg u.1.2.2,
        sq_nonneg u.2.1.1,sq_nonneg u.2.1.2.1,sq_nonneg u.2.1.2.2]
    exact le_trans (hM v hv) (Real.le_coe_toNNReal M)
  · have hq : gate (size u) = 0 := by
      apply gate.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact (le_of_not_gt h).trans (le_abs_self _)
    simp [field,hq]

private theorem launch {T : ℝ} (y : State) (hT : 0 ≤ T) :
    ∃ f : ℝ → State, f 0 = y ∧ ∀ t ∈ Icc (0:ℝ) T, HasDerivAt f (field (f t)) t := by
  obtain ⟨L,hL⟩ := bounded
  let r := L * (T+1).toNNReal
  let z : Icc (-1:ℝ) (T+1) := ⟨0,by constructor <;> linarith⟩
  obtain ⟨K,hK⟩ := (smooth).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall y (r:ℝ)) (isCompact_closedBall y r)
  have pic : IsPicardLindelof (fun _ => field) z y r 0 L K := by
    refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, fun _ _ a _ => hL a, ?_⟩
    change (L:ℝ) * max (T+1-0) (0- -1) ≤ (r:ℝ) - ↑(0:ℝ≥0)
    simp [r, Real.coe_toNNReal _ (by linarith : 0 ≤ T+1), max_eq_left (by linarith : 1 ≤ T+1)]
  obtain ⟨f,init,rate⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨f,init,fun t ht => ?_⟩
  have ht' : -1 < t ∧ t < T+1 := by constructor <;> linarith [ht.1,ht.2]
  exact (rate t ⟨ht'.1.le,ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)


/-- No intervention at any positive time. -/
theorem existsLive {e T : ℝ} (he : e ∈ Icc (0:ℝ) (1/8)) (hT : 0 ≤ T) :
    ∃ x, Start x e ∧ Live x T := by
  obtain ⟨f,init,rate⟩ := launch ((0,0,1),(e,0,0),0) hT
  let x : Run := ⟨fun t => (f t).1.1, fun t => (f t).1.2.1, fun t => (f t).1.2.2,
    fun t => (f t).2.1.1, fun t => (f t).2.1.2.1, fun t => (f t).2.1.2.2,
    fun t => (f t).2.2⟩
  let w := fun t => gate (size (f t))
  have start : Start x e := by simp [Start,x,init]
  have run : Rates x T w := by
    intro t ht
    have z := rate t ht
    exact ⟨z.fst.fst,z.fst.snd.fst,z.fst.snd.snd,z.snd.fst.fst,z.snd.fst.snd.fst,
      z.snd.fst.snd.snd,z.snd.snd⟩
  refine ⟨x,start,?_⟩
  intro t ht
  have n := run.norm start ht
  have v := run.budget start (fun _ => gate.nonneg' _) ht
  unfold cost at v
  have ok : w t = 1 := by
    apply gate.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]
    change -20 ≤ x.z t^2+x.y t^2+x.a t^2+x.b t^2+x.d t^2+x.c t^2 ∧
      x.z t^2+x.y t^2+x.a t^2+x.b t^2+x.d t^2+x.c t^2 ≤ 20
    have small : e^2 ≤ 1/64 := by nlinarith only [he.1,he.2]
    constructor <;> nlinarith only [small,v,n,sq_nonneg e,sq_nonneg (x.y t),
      sq_nonneg (x.a t),sq_nonneg (x.b t),sq_nonneg (x.d t),sq_nonneg (x.c t)]
  simpa only [ok] using run t ht

end Music.Band
