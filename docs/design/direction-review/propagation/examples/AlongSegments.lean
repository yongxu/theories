import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Propagate one initial reading on a connected open set.
Use uniqueness only on short segments. Neither convexity of
the whole region nor knowledge of whole level sets is needed. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {S : Set E}
  {f g : E → D} {P : E → D → D} {x y : E}

def Evolves (S : Set E) (P : E → D → D) (f : E → D) :=
  ∀ x ∈ S, DifferentiableAt ℝ f x ∧ ∀ v, fderiv ℝ f x v = P v (f x)

theorem Evolves.along (d : Evolves S P f) (x v : E) {t : ℝ} (h : x+t • v ∈ S) :
    HasDerivAt (fun z => f (x+z • v)) (P v (f (x+t • v))) t := by
  have j : HasDerivAt (fun z : ℝ => x+z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  rw [← (d _ h).2 v]
  exact (d _ h).1.hasFDerivAt.comp_hasDerivAt_of_eq t j rfl

variable {T : ℝ}

theorem unique_motion {F H : ℝ → D} {Z : D → D} (smooth : ContDiff ℝ 1 Z)
    (a : ∀ z ∈ Icc 0 T, HasDerivAt F (Z (F z)) z)
    (b : ∀ z ∈ Icc 0 T, HasDerivAt H (Z (H z)) z)
    (start : F 0 = H 0) : EqOn F H (Icc 0 T) := by
  have i : ContinuousOn F (Icc 0 T) := fun t h => (a t h).continuousAt.continuousWithinAt
  have j : ContinuousOn H (Icc 0 T) := fun t h => (b t h).continuousAt.continuousWithinAt
  let U := F '' Icc 0 T ∪ H '' Icc 0 T
  have c : IsCompact U := (isCompact_Icc.image_of_continuousOn i).union
    (isCompact_Icc.image_of_continuousOn j)
  obtain ⟨K,m⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact c
    smooth.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => Z) (s := fun _ => U)
    (fun _ _ => m) i
    (fun t h => (a t (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun t h => Or.inl (mem_image_of_mem F (Ico_subset_Icc_self h))) j
    (fun t h => (b t (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun t h => Or.inr (mem_image_of_mem H (Ico_subset_Icc_self h))) start

theorem segment_unique (smooth : ∀ v, ContDiff ℝ 1 (P v))
    (a : Evolves S P f) (b : Evolves S P g)
    (seg : ∀ z ∈ Icc (0:ℝ) 1, x+z • (y-x) ∈ S) (start : f x = g x) : f y = g y := by
  let v := y-x
  let F (t : ℝ) := f (x+t • v)
  let H (t : ℝ) := g (x+t • v)
  have s : F 0 = H 0 := by simpa [F,H] using start
  have r := unique_motion (T := 1) (smooth v) (fun t h => a.along x v (seg t h))
    (fun t h => b.along x v (seg t h)) s
  simpa [F,H,v] using r (right_mem_Icc.mpr zero_le_one)

theorem determined (op : IsOpen S) (conn : IsPreconnected S) (smooth : ∀ v, ContDiff ℝ 1 (P v))
    (a : Evolves S P f) (b : Evolves S P g) (h : x ∈ S) (start : f x = g x) :
    EqOn f g S := by
  let R (y z : E) := f y = g y ↔ f z = g z
  have localEq (y) (i : y ∈ S) : ∀ᶠ z in 𝓝[S] y, R y z := by
    obtain ⟨ε,t,u⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds i)
    have p := Metric.mem_ball_self t (x := y)
    have w := convex_ball y ε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y t)] with z q
    exact ⟨segment_unique smooth a b (fun _ r => u (w.add_smul_sub_mem p q r)),
      segment_unique smooth a b (fun _ r => u (w.add_smul_sub_mem q p r))⟩
  intro y i
  exact (conn.induction₂ R localEq (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) h i).mp start

end
end Radar.Radiation
