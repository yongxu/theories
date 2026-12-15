import AlongSegments

/-! Propagate zero through connected open regions. The linear
system may change with position, so its operator is bounded only
on the short segment being traversed. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Set U} {f : U → Y} {P : U → U → Y →L[ℝ] Y} {x y : U}

structure Transported (S : Set U) (P : U → U → Y →L[ℝ] Y) (f : U → Y) : Prop where
  regular : ∀ z ∈ S, ∀ v, ContinuousAt (fun t => P v t) z
  smooth : ∀ z ∈ S, DifferentiableAt ℝ f z
  law : ∀ z ∈ S, ∀ v, fderiv ℝ f z v = P v z (f z)

namespace Transported
variable (h : Transported S P f)
include h

theorem segment (seg : ∀ z ∈ Icc (0:ℝ) 1, x+z • (y-x) ∈ S) (start : f x = 0) : f y = 0 := by
  let v := y-x
  let c (t : ℝ) := x+t • v
  have d (t : ℝ) : HasDerivAt c v t := by
    simpa [c] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have law (t) (i : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f ∘ c) (P v (c t) (f (c t))) t := by
    rw [← h.law (c t) (seg t i)]
    exact (h.smooth _ (seg t i)).hasFDerivAt.comp_hasDerivAt t (d t)
  have s : ContinuousOn (fun t => P v (c t)) (Icc (0:ℝ) 1) :=
    fun t i => ((h.regular (c t) (seg t i) v).comp (d t).continuousAt).continuousWithinAt
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn s
  have z : (f ∘ c) 0 = 0 := by simpa [c] using start
  have q := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f ∘ c)
    (f' := fun t => P v (c t) (f (c t))) (a := 0) (b := 1) (K := K)
    (fun t i => (law t i).continuousAt.continuousWithinAt)
    (fun t i => (law t (Ico_subset_Icc_self i)).hasDerivWithinAt) z
    (fun t i => ((P v (c t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (b t (Ico_subset_Icc_self i)) (norm_nonneg _)))
  simpa [c,v] using q 1 (right_mem_Icc.mpr zero_le_one)

theorem zero (op : IsOpen S) (conn : IsPreconnected S) (i : x ∈ S) (z : f x = 0) :
    ∀ y ∈ S, f y = 0 := by
  let R (y z : U) := f y = 0 ↔ f z = 0
  have localEq (y) (a : y ∈ S) : ∀ᶠ t in 𝓝[S] y, R y t := by
    obtain ⟨ε,b,u⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds a)
    have p := Metric.mem_ball_self b (x := y)
    have w := convex_ball y ε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y b)] with t q
    exact ⟨h.segment (fun _ r => u (w.add_smul_sub_mem p q r)),
      h.segment (fun _ r => u (w.add_smul_sub_mem q p r))⟩
  intro y j
  exact (conn.induction₂ R localEq (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) i j).mp z

end Transported
end
end Radar.Radiation
