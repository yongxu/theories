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

/-- It is enough that the differential equation hold on an open
set containing every possible zero of the state. -/
theorem zero (op : IsOpen S) {R : Set U} (conn : IsPreconnected R)
    (reg : ContinuousOn f R) (guarded : ∀ z ∈ R, f z = 0 → z ∈ S)
    (i : x ∈ R) (z : f x = 0) : ∀ y ∈ R, f y = 0 := by
  let eqv (y z : U) := f y = 0 ↔ f z = 0
  have localEq (y) (a : y ∈ R) : ∀ᶠ t in 𝓝[R] y, eqv y t := by
    by_cases r : f y = 0
    · obtain ⟨ε,b,u⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (guarded y a r))
      have p := Metric.mem_ball_self b (x := y)
      have w := convex_ball y ε
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y b)] with t q
      exact ⟨h.segment (fun _ j => u (w.add_smul_sub_mem p q j)),
        h.segment (fun _ j => u (w.add_smul_sub_mem q p j))⟩
    filter_upwards [(reg y a).eventually (eventually_ne_nhds r)] with t u
    exact iff_of_false r u
  intro y j
  exact (conn.induction₂ eqv localEq (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) i j).mp z

end Transported
end
end Radar.Radiation
