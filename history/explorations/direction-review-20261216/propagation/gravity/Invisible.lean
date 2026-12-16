import FieldLaw

/-! The constant left by tests on rays. If two conserved symmetric
sources give the same nine readings everywhere, their difference is
one constant multiple of the metric. An Einstein law with specified
sources and a free choice of vacuum zero are different questions. -/
namespace Radar.Patch
noncomputable section
variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : Metric V}
  (P : Patch U g) {e a b : V} (p : g.Basis3 e a b)
  {R S T : Field U V} {κ Λ : ℝ}

include p in
theorem must_conserve (r : P.Smooth R) (t : P.Smooth T) (bianchi : P.Bianchi e a b R)
    (positive : κ ≠ 0) (law : P.Einstein e a b R T κ Λ) : P.Conserved e a b T := by
  let q := halfTrace e a b R
  have d (y) (hy : y ∈ P.region) : DifferentiableAt ℝ q y := P.smooth_trace e a b r hy
  have equal (y) (hy : y ∈ P.region) : residual R T κ y = (q y - Λ) • g.tensor := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun (LinearMap.congr_fun (law y hy) u) v
    simp only [q,residual,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.sub_apply,smul_eq_mul] at h ⊢
    linarith
  intro x h w
  have eq := P.linear_div e a b κ r t h w
  rw [P.metric_div p equal h ((d x h).sub_const Λ),bianchi x h] at eq
  have diff : P.along (fun y => q y - Λ) x w = P.along q x w :=
    DFunLike.congr_fun ((d x h).hasFDerivAt.sub_const Λ).fderiv (P.frame x w)
  rw [diff] at eq
  exact (mul_eq_zero.mp (show κ*P.div e a b T x w = 0 by
    dsimp only [q] at eq
    linarith)).resolve_left positive

include p in
theorem unseen_iff (s : P.Smooth S) (t : P.Smooth T)
    (symS : ∀ x ∈ P.region, ∀ u v, S x u v = S x v u)
    (symT : ∀ x ∈ P.region, ∀ u v, T x u v = T x v u)
    (cs : P.Conserved e a b S) (ct : P.Conserved e a b T) :
    P.Nine e a b S T 1 ↔ ∃ c : ℝ, ∀ x ∈ P.region, S x = T x + c • g.tensor := by
  constructor
  · intro light
    let f := fun x => residual S T 1 x (1,0) (1,0)
    have df (x) (h : x ∈ P.region) : DifferentiableAt ℝ f x := P.smooth_residual 1 s t x h _ _
    have scalar (x) (h : x ∈ P.region) : residual S T 1 x = f x • g.tensor := by
      have sym (u v) : residual S T 1 x u v = residual S T 1 x v u := by
        simp only [residual,LinearMap.sub_apply,LinearMap.smul_apply,symS x h u v,symT x h u v]
      exact (p.nine _ sym).mp (fun i => sub_eq_zero.mpr (light x h i))
    have zero (x) (h : x ∈ P.region) (w) : P.along f x w = 0 := by
      rw [← P.metric_div p scalar h (df x h),P.linear_div e a b 1 s t h,cs x h,ct x h]
      ring
    obtain ⟨c,q⟩ := P.constant_from_gradient df zero
    refine ⟨c,fun x h => ?_⟩
    have k := scalar x h
    rw [q x h] at k
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have m := LinearMap.congr_fun (LinearMap.congr_fun k u) v
    simp only [residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul] at m ⊢
    linarith
  · rintro ⟨c,h⟩ x hx i
    simp [h x hx,(p.lightlike i).2]

theorem shift (law : P.Einstein e a b R T κ Λ) (c : ℝ) :
    P.Einstein e a b R (fun x => T x + c • g.tensor) κ (Λ+κ*c) := by
  intro x h
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have m := LinearMap.congr_fun (LinearMap.congr_fun (law x h) u) v
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at m ⊢
  linarith

end
end Radar.Patch
