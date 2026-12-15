import NoLostField

/-! At a point of maximum rank, the image of the derivative
provides just enough linear tests to detect its kernel nearby. -/
namespace Radar.Overlap
noncomputable section
open Filter Topology Set LinearMap Module
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ U]

theorem largest {f : U → U →L[ℝ] Z} {D : Set U} (h : D.Nonempty) :
    ∃ x ∈ D, ∀ y ∈ D,
      finrank ℝ (f y).toLinearMap.range ≤ finrank ℝ (f x).toLinearMap.range := by
  let r (x : U) := finrank ℝ (f x).toLinearMap.range
  have b : BddAbove (r '' D) := by
    refine ⟨finrank ℝ U,?_⟩
    rintro _ ⟨w,_,rfl⟩
    exact (f w).toLinearMap.finrank_range_le
  obtain ⟨x,i,e⟩ := Nat.sSup_mem (h.image r) b
  refine ⟨x,i,fun y j => ?_⟩
  change r y ≤ r x
  rw [e]
  exact le_csSup b (mem_image_of_mem r j)

theorem tests [FiniteDimensional ℝ Z] (L : U →L[ℝ] Z) :
    ∃ (T : Z →L[ℝ] L.toLinearMap.range) (S : L.toLinearMap.range →L[ℝ] U),
      (T.comp L).comp S = 1 := by
  let A := L.toLinearMap
  obtain ⟨Q,j⟩ := A.range.exists_isCompl
  obtain ⟨S,s⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  refine ⟨(A.range.projectionOnto Q j).toContinuousLinearMap,S.toContinuousLinearMap,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have b : A (S v) = (v:Z) := congrArg Subtype.val (LinearMap.congr_fun s v)
  change A.range.projectionOnto Q j (A (S v)) = v
  rw [b,Submodule.projectionOnto_apply_left j]

theorem same_kernel [FiniteDimensional ℝ V] {L : U →L[ℝ] Z} {T : Z →L[ℝ] V}
    (r : finrank ℝ L.toLinearMap.range ≤ finrank ℝ V)
    (onto : Function.Surjective (T.comp L)) :
    L.toLinearMap.ker = (T.comp L).toLinearMap.ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro u h
    rw [LinearMap.mem_ker] at h ⊢
    change T (L.toLinearMap u) = 0
    rw [h,map_zero]
  have a := L.toLinearMap.finrank_range_add_finrank_ker
  have b := (T.comp L).toLinearMap.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto,finrank_top] at b
  omega

end
end Radar.Overlap
