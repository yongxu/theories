import Dao.Analysis.ActionValue

/-!
# When can two records be obtained from one another?

Take two finite experiments. Each origin has a unique most probable
record in the first experiment. If the second experiment attains
the same heights on a bijective labeling, then every stochastic
recoding producing it is forced, even if the heights differ among
origins. The first labeling must itself be bijective. This argument
does not use the lattice, a prior, or a noise model.
-/

namespace PeakLabels

open Dao.Analysis.Probability Dao.Analysis.ActionValue
noncomputable section

variable {S X : Type*} [Fintype X] {a b : S ≃ X} {u v : S → X → ℝ}

theorem forced {c : S → X} (positive : ∀ i, 0 < u i (c i))
    (strict : ∀ i x, x ≠ c i → u i x < u i (c i))
    (same : ∀ i, u i (c i) = v i (b i))
    {K : FinKernel X X} (law : ∀ i, through K (u i) = v i) :
    ∀ i x, 0 < (K x).w (b i) → x = c i := by
  let size (y : X) := ∑ x, (K x).w y
  have remainder (i : S) :
      ∑ x, (u i (c i) - u i x) * (K x).w (b i) =
        u i (c i) * (size (b i) - 1) := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [mul_sub,mul_one]
    change _ - through K (u i) (b i) = _
    rw [law i,← same i]
  have nn (i : S) (x : X) :
      0 ≤ (u i (c i) - u i x) * (K x).w (b i) := by
    apply mul_nonneg _ ((K x).nonneg _)
    by_cases f : x = c i
    · simp [f]
    exact (sub_pos.mpr (strict _ _ f)).le
  have lower (y : X) : 0 ≤ size y - 1 := by
    obtain ⟨i,rfl⟩ := b.surjective y
    have k := Finset.sum_nonneg (s := Finset.univ) (fun x _ => nn i x)
    rw [remainder] at k
    exact nonneg_of_mul_nonneg_right k (positive i)
  have total : ∑ y, (size y - 1) = 0 := by
    unfold size
    rw [Finset.sum_sub_distrib,Finset.sum_comm]
    simp only [FinDist.sumEqOne,sub_self]
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => lower y)).mp total
  intro i x l
  have eq := remainder i
  rw [z _ (Finset.mem_univ _),mul_zero] at eq
  have w := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nn i x)).mp eq x (Finset.mem_univ _)
  by_contra h
  exact (mul_pos (sub_pos.mpr (strict _ _ h)) l).ne' w

/-- No loss of peak labels can be hidden by using a randomized channel. -/
theorem necessary {c : S → X} (positive : ∀ i, 0 < u i (c i))
    (strict : ∀ i x, x ≠ c i → u i x < u i (c i))
    (same : ∀ i, u i (c i) = v i (b i))
    {K : FinKernel X X} (law : ∀ i, through K (u i) = v i) :
    Function.Injective c := by
  have onto : Function.Surjective (c ∘ b.symm) := by
    intro x
    have received : ∃ y, 0 < (K x).w y := by
      by_contra! missed
      have zero := Finset.sum_nonpos (s := Finset.univ) (fun y _ => missed y)
      rw [(K x).sumEqOne] at zero
      exact one_pos.not_ge zero
    obtain ⟨y,h⟩ := received
    obtain ⟨i,rfl⟩ := b.surjective y
    exact ⟨b i,by rw [Function.comp_apply,b.symm_apply_apply]; exact (forced positive strict same law i x h).symm⟩
  have k := Finite.injective_iff_surjective.mpr onto
  intro i j e
  apply b.injective
  apply k
  simpa only [Function.comp_apply,b.symm_apply_apply] using e

theorem exact (positive : ∀ i, 0 < u i (a i))
    (strict : ∀ i x, x ≠ a i → u i x < u i (a i))
    (same : ∀ i, u i (a i) = v i (b i)) :
    (∃ K : FinKernel X X, ∀ i, through K (u i) = v i) ↔
    ∀ i j, u i (a j) = v i (b j) := by
  classical
  constructor
  · rintro ⟨K,w⟩ i j
    have only (x : X) (_ : x ∈ Finset.univ) (d : x ≠ a j) : (K x).w (b j) = 0 :=
      le_antisymm (not_lt.mp (fun l => d (forced (c := a) positive strict same w _ _ l)))
        ((K x).nonneg _)
    have one : (K (a j)).w (b j) = 1 := by
      have h := (K (a j)).sumEqOne
      rw [Finset.sum_eq_single_of_mem (b j) (Finset.mem_univ _)] at h
      · exact h
      · intro y _ d
        obtain ⟨k,rfl⟩ := b.surjective y
        exact le_antisymm (not_lt.mp (fun l =>
          d (congrArg b (a.injective (forced (c := a) positive strict same w _ _ l)).symm)))
          ((K _).nonneg _)
    rw [← w i]
    unfold through
    rw [Finset.sum_eq_single_of_mem (a j) (Finset.mem_univ _),one,mul_one]
    intro x r e
    rw [only x r e,mul_zero]
  · intro eq
    refine ⟨fun x => diracDist (b (a.symm x)),fun i => ?_⟩
    funext y
    obtain ⟨j,rfl⟩ := b.surjective y
    simp [through,diracDist]
    rw [Finset.sum_eq_single_of_mem (a j) (Finset.mem_univ _)]
    · simp [eq]
    · intro x _ d
      rw [if_neg (fun h => d (by rw [h,a.apply_symm_apply]))]

#print axioms forced
#print axioms necessary
#print axioms exact

end
end PeakLabels
