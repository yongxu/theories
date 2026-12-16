import WhenEveryoneMeets

/-!
What if every site retains the same ability to initiate a contact
that was available at the beginning? Try an ordered pair using only the
local amount at the source. The old pulse is not read. The order of
offers, and access to this operation after a tie, are extra conditions.
-/
set_option autoImplicit false
namespace Division.Return.Amount
variable {I K : Type} [Fintype K] [DecidableEq I]
  {t : Stock I K} {m b i j : I} {v : Values I}

omit [DecidableEq I] in
theorem admissible (h : Hub t b) (v : Values I) (i j : I) :
    accepts t v i j ↔ v i ≠ 0 ∧ Ready t i j := by
  rw [test]
  refine and_congr_right fun _ => ⟨fun positive => ?_,fun on => by rw [on.2.1];decide⟩
  have ne : i ≠ j := by
    rintro rfl
    have e := Finset.sum_nonneg (s := Finset.univ) (fun k _ => mul_self_nonneg (t i k))
    unfold gain at positive
    omega
  apply (h.exact ne).mpr
  by_cases ib : i = b
  · exact .inl ib
  by_cases jb : j = b
  · exact .inr jb
  exact (positive.ne (h.apart i j ib jb ne).symm).elim

theorem launched (on : Ready t i j) (nz : v i ≠ 0) :
    contact t v i j = some (charged (landed t i j v)) := by
  have hit : accepts t v i j := (test ..).mpr ⟨nz,by rw [on.2.1];decide⟩
  dsimp only [accepts] at hit
  dsimp only [contact]
  rw [if_pos hit]
  rw [driven,arrival on nz]

omit [DecidableEq I] in
theorem anyOrigin (h : Hub t b) (silent : v b = 0) (i : I) :
    (∃ j, accepts t v i j) ↔ v i ≠ 0 := by
  refine ⟨fun ⟨j,z⟩ => ((test ..).mp z).1,fun ne => ?_⟩
  have away : i ≠ b := fun eq => ne (eq.symm ▸ silent)
  exact ⟨b,(admissible h v i b).mpr ⟨ne,(h.forward away).reverse⟩⟩

theorem newStart (h : Hub t b) (silent : v b = 0) (nonzero : v i ≠ 0) (jb : j ≠ b) :
    let w := pass t v i b
    contact t v i b = some (charged (landed t i b v)) ∧
    (charged (landed t i b v)).stock = t ∧ w i = 0 ∧ w b = v i ∧
    contact t w b j = some (charged (landed t b j w)) ∧
    (charged (landed t b j w)).stock ≠ t ∧
    (charged (landed t b j w)).data j = w j + v i ∧
    History (landed t b j w) b := by
  have ib : i ≠ b := fun e => nonzero (e.symm ▸ silent)
  have a := (h.forward ib).reverse
  have d := h.forward jb
  have transfer := passes_unit v a.1 a.2.1
  have got : pass t v i b b = v i := by rw [transfer.2,silent,zero_add]
  have active : pass t v i b b ≠ 0 := by rwa [got]
  exact ⟨launched a nonzero,still a (h.unit _ ib),transfer.1,got,launched d active,
    (h.changes d).mpr rfl,((passes_unit _ d.1 d.2.1).2).trans (by rw [got]),
    t,j,_,h,jb,rfl⟩

end Division.Return.Amount
