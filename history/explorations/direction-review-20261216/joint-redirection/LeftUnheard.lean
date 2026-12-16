import AnotherOrigin

/-! What remains elsewhere is exactly what can initiate another contact,
provided the initial pair operation is still available to all. -/
set_option autoImplicit false
namespace Division.Return.Amount
open Finset
variable {I K : Type} [Fintype K] [DecidableEq I]
    {t : Stock I K} {m b : I} {v : Values I} {s : ℕ → I} {n : ℕ}

theorem atTie (h : Hub t m) (bm : b ≠ m) (nz : v m ≠ 0) (tie : firstTie m b v s n) :
    let endState := run (starts t m b v) s n
    ∀ i, endState.data i = if i ∈ seen m b s n then 0 else v i := by
  have his : History (landed t m b v) m := ⟨t,b,v,h,bm,rfl⟩
  have old (j : ℕ) (lt : j < n) : value ((landed t m b v).run s j) ≠ 0 := by
    rw [(invited h bm v s j).1.2.1]
    exact tie.2 _ lt
  let r := (landed t m b v).run s n
  have g : gathered v (seen m b s n) r := (invited h bm v s n).1
  dsimp only
  rw [first (h.forward bm) nz,beforeEmpty his s n old]
  intro i
  by_cases eq : i = r.holder
  · subst i
    rw [if_pos g.1]
    exact g.2.1.trans tie.1
  · exact g.2.2 i eq

theorem canBegin (h : Hub t m) (bm : b ≠ m) (nz : v m ≠ 0) (tie : firstTie m b v s n) :
    let r := run (starts t m b v) s n
    ∀ i, (∃ j, accepts r.stock r.data i j) ↔ i ∉ seen m b s n ∧ v i ≠ 0 := by
  obtain ⟨_,silent,_,_,hub⟩ := vanishes h bm nz tie
  intro r i
  have on : r.data r.holder = 0 := silent
  rw [anyOrigin hub on]
  dsimp only [r]
  rw [atTie h bm nz tie i]
  by_cases e : i ∈ seen m b s n <;> simp [e]

theorem reuse (h : Hub t m) (bm : b ≠ m) (nz : v m ≠ 0) (tie : firstTie m b v s n)
    {i : I} (absent : i ∉ seen m b s n) (amount : v i ≠ 0) :
    let r := run (starts t m b v) s n
    let w := pass r.stock r.data i r.holder
    contact r.stock r.data i r.holder = some (charged (landed r.stock i r.holder r.data)) ∧
    (charged (landed r.stock i r.holder r.data)).stock = r.stock ∧
    w r.holder = v i ∧
    ∀ j, j ≠ r.holder →
      contact r.stock w r.holder j = some (charged (landed r.stock r.holder j w)) ∧
      (charged (landed r.stock r.holder j w)).stock ≠ r.stock ∧
      (charged (landed r.stock r.holder j w)).data j = w j + v i := by
  obtain ⟨_,silent,_,_,hub⟩ := vanishes h bm nz tie
  intro r w
  have e : r.data i = v i := (atTie h bm nz tie i).trans (if_neg absent)
  have ne : r.data i ≠ 0 := by rwa [e]
  have ib : i ≠ r.holder := fun eq => ne (eq.symm ▸ (show r.data r.holder = 0 from silent))
  have go := newStart hub (show r.data r.holder = 0 from silent) ne ib
  refine ⟨go.1,go.2.1,go.2.2.2.1.trans e,fun j diff => ?_⟩
  have next := (newStart hub (show r.data r.holder = 0 from silent) ne diff).2.2.2.2
  exact ⟨next.1,next.2.1,next.2.2.1.trans (by rw [e])⟩

end Division.Return.Amount
