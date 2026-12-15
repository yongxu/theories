import KeepTheChoice

/-! From the two possible deliveries choose *afterwards* whether
to keep only what came first or only what came later. In either
case the next participant uses a single script. No stored history,
test of K or response-dependent branching is required. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]

theorem retainAppend {s t : State G} {a : G} {L M : Script G}
    (l : retains s a t L) (r : retains s a (run t L) M) : retains s a t (L ++ M) := by
  induction L generalizing t with
  | nil => exact r
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    exact ⟨l.1,ih l.2 r⟩

theorem retainReverse {s t : State G} {a : G} {L : Script G}
    (ok : retains s a t L) : retains s a (run t L) L.reverse := by
  induction L generalizing t with
  | nil => exact ok
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [run,List.reverse_cons]
    apply retainAppend (ih ok.2)
    rw [rewind,retains,Composite.undo]
    have ready : s ⊆ step t x y ∧ a ∉ step t x y := by
      have h : retains s a (step t x y) L := ok.2
      cases L with
      | nil => exact h
      | cons c L => obtain ⟨_,_⟩ := c;exact h.1
    exact ⟨ready,ok.1⟩

end JointDecision.Attempts

namespace JointDecision.Hidden
open Composite Finset Attempts
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
    {P : Finset ℕ} {i j : ℕ}

def chooseFrom (marked plain targetMarked targetPlain : State G) (a : G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧
    run marked L = targetMarked ∧ run plain L = targetPlain ∧
    retains targetMarked a marked L ∧ retains targetPlain a plain L

theorem turnAround (d : Two G) (P : Finset ℕ) (i j n : ℕ) :
    let x := leftWith d P i
    let y := leftWith d P j
    let t := both d P i j
    let u := insert (extra d i j) t
    chooseFrom u t x y d.a n ↔ ∃ L : Script G, L.length ≤ n ∧ leavesChoice d P i j L := by
  intro x y t u
  constructor
  · rintro ⟨L,len,l,r,a,b⟩
    have left := retainReverse a
    have right := retainReverse b
    rw [l] at left
    rw [r] at right
    refine ⟨L.reverse,by simpa using len,?_,?_,left,right⟩
    · change run x L.reverse = u
      rw [← l,rewind]
    change run y L.reverse = t
    rw [← r,rewind]
  rintro ⟨L,len,ok⟩
  change run x L = u ∧ run y L = t ∧ retains x d.a x L ∧ retains y d.a y L at ok
  obtain ⟨l,r,a,b⟩ := ok
  refine ⟨L.reverse,by simpa using len,?_,?_,?_,?_⟩
  · rw [← l,rewind]
  · rw [← r,rewind]
  · rw [← l];exact retainReverse a
  rw [← r];exact retainReverse b

/-- The release need not be a return. Both lower bounds concern
an exact final stock (including the removal of K) and allow the
later fixed script to be freely redesigned. -/
theorem eitherWay (fr : d.Free) (mi : i ∈ P) (mj : j ∈ P) (ne : i ≠ j) (n : ℕ) :
    let x := leftWith d P i
    let y := leftWith d P j
    let t := both d P i j
    let u := insert (extra d i j) t
    (chooseFrom u t x y d.a n ↔ enoughFixed P i j n) ∧
    (chooseFrom u t y x d.a n ↔ enoughFixed P i j n) := by
  refine ⟨(turnAround d P i j n).trans (fixedTime fr mi mj ne n).2,?_⟩
  have h := (turnAround d P j i n).trans (fixedTime fr mj mi ne.symm n).2
  have eq : enoughFixed P j i n ↔ enoughFixed P i j n :=
    or_congr Iff.rfl (and_congr Iff.rfl ⟨gap.symm,gap.symm⟩)
  rw [symmetric d j i,eitherOrder d P j i] at h
  exact h.trans eq


/-- Only the exact endpoints matter to this lower bound. There
is no preservation condition on the intermediate states. -/
theorem noShortcut (fr : d.Free) (ne : i ≠ j) {L : Script G}
    (l : run (insert (extra d i j) (both d P i j)) L = leftWith d P i)
    (r : run (both d P i j) L = leftWith d P j) : enoughFixed P i j L.length := by
  have sub : ({partner d i,partner d j} : State G) ⊆ both d P i j := by
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [both,leftWith]
  have back : coversBoth d P i j L.reverse := by
    constructor
    · rw [← l,rewind];exact sub.trans (subset_insert ..)
    rw [← r,rewind];exact sub
  simpa only [List.length_reverse] using minimumFixed fr ne back

end JointDecision.Hidden
