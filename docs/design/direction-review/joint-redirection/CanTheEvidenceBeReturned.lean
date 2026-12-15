import WhoCanFindOutAndPutItBack

/-! A test that takes at most four attempts and returns all the materials needs three actual kinds of duplicate, all on one enlarged stock. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {a b i j : G}

/-- Two partners make a new item. Their second meeting holds it.
One of the new item's own contacts must retain a protected item too.
A third kind of contact can erase the new item. -/
structure FourSteps (R : Rule G) (s : State G) (x y i j a b : G) : Prop where
  make : enabled s x y
  fresh : x*y ∉ s
  keep : R (insert (x*y) s) (x,y) = true
  missed : ¬enabled s i j
  heard : enabled (insert (x*y) s) i j
  old : i*j ∈ s
  unchanged : R (insert (x*y) s) (i,j) = true
  clear : enabled s a b
  same : a*b = x*y
  lose : R (insert (x*y) s) (a,b) = false

def shortTestExists (R : Rule G) (s : State G) :=
  ∃ x y i j a b, FourSteps R s x y i j a b

theorem noOtherInput (on : enabled (insert z s) x y) (e : x*y = z) :
    enabled s x y := by
  obtain ⟨l,r⟩ := different on.2.2
  rw [e] at l r
  exact ⟨(mem_insert.mp on.1).resolve_left l,
    (mem_insert.mp on.2.1).resolve_left r,on.2.2⟩

theorem differenceIsNew (on : enabled (insert z s) x y) (off : ¬enabled s x y) :
    x = z ∨ y = z := by
  by_contra! h
  exact off ⟨(mem_insert.mp on.1).resolve_left h.1,
    (mem_insert.mp on.2.1).resolve_left h.2,on.2.2⟩

theorem restoreOne (time : n ≤ 1) (here : z ∈ t) (out : z ∉ s)
    (endAt : leaves R t n p = s) :
    t = insert z s ∧ ∃ a b, enabled s a b ∧ a*b = z ∧ R t (a,b) = false := by
  have diff : t ≠ s := fun e => out (e ▸ here)
  cases n with
  | zero => exact (diff endAt).elim
  | succ n =>
    obtain rfl : n = 0 := by omega
    cases p with
    | stop => exact (diff endAt).elim
    | ask a b yes no =>
      change applyRule R t (a,b) = s at endAt
      have on : enabled t a b := by
        by_contra off
        simp [applyRule,step,off,diff] at endAt
      have change : Composite.flip (a*b) t = s := by
        unfold applyRule at endAt
        split at endAt
        · exact (diff endAt).elim
        simpa only [step,if_pos on] using endAt
      have product : a*b = z := by
        by_contra otherOne
        have eq := Composite.other t (Ne.symm otherOne)
        rw [change] at eq
        exact out (eq.mpr here)
      have can : enabled s a b := by rw [← endAt,stillEnabled]; exact on
      have drop : R t (a,b) = false := by
        apply Bool.eq_false_iff.mpr
        intro keep
        simp [applyRule,on,product,here,keep,diff] at endAt
      refine ⟨?_,a,b,can,product,drop⟩
      rw [product] at change
      rw [← change,Composite.flip,if_pos here,insert_erase here]

theorem sameIfLast (time : n ≤ 2) (same : leaves old s n p = leaves R t n p)
    (diff : reads old s n p ≠ reads R t n p) :
    ∃ k x y l r, n = k+1 ∧ p = .ask x y l r ∧
      (¬(enabled s x y ↔ enabled t x y)) := by
  cases n with
  | zero => exact (diff rfl).elim
  | succ k =>
    cases p with
    | stop => exact (diff rfl).elim
    | ask x y l r =>
      refine ⟨k,x,y,l,r,rfl,rfl,fun eq => diff ?_⟩
      simp only [alone,eq]
      simp only [leaves,route,Concern.Arrangements.follow,eq] at same
      exact congrArg _ (lastOne (n := k) (p := if enabled t x y then l else r)
        (s := applyRule old s (x,y)) (t := applyRule R t (x,y)) (by omega) same)

/-- When two steps remain at the first possible disagreement, the
old side is already back. The observer's contact has no room to
change anything else if the new item must also be cleared. -/
theorem fromLastTwo (time : n ≤ 2) (out : z ∉ s)
    (left : leaves old s n p = s) (right : leaves R (insert z s) n p = s)
    (diff : reads old s n p ≠ reads R (insert z s) n p) :
    (∃ i j, ¬enabled s i j ∧ enabled (insert z s) i j ∧ i*j ∈ s ∧
      R (insert z s) (i,j) = true) ∧
    ∃ a b, enabled s a b ∧ a*b = z ∧ R (insert z s) (a,b) = false := by
  obtain ⟨k,i,j,l,r,rfl,rfl,contrast⟩ := sameIfLast time (left.trans right.symm) diff
  have off : ¬enabled s i j :=
    fun h => contrast (iff_of_true h (enabledMore (subset_insert ..) h))
  have on : enabled (insert z s) i j := by
    by_contra h
    exact contrast (iff_of_false off h)
  have ne : i*j ≠ z := fun e => off (noOtherInput on e)
  have still : z ∈ applyRule R (insert z s) (i,j) := by
    unfold applyRule
    split
    · exact mem_insert_self ..
    rw [step,if_pos on,Composite.other _ (Ne.symm ne)]
    exact mem_insert_self ..
  obtain ⟨same,remove⟩ := restoreOne (n := k)
    (p := if enabled (insert z s) i j then l else r) (by omega) still out right
  rw [same] at remove
  refine ⟨⟨i,j,off,on,?_⟩,remove⟩
  unfold applyRule at same
  split at same
  next h => exact ⟨(mem_insert.mp h.2.1).resolve_left ne,h.2.2⟩
  exact ((forced on).mp rfl).1 same |>.elim

theorem fromLastThree (time : n ≤ 3) (inside : s ⊆ t) (small : t ⊆ insert z s)
    (ok : safeguards old s t (route old t n p))
    (left : leaves old t n p = s) (right : leaves R t n p = s)
    (diff : reads old t n p ≠ reads R t n p) : shortTestExists R s := by
  cases n with
  | zero => exact (diff rfl).elim
  | succ k =>
    cases p with
    | stop => exact (diff rfl).elim
    | ask x y l r =>
      let rest := if enabled t x y then l else r
      rw [alone,alone] at diff
      have answers : reads old (applyRule old t (x,y)) k rest ≠
          reads R (applyRule R t (x,y)) k rest := fun e => diff (congrArg _ e)
      change leaves old (applyRule old t (x,y)) k rest = s at left
      change leaves R (applyRule R t (x,y)) k rest = s at right
      have ne : applyRule R t (x,y) ≠ applyRule old t (x,y) := by
        intro eq
        rw [eq] at answers right
        exact answers (lastTwo (by omega) (left.trans right.symm))
      rw [alwaysOld] at ne answers left
      have occasion : enabled t x y ∧ x*y ∈ t ∧ R t (x,y) = true := by
        by_contra h
        exact ne (if_neg h)
      obtain ⟨on,here,preserve⟩ := occasion
      have retention : applyRule R t (x,y) = t := if_pos ⟨on,here,preserve⟩
      rw [route,safeguards,alwaysOld] at ok
      have out : x*y ∉ s := by
        intro a
        have b := atStart ok.2 a
        rw [step,if_pos on,target] at b
        exact b here
      have eq : t = insert (x*y) s := by
        have this := (mem_insert.mp (small here)).resolve_right out
        exact Subset.antisymm (this.symm ▸ small) (insert_subset here inside)
      have lose : step t x y = s := by simp [eq,step,eq ▸ on,Composite.flip,out]
      rw [lose] at left answers
      rw [retention,eq] at right answers
      obtain ⟨⟨i,j,miss,hear,was,keep⟩,a,b,clear,same,drop⟩ :=
        fromLastTwo (by omega) out left right answers
      rw [eq] at on preserve
      exact ⟨x,y,i,j,a,b,noOtherInput on rfl,out,preserve,miss,hear,was,keep,clear,same,drop⟩

theorem fourNecessary (time : n ≤ 4) (ok : safe old s n p)
    (left : leaves old s n p = s) (right : leaves R s n p = s)
    (diff : reads old s n p ≠ reads R s n p) : shortTestExists R s := by
  cases n with
  | zero => exact (diff rfl).elim
  | succ k =>
    cases p with
    | stop => exact (diff rfl).elim
    | ask x y l r =>
      have eq := firstAgrees ok R
      let rest := if enabled s x y then l else r
      rw [alone,alone,eq] at diff
      change leaves R (applyRule R s (x,y)) k rest = s at right
      rw [eq] at right
      rw [safe,route,safeguards] at ok
      have small : applyRule old s (x,y) ⊆ insert (x*y) s := by
        rw [alwaysOld,step]
        split
        · unfold Composite.flip
          split
          · exact Subset.trans (erase_subset ..) (subset_insert ..)
          exact Subset.refl _
        exact subset_insert ..
      exact fromLastThree (n := k) (p := rest) (by omega) (atStart ok.2) small ok.2 left right
        (fun e => diff (congrArg _ e))

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
