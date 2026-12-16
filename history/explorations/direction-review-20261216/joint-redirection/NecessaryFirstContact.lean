import WhichWayIsForced

/-! A delivery might be chosen by somebody else. Is the person
doing the later work really allowed to use the same first contact
for any of those conventions? Even arbitrary subsequent feedback
cannot make that first contact common in the fast case. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s : State G} {a b z w : G}
  {p q : Plan G}

def initialCall : Plan G → Option (Call G)
  | .stop => none
  | .ask x y _ _ => some (x,y)

theorem needsFirstDifference (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b)
    (ok : differentEnds (insert z s) s a b p 2) :
    ∃ x y, initialCall p = some (x,y) ∧ enabled (insert z s) x y ∧ ¬enabled s x y := by
  have left : a ∈ insert z s := mem_insert_of_mem ma
  have right : b ∈ insert z s := mem_insert_of_mem mb
  cases p with
  | stop => exact (ok.2.1 mb).elim
  | ask x y yes no =>
    have miss : ¬enabled s x y := fun h =>
      cannotStartTogether left right ma mb ne (enabledMore (subset_insert ..) h) h ok
    refine ⟨x,y,rfl,?_,miss⟩
    by_contra off
    unfold differentEnds at ok
    rw [finish,finish,path,path,if_neg off,if_neg miss,run,run,
      step,if_neg off,step,if_neg miss] at ok
    cases no with
    | stop => exact ok.2.1 mb
    | ask j k _ _ =>
      exact ne ((productOfDrop (x := j) (y := k) left ok.1.1).2.symm.trans
        (productOfDrop (x := j) (y := k) mb ok.2.1).2)

def swapsAt (s : State G) (z a b : G) (p : Plan G) :=
  differentEnds (insert z s) s a b p 2 ∨ differentEnds (insert z s) s b a p 2

theorem determinesMark (ma : a ∈ s) (mb : b ∈ s) (ne : a ≠ b)
    (l : swapsAt s z a b p) (r : swapsAt s w a b q)
    (same : initialCall p = initialCall q) : z = w := by
  have needed {u : G} {tree : Plan G} (h : swapsAt s u a b tree) :
      ∃ x y, initialCall tree = some (x,y) ∧ enabled (insert u s) x y ∧ ¬enabled s x y :=
    h.elim (needsFirstDifference ma mb ne) (needsFirstDifference mb ma ne.symm)
  obtain ⟨x,y,lp,l1,l2⟩ := needed l
  obtain ⟨i,j,rp,r1,_⟩ := needed r
  rw [lp,rp] at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
  by_contra notSame
  have sub {v : G} (a : v ∈ insert z s) (b : v ∈ insert w s) : v ∈ s := by
    rcases mem_insert.mp a with e|h
    · exact (mem_insert.mp b).resolve_left (fun e' => notSame (e.symm.trans e'))
    exact h
  exact l2 ⟨sub l1.1 r1.1,sub l1.2.1 r1.2.1,l1.2.2⟩

end JointDecision.Attempts.Futures

namespace InTime.Arrivals.Remainder
open DihedralGroup Composite JointDecision.Attempts JointDecision.Attempts.Futures

def urgent (i : Bool) : Terms := exceptFor (some (!i))

theorem fastDemand (i : Bool) :
    termsPossible (urgent i) ∧ deadline (urgent i) = true ∧ urgent i (some i) := by
  exact ⟨(proper _).mpr ⟨some (!i),fun h => h rfl⟩,
    by simp [deadline,urgent,exceptFor],by cases i <;> unfold urgent exceptFor <;> decide⟩

theorem firstAtChoice {i : Bool} {p : Decision} (good : accepted (urgent i) p) :
    swapsAt enlarged (direction (!i)) (sr 6) (sr 4) (p.take true) := by
  obtain ⟨valid,fast,asks⟩ := fastDemand i
  obtain ⟨act,yes⟩ := good valid
  rw [fast,if_pos rfl] at act
  have h : builds (firstStock p) (secondStock p) := ⟨p.give,rfl,rfl⟩
  have sides := wholeForces i h ⟨_,_,act⟩ (yes i asks)
  have first := act.1
  rcases sides with ⟨e,f⟩|⟨e,f⟩
  · rw [e,f] at first;exact .inr ⟨first.2,first.1⟩
  rw [e,f] at first;exact .inl first

theorem mustInform {p q : Decision} (l : accepted (urgent true) p)
    (r : accepted (urgent false) q) :
    initialCall (p.take true) ≠ initialCall (q.take true) := by
  intro same
  have e := determinesMark (by decide) (by decide) (by decide)
    (firstAtChoice l) (firstAtChoice r) same
  exact (by decide : direction (!true) ≠ direction (!false)) e

end InTime.Arrivals.Remainder
