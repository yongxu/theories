import WhatSwitchingCosts

/-! If both runs attain a condition requiring z, remove
the first distinguishing miss. The exchange of the two histories
before that miss costs time and need not be imitated. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

def endsAt (P s t : State G) (n : ℕ) (p : Plan G) :=
  keptDuring P s (path s n p) ∧ finish s n p = t

def cleanArrival (P s : State G) (z : G) (n : ℕ) :=
  ∃ p, endsAt P s (insert z s) n p ∧ endsAt P (insert z s) (insert z s) n p

def finishesIn (P s : State G) (allowed : State G → Prop) (n : ℕ) (p : Plan G) :=
  keptDuring P s (path s n p) ∧ allowed (finish s n p)

def limitedArrival (P s : State G) (z : G) (n k : ℕ) :=
  ∃ p, ∀ t, t = s ∨ t = insert z s →
    fulfills P t z n p ∧ (finish t n p).card ≤ s.card + 1 + k

variable {allowed : State G → Prop}

theorem finishesIn.next (ok : finishesIn P s allowed (n+1) (.ask x y p q)) :
    finishesIn P (step s x y) allowed n (if enabled s x y then p else q) := by
  rw [finishesIn,finish,path,run,keptDuring] at ok
  exact ⟨ok.1.2,ok.2⟩

/-- In the absence of slack the shorter witness is the actual path
from the smaller state with a single missed call taken out. -/
def exactTrace (s : State G) (z : G) (n : ℕ) (p : Plan G) (A B : Script G) :=
  (A ++ B).length + 1 = n →
    ∃ x y, path s n p = A ++ (x,y)::B ∧
      ¬enabled (run s A) x y ∧ enabled (insert z (run s A)) x y

theorem skipMiss (out : z ∉ s) (final : ∀ t, allowed t → z ∈ t)
    (l : finishesIn P s allowed n p) (r : finishesIn P (insert z s) allowed n p) :
    ∃ A B : Script G, (A ++ B).length < n ∧
      z ∉ seen s A ∧ ¬blockedBy P (run s A) z ∧ allowed (run s (A ++ B)) ∧
      exactTrace s z n p A B := by
  induction n generalizing s p with
  | zero => exact (out (final s l.2)).elim
  | succ n ih =>
    cases p with
    | stop => exact (out (final s l.2)).elim
    | ask x y p q =>
      have left := l.next
      have right := r.next
      by_cases on : enabled s x y
      · rw [if_pos on] at left
        rw [if_pos (enabledMore (subset_insert ..) on)] at right
        by_cases eq : x*y = z
        · obtain ⟨back,there⟩ := exchanges out on eq
          rw [back] at left;rw [there] at right
          obtain ⟨A,B,k,h,yes,end',_⟩ := ih out right left
          exact ⟨A,B,by omega,h,yes,end',fun e => by omega⟩
        obtain ⟨eq',none⟩ := outOfWay out on eq
        rw [eq'] at right
        obtain ⟨A,B,k,h,yes,end',trace⟩ := ih none left right
        refine ⟨(x,y)::A,B,?_,?_,yes,end',?_⟩
        · rw [List.cons_append,List.length_cons];omega
        · rw [seen,mem_union];exact not_or.mpr ⟨out,h⟩
        intro total
        rw [List.cons_append,List.length_cons] at total
        obtain ⟨a,b,tail,off,hit⟩ := trace (by omega)
        refine ⟨a,b,?_,off,hit⟩
        rw [path,if_pos on,tail,List.cons_append]
      rw [if_neg on,show step s x y = s from if_neg on] at left
      by_cases yes : enabled (insert z s) x y
      · refine ⟨[],path s n q,Nat.lt_succ_of_le (size ..),out,
          unprotected yes on l.1.initial right.1.initial,left.2,fun _ => ⟨x,y,?_,on,yes⟩⟩
        rw [path,if_neg on,show step s x y = s from if_neg on];rfl
      rw [if_neg yes,show step (insert z s) x y = insert z s from if_neg yes] at right
      obtain ⟨A,B,k,h,a,end',_⟩ := ih out left right
      exact ⟨A,B,by omega,h,a,end',fun e => by omega⟩

end JointDecision.Attempts.Futures
