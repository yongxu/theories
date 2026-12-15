import LiveCalls

/-!
One encounter, three ways to test its consequences. The first loss can be
read from the dynamics. The demand to retain every immediate possibility
from either side of the change is an additional choice.
-/
set_option autoImplicit false
namespace ContinuationChoice.Encounter
open Composite Calls Dao.Core.Observation
open ChoiceTests (Accounts)

variable {G : Type} [Group G] [DecidableEq G] {s t : State G} {x y : G}

def byTime (n : Nat) (s : State G) (L : Script G) := L.length ≤ n ∧ Live s L

def retains (n : Nat) (s t : State G) :=
  ContextDominates (fun L a => byTime n a L) s t

theorem atOne : retains 1 s t ↔ ∀ a b, enabled s a b → enabled t a b := by
  constructor
  · intro keep a b ok
    exact (keep [(a,b)] ⟨le_rfl,ok,trivial⟩).2.1
  · rintro keep (_|⟨⟨a,b⟩,l⟩) ⟨size,ok⟩
    · exact ⟨size,trivial⟩
    cases l
    · exact ⟨size,keep a b ok.1,trivial⟩
    simp at size

/-- A one-call witness if the product disappeared. If it appeared, the same
witness works after first repeating the call, and no shorter one works. -/
theorem firstLoss (on : enabled s x y) (n : Nat) :
    ¬ retains n s (step s x y) ↔ 2 ≤ n ∨ (1 ≤ n ∧ x*y ∈ s) := by
  have target' : x*y ∈ step s x y ↔ x*y ∉ s := by rw [step,if_pos on,target]
  have one (here : x*y ∈ s) : enabled s x (x*y) ∧ ¬enabled (step s x y) x (x*y) :=
    ⟨⟨on.1,here,(new_partners on.2.2).1⟩,fun p => target'.mp p.2.1 here⟩
  constructor
  · intro no
    by_cases two : 2 ≤ n
    · exact .inl two
    right
    have pos : 1 ≤ n := by
      by_contra bad
      apply no
      rintro (_|⟨p,L⟩) ⟨len,_⟩
      · exact ⟨len,trivial⟩
      simp only [List.length_cons] at len
      omega
    refine ⟨pos,?_⟩
    by_contra absent
    have sub : s ⊆ step s x y := by
      rw [step,if_pos on,Composite.flip,if_neg absent]
      exact Finset.subset_insert ..
    rw [show n = 1 by omega] at no
    exact no (atOne.mpr (fun _ _ h => ⟨sub h.1,sub h.2.1,h.2.2⟩))
  · intro bound keep
    by_cases here : x*y ∈ s
    · exact (one here).2 (keep [(x,x*y)] ⟨by simp;omega,(one here).1,trivial⟩).2.1
    have two : 2 ≤ n := bound.resolve_right fun h => here h.2
    obtain ⟨off,yes,_⟩ := starts on here
    have next := (keep [(x,y),(x,x*y)] ⟨two,on,yes,trivial⟩).2.2
    rw [undo] at next
    exact off next.1

theorem strictAt (on : enabled s x y) (n : Nat) :
    Accounts (byTime n) (strict s (step s x y)) ↔ 2 ≤ n ∨ (1 ≤ n ∧ x*y ∈ s) :=
  pair.trans (firstLoss on n)

theorem threeTests (on : enabled s x y) :
    reaches s = reaches (step s x y) ∧
    Accounts (usable (action G) Eq) (strict s (step s x y)) ∧
    Accounts (usable (action G) Eq) (strict (step s x y) s) := by
  have loses {a : State G} (active : enabled a x y) :
      Accounts (usable (action G) Eq) (strict a (step a x y)) := by
    rw [oneProduct,substitution]
    exact fun keep => (firstLoss active 2).mpr (.inl le_rfl)
      (fun L p => ⟨p.1,keep L p.2⟩)
  have reverse := loses (stay on)
  rw [undo] at reverse
  exact ⟨detour (L := [(x,y)]) ⟨on,trivial⟩,loses on,reverse⟩

/-- Exactly one opportunity after the change. A reply, when made, must
repeat the very encounter. Both alternatives are physically possible. -/
def result (s : State G) (x y : G) (reply : Bool) :=
  let t := step s x y
  if reply then step t x y else t

def both (n : Nat) (s : State G) (x y : G) (reply : Bool) :=
  retains n s (result s x y reply) ∧ retains n (step s x y) (result s x y reply)

theorem criterion (on : enabled s x y) (reply : Bool) :
    both 1 s x y reply ↔ (reply = true ↔ x*y ∈ s) := by
  have self (a : State G) : retains 1 a a := fun _ => id
  have keep {a : State G} (p : enabled a x y) :
      retains 1 a (step a x y) ↔ x*y ∉ a := by
    have k := firstLoss p 1
    simp only [Nat.not_ofNat_le_one, false_or, le_refl, true_and] at k
    exact ⟨fun h here => k.mpr here h, fun out => Classical.byContradiction fun no => out (k.mp no)⟩
  have back := keep (stay on)
  rw [undo,show (x*y ∈ step s x y) = (x*y ∉ s) by
    rw [step,if_pos on,target]] at back
  cases reply
  · simp [both,result,self,keep on]
  · simp [both,result,self,back]

theorem twoConflict (on : enabled s x y) (reply : Bool) : ¬ both 2 s x y reply := by
  have left := (firstLoss on 2).mpr (.inl le_rfl)
  have right := (firstLoss (stay on) 2).mpr (.inl le_rfl)
  rw [undo] at right
  cases reply
  · exact fun keep => left keep.1
  · unfold both result
    simp only [if_true,undo]
    exact fun keep => right keep.2

end ContinuationChoice.Encounter
