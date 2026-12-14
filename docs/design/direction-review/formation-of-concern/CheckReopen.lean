import Reopen
open Concern.Reaction.Window

#print axioms early_iff
#print axioms same_finish
#print axioms access_iff
#print axioms window_iff
#print axioms unbound_iff
#print axioms tick_iff
#print axioms reactions
#print axioms actual_windows
#print axioms old_when_fit
#print axioms same_future
#print axioms weak_tick
#print axioms replay
#print axioms admission
#print axioms by_when
#print axioms after_delay
#print axioms grow
#print axioms one_return
#print axioms from_empty
#print axioms reversal_iff
#print axioms only_iff
#print axioms exclusive_iff

open Concern.Reaction.OldUse
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w lag j : Nat} {r a : Round edge x y}

/-- At the original demand, choice can reverse and yet the new winner
    cannot monopolize marks after any finite history. -/
example (ne : x ≠ y) (one : FirstOnly o life a) (two : SecondOnly o life r)
    (gain : 0 < w) (formed : w < j) (carry : 0 < lag) :
    let start := play (w+2) lag o life w ⟨[],[]⟩ (List.replicate j a)
    (∃ rs : List (Round edge x y), ∀ (q : Round edge y x) (g : Gate),
      Tracks (directRun y x (play (w+2) lag o life w start rs).book (supply w o q)) g) ∧
    (∀ rs : List (Round edge x y),
      ¬ OnlyRight edge o x y w (w+2) lag (play (w+2) lag o life w start rs)) := by
  intro start
  refine ⟨(reversal_iff ne one two gain formed (Nat.le_refl _) lag).2.mpr (by omega),?_⟩
  intro rs only
  have impossible := (exclusive_iff ne one two gain formed (Nat.le_refl _) lag).mp ⟨rs,only⟩
  omega

/-- With enough sites and a long enough recovery, even exclusivity is
    reachable without changing any capacity during a run. -/
example (ne : x ≠ y) (one : FirstOnly o life a) (two : SecondOnly o life r)
    (gain : 0 < w) (formed : w < j) :
    let start := play (j+w+2) (j+1) o life w ⟨[],[]⟩ (List.replicate j a)
    ∃ rs : List (Round edge x y), OnlyRight edge o x y w (j+w+2) (j+1)
      (play (j+w+2) (j+1) o life w start rs) := by
  exact (exclusive_iff (n := j+w+2) ne one two gain formed (by omega) (j+1)).mpr (by omega)
