import BeforeTheyMeet

/-! One rule may have to work on a proper part of the target
and on the target itself. Temporary change at the target is then
necessary. Throughout, feedback is limited to a hit or a miss. -/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
    {s t z : State G} {n : ℕ} {a : Plan G}

def finish (s : State G) (n : ℕ) (a : Plan G) := run s (path s n a)

def idle (s : State G) : Script G → Prop
  | [] => True
  | (x,y)::L => step s x y = s ∧ idle s L

/-- No change anywhere on the full stock implies no change
from *any* substock, including on a branch that may stop early. -/
theorem cannotStart (sub : s ⊆ z) (fixedPoint : idle z (path z n a)) :
    finish s n a = s := by
  unfold finish
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases a with
    | stop => rfl
    | ask x y yes no =>
      rw [path,idle] at fixedPoint
      have off : ¬enabled z x y := fun h =>
        ((forced h).mp (show step z x y = step z x y from rfl)).1 fixedPoint.1
      have notHere : ¬enabled s x y := fun h => off ⟨sub h.1,sub h.2.1,h.2.2⟩
      have f := fixedPoint.2
      rw [if_neg off,fixedPoint.1] at f
      rw [path,if_neg notHere,run,show step s x y = s by rw [step,if_neg notHere]]
      exact ih f

theorem mustMove (sub : s ⊆ z) (ne : s ≠ z) (yes : finish s n a = z) :
    ¬idle z (path z n a) := fun still => ne ((cannotStart sub still).symm.trans yes)

/-- If three distinct starting stocks must finish alike, two
attempts cannot suffice. The last response can do no further work. -/
theorem thirdStart (l : s ≠ z) (r : t ≠ z) (ne : s ≠ t)
    (one : finish s n a = z) (two : finish t n a = z) (again : finish z n a = z) :
    3 ≤ n := by
  have ab : sameEnd s t z n a := ⟨one,two⟩
  have min := notOne ne ab
  by_contra short
  have eq : n = 2 := by omega
  subst n
  have diff := differentPaths ne ab
  have left := differentPaths l (show sameEnd s z z 2 a from ⟨one,again⟩)
  have right := differentPaths r (show sameEnd t z z 2 a from ⟨two,again⟩)
  cases a with
  | stop => exact (diff rfl).elim
  | ask x y yes no =>
    have same {u v : State G} (h : enabled u x y ↔ enabled v x y) :
        path u 2 (.ask x y yes no) = path v 2 (.ask x y yes no) := by
      rw [path,path,if_congr h rfl rfl,noEarlierFeedback (s := step u x y)
        (t := step v x y) _ (le_refl 1)]
    by_cases h : enabled s x y
    · have nt : ¬enabled t x y := fun e => diff (same (iff_of_true h e))
      have nz : ¬enabled z x y := fun e => left (same (iff_of_true h e))
      exact right (same (iff_of_false nt nz))
    have ht : enabled t x y := by by_contra e;exact diff (same (iff_of_false h e))
    have hz : enabled z x y := by by_contra e;exact left (same (iff_of_false h e))
    exact right (same (iff_of_true ht hz))

/-- Preservation is tested along the whole attempt list.
Keep all initial items, and exclude A even between calls. -/
def retains (s : State G) (a : G) (t : State G) : Script G → Prop
  | [] => s ⊆ t ∧ a ∉ t
  | (x,y)::L => (s ⊆ t ∧ a ∉ t) ∧ retains s a (step t x y) L

def takesCare (s z : State G) (x : G) (n : ℕ) (a : Plan G) :=
  finish s n a = z ∧ retains s x s (path s n a)

/-- Run one complete instance at a time. No reports from earlier
participants are passed along. -/
def repeatFrom (n : ℕ) (a : Plan G) (s : State G) : ℕ → State G
  | 0 => s
  | k+1 => finish (repeatFrom n a s k) n a

theorem anyNumber (one : finish s n a = z) (again : finish z n a = z) (k : ℕ) :
    repeatFrom n a s (k+1) = z := by
  induction k with
  | zero => exact one
  | succ k ih => rw [repeatFrom,ih,again]

end JointDecision.Attempts
