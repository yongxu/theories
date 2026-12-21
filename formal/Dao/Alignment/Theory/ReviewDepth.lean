import Dao.Core.Structure.OrderAndCycles

set_option genInjectivity false

/-!
# How many consecutive reviews suffice?

Count surviving states, not successful trials. The list must cover every state
at the boundary between rounds, including any resources that change later
options. Repeated entries are harmless. Decidability is local to the finite
approximants; neither equality on states nor a decision for the limit is used.
-/

namespace Dao.Alignment.ReviewDepth

open Dao.Core.Kernel.Fixpoint
open Dao.Core.Structure.OrderAndCycles

universe u
variable {S : Type u} {F : (S → Prop) → S → Prop}

/-- The obligation for zero further rounds is empty. -/
def rounds (F : (S → Prop) → S → Prop) : Nat → S → Prop
  | 0 => fun _ => True
  | n + 1 => F (rounds F n)

theorem gfpRounds (mono : MonotoneOp F) (n : Nat) (s : S) :
    Gfp F s → rounds F n s := by
  induction n generalizing s with
  | zero => exact fun _ => True.intro
  | succ n ih => exact fun h => mono _ _ ih s (gfpPostfixed mono s h)

private theorem oneLess (mono : MonotoneOp F) (n : Nat) (s : S) :
    rounds F (n + 1) s → rounds F n s := by
  induction n generalizing s with
  | zero => exact fun _ => True.intro
  | succ n ih => exact mono _ _ ih s

private def count {P : S → Prop} (d : ∀ x, Decidable (P x)) : List S → Nat
  | [] => 0
  | x :: xs => @ite _ (P x) (d x) (count d xs + 1) (count d xs)

/-- Along a decreasing chain, equal counts force agreement on the list. -/
private theorem compareCounts {P Q : S → Prop} (p : ∀ x, Decidable (P x))
    (q : ∀ x, Decidable (Q x)) (sub : ∀ x, P x → Q x) (xs : List S) :
    count p xs ≤ count q xs ∧ count q xs ≤ xs.length ∧
    (count p xs = count q xs → ∀ x, x ∈ xs → Q x → P x) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ _ m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨le, bound, eq⟩ := ih
    rw [count, count]
    cases p x with
    | isTrue px =>
      cases q x with
      | isFalse h => exact (h (sub x px)).elim
      | isTrue _ =>
        refine ⟨Nat.succ_le_succ le, Nat.succ_le_succ bound, ?_⟩
        intro e y mem hy
        cases mem with
        | head => exact px
        | tail _ m => exact eq (Nat.succ.inj e) y m hy
    | isFalse _ =>
      cases q x with
      | isTrue _ =>
        exact ⟨Nat.le_succ_of_le le, Nat.succ_le_succ bound,
          fun e => (Nat.ne_of_lt (Nat.lt_succ_of_le le) e).elim⟩
      | isFalse h =>
        refine ⟨le, Nat.le_succ_of_le bound, ?_⟩
        intro e y mem hy
        cases mem with
        | head => exact (h hy).elim
        | tail _ m => exact eq e y m hy

/-- A plateau occurs by the size of the cover. It already supports a
coinductive invariant, so no deeper test can remove another state. -/
theorem gfpIffRounds (mono : MonotoneOp F) (states : List S) (cover : ∀ s, s ∈ states)
    (test : ∀ n s, Decidable (rounds F n s)) (s : S) :
    Gfp F s ↔ rounds F states.length s := by
  refine ⟨gfpRounds mono _ s, ?_⟩
  have cmp := fun n => compareCounts (test (n + 1)) (test n) (oneLess mono n) states
  obtain ⟨k, hk, eq⟩ := antitoneChainStabilizes (fun n => count (test n) states)
    (fun n => (cmp n).1)
  have post : PostFixed F (rounds F k) := fun x => (cmp k).2.2 eq x (cover x)
  have earlier : ∀ n, k ≤ n → rounds F n s → rounds F k s := by
    intro n h
    induction h with
    | refl => exact fun hs => hs
    | step h ih => exact fun hs => ih (oneLess mono _ s hs)
  exact fun hs => gfpGreatest post s (earlier _ (Nat.le_trans hk (cmp 0).2.1) hs)

end Dao.Alignment.ReviewDepth
