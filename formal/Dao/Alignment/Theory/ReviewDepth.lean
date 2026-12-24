import Dao.Core.Kernel.Fixpoint

set_option genInjectivity false

/-!
# How many consecutive reviews suffice?

Count possible states, not successful trials. The list must cover every state
at the boundary between rounds, including any resources that change later
options. Repeated entries are harmless.

**Main theorem.** `gfpIffRounds`: for a monotone review step and a list that covers every
state, passing as many rounds as the list is long is the same as passing for ever.
In other words, the iterate at the list's length is the greatest fixed point.

Nothing has to be tested: neither equality of states, nor whether a state passes
a given round. The proof takes the listed states out one at a time, and comes from
`history/pieces/foundations-and-logic/lean/Becoming/Kernel/PredicateIteration.lean`.
That file proves more: the rounds may start from any predicate that the step takes into
itself, and the list need only cover the states that pass at the start. The result is then
the largest class inside the start that the step preserves. Here every state passes at the
start, so that class is the greatest fixed point.
-/

namespace Dao.Alignment.ReviewDepth

open Dao.Core.Kernel.Fixpoint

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

/-- Take one listed state out: the rest is one shorter and still lists every other state.
`removeOne` in `Dao.Core.Kernel.FiniteResponse` is the weaker form, for states known to differ. -/
private theorem without : ∀ {xs : List S} {x : S}, x ∈ xs →
    ∃ rest : List S, rest.length + 1 = xs.length ∧ ∀ y, y ∈ xs → y = x ∨ y ∈ rest
  | _ :: xs, _, .head _ => ⟨xs, rfl, fun _ m => by
      cases m with
      | head => exact .inl rfl
      | tail _ h => exact .inr h⟩
  | a :: _, _, .tail _ m => match without m with
    | ⟨rest, len, sub⟩ => ⟨a :: rest, congrArg (· + 1) len, fun y my => by
        cases my with
        | head => exact .inr (.head _)
        | tail _ h => exact (sub y h).elim .inl (fun k => .inr (.tail _ k))⟩

/-- If every state outside a list of length `n` passes `n + 1` rounds, then passing `n` rounds is
enough to pass one more. A state still on the list that passes `n` rounds may be taken off it. -/
private theorem oneMore (mono : MonotoneOp F) : ∀ (n : Nat) (left : List S), left.length = n →
    (∀ z, z ∈ left ∨ rounds F (n + 1) z) → ∀ y, rounds F n y → rounds F (n + 1) y
  | 0, [], _, passed, y, _ => (passed y).elim (fun m => nomatch m) id
  | n + 1, _, len, passed, y, kept => match passed y with
    | .inr enough => enough
    | .inl listed => match without listed with
      | ⟨rest, short, sub⟩ =>
        mono _ _ (oneMore mono n rest (Nat.succ.inj (short.trans len)) (fun z => (passed z).elim
          (fun m => (sub z m).elim (fun e => .inr (e ▸ kept)) .inl)
          (fun h => .inr (oneLess mono _ z h)))) y kept

/-- As many rounds as listed states are enough. After that the states that remain keep themselves,
so no deeper round can remove another. -/
theorem gfpIffRounds (mono : MonotoneOp F) (states : List S) (cover : ∀ s, s ∈ states) (s : S) :
    Gfp F s ↔ rounds F states.length s :=
  ⟨gfpRounds mono _ s, gfpGreatest (oneMore mono _ states rfl fun z => .inl (cover z)) s⟩

end Dao.Alignment.ReviewDepth
