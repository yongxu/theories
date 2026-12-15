import SettlementTree
import PriorReplay

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System
open Site

variable {c : Wire} {V : Type} {upd : Msg → V → V} {init : V} {sel : V → Bool}

/-- If step `k` introduces no new message (`¬Mark c (k + 1)`), any message emitted at step `k`
was already heard before step `k`. -/
theorem heard_of_not_mark {k : Nat} (old : ¬Mark c (k + 1)) {m : Msg}
    (hck : c k = some m) : Heard c k m := by
  by_cases h : Heard c k m
  · exact h
  · exact False.elim (old ⟨m, hck, h⟩)

private theorem move_to_active_succ {x : Site} {n k : Nat}
    (h : Move x (Site.active n (k + 1))) : x = Site.active n k := by
  cases h
  rfl

/-- If step `k` (from `Site.active n k` to `Site.active n (k + 1)`) emits no new message, then any
execution memory reachable at `Site.active n (k + 1)` is already reachable at `Site.active n k`
through replays of previously heard messages. The unique predecessor `Site.active n k` of
`Site.active n (k + 1)` is what allows pulling back any memory that reaches `Site.active n (k + 1)`. -/
theorem retreat {n k : Nat} {v : V} (old : ¬Mark c (k + 1))
    (h : Arrived c upd init sel (Site.active n (k + 1)) v) :
    Arrived c upd init sel (Site.active n k) v := by
  have sub : Before H (route c) (Site.active n k) (Site.active n (k + 1)) := by
    intro d hseen m hm
    apply seen_iff.mp
    rcases seen_or_past (Move.work n k) hseen with hpast | hval
    · exact seen_iff.mpr ⟨d, hpast, hm⟩
    · change send c d.val = some m at hm
      rw [hval] at hm
      change c k = some m at hm
      exact heard_of_not_mark old hm
  exact sub.retreat (by intro he; change Site.active n (k + 1) = Site.start at he; cases he)
    (fun _ _ a => move_to_active_succ a.1) h

/-- Any family of active branches sharing memory `v` at step `k` can be retreated together to some
marked step `j` (either `0` or a step introducing a new message) while keeping the same memory
`v`. -/
theorem retreat_mark {U : Nat → Prop} {v : V} {k : Nat}
    (h : ∀ n, U n → Arrived c upd init sel (Site.active n k) v) :
    ∃ j, Mark c j ∧ ∀ n, U n → Arrived c upd init sel (Site.active n j) v := by
  revert h
  induction k with
  | zero =>
    intro h
    exact ⟨0, True.intro, h⟩
  | succ k ih =>
    intro h
    by_cases hm : Mark c (k + 1)
    · exact ⟨k + 1, hm, h⟩
    · exact ih fun n hn => retreat hm (h n hn)

end Intrinsic.Repair.Receipt.Settlement
