/-!
# Legacy Prelude Namespaces (`Becoming.LegacyPrelude`)

Relocated from `Becoming.Prelude` (`ChanceFloors`, `CrossSituational`, `Hexagram`,
`SupportGated`, `TreeSearch`, `Copying`, `Settling`) so `Becoming.Prelude` (`Layer 0a`)
remains strictly domain-neutral.
-/

namespace Becoming

namespace ChanceFloors

theorem or_true (b : Bool) : (b || true) = true := match b with | true => rfl | false => rfl

end ChanceFloors

namespace CrossSituational

theorem mem_singleton {m e : M} (mem : m ∈ [e]) : m = e := by
  cases mem with
  | head => rfl
  | tail _ rest => exact nomatch rest

end CrossSituational

namespace Hexagram

theorem and_false_of_true : ∀ {x y : Bool}, (x && y) = false → x = true → y = false
  | true, false, _, _ => rfl
  | true, true, h, _ => Bool.noConfusion h
  | false, _, _, h => Bool.noConfusion h

end Hexagram

namespace SupportGated

/-- What exceeds leaves a positive remainder. -/
theorem sub_pos_of_lt : ∀ {d c : Nat}, d < c → 0 < c - d
  | _, 0, less => absurd less (Nat.not_lt_zero _)
  | 0, c + 1, _ => Nat.succ_pos c
  | d + 1, c + 1, less => Nat.lt_of_lt_of_le (sub_pos_of_lt (Nat.lt_of_succ_lt_succ less))
      (Nat.le_of_eq (Nat.succ_sub_succ c d).symm)

end SupportGated

namespace TreeSearch

theorem append_nil {α : Type} : ∀ (a : List α), a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (x :: ·) (append_nil a)

end TreeSearch

namespace Copying

/-- The member at index `i`, if any. -/
def nth : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => nth xs i

end Copying

namespace Settling

/-- The sequence that starts with `a` and continues as `h`. -/
def consAct (a : α) (h : Nat → α) : Nat → α
  | 0 => a
  | k + 1 => h k

end Settling

end Becoming
