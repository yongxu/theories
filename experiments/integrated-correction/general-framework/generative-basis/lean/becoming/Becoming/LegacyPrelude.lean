import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.GrammarLaws

/-!
# Legacy Prelude Compatibility Shell (`Becoming.LegacyPrelude`)

Zero-importer thin forwarding shell retaining the 7 legacy FQN anchors pinned by historical
`records/*.json` entries (`ChanceFloors`, `CrossSituational`, `Hexagram`, `SupportGated`,
`TreeSearch`, `Copying`, `Settling`). All active modules import `Init`, `Becoming.Prelude`,
`Becoming.CoreHelpers`, and `Becoming.GrammarLaws` directly.
-/

namespace Becoming

universe u

namespace ChanceFloors

theorem or_true (b : Bool) : (b || true) = true := Bool.or_true b

end ChanceFloors

namespace CrossSituational

theorem mem_singleton {M : Type u} {m e : M} (mem : m ∈ [e]) : m = e :=
  ListTests.mem_singleton_iff.mp mem

end CrossSituational

namespace Hexagram

theorem and_false_of_true {x y : Bool} (h : (x && y) = false) (hx : x = true) : y = false :=
  Bool.and_eq_false_imp.mp h hx

end Hexagram

namespace SupportGated

/-- What exceeds leaves a positive remainder. -/
theorem sub_pos_of_lt {d c : Nat} (less : d < c) : 0 < c - d :=
  Naturals.sub_pos_of_lt less

end SupportGated

namespace TreeSearch

theorem append_nil {α : Type} (a : List α) : a ++ [] = a := ListTests.append_nil a

end TreeSearch

namespace Copying

/-- The member at index `i`, if any. -/
abbrev nth {β : Type u} : List β → Nat → Option β := CoreHelpers.nth

end Copying

namespace Settling

/-- The sequence that starts with `a` and continues as `h`. -/
abbrev consAct {α : Type u} (a : α) (h : Nat → α) : Nat → α := GrammarLaws.prepend a h

end Settling

end Becoming
