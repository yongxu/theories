import EncounterEntry

/-! Count actual replies in the archived controller. A threshold
takes the high branch exactly when the oracle returns true. -/
namespace ShortPaths

open EncounterEntry

abbrev Tree := InquiryTree Nat Bool Nat
abbrev Oracle := Nat → Bool

def cost (o : Oracle) : Tree → Nat
  | .stop _ => 0
  | .ask p next => cost o (next (o p)) + 1

def fork (k : Nat) (lo hi : Tree) : Tree := .ask k (fun b => if b then hi else lo)

end ShortPaths
