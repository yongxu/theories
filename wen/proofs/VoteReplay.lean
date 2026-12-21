import Dao.Alignment.Governance.VoteHandoff
import Lean.Data.Json

/-!
Follow the same roll into both execution queries. Holding the session,
A's next ballot and the human signature fixed isolates B's present choice.
Silence appends nothing. This interface cannot remove a recorded vote.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace VoteReplay

open Dao.Alignment.Governance.VoteHandoff TwoSeats

/-- This concerns ballot collection only, including any delayed mail. -/
theorem survives {s : Session} (seat : Nat) (mail : List Ballot) (r : Roll s)
    (old : voted r seat = true) : voted (mail.foldl receive r) seat = true := by
  induction mail generalizing r with
  | nil => exact old
  | cons c cs ih =>
    apply ih (receive r c)
    rw [votedReceive, old]
    split <;> rfl

#print axioms survives

structure Row where
  oldB : Bool
  sendB : Bool
  released : Bool
  signed : Bool
  unsigned : Bool
  deriving Lean.ToJson

def row (first : Ballot) (sendB : Bool) : Row :=
  let old := replay session [first]
  let final := (if sendB then [a, b] else [a]).foldl receive old
  ⟨voted old b.seat, sendB, (release final).isSome,
    (reauthorize final true).isSome, (reauthorize final false).isSome⟩

def rows : List Row :=
  [a, b].flatMap fun first => [false, true].map (row first)

end VoteReplay

def main (args : List String) : IO Unit := do
  let [dest] := args | throw (IO.userError "expected one output path")
  IO.FS.writeFile dest (Lean.toJson VoteReplay.rows).compress
