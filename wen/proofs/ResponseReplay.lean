import Dao.Core.Kernel.FiniteResponse
import Lean.Data.Json

/-!
Replay complete projected tables. The caller checks the projection and
interprets the IDs. This program imports no Wen export.
-/

namespace ResponseReplay

open Dao.Core.Kernel.FiniteResponse Lean

structure Entry where
  id : String
  seen : List Bool
  ok : List (String × Bool)
  deriving FromJson, ToJson

structure Job where
  menu : List String
  rows : List Entry
  deriving FromJson, ToJson

/-- A full-menu pick need not be the reader's first choice. Query singletons
as well to check the complete list of common actions in menu order. -/
def cell (job : Job) (seen : List Bool) : Json :=
  let query := fun menu =>
    ask job.rows menu (fun s a => (a, true) ∈ s.ok) Entry.seen seen
  let lower := job.menu.filter fun a =>
    match query [a] with
    | .pick .. => true
    | _ => false
  let result := fun (pick : Option String) (obstruction : List String) =>
    Json.mkObj [("seen", toJson seen), ("lower", toJson lower),
      ("pick", toJson pick), ("obstruction", toJson obstruction)]
  match query job.menu with
  | .pick a .. => result (some a) []
  | .blocked b .. => result none (b.rows.map Entry.id)
  | .unseen .. => .null  -- The caller rejects this on any occupied reading.

def report (job : Job) : Json :=
  let readings := (job.rows.map Entry.seen).eraseDups
  Json.mkObj [("job", toJson job), ("cells", toJson (readings.map (cell job)))]

end ResponseReplay

open Lean ResponseReplay

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw (IO.userError "expected input and output paths")
  let text ← IO.FS.readFile src
  let jobs : List Job ← IO.ofExcept (Json.parse text >>= fromJson?)
  IO.FS.writeFile dest ((toJson (jobs.map report)).compress ++ "\n")
