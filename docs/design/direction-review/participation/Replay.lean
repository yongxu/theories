import Inheritance
import Lean.Data.Json

/-! Executable cross-check on exported finite menus. Four probe and reply
    slots, padded by disabled probes and unacceptable replies. This reads
    tables, not Python code. The transcription is checked separately. -/
open Inquiry Lean

namespace Participation.Replay

structure Row where
  yes : Array Bool
  edges : Array (List (Nat × Nat × Bool))
  deriving FromJson

structure Case where
  name : String
  depth : Nat
  start : List Nat
  rows : Array Row
  expected : Bool
  deriving FromJson

def row (c : Case) (s : Nat) : Row := c.rows[s]?.getD ⟨#[],#[]⟩

def exits (c : Case) (s : Nat) (a : Fin 4) :=
  (row c s).edges[a.val]?.getD []

def find (c : Case) (s : Nat) (a : Fin 4) (t : Nat) :=
  ((exits c s a).find? (fun e => e.1 == t)).getD (t,0,false)

def table (c : Case) : Menu Nat (Fin 4) (Fin 4) Nat where
  probes := [0,1,2,3]
  replies := [0,1,2,3]
  step s a := (exits c s a).map Prod.fst
  read s a t := (find c s a t).2.1
  safe s a t := (find c s a t).2.2
  accept s a := (row c s).yes[a.val]?.getD false

theorem covers (c : Case) : (table c).covers := by
  change (∀ a : Fin 4, a ∈ [0,1,2,3]) ∧ (∀ r : Fin 4, r ∈ [0,1,2,3])
  decide

theorem exact (c : Case) :
    ((table c).solve c.depth c.start).isSome ↔
      (∃ s, s ∈ c.start) ∧ ¬ Finite.Block (table c) c.depth c.start := by
  rw [(table c).exactSearch (covers c),Finite.blockIff, Classical.not_not]

end Participation.Replay

open Participation.Replay

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one menu file")
  let raw ← IO.FS.readFile path
  let .ok data := Json.parse raw | throw (IO.userError "not JSON")
  let cases ← IO.ofExcept (fromJson? data : Except String (Array Case))
  if cases.isEmpty then throw (IO.userError "no cases")
  for c in cases do
    if ((table c).solve c.depth c.start).isSome != c.expected then
      throw (IO.userError s!"different result in {c.name}")
  IO.println s!"Lean search matched {cases.size} finite menus"
