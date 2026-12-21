import Lean.Data.Json

/-!
Decide claims on the supplied Boolean rows. Reading a sentence, selecting
columns and establishing that the table covers a situation are outside this check.
-/

namespace ClaimReplay

open Lean

inductive Mode where
  | sufficient | necessary | equivalent

structure Row where
  id : String
  conditions : List Bool
  outcome : Bool
  deriving FromJson, ToJson

structure Job where
  mode : String
  rows : List Row
  deriving FromJson, ToJson

/-- The executable decision below uses these propositions directly. -/
def Claim (m : Mode) (r : Row) : Prop :=
  let c := r.conditions.all id = true
  let q := r.outcome = true
  match m with
  | .sufficient => c → q
  | .necessary => q → c
  | .equivalent => c ↔ q

instance (m : Mode) (r : Row) : Decidable (Claim m r) := by
  cases m <;> unfold Claim <;> infer_instance

/-- Return the IDs with a proof that none are invented or omitted. -/
def selectIds (p : Row → Prop) [DecidablePred p] :
    (rows : List Row) → {ids : List String // ∀ k, k ∈ ids ↔ ∃ r ∈ rows, r.id = k ∧ p r}
  | [] => ⟨[], fun _ => ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => nomatch h⟩⟩
  | r :: rows =>
    let rest := selectIds p rows
    ⟨if p r then r.id :: rest.val else rest.val, by
      intro k
      have later (h : k ∈ rest.val) : ∃ s ∈ r :: rows, s.id = k ∧ p s := by
        obtain ⟨s, mem, ok⟩ := (rest.property k).mp h
        exact ⟨s, .tail _ mem, ok⟩
      constructor
      · split
        · intro h
          cases h with
          | head => exact ⟨r, .head _, rfl, by assumption⟩
          | tail _ mem => exact later mem
        · exact later
      · rintro ⟨s, mem, eq, hp⟩
        cases mem with
        | head =>
          rw [if_pos hp, eq]
          exact .head _
        | tail _ mem =>
          have h := (rest.property k).mpr ⟨s, mem, eq, hp⟩
          split
          · exact .tail _ h
          · exact h⟩

def counterexamples (m : Mode) (rows : List Row) :=
  selectIds (fun r => ¬ Claim m r) rows

def support (rows : List Row) :=
  selectIds (fun r => r.conditions.all id = true ∧ r.outcome = true) rows

#print axioms counterexamples
#print axioms support

def report (m : Mode) (rows : List Row) : Json :=
  let bad := (counterexamples m rows).val
  let good := (support rows).val
  let kind := if !bad.isEmpty then "refuted" else if good.isEmpty then "vacuous" else "holds"
  Json.mkObj [("kind", toJson kind), ("counterexamples", toJson bad), ("support", toJson good)]

end ClaimReplay

open Lean ClaimReplay

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw (IO.userError "expected input and output paths")
  let text ← IO.FS.readFile src
  let json ← IO.ofExcept (Json.parse text)
  let job : Job ← IO.ofExcept (fromJson? json)
  unless toJson job == json do throw (IO.userError "unexpected projection fields")
  let first :: _ := job.rows | throw (IO.userError "expected at least one row")
  let width := first.conditions.length
  if width == 0 || job.rows.any (fun r => r.conditions.length != width) then
    throw (IO.userError "expected one or more conditions of the same width on every row")
  if (job.rows.map Row.id).eraseDups.length != job.rows.length then
    throw (IO.userError "duplicate row ID")
  let mode ← match job.mode with
    | "if" => pure Mode.sufficient
    | "onlyIf" => pure Mode.necessary
    | "iff" => pure Mode.equivalent
    | _ => throw (IO.userError "expected if, onlyIf or iff")
  IO.FS.writeFile dest ((report mode job.rows).compress ++ "\n")
