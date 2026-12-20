import Dao.Core.Kernel.FiniteReading
import WenBridges.ReadsOffIffFibers
import Lean.Data.Json

/-!
Read the two finite projections supplied by the caller. The question, the
observer and the projection from source records are outside this proof.
-/

namespace WenBridges.ReadingFromWen

open Dao.Core.Kernel.FiniteReading
open WenBridges.ReadsOffIffFibers (daoFromWen)

universe u v
variable {S : Type u} {O : Type v}

def Claims (xs : List S) (see : S → O) (q : S → Bool) : Prop :=
  ∃ d : O → Prop, ∀ s : Row xs, q s = true ↔ d (see s)

/-- Even a proposition-valued reader would contradict the exported 读出判. -/
theorem blocked {xs : List S} {see : S → O} {q : S → Bool} (a b : Row xs)
    (same : see a = see b) (yes : q a = true) (no : q b ≠ true) : ¬ Claims xs see q :=
  fun claim => no (((daoFromWen (Row xs) O (fun s => see s) (fun s => q s = true)).mp
    claim a b same).mp yes)

/-- Attach the logical conclusion to the actual solution, retaining its
witnesses or the runnable reader and its abstention guarantee. -/
def certified [DecidableEq O] (xs : List S) (see : S → O) (q : S → Bool) :
    {r : Answer xs see q // match r with
      | .split .. => ¬ Claims xs see q
      | .rule .. => Claims xs see q} :=
  match solve xs see q with
  | .split a b h t f =>
    ⟨.split a b h t f, blocked (see := see) (q := q) a b h t f⟩
  | .rule d ok outside =>
    ⟨.rule d ok outside, ⟨fun z => d z = some true, fun s =>
      ⟨fun e => (ok s).trans (congrArg some e),
       fun h => Option.some.inj ((ok s).symm.trans h)⟩⟩⟩

#print axioms blocked
#print axioms certified

open Lean

structure Entry where
  id : String
  seen : List Bool
  answer : Bool
  deriving FromJson, ToJson

structure Query where
  id : String
  seen : List (Option Bool)
  deriving FromJson

structure Job where
  rows : List Entry
  queries : List Query
  deriving FromJson

/-- The installed reader receives only the old columns, never the new answer. -/
def replay (d : List Bool → Option Bool) (q : Query) : Json :=
  let output := (q.seen.mapM id).bind d
  Json.mkObj [("id", toJson q.id), ("seen", toJson q.seen), ("output", toJson output)]

/-- Both tables take this same path. Reuse the very same reader for new queries. -/
def report (job : Job) : Json :=
  let rows := ("rows", toJson job.rows)
  match (certified job.rows Entry.seen Entry.answer).val with
  | .split a b _ _ _ =>
    Json.mkObj [rows, ("witness", toJson [a.val.id, b.val.id]), ("answers", .null),
      ("replay", .arr #[])]
  | .rule d _ _ =>
    Json.mkObj [rows, ("witness", .null), ("answers", toJson (job.rows.map fun s => d s.seen)),
      ("replay", toJson (job.queries.map (replay d)))]

end WenBridges.ReadingFromWen

open Lean WenBridges.ReadingFromWen

def main (args : List String) : IO Unit := do
  let [src, dest] := args | throw (IO.userError "expected input and output paths")
  let text ← IO.FS.readFile src
  let jobs : List Job ← IO.ofExcept (Json.parse text >>= fromJson?)
  let result := toJson (jobs.map report)
  IO.FS.writeFile dest (result.compress ++ "\n")

run_cmd do
  let env ← getEnv
  for (start, required) in [
      (``main, [``report]),
      (``report, [``certified, ``replay]),
      (``certified, [``Dao.Core.Kernel.FiniteReading.solve, ``blocked]),
      (``blocked, [``WenBridges.ReadsOffIffFibers.daoFromWen,
        ``WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers])] do
    let deps := WenBridges.Guard.reach env start
    for n in required do
      unless deps.contains n do throwError "{start} does not use {n}"
    if deps.contains ``Dao.Core.Kernel.Observation.readsOffIffFibers then
      throwError "{start} uses the parallel Dao proof"
  -- Static dependency check. Cut the path at certified and reject any
  -- remaining call to solve, even if another branch still uses certified.
  let mut seen : NameSet := {}
  let mut todo := #[``main]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if n == ``certified || seen.contains n then continue
    if n == ``Dao.Core.Kernel.FiniteReading.solve then
      throwError "reading replay bypasses certified"
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        if !seen.contains c then todo := todo.push c
  logInfo "reading guard passed"
