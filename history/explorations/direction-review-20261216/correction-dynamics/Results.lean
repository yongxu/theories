import Dependencies
import FourOrigins

/-!
Machine-readable entry points. `check.py` builds FourOrigins from the
pinned ledger, then invokes this module in the same clean environment.
The type strings are for discovery. Proof use goes through the imported
Lean declarations, not a parser of pretty-printed propositions.
-/
open Lean Correction Correction.Paid

run_cmd do
  let env ← getEnv
  let entries : List Name := [
    ``Passing.exact, ``Passing.atEnd, ``Passing.generates, ``Passing.constantTail,
    ``Passing.flicker, ``Course.Safe.extendsPath, ``Course.Produces.handoff,
    ``Course.certificateIff, ``Course.observedIff, ``Course.sharedIff,
    ``Course.impossibleIff, ``Course.noNewAccess, ``Study.noRule, ``Study.passingIff,
    ``Study.historyIff, ``Study.historyPassingIff, ``Signal.workIff, ``Signal.verified,
    ``Signal.noCommon, ``Signal.afterWaiting, ``Signal.Storage.newAction,
    ``Signal.Storage.onlyStores, ``Signal.Storage.boundary, ``Signal.Storage.separation,
    ``Signal.Storage.failsAtEveryDate, ``Signal.Storage.asymptotic,
    ``Tradeoff.budgets, ``Tradeoff.jointImpossible]
  let mut results := #[]
  for name in entries do
    let some (.thmInfo thm) := env.find? name | throwError "Missing theorem {name}"
    let some moduleIndex := env.getModuleIdxFor? name | throwError "No module for {name}"
    let mod := env.header.moduleNames[moduleIndex.toNat]!
    let stmt ← Elab.Command.liftTermElabM do
      withOptions (fun opts => opts.setBool `pp.fullNames true) do
        return (← Meta.ppExpr thm.type).pretty 100
    let deps ← collectAxioms name
    for dep in deps do
      unless [`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "{name} uses {dep}"
    results := results.push <| Json.mkObj [
      ("module", toJson mod.toString), ("name", toJson name.toString),
      ("statement", toJson stmt), ("axioms", toJson (deps.map Name.toString))]
  IO.println (Json.arr results).compress
