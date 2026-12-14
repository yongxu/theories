import Lean
import History
import CausalGrid

open Lean

run_cmd do
  let env ← getEnv
  for m in [`Release, `History, `CausalGrid] do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing {m}"
    let mut checked := 0
    for decl in env.header.moduleData[idx]!.constants do
      if let .axiomInfo _ := decl then throwError "New axiom {decl.name}"
      if let .thmInfo _ := decl then
        unless decl.name.isInternal || isPrivateName decl.name do
          let deps ← collectAxioms decl.name
          for d in deps do
            unless [`propext, `Classical.choice, `Quot.sound].contains d do
              throwError "Unexpected dependency {d} in {decl.name}"
          checked := checked + 1
          IO.println s!"{decl.name} {deps}"
    if checked == 0 then throwError "Nothing checked in {m}"
    IO.println s!"{m} checked {checked} named public theorems."
