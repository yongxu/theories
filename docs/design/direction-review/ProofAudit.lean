import Lean

open Lean

namespace Audit

private def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def auditModules (modules : List Name) : Elab.Command.CommandElabM Unit := do
  if modules.isEmpty then throwError "No modules to audit"
  let env ← getEnv
  let mut seen : NameSet := {}
  for m in modules do
    if seen.contains m then throwError "Duplicate module {m}"
    seen := seen.insert m
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing {m}"
    let mut checked := 0
    for decl in env.header.moduleData[idx]!.constants do
      match decl with
      | .axiomInfo _ => throwError "New axiom {decl.name}"
      | .opaqueInfo _ => throwError "Opaque declaration {decl.name}"
      | .quotInfo _ => throwError "Quotient declaration {decl.name}"
      | _ =>
        if decl.isUnsafe then throwError "Unsafe declaration {decl.name}"
        let deps ← collectAxioms decl.name
        for d in deps do
          unless allowedAxioms.contains d do
            throwError "Unexpected dependency {d} in {decl.name}"
        if let .thmInfo _ := decl then
          unless decl.name.isInternal || isPrivateName decl.name do
            checked := checked + 1
            IO.println s!"{decl.name} {deps}"
    if checked == 0 then throwError "Nothing checked in {m}"
    IO.println s!"{m} checked {checked} named public theorems."

end Audit
