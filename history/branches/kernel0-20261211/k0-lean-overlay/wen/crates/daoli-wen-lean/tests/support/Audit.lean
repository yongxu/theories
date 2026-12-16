import Lean
import Export

open Lean

-- A unit name either resolves straight to the shared constant or is an abbrev
-- of precisely that constant at the same universe parameters. Comparing names
-- also distinguishes two proofs that Lean considers definitionally equal.
elab "#check_wen_alias " localId:ident " => " targetId:ident : command => do
  let actual ← resolveGlobalConstNoOverload localId
  let target ← resolveGlobalConstNoOverload targetId
  if actual == target then return
  if let .defnInfo d ← getConstInfo actual then
    if d.hints.isAbbrev && d.value == .const target (d.levelParams.map Level.param) then return
  throwErrorAt localId "{localId.getId} does not name {target}"

-- Inspect the olean produced by compiling the actual Init-only export. Module
-- ownership includes private constants and auxiliaries with generated names.
#eval show CoreM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Export | throwError "missing Export module"
  let mut count := 0
  for (name, _) in env.constants.toList do
    if env.getModuleIdxFor? name == some modIdx then
      count := count + 1
      let axioms ← collectAxioms name
      unless axioms.isEmpty do throwError "{name} depends on axioms {axioms}"
  if count == 0 then throwError "empty Export module"
  IO.println s!"audited {count} module constants"
