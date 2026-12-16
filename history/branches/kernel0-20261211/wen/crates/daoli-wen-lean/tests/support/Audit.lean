import Lean
import Export

open Lean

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
