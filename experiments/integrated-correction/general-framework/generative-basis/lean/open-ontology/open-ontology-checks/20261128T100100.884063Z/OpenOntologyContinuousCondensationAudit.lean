import Lean
import OpenOntology.ContinuousCondensation
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `OpenOntology.ContinuousCondensation | throwError "missing module"
  let mdata := env.header.moduleData[idx.toNat]!
  for imp in mdata.imports do
    IO.println s!"ENV_DIRECT_IMPORT\t{imp.module}"
  for imp in env.header.imports do
    IO.println s!"ENV_AUDIT_HEADER_IMPORT\t{imp.module}"
  for m in env.allImportedModuleNames do
    IO.println s!"ENV_IMPORT\t{m}"
  let mut count : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      count := count + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      let isInst ← liftCoreM <| Lean.Meta.isInstance n
      let dr ← liftCoreM <| findDeclarationRanges? n
      let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false
      let eqStemMod := match env.getModuleIdxFor? n.getPrefix with | some pidx => if pidx != idx then toString (env.header.moduleNames[pidx.toNat]!) else "" | none => ""
      let eqStemIsCtor := match env.find? n.getPrefix with | some (.ctorInfo _) => true | _ => false
      IO.println s!"ENV_CONST\t{n}\t{axs.toList}\t{isInst}\t{dr.isSome}\t{eqStemImp}\t{eqStemMod}\t{eqStemIsCtor}"
      if let some si := getStructureInfo? env n then
        IO.println s!"ENV_STRUCT\t{n}\t{si.fieldNames.toList}"
      if let some (.inductInfo iv) := env.find? n then
        IO.println s!"ENV_INDUCT\t{n}\t{iv.ctors}"
  IO.println s!"ENV_AUDIT_DONE COUNT={count}"
