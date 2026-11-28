import Lean
import GenerativeViability
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let modules : Array Name := #[`GenerativeViability.Core, `GenerativeViability.CognitiveFlow, `GenerativeViability.LoveField, `GenerativeViability.ContinuousFEPBridge, `GenerativeViability.DynamicSubalgebraBoundary, `GenerativeViability.CognitiveBridges, `GenerativeViability.LoveFieldBridges, `GenerativeViability]
  let mut position : Std.HashMap Nat Nat := {}
  for i in [0:modules.size] do
    let m := modules[i]!
    let some idx := env.getModuleIdx? m | throwError m!"missing module {m}"
    position := position.insert idx.toNat i
  let mut counts : Array Nat := Array.replicate modules.size 0
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if let some i := position[idx.toNat]? then
        counts := counts.set! i (counts[i]! + 1)
        let axs ← liftCoreM <| Lean.collectAxioms n
        let isInst ← liftCoreM <| Lean.Meta.isInstance n
        let dr ← liftCoreM <| findDeclarationRanges? n
        let eqStemImp := match env.getModuleIdxFor? n.getPrefix with | some pidx => pidx != idx | none => false
        IO.println s!"ENV_CONST\t{modules[i]!}\t{n}\t{axs.toList}\t{isInst}\t{dr.isSome}\t{eqStemImp}"
        if let some si := getStructureInfo? env n then
          IO.println s!"ENV_STRUCT\t{modules[i]!}\t{n}\t{si.fieldNames.toList}"
  for i in [0:modules.size] do
    IO.println s!"ENV_AUDIT_DONE\t{modules[i]!}\t{counts[i]!}"
