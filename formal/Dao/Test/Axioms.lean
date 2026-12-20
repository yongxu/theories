import Lean
import Dao.Core
import Dao.Analysis
import Dao.Learning
import Dao.Alignment
import Dao.Alignment.OssCommitSplitBridge

/-!
# Black-Box Axiom, Purity & Pillar Audit (`Dao.Test.Axioms`)

Enforces the `0`-axiom `Init`-only contract across all `Dao.Core` (excl. `Dao.Core.Meta`) and
zero-axiom domain modules, strict `#[]` quarantine on `Dao.Alignment.OssCommitSplitBridge`,
standard-axiom Mathlib bounds on `Dao.Analysis`, Mathlib-backed `Dao.Learning`/`Dao.Alignment`,
and `Dao.Core.Meta`, plus `[[declaration_contracts]]` from `formal/layers.toml`:
1. Single-pass `Lean.collectAxioms` sweep over `env.constants`, attributing every declaration
   strictly via `env.getModuleIdxFor?` (`env.header.moduleNames[idx]`), never string prefixes.
2. Inverted strict-zero default: `#[]` (zero `.injEq` exemption) is mandatory for every
   zero-axiom module not listed in the shrinking `legacyInjEqExempt` ratchet (which fails loudly
   if any listed module emits `0` `propext`-dependent `.injEq` constants).
3. Upper-bound declaration contracts (`axioms ⊆ max_axioms ∧ ¬ sorryAx`) locking the `9` `#[]`
   and `1` `[Classical.choice]` declarations inside Mathlib modules plus curated spine APIs.
4. `Dao.Core.Meta` isolation check, structured `@[pillar]`/`@[refines]` validation (acyclicity,
   existence, coverage), and read-only transitive proof-term usage audit of `@[refines]`.

NOTE: `PolicySpec` intentionally avoids `IO.FS.readFile` so Lake `.olean` caching stays sound;
`formal/scripts/check_architecture.py` enforces 3-way mechanical parity between
`formal/layers.toml`, `formal/core-isolated/lakefile.toml`, and `PolicySpec` below.
-/

namespace Dao.Test.Axioms

private structure DeclContract where
  name : Lean.Name
  maxAxioms : Array Lean.Name

private structure PolicySpec where
  zeroAxiomPrefixes : Array String
  excludeZeroAxiom : Array String
  quarantinedModules : Array String
  zeroAxiomModules : Array String
  legacyInjEqExempt : Array String
  declarationContracts : Array DeclContract

-- BEGIN POLICY_SPEC (parity-checked against formal/layers.toml by check_architecture.py)
private def policy : PolicySpec := {
  zeroAxiomPrefixes := #[
    "Dao.Core",
    "Dao.Learning.Discrete",
    "Dao.Alignment.Theory",
    "Dao.Alignment.Governance",
    "Dao.Alignment.Runtime",
    "Dao.Alignment.Evidence"
  ]
  excludeZeroAxiom := #[
    "Dao.Core.Meta"
  ]
  quarantinedModules := #[
    "Dao.Alignment.OssCommitSplitBridge"
  ]
  zeroAxiomModules := #[
    "Dao.Learning.RelationalGenesis",
    "Dao.Alignment.CoAlignment",
    "Dao.Alignment.BrakeReview",
    "Dao.Alignment.TR2SplitBridge",
    "Dao.Alignment.RealHarmSplitBridge",
    "Dao.Alignment.CompoundingLockIn",
    "Dao.Alignment.EndogenousLockIn",
    "Dao.Alignment.MultiAgentCoSelection",
    "Dao.Alignment.MultiSeasonRegen",
    "Dao.Alignment.TimelyObservation",
    "Dao.Alignment.Refinement",
    "Dao.Alignment.GatedRuntime",
    "Dao.Alignment.ShengshengSkeleton",
    "Dao.Alignment.ShengshengDynamics",
    "Dao.Alignment.ShengshengBoundary",
    "Dao.Alignment.DecentralizedPersistence",
    "Dao.Alignment.SovereignGovernance",
    "Dao.Alignment.SovereignGovernanceExec",
    "Dao.Alignment.VerdictKernel",
    "Dao.Alignment.WasmCore",
    "Dao.Alignment.ExtractorRefinement",
    "Dao.Alignment.VerifiedVerdictWasmScalars",
    "Dao.Alignment.VerifiedVerdictWasmCuts",
    "Dao.Alignment.VerifiedVerdictWasm",
    "Dao.Alignment.DistinctionGenesis",
    "Dao.Alignment.FollowableHarmony",
    "Dao.Alignment.UnitFormation"
  ]
  legacyInjEqExempt := #[
    "Dao.Alignment.CompoundingLockIn",
    "Dao.Alignment.MultiSeasonRegen",
    "Dao.Alignment.Refinement",
    "Dao.Learning.RelationalGenesis",
    "Dao.Alignment.CoAlignment",
    "Dao.Alignment.TR2SplitBridge"
  ]
  declarationContracts := #[
    { name := `Dao.Analysis.QuantitativeLift.boolScale, maxAxioms := #[] },
    { name := `Dao.Analysis.QuantitativeLift.discreteDist, maxAxioms := #[] },
    { name := `Dao.Analysis.QuantitativeLift.pullDist, maxAxioms := #[] },
    { name := `Dao.Analysis.QuantitativeLift.liftOneConservativeEmbedding, maxAxioms := #[] },
    { name := `Dao.Analysis.QuantitativeLift.liftOnePullbackNatural, maxAxioms := #[] },
    { name := `Dao.Alignment.ReflectiveAgency.threeCutValuationInvariance, maxAxioms := #[] },
    { name := `Dao.Alignment.ReflectiveAgency.dynamicThreeCutOcapPreservation, maxAxioms := #[] },
    { name := `Dao.Alignment.ReflectiveAgency.dynamicThreeCutCrossShieldWiringSafe, maxAxioms := #[] },
    { name := `Dao.Alignment.ReflectiveAgency.dynamicThreeCutFailureSharpness, maxAxioms := #[] },
    { name := `Dao.Alignment.CoGovernance.classicalPointwiseNonemptyIffDynamicStateRect, maxAxioms := #[``Classical.choice] },
    { name := `Dao.Core.Kernel.Unfolding.projectionExactIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Observation.agreeRefutesClosedCert, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Fixpoint.gfpFixed, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Fixpoint.kernelIffGfp, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.FiniteLog.splitPassesBad, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.FiniteLog.exactRange, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Boundaries.ParamIndep.notEntails, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.JointKernel.jointKernelIffBestSound, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Unit.Triple.bodyLargest, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Continuation.extensionIff, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Guarantee.transfersIff, maxAxioms := #[] },
    { name := `Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection, maxAxioms := #[] },
    { name := `Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Openness.gapUnsaid, maxAxioms := #[] },
    { name := `Dao.Core.Kernel.Openness.endogenousSigmaGenesis, maxAxioms := #[] },
    { name := `Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff, maxAxioms := #[] },
    { name := `Dao.Alignment.VerifiedVerdictWasm.verifiedVerdictWasm_zero_imports, maxAxioms := #[] }
  ]
}
-- END POLICY_SPEC

private inductive PolicyTier where
  | quarantined
  | metaMod
  | zeroStrict
  | zeroLegacyInjEq
  | stdAxioms
  deriving BEq, Inhabited

private def matchesPrefix (modStr : String) (p : String) : Bool :=
  modStr == p || modStr.startsWith (p ++ ".")

private def isExcludedOrTool (modStr : String) : Bool :=
  !matchesPrefix modStr "Dao" ||
  matchesPrefix modStr "Dao.Test" ||
  matchesPrefix modStr "Dao.Tools"

private def isBarrelModule (modStr : String) : Bool :=
  modStr == "Dao.Core" || modStr == "Dao.Analysis" ||
  modStr == "Dao.Learning" || modStr == "Dao.Alignment"

private def classifyModule (modStr : String) : Except String PolicyTier :=
  let isQuar := policy.quarantinedModules.any (· == modStr)
  let isMeta := policy.excludeZeroAxiom.any (matchesPrefix modStr)
  let inZeroPrefix := policy.zeroAxiomPrefixes.any (matchesPrefix modStr)
  let inZeroMod := policy.zeroAxiomModules.any (· == modStr)
  let isZero := !isMeta && (inZeroPrefix || inZeroMod)
  let isStdDomain :=
    !isQuar && !isMeta && !isZero &&
    (matchesPrefix modStr "Dao.Analysis" ||
     matchesPrefix modStr "Dao.Learning" ||
     matchesPrefix modStr "Dao.Alignment")
  let hits : Nat :=
    (if isQuar then 1 else 0) +
    (if isMeta then 1 else 0) +
    (if isZero then 1 else 0) +
    (if isStdDomain then 1 else 0)
  if hits != 1 then
    .error s!"Module '{modStr}' matched {hits} policy tiers (expected exactly 1)"
  else if isQuar then
    .ok .quarantined
  else if isMeta then
    .ok .metaMod
  else if isZero then
    if policy.legacyInjEqExempt.any (· == modStr) then
      .ok .zeroLegacyInjEq
    else
      .ok .zeroStrict
  else
    .ok .stdAxioms

private def fmtAxioms (axioms : Array Lean.Name) : String :=
  String.intercalate ", " (axioms.toList.map (·.toString))

/-! ## 1. Single-Pass Environment Sweep + Anti-Rot Ratchet + Declaration Contracts -/

run_cmd do
  let env ← Lean.getEnv
  let modNames := env.header.moduleNames
  let stdAxioms : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modCounts : Lean.NameMap Nat := {}
  let mut injEqPropextCounts : Lean.NameMap Nat := {}
  let mut seenMods : Lean.NameSet := {}
  let mut bad : Array String := #[]
  let mut tierStrict : Nat := 0
  let mut tierLegacy : Nat := 0
  let mut tierQuar : Nat := 0
  let mut tierMeta : Nat := 0
  let mut tierStd : Nat := 0
  let mut metaLeak : Array String := #[]

  -- Verify every imported Dao.* non-Test/non-Tools module classifies uniquely
  for m in modNames do
    let mStr := m.toString
    if isExcludedOrTool mStr then continue
    seenMods := seenMods.insert m
    match classifyModule mStr with
    | .error msg => bad := bad.push msg
    | .ok _ => pure ()

  -- Single-pass sweep over ALL constants (private, auto-gen, ctor, recursor, aux, opaque)
  for (n, info) in env.constants do
    let modName : Lean.Name :=
      match env.getModuleIdxFor? n with
      | some idx => modNames[idx.toNat]!
      | none => env.mainModule
    let modStr := modName.toString
    if isExcludedOrTool modStr then continue
    let prevCount := (modCounts.find? modName).getD 0
    modCounts := modCounts.insert modName (prevCount + 1)
    let axioms ← Lean.collectAxioms n
    match classifyModule modStr with
    | .error _ => pure ()
    | .ok tier =>
      if axioms.contains ``sorryAx then
        bad := bad.push s!"sorryAx violation in {modName} ({n})"
      else
        match tier with
        | .quarantined =>
          tierQuar := tierQuar + 1
          unless axioms.isEmpty do
            bad := bad.push s!"Quarantined strict-#[] violation in {modName} ({n}): [{fmtAxioms axioms}]"
        | .zeroStrict =>
          tierStrict := tierStrict + 1
          unless axioms.isEmpty do
            bad := bad.push s!"Strict-#[] violation in {modName} ({n}): [{fmtAxioms axioms}]"
        | .zeroLegacyInjEq =>
          tierLegacy := tierLegacy + 1
          if n.toString.endsWith ".injEq" then
            if axioms.any (· != ``propext) then
              bad := bad.push s!"Zero-axiom .injEq violation in {modName} ({n}): [{fmtAxioms axioms}]"
            else if axioms.contains ``propext then
              let c := (injEqPropextCounts.find? modName).getD 0
              injEqPropextCounts := injEqPropextCounts.insert modName (c + 1)
          else unless axioms.isEmpty do
            bad := bad.push s!"Zero-axiom violation in {modName} ({n}): [{fmtAxioms axioms}]"
        | .metaMod =>
          tierMeta := tierMeta + 1
          if axioms.any (fun ax => !stdAxioms.contains ax) then
            bad := bad.push s!"Meta non-standard axiom in {modName} ({n}): [{fmtAxioms axioms}]"
        | .stdAxioms =>
          tierStd := tierStd + 1
          if axioms.any (fun ax => !stdAxioms.contains ax) then
            bad := bad.push s!"Non-standard axiom in {modName} ({n}): [{fmtAxioms axioms}]"
      -- Dao.Core.Meta isolation check across Dao.Core.* (excl. Dao.Core.Meta.*)
      if matchesPrefix modStr "Dao.Core" && !matchesPrefix modStr "Dao.Core.Meta" then
        let checkExpr (e : Lean.Expr) : Bool :=
          e.getUsedConstants.any (fun u => matchesPrefix u.toString "Dao.Core.Meta")
        let leaksType := checkExpr info.type
        let leaksVal := match info.value? (allowOpaque := true) with
          | some v => checkExpr v
          | none => false
        if leaksType || leaksVal then
          metaLeak := metaLeak.push s!"Dao.Core.Meta leak in {modName} ({n})"

  -- Ensure every non-barrel imported Dao.* module emitted >= 1 declaration
  for m in modNames do
    let mStr := m.toString
    if isExcludedOrTool mStr || isBarrelModule mStr then continue
    if (modCounts.find? m).getD 0 == 0 then
      bad := bad.push s!"Empty math module (0 declarations) in environment: {mStr}"

  -- Anti-rot ratchet: every legacyInjEqExempt module must exist and emit >= 1 propext .injEq
  for exStr in policy.legacyInjEqExempt do
    let exName := exStr.toName
    unless seenMods.contains exName do
      bad := bad.push s!"legacyInjEqExempt module not imported in environment: {exStr}"
    let c := (injEqPropextCounts.find? exName).getD 0
    if c == 0 then
      bad := bad.push s!"ANTI-ROT RATCHET: legacyInjEqExempt module '{exStr}' emitted 0 propext .injEq constants; remove it from legacyInjEqExempt!"

  -- Enforce quarantined modules are actually imported and audited
  for qStr in policy.quarantinedModules do
    unless seenMods.contains qStr.toName do
      bad := bad.push s!"Quarantined module not imported by Axioms.lean: {qStr}"

  -- Enforce [[declaration_contracts]] (upper-bound: axioms ⊆ maxAxioms ∧ ¬ sorryAx)
  for c in policy.declarationContracts do
    if !env.contains c.name then
      bad := bad.push s!"Missing contracted declaration: {c.name}"
    else
      let axioms ← Lean.collectAxioms c.name
      if axioms.contains ``sorryAx then
        bad := bad.push s!"Contracted declaration uses sorryAx: {c.name}"
      else if axioms.any (fun ax => !c.maxAxioms.contains ax) then
        bad := bad.push s!"Contract violation for {c.name}: got [{fmtAxioms axioms}], allowed ⊆ [{fmtAxioms c.maxAxioms}]"

  unless metaLeak.isEmpty do
    for msg in metaLeak do bad := bad.push msg

  unless bad.isEmpty do
    let joined := String.intercalate "\n" bad.toList
    throwError "Dao.Test.Axioms audit failed ({bad.size} issue(s)):\n{joined}"

  Lean.logInfo m!"Dao.Test.Axioms sweep PASS: strictZero={tierStrict}, legacyInjEq={tierLegacy} ({policy.legacyInjEqExempt.size} exempt modules), quarantined={tierQuar}, meta={tierMeta}, stdAxioms={tierStd}, contracts={policy.declarationContracts.size}, modules={seenMods.toList.length}."

/-! ## 2. Structured `@[pillar]` / `@[refines]` Verification & Proof-Term Usage Audit -/

private partial def collectTransitiveDeps (env : Lean.Environment) (root : Lean.Name)
    (target : Lean.Name) : Bool := Id.run do
  let mut stack : List Lean.Name := [root]
  let mut visited : Lean.NameSet := {}
  while true do
    match stack with
    | [] => return false
    | cur :: rest =>
      stack := rest
      if cur == target then
        return true
      if visited.contains cur then
        continue
      visited := visited.insert cur
      if let some info := env.find? cur then
        if let some v := info.value? (allowOpaque := true) then
          for u in v.getUsedConstants do
            if u == target then return true
            if !visited.contains u && u.toString.startsWith "Dao." then
              stack := u :: stack
        for u in info.type.getUsedConstants do
          if u == target then return true
          if !visited.contains u && u.toString.startsWith "Dao." then
            stack := u :: stack
  return false

private partial def refinesHasCycle (adj : Lean.NameMap (Array Lean.Name))
    (node : Lean.Name) (v d : Lean.NameSet) : (Bool × Lean.NameSet × Lean.NameSet) := Id.run do
  if d.contains node then return (false, v, d)
  if v.contains node then return (true, v, d)
  let mut vc := v.insert node
  let mut dc := d
  let nexts := (adj.find? node).getD #[]
  for nxt in nexts do
    let (cyc, v2, d2) := refinesHasCycle adj nxt vc dc
    vc := v2
    dc := d2
    if cyc then return (true, vc, dc)
  return (false, vc, dc.insert node)

run_cmd do
  let env ← Lean.getEnv
  let collectEntries {α : Type} [Inhabited α] (attr : Lean.ParametricAttribute α) : Array α := Id.run do
    let mut out : Array α := #[]
    for modEntries in (attr.ext.toEnvExtension.getState env).importedEntries do
      for (_, entry) in modEntries do
        out := out.push entry
    let (_, localMap) := attr.ext.getState env
    out := localMap.foldl (fun acc _ entry => acc.push entry) out
    return out
  let pillars := collectEntries Dao.Core.Meta.pillarAttr
  let refines := collectEntries Dao.Core.Meta.refinesAttr
  let analogous := collectEntries Dao.Core.Meta.analogousAttr
  let mut bad : Array String := #[]

  -- Pillar checks: P1..P4 non-empty, both roles present, all decls exist
  let mut seenP1 := false
  let mut seenP2 := false
  let mut seenP3 := false
  let mut seenP4 := false
  let mut seenObs := false
  let mut seenCon := false
  for entry in pillars do
    unless env.contains entry.declName do
      bad := bad.push s!"@[pillar] references missing declaration: {entry.declName}"
    match entry.pillar with
    | .p1 => seenP1 := true
    | .p2 => seenP2 := true
    | .p3 => seenP3 := true
    | .p4 => seenP4 := true
    match entry.role with
    | .obstruction => seenObs := true
    | .construction => seenCon := true
  unless seenP1 && seenP2 && seenP3 && seenP4 do
    bad := bad.push "@[pillar] missing coverage for one of P1..P4"
  unless seenObs && seenCon do
    bad := bad.push "@[pillar] missing obstruction or construction role"

  -- Refines checks: existence, no self-loops, acyclicity, and proof-term usage classification
  let mut adj : Lean.NameMap (Array Lean.Name) := {}
  let mut proofBacked : Nat := 0
  let mut unbacked : Nat := 0
  for entry in refines do
    unless env.contains entry.declName do
      bad := bad.push s!"@[refines] source missing: {entry.declName}"
    unless env.contains entry.targetName do
      bad := bad.push s!"@[refines] target missing: {entry.targetName}"
    if entry.declName == entry.targetName then
      bad := bad.push s!"@[refines] self-loop: {entry.declName}"
    let cur := (adj.find? entry.declName).getD #[]
    adj := adj.insert entry.declName (cur.push entry.targetName)
    if collectTransitiveDeps env entry.declName entry.targetName then
      proofBacked := proofBacked + 1
    else
      unbacked := unbacked + 1

  -- DFS acyclicity check on @[refines] graph
  let mut visiting : Lean.NameSet := {}
  let mut done : Lean.NameSet := {}
  for entry in refines do
    let (cyc, v2, d2) := refinesHasCycle adj entry.declName visiting done
    visiting := v2
    done := d2
    if cyc then
      bad := bad.push s!"@[refines] cycle detected reachable from {entry.declName}"
      break

  -- Analogous_to checks: existence and no self-loops (no proof-term dep required)
  for entry in analogous do
    unless env.contains entry.declName do
      bad := bad.push s!"@[analogous_to] source missing: {entry.declName}"
    unless env.contains entry.targetName do
      bad := bad.push s!"@[analogous_to] target missing: {entry.targetName}"
    if entry.declName == entry.targetName then
      bad := bad.push s!"@[analogous_to] self-loop: {entry.declName}"

  unless bad.isEmpty do
    let joined := String.intercalate "\n" bad.toList
    throwError "Pillar/refines validation failed ({bad.size} issue(s)):\n{joined}"

  Lean.logInfo m!"Pillar/refines PASS: {pillars.size} @[pillar], {refines.size} @[refines] (proof_backed={proofBacked}, unbacked_analogy={unbacked}), {analogous.size} @[analogous_to]."

end Dao.Test.Axioms
