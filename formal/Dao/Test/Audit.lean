import Lean

/-!
# Axiom policy and environment audit

Only Lean is imported here. The caller imports the modules to audit.
-/

namespace Dao.Test.Audit

structure DeclContract where
  name : Lean.Name
  maxAxioms : Array Lean.Name

structure PolicySpec where
  zeroAxiomPrefixes : Array String
  excludeZeroAxiom : Array String
  quarantinedModules : Array String
  declarationContracts : Array DeclContract

private inductive PolicyTier where
  | quarantined
  | metaMod
  | zeroStrict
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

private def classifyModule (policy : PolicySpec) (modStr : String) : Except String PolicyTier :=
  let isQuar := policy.quarantinedModules.any (· == modStr)
  let isMeta := policy.excludeZeroAxiom.any (matchesPrefix modStr)
  let isZero := !isMeta && policy.zeroAxiomPrefixes.any (matchesPrefix modStr)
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
    .ok .zeroStrict
  else
    .ok .stdAxioms

private def fmtAxioms (axioms : Array Lean.Name) : String :=
  String.intercalate ", " (axioms.toList.map (·.toString))

/-- Audit the imported Dao modules and the declaration bounds supplied by the caller.
The production driver and the small, deliberately failing modules use this same sweep. -/
def audit (policy : PolicySpec) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let modNames := env.header.moduleNames
  let stdAxioms : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modCounts : Lean.NameMap Nat := {}
  let mut seenMods : Lean.NameSet := {}
  let mut bad : Array String := #[]
  let mut tierStrict : Nat := 0
  let mut tierQuar : Nat := 0
  let mut tierMeta : Nat := 0
  let mut tierStd : Nat := 0
  let mut metaLeak : Array String := #[]

  -- Verify every imported Dao.* non-Test/non-Tools module classifies uniquely
  for m in modNames do
    let mStr := m.toString
    if isExcludedOrTool mStr then continue
    seenMods := seenMods.insert m
    match classifyModule policy mStr with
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
    match classifyModule policy modStr with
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

  Lean.logInfo m!"Dao.Test.Axioms sweep PASS: strictZero={tierStrict}, legacyInjEq=0 (zero exemptions!), quarantined={tierQuar}, meta={tierMeta}, stdAxioms={tierStd}, contracts={policy.declarationContracts.size}, modules={seenMods.toList.length}."

end Dao.Test.Audit
