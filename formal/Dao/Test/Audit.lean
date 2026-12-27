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
  modStr == "Dao.Core.Kernel" || modStr == "Dao.Core.Spine" ||
  modStr == "Dao.Core" || modStr == "Dao.Analysis" ||
  modStr == "Dao.Learning" || modStr == "Dao.Alignment"

private def classifyModule (policy : PolicySpec) (modStr : String) : Except String PolicyTier :=
  let isQuar := policy.quarantinedModules.any (· == modStr)
  let isMeta := policy.excludeZeroAxiom.contains modStr
  let isZero := !isQuar && !isMeta && policy.zeroAxiomPrefixes.any (matchesPrefix modStr)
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

/-- Lean 4.30+ emits a `safety = .partial` codegen auxiliary `foo._unsafe_rec` for every
recursive definition `foo`, including kernel-checked total (structural or well-founded)
definitions. For a genuine `partial def`, the kernel parent `foo` is `.opaqueInfo`; for a
safe recursive definition, the parent `foo` is `.defnInfo` with `safety = .safe`, identical
`type` and `levelParams`, lives in the same module, and carries no `@[implemented_by]` or
`@[extern]` escape. Only that benign codegen auxiliary is exempted from the `isPartial` flag
(while remaining subject to axiom, `sorryAx`, `isUnsafe`, `implemented_by`, `extern`, and
`Meta`-leak checks). -/
private def isSafeRecCodegenAux (env : Lean.Environment) (n : Lean.Name)
    (info : Lean.ConstantInfo) : Bool :=
  match Lean.Compiler.isUnsafeRecName? n, info with
  | some parent, .defnInfo d =>
    if d.safety != .partial then false
    else if env.getModuleIdxFor? n != env.getModuleIdxFor? parent then false
    else if (Lean.Compiler.getImplementedBy? env parent).isSome || Lean.isExtern env parent then false
    else
      match env.find? parent with
      | some (.defnInfo pd) =>
        pd.safety == .safe && pd.type == d.type && pd.levelParams == d.levelParams
      | _ => false
  | _, _ => false

/-- Audit the imported Dao modules and the declaration bounds supplied by the caller.
The production driver and the small, deliberately failing modules use this same sweep. -/
def audit (policy : PolicySpec) : Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  let modNames := env.header.moduleNames
  let owner (n : Lean.Name) : Lean.Name :=
    match env.getModuleIdxFor? n with
    | some idx => modNames[idx.toNat]!
    | none => env.mainModule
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
    let modName := owner n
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
      -- Compiler/kernel escape & partiality checks on all non-test/non-tool non-Meta modules.
      if tier != .metaMod then
        if info.isUnsafe then
          bad := bad.push s!"Unsafe declaration in {modName} ({n})"
        if info.isPartial && !isSafeRecCodegenAux env n info then
          bad := bad.push s!"Partial declaration in {modName} ({n})"
        if let some target := Lean.Compiler.getImplementedBy? env n then
          bad := bad.push s!"implemented_by declaration in {modName} ({n} -> {target})"
        if Lean.isExtern env n then
          bad := bad.push s!"extern declaration in {modName} ({n})"
      -- The exception belongs to one source module, independent of namespace.
      -- Forbid declaration-level references to excludeZeroAxiom constants in ALL
      -- .zeroStrict and .quarantined modules (importing Dao.Core.Meta for attributes is allowed).
      if tier == .zeroStrict || tier == .quarantined then
        let checkExpr (e : Lean.Expr) : Bool :=
          e.getUsedConstants.any (fun u => policy.excludeZeroAxiom.contains (owner u).toString)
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

/-- Collect constants in value expressions. Ignore binder annotations, and
substitute lets and immediate lambda applications before visiting arguments.
This checks syntactic use, not logical indispensability. -/
private def termRefs (v : Lean.Expr) : Lean.NameSet := Id.run do
  let mut todo := [v]
  let mut seen : Lean.ExprSet := {}
  let mut names : Lean.NameSet := {}
  while !todo.isEmpty do
    let e :: tail := todo | break
    todo := tail
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .const n _ => names := names.insert n
    | .app f a =>
      -- Reduce the whole application before deciding which arguments survive.
      match e.getAppFn.consumeMData with
      | .lam .. => todo := e.headBeta :: todo
      | .letE _ _ val b _ => todo := Lean.mkAppN (b.instantiate1 val) e.getAppArgs :: todo
      | _ => todo := f :: a :: todo
    | .lam _ _ b _ | .mdata _ b => todo := b :: todo
    | .proj type _ b =>
      names := names.insert type
      todo := b :: todo
    | .letE _ _ val b _ => todo := b.instantiate1 val :: todo
    | _ => pure ()
  return names

/-- Follow only bodies of Dao declarations, never their declared types.
Constructing a value uses its inductive type even when the body names only
the constructor. No inference about uniqueness or minimal assumptions. -/
def valueDependsOn (env : Lean.Environment) (root target : Lean.Name) : Bool := Id.run do
  let mut stack := [root]
  let mut visited : Lean.NameSet := {}
  while !stack.isEmpty do
    let cur :: rest := stack | break
    stack := rest
    if visited.contains cur then continue
    visited := visited.insert cur
    if let some info := env.find? cur then
      if let .ctorInfo ctor := info then
        if ctor.induct == target then return true
      if let some v := info.value? (allowOpaque := true) then
        for u in termRefs v do
          if u == target then return true
          let owner := match env.getModuleIdxFor? u with
            | some idx => env.header.moduleNames[idx.toNat]!
            | none => Lean.privateToUserName u
          if (`Dao).isPrefixOf owner && !visited.contains u then stack := u :: stack
  return false

end Dao.Test.Audit
