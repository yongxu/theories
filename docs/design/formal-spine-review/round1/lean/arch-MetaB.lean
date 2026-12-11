import Lean
import Dao.Core

/-!
Scratch check B (round 1, arch): what can be read mechanically off the compiled environment.

* `#jing d`        : premises of `d` that its proof never uses; for each conjunct of the conclusion
                     the premises it uses; the number of premise-connected groups of conjuncts;
                     for structure-typed arguments, which fields the proof touches.
* `#applies d to m`: does the proof of `d` apply `m`, and are `m`'s premises constructed or passed through.
* `#recognize m in (goal)`: try the law `m` on a goal; print what is still missing.
* `necessity% m i` : the statement "premise `i` of `m` cannot be dropped", generated from `m`'s type.
-/

open Lean Meta Elab Command Term

namespace ScratchMeta

/-- Inline `have`/`let`, drop metadata, beta-reduce, and reduce `And.left/right (And.intro ..)`. -/
def norm (e : Expr) : CoreM Expr := do
  let e ← Core.transform e
    (pre := fun e => do
      match e with
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | .mdata _ b => return .visit b
      | _ => return .continue)
  let e ← Core.betaReduce e
  let e ← Core.transform e
    (post := fun e => do
      if (e.isAppOfArity ``And.left 3 || e.isAppOfArity ``And.right 3) then
        let arg := e.appArg!
        if arg.isAppOfArity ``And.intro 4 then
          return .done (if e.isAppOf ``And.left then arg.getArg! 2 else arg.getArg! 3)
      match e with
      | .proj ``And i s =>
        if s.isAppOfArity ``And.intro 4 then return .done (s.getArg! (2 + i))
        else return .done e
      | _ => return .done e)
  Core.betaReduce e

partial def leaves (ty pf : Expr) (path : String) : MetaM (Array (String × Expr)) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``And 2 && pf.isAppOfArity ``And.intro 4 then
    let l ← leaves (ty.getArg! 0) (pf.getArg! 2) (path ++ "1")
    let r ← leaves (ty.getArg! 1) (pf.getArg! 3) (path ++ "2")
    return l ++ r
  else
    return #[(path, pf)]

/-- Fields of the structure-typed variable `x` that `body` projects, and the non-projection
constants that receive `x` whole. -/
def fieldUse (body x : Expr) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let fields ← IO.mkRef (#[] : Array Name)
  let whole ← IO.mkRef (#[] : Array Name)
  body.forEach fun sub => do
    match sub with
    | .proj S i s =>
      if s == x then
        let fs := getStructureFields env S
        fields.modify fun a => let n := fs[i]!; if a.contains n then a else a.push n
    | _ =>
      if sub.isApp then
        let fn := sub.getAppFn
        if let .const c _ := fn then
          let args := sub.getAppArgs
          match env.getProjectionFnInfo? c with
          | some info =>
            if h : info.numParams < args.size then
              if args[info.numParams] == x then
                fields.modify fun a => let n := c.getString!.toName; if a.contains n then a else a.push n
          | none =>
            if args.contains x then
              whole.modify fun a => if a.contains c then a else a.push c
  return (← fields.get, ← whole.get)

elab "#jing " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  lambdaTelescope v fun xs body => do
    let body ← norm body
    let concl ← instantiateForall ci.type xs
    let mut props : Array Expr := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x
    let nameOf (x : Expr) : MetaM Name := do return (← x.fvarId!.getDecl).userName
    let mut unused : Array Name := #[]
    for p in props do
      if !body.containsFVar p.fvarId! then unused := unused.push (← nameOf p)
    let lv ← leaves concl body ""
    -- incidence and connected groups
    let mut rows : Array (String × Array Name) := #[]
    for (path, pf) in lv do
      let mut used : Array Name := #[]
      for p in props do
        if pf.containsFVar p.fvarId! then used := used.push (← nameOf p)
      rows := rows.push (path, used)
    let mut comp : Array Nat := Array.range rows.size
    for _ in [0:rows.size] do
      for i in [0:rows.size] do
        for j in [0:rows.size] do
          if rows[i]!.2.any (rows[j]!.2.contains ·) then
            let m := min comp[i]! comp[j]!
            comp := (comp.set! i m).set! j m
    let groups := (comp.toList.eraseDups).length
    let mut msg := m!"{n}\n  premises: {props.size}; unused in proof: {unused}\n  conjuncts: {rows.size}; premise-connected groups: {groups}"
    for (path, used) in rows do
      msg := msg ++ m!"\n    [{if path == "" then "·" else path}] uses {used}"
    for x in xs do
      let t ← whnfR (← inferType x)
      if let .const S _ := t.getAppFn then
        if isStructure (← getEnv) S then
          let all := getStructureFields (← getEnv) S
          let (fs, whole) ← fieldUse body x
          msg := msg ++ m!"\n  {← nameOf x} : {S} — fields projected in proof {fs.size}/{all.size}: {fs}; passed whole to: {whole}"
    logInfo msg

elab "#applies " id:ident " to " tgt:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let t ← realizeGlobalConstNoOverloadWithInfo tgt
  let ci ← getConstInfo n
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  let tci ← getConstInfo t
  let mask ← forallTelescope tci.type fun ys _ => ys.mapM fun y => do isProp (← inferType y)
  lambdaTelescope v fun xs body => do
    let body ← norm body
    match body.find? (fun sub => sub.getAppFn.isConstOf t) with
    | none =>
      let inStmt := (ci.type.getUsedConstants.contains t)
      logInfo m!"{n} ⟶ {t}: NOT applied in the proof (in statement: {inStmt})"
    | some app =>
      let args := app.getAppArgs
      let mut pass : Nat := 0
      let mut built : Nat := 0
      let mut open_ : Nat := 0
      for i in [0:mask.size] do
        if mask[i]! then
          if h : i < args.size then
            let a := args[i]
            if a.isFVar && xs.contains a then pass := pass + 1 else built := built + 1
          else open_ := open_ + 1
      let head := body.getAppFn.isConstOf t
      logInfo m!"{n} ⟶ {t}: applied (at the head: {head}); premises of the law: passed through {pass}, constructed {built}, left open {open_}"

elab "#recognize " law:ident " in " g:term : command => liftTermElabM do
  let goalTy ← Term.elabType g
  Term.synthesizeSyntheticMVarsNoPostponing
  let goalTy ← instantiateMVars goalTy
  let mvar ← mkFreshExprSyntheticOpaqueMVar goalTy
  let (_, m) ← mvar.mvarId!.intros
  let lawName ← realizeGlobalConstNoOverloadWithInfo law
  let lawE ← mkConstWithFreshMVarLevels lawName
  try
    let gs ← m.apply lawE
    let mut msg := m!"{lawName} applies; still to supply ({gs.length}):"
    for g in gs do
      msg := msg ++ m!"\n{MessageData.ofGoal g}\n"
    logInfo msg
  catch e =>
    logInfo m!"{lawName} does not apply: {e.toMessageData}"

/-- "Premise `i` (counting only propositional premises, from 0) of the law cannot be dropped":
there are data meeting every other premise at which the conclusion fails. -/
elab "necessity% " law:ident i:num : term => do
  let lawName ← realizeGlobalConstNoOverloadWithInfo law
  let ci ← getConstInfo lawName
  let lawE := Lean.mkConst lawName (ci.levelParams.map fun _ => Level.zero)
  let ty ← inferType lawE
  forallTelescope ty fun xs concl => do
    let mut props : Array Expr := #[]
    let mut data : Array Expr := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x else data := data.push x
    let k := i.getNat
    let mut body ← mkAppM ``Not #[concl]
    let mut idx := props.size
    for p in props.reverse do
      idx := idx - 1
      if idx != k then body := mkAnd (← inferType p) body
    for p in props do
      if body.containsFVar p.fvarId! then throwError "statement depends on a proof variable"
    let mut acc := body
    for x in data.reverse do
      acc ← mkAppM ``Exists #[← mkLambdaFVars #[x] acc]
    return acc

end ScratchMeta

open ScratchMeta

-- 1. unused premises
#jing Dao.Core.Openness.openLocusNotSilentUpgrade
#jing Dao.Core.Persistence.lateMarginBreach
-- 2. staples
#jing Dao.Core.ScaleUnit.ziComposeEmergesMacroZi
#jing Dao.Core.Observation.wideningRefinesSeparates
#jing Dao.Core.Persistence.monitorPlantEarlySavesVsBlindCollapse
#jing Dao.Core.Observation.optimumEndsBeyond
-- 3. connected conjunctions (controls)
#jing Dao.Core.Observation.agreeRefutesClosedCert
#jing Dao.Core.Persistence.neutralPairGfpViability
#jing Dao.Core.GroupFactorization.writeIsolatedShuTransfersLaw
#jing Dao.Core.ScaleUnit.ziViableBasinKeepsFloor

-- 4. recognition links
#applies Dao.Core.Boundaries.agreeRefutesExactClassifier to Dao.Core.Observation.agreeRefutesClosedCert
#applies Dao.Core.Observation.noCutImpliesSelfRefitClosureWall to Dao.Core.Observation.agreeRefutesClosedCert
#applies Dao.Core.Boundaries.ParamIndep.notEntails to Dao.Core.Observation.Closed.notEntails
#applies Dao.Core.Boundaries.prefixMonitorRefutesClosedCert to Dao.Core.Observation.agreeRefutesClosedCert
#applies Dao.Core.ScaleUnit.ziCoherenceIffYunNoSplit to Dao.Core.Observation.agreeRefutesClosedCert
#applies Dao.Core.ScaleUnit.ziComposeEmergesMacroZi to Dao.Core.Persistence.neutralPairGfpViability
#applies Dao.Core.Openness.endogenousSigmaGenesis to Dao.Core.Openness.gapUnsaid
#applies Dao.Core.ScaleUnit.dynamicXiangExistsIffYunClosed to Dao.Core.Observation.realizedQuotientExistsIff

-- 5. recognition as `apply`: the fishery sentence, and what the law still needs
open Dao.Core.Observation Dao.Core.Witnesses in
#recognize Dao.Core.Observation.fiberSplitRefutesClosedCert in
  (∀ cert : (FisheryPlace → Nat) → Prop,
    Closed (fun o₁ o₂ => o₁ .store = o₂ .store) cert →
    ¬ ((∀ o, 2 ≤ o .source → cert o) ∧ (∀ o, cert o → 2 ≤ o .source)))

-- 6. a generated sharpness statement, proved by the library's own countermodel data
#check (necessity% Dao.Core.Boundaries.ParamIndep.cannotEntail 0)
#check (necessity% Dao.Core.Boundaries.ParamIndep.cannotEntail 2)

theorem independentNecessary_generated :
    necessity% Dao.Core.Boundaries.ParamIndep.cannotEntail 0 :=
  ⟨Unit, Bool, fun _ v => v = true, fun v => v = true, (), true, false,
   rfl, Bool.noConfusion, fun h => h (fun _ _ h => h)⟩

#print axioms independentNecessary_generated
