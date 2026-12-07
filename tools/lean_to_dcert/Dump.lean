import Lean

open Lean

namespace LeanToDcert

def l0Modules : Array Name := #[
  `GenerativeCore,
  `Becoming.Prelude,
  `Becoming.CoreHelpers,
  `Becoming.Kernel.Modal,
  `Becoming.Kernel.PredicateIteration,
  `Becoming.Kernel.DissipativeOpen,
  `Becoming.Kernel.Enriched,
  `Becoming.Kernel.Diagonal,
  `Becoming.Kernel.FiniteCounting
]

structure SynthDef where
  name : Name
  module : Name
  kind : String := "def"
  transparent : Bool := true
  levelParams : List Name
  ty : Expr
  val : Expr
  deps : Array Name
  deriving Inhabited

structure LowerCtx where
  strCap : Nat := 0
  useTwins : Bool := true
  allowStd3 : Bool := false
  modMap : Std.HashMap Name Name := {}
  currentDecl : Name := .anonymous
  currentModule : Name := `Init
  deriving Inhabited

structure LowerState where
  synthDefs : Std.HashMap Name SynthDef := {}
  synthOrder : Array Name := #[]
  extraDeps : NameSet := {}
  nextSubIdx : Nat := 0
  deriving Inhabited

abbrev LowerM := ReaderT LowerCtx (StateT LowerState MetaM)

def isModuleHelperSeed (env : Environment) (c : Name) (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe then true
  else if (match ci with | .defnInfo v => v.safety != .safe | _ => false) == true then true
  else if isAuxRecursor env c || isNoConfusion env c then true
  else
    let s := c.toString
    s.endsWith ".inj" || s.endsWith ".injEq" || s.endsWith ".noConfusionType" ||
    s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".brecOn" ||
    s.endsWith ".binductionOn" ||
    (s.splitOn "_macroRules").length > 1 ||
    (s.splitOn "_unexpand").length > 1 ||
    (s.splitOn "termI").length > 1

def unaryNatExpr (k : Nat) : Expr := Id.run do
  let mut t := mkConst ``Nat.zero
  for _ in [:k] do
    t := mkApp (mkConst ``Nat.succ) t
  return t

partial def encodeNatExpr (n : Nat) : LowerM Expr := do
  if n < 64 then
    modify fun st => { st with extraDeps := (st.extraDeps.insert ``Nat.zero).insert ``Nat.succ }
    return unaryNatExpr n
  else
    let q := n / 16
    let r := n % 16
    let qExpr ← encodeNatExpr q
    let base16 := unaryNatExpr 16
    modify fun st => { st with
      extraDeps := ((st.extraDeps.insert ``Nat.mul).insert ``Nat.zero).insert ``Nat.succ }
    let mulExpr := mkApp2 (mkConst ``Nat.mul) qExpr base16
    if r == 0 then
      return mulExpr
    else
      modify fun st => { st with extraDeps := st.extraDeps.insert ``Nat.add }
      return mkApp2 (mkConst ``Nat.add) mulExpr (unaryNatExpr r)

partial def stripMData : Expr → Expr
  | .mdata _ b => stripMData b
  | e => e

partial def peelProjLambdaBody (e : Expr) (count : Nat := 0) : (Nat × Expr) :=
  match stripMData e with
  | .lam _ _ b _ => peelProjLambdaBody b (count + 1)
  | body => (count, body)

def isCanonicalProjLambda (structName : Name) (idx : Nat) (numBinders : Nat) (e : Expr) : Bool :=
  let (n, body) := peelProjLambdaBody e
  if n != numBinders then false
  else
    match body with
    | .proj s i arg =>
      match stripMData arg with
      | .bvar 0 => s == structName && i == idx
      | _ => false
    | _ => false

def findCanonicalProjFn? (env : Environment) (structName : Name) (idx : Nat) : Option Name := Id.run do
  let some (.inductInfo ind) := env.find? structName | return none
  if ind.all.length != 1 || ind.isNested || ind.ctors.length != 1 || ind.numIndices != 0 then
    return none
  let some sinfo := Lean.getStructureInfo? env structName | return none
  for fi in sinfo.fieldInfo do
    if let some (.defnInfo dv) := env.find? fi.projFn then
      if dv.safety == .safe && dv.levelParams == ind.levelParams &&
          isCanonicalProjLambda structName idx (ind.numParams + 1) dv.value then
        return some fi.projFn
  return none

def findOwnProjTarget? (env : Environment) (canonical : Name) (v : DefinitionVal) : Option (Name × Nat) :=
  let (k, body) := peelProjLambdaBody v.value
  match body with
  | .proj structName idx arg =>
    match stripMData arg with
    | .bvar 0 =>
      match env.find? structName with
      | some (.inductInfo ind) =>
        if ind.all.length == 1 && !ind.isNested && ind.ctors.length == 1 && ind.numIndices == 0 &&
            k == ind.numParams + 1 && v.levelParams == ind.levelParams &&
            findCanonicalProjFn? env structName idx == some canonical then
          some (structName, idx)
        else none
      | _ => none
    | _ => none
  | _ => none

mutual
partial def buildProjRecTerm (structName : Name) (idx : Nat) (useLevelParams : List Name) : LowerM (Expr × Expr) := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? structName
    | throwError "proj:non_inductive:{structName}"
  if ind.all.length > 1 || ind.isNested then
    throwError "nested_ind:{structName}"
  if ind.ctors.length != 1 || ind.numIndices != 0 then
    throwError "proj:multi_ctor_or_indexed:{structName}"
  let ctorName := ind.ctors.head!
  let some (.ctorInfo ctor) := env.find? ctorName
    | throwError "proj:missing_ctor:{ctorName}"
  let lvls := useLevelParams.map Level.param
  let recName := mkRecName structName
  let some (.recInfo recInfo) := env.find? recName
    | throwError "proj:missing_rec:{recName}"
  let indTy := ind.type.instantiateLevelParams ind.levelParams lvls
  Meta.forallBoundedTelescope indTy (some ind.numParams) fun pVars _ => do
    let sTy := mkAppN (mkConst structName lvls) pVars
    Meta.withLocalDeclD `s sTy fun sVar => do
      let mut origCt := ctor.type.instantiateLevelParams ctor.levelParams lvls
      for p in pVars do
        let .forallE _ _ body _ := origCt | throwError "proj:ctor_param_short:{structName}"
        origCt := body.instantiate1 p
      let mut curOrig := origCt
      for i in [:idx] do
        let .forallE _ _ body _ := curOrig | throwError "proj:ctor_field_short:{structName}"
        curOrig := body.instantiate1 (.proj structName i sVar)
      let .forallE _ origResDom _ _ := curOrig | throwError "proj:missing_target_field:{structName}:{idx}"
      let wholeSort ← Meta.whnfD (← Meta.inferType origResDom)
      let .sort motiveLvl := wholeSort
        | throwError "proj:target_not_sort:{structName}:{idx}"
      let retTy ← lowerExpr origResDom
      let projTy ← Meta.mkForallFVars (pVars.push sVar) retTy
      let motive ← Meta.mkLambdaFVars #[sVar] retTy
      let recLvls :=
        if recInfo.levelParams.length == ind.levelParams.length + 1 then
          motiveLvl :: lvls
        else
          lvls
      let rec buildMinor (i : Nat) (fvars : Array Expr) (t : Expr) : LowerM Expr := do
        if i == ctor.numFields then
          Meta.mkLambdaFVars fvars fvars[idx]!
        else
          let .forallE fn fd fb bi := t | throwError "proj:minor_short:{structName}"
          let fd' ← lowerExpr fd
          Meta.withLocalDecl fn bi fd' fun fv =>
            buildMinor (i + 1) (fvars.push fv) (fb.instantiate1 fv)
      let minor ← buildMinor 0 #[] origCt
      let recApp := mkAppN (mkConst recName recLvls) (pVars ++ #[motive, minor, sVar])
      let projVal ← Meta.mkLambdaFVars (pVars.push sVar) recApp
      pure (projTy, projVal)

partial def ensureProjDef (structName : Name) (idx : Nat) : LowerM Name := do
  let projName := structName ++ Name.mkSimple s!"_proj_{idx}"
  let st ← get
  if st.synthDefs.contains projName then
    return projName
  let env ← getEnv
  let some (.inductInfo ind) := env.find? structName
    | throwError "proj:non_inductive:{structName}"
  let (projTy, projVal) ← buildProjRecTerm structName idx ind.levelParams
  let prevExtra := (← get).extraDeps
  let mut deps := projVal.foldConsts (projTy.foldConsts ({} : NameSet) (fun n s => s.insert n)) (fun n s => s.insert n)
  deps := deps.foldl (fun acc d => acc.insert d) prevExtra
  let modName := (← read).modMap.getD structName `Init
  modify fun s => {
    s with
    synthDefs := s.synthDefs.insert projName {
      name := projName
      module := modName
      levelParams := ind.levelParams
      ty := projTy
      val := projVal
      deps := deps.toArray
    }
    synthOrder := s.synthOrder.push projName
  }
  return projName

partial def lowerExpr (e : Expr) : LowerM Expr := do
  match e with
  | .mdata _ b => lowerExpr b
  | .lit (.natVal n) => encodeNatExpr n
  | .lit (.strVal s) =>
    let cap := (← read).strCap
    if s.utf8ByteSize > cap then
      throwError "string_lit:{s.utf8ByteSize}>{cap}"
    -- If strCap > 0 were ever used, reject because frozen 7-ctor Term has no strLit
    throwError "string_lit:unsupported"
  | .app f a => return .app (← lowerExpr f) (← lowerExpr a)
  | .lam n d b bi =>
    let d' ← lowerExpr d
    Meta.withLocalDecl n bi d fun fvar => do
      let b' ← lowerExpr (b.instantiate1 fvar)
      return .lam n d' (b'.abstract #[fvar]) bi
  | .forallE n d b bi =>
    let d' ← lowerExpr d
    Meta.withLocalDecl n bi d fun fvar => do
      let b' ← lowerExpr (b.instantiate1 fvar)
      return .forallE n d' (b'.abstract #[fvar]) bi
  | .letE n d v b nondep =>
    let d' ← lowerExpr d
    let v' ← lowerExpr v
    Meta.withLetDecl n d v (nondep := nondep) fun fvar => do
      let b' ← lowerExpr (b.instantiate1 fvar)
      return .letE n d' v' (b'.abstract #[fvar]) nondep
  | .proj structName idx structExpr =>
    let structTy ← Meta.whnfD (← Meta.inferType structExpr)
    let (fn, args) := structTy.getAppFnArgs
    if fn != structName then
      throwError "proj:head_mismatch:{structName}:{fn}"
    let lvls := structTy.getAppFn.constLevels!
    let env ← getEnv
    let some (.inductInfo ind) := env.find? structName
      | throwError "proj:non_inductive:{structName}"
    let projName ←
      if let some canonProj := findCanonicalProjFn? env structName idx then
        if canonProj != (← read).currentDecl then
          modify fun st => { st with extraDeps := st.extraDeps.insert canonProj }
          pure canonProj
        else
          ensureProjDef structName idx
      else
        ensureProjDef structName idx
    let structExpr' ← lowerExpr structExpr
    let params' ← args[:ind.numParams].toArray.mapM lowerExpr
    return mkAppN (mkConst projName lvls) (params' ++ #[structExpr'])
  | _ => return e
end

def buildEqOfHeqKfreeVal (uName : Name) (origTy : Expr) : MetaM Expr := do
  let u := Level.param uName
  let sortU := Expr.sort u
  Meta.forallBoundedTelescope origTy (some 4) fun xs _ => do
    let α := xs[0]!
    let a := xs[1]!
    let a' := xs[2]!
    let h := xs[3]!
    let eqPropTy := mkAppN (mkConst ``Eq [Level.succ u]) #[sortU, α, α]
    let rflAlpha := mkApp2 (mkConst ``rfl [Level.succ u]) sortU α
    let eqReflA := mkApp2 (mkConst ``Eq.refl [u]) α a
    let eqReflRfl := mkApp2 (mkConst ``Eq.refl [Level.zero]) eqPropTy rflAlpha
    let motiveHeq ← Meta.withLocalDecl `β .implicit sortU fun β => do
      Meta.withLocalDecl `b .default β fun b => do
        let hSub := mkAppN (mkConst ``HEq [u]) #[α, a, β, b]
        Meta.withLocalDecl `_h .default hSub fun _h => do
          let eqAB := mkAppN (mkConst ``Eq [Level.succ u]) #[sortU, α, β]
          Meta.withLocalDecl `e .default eqAB fun e => do
            let castA := mkAppN (mkConst ``cast [u]) #[α, β, e, a]
            let body := mkAppN (mkConst ``Eq [u]) #[β, castA, b]
            Meta.mkLambdaFVars #[β, b, _h] (← Meta.mkForallFVars #[e] body)
    let branch ← Meta.withLocalDecl `e .default eqPropTy fun e => do
      let motiveEq ← Meta.withLocalDecl `e' .default eqPropTy fun e' => do
        let eqRfl := mkAppN (mkConst ``Eq [Level.zero]) #[eqPropTy, rflAlpha, e']
        Meta.withLocalDecl `_he .default eqRfl fun _he => do
          let castA := mkAppN (mkConst ``cast [u]) #[α, α, e', a]
          let body := mkAppN (mkConst ``Eq [u]) #[α, castA, a]
          Meta.mkLambdaFVars #[e', _he] body
      let body := mkAppN (mkConst ``Eq.rec [Level.zero, Level.zero])
        #[eqPropTy, rflAlpha, motiveEq, eqReflA, e, eqReflRfl]
      Meta.mkLambdaFVars #[e] body
    let heqApp := mkAppN (mkConst ``HEq.rec [Level.zero, u])
      #[α, a, motiveHeq, branch, α, a', h, rflAlpha]
    Meta.mkLambdaFVars xs heqApp

-- Rewrite `have hNeu := fun p u hAllow => hCyclicNeutral p.1 p.2 u.1 u.2 hAllow`
-- into nested `Prod.rec` without structure eta.
partial def rewriteProdRecLet (e : Expr) : MetaM (Expr × Bool) := do
  match e with
  | .letE n d v b nondep =>
    let isTargetLet := match n with
      | .str _ "hNeu" => true
      | _ => n == `hNeu
    if isTargetLet then
      let (v', changed) ← Meta.lambdaTelescope v fun xs body => do
        if xs.size == 3 then
          let p := xs[0]!
          let u := xs[1]!
          let hAllow := xs[2]!
          let pTy ← Meta.whnfD (← Meta.inferType p)
          let uTy ← Meta.whnfD (← Meta.inferType u)
          let (pHead, pArgs) := pTy.getAppFnArgs
          let (uHead, uArgs) := uTy.getAppFnArgs
          if pHead == ``Prod && uHead == ``Prod && pArgs.size == 2 && uArgs.size == 2 then
            let pLvls := pTy.getAppFn.constLevels!
            let uLvls := uTy.getAppFn.constLevels!
            let x1Ty := pArgs[0]!
            let x2Ty := pArgs[1]!
            let u1Ty := uArgs[0]!
            let u2Ty := uArgs[1]!
            let fn := body.getAppFn
            let bArgs := body.getAppArgs
            let nArgs := bArgs.size
            if nArgs >= 5 then
              let prefixArgs := bArgs[:nArgs - 5].toArray
              let bodyTy ← Meta.inferType body
              let uhForall ← Meta.mkForallFVars #[u, hAllow] bodyTy
              let pMotive ← Meta.mkLambdaFVars #[p] uhForall
              let pBranch ← Meta.withLocalDeclD `x₁ x1Ty fun x1 =>
                Meta.withLocalDeclD `x₂ x2Ty fun x2 => do
                  let px := mkAppN (mkConst ``Prod.mk pLvls) #[x1Ty, x2Ty, x1, x2]
                  let hForall := (← Meta.mkForallFVars #[hAllow] bodyTy).replaceFVar p px
                  let uMotive ← Meta.mkLambdaFVars #[u] hForall
                  let uBranch ← Meta.withLocalDeclD `u₁ u1Ty fun u1 =>
                    Meta.withLocalDeclD `u₂ u2Ty fun u2 => do
                      let ux := mkAppN (mkConst ``Prod.mk uLvls) #[u1Ty, u2Ty, u1, u2]
                      let allowTy := (← Meta.inferType hAllow).replaceFVars #[p, u] #[px, ux]
                      Meta.withLocalDeclD `hAllow' allowTy fun hA' => do
                        let call := mkAppN fn (prefixArgs ++ #[x1, x2, u1, u2, hA'])
                        Meta.mkLambdaFVars #[u1, u2, hA'] call
                  let uRec := mkAppN (mkConst ``Prod.rec (Level.zero :: uLvls)) #[u1Ty, u2Ty, uMotive, uBranch]
                  Meta.mkLambdaFVars #[x1, x2] uRec
              let pRec := mkAppN (mkConst ``Prod.rec (Level.zero :: pLvls)) #[x1Ty, x2Ty, pMotive, pBranch]
              return (pRec, true)
        return (v, false)
      if changed then
        return (.letE n d v' b nondep, true)
    Meta.withLetDecl n d v (nondep := nondep) fun fv => do
      let (b', ch) ← rewriteProdRecLet (b.instantiate1 fv)
      if ch then
        return (.letE n d v (b'.abstract #[fv]) nondep, true)
      return (e, false)
  | .lam .. =>
    Meta.lambdaTelescope e fun xs body => do
      let (body', ch) ← rewriteProdRecLet body
      if ch then
        return (← Meta.mkLambdaFVars xs body', true)
      return (e, false)
  | _ => return (e, false)

def buildNatDirectRecTwin? (canonical : Name) : MetaM (Option (Expr × String)) := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let zero := mkConst ``Nat.zero
  let succ := mkConst ``Nat.succ
  let bTrue := mkConst ``Bool.true
  let bFalse := mkConst ``Bool.false
  let natRecType := mkConst ``Nat.rec [Level.succ Level.zero]
  let natRecProp := mkConst ``Nat.rec [Level.zero]
  if canonical == ``Nat.add then
    let val ← Meta.withLocalDeclD `a natTy fun a =>
      Meta.withLocalDeclD `b natTy fun b => do
        let motive ← Meta.withLocalDeclD `_ natTy fun n => Meta.mkLambdaFVars #[n] natTy
        let step ← Meta.withLocalDeclD `_ natTy fun n =>
          Meta.withLocalDeclD `ih natTy fun ih =>
            Meta.mkLambdaFVars #[n, ih] (mkApp succ ih)
        Meta.mkLambdaFVars #[a, b] (mkAppN natRecType #[motive, a, step, b])
    return some (val, "nat_add_direct_rec")
  else if canonical == ``Nat.mul then
    let val ← Meta.withLocalDeclD `a natTy fun a =>
      Meta.withLocalDeclD `b natTy fun b => do
        let motive ← Meta.withLocalDeclD `_ natTy fun n => Meta.mkLambdaFVars #[n] natTy
        let step ← Meta.withLocalDeclD `_ natTy fun n =>
          Meta.withLocalDeclD `ih natTy fun ih =>
            Meta.mkLambdaFVars #[n, ih] (mkApp2 (mkConst ``Nat.add) ih a)
        Meta.mkLambdaFVars #[a, b] (mkAppN natRecType #[motive, zero, step, b])
    return some (val, "nat_mul_direct_rec")
  else if canonical == ``Nat.pred then
    let val ← Meta.withLocalDeclD `n natTy fun n => do
      let motive ← Meta.withLocalDeclD `_ natTy fun k => Meta.mkLambdaFVars #[k] natTy
      let step ← Meta.withLocalDeclD `k natTy fun k =>
        Meta.withLocalDeclD `_ih natTy fun ih =>
          Meta.mkLambdaFVars #[k, ih] k
      Meta.mkLambdaFVars #[n] (mkAppN natRecType #[motive, zero, step, n])
    return some (val, "nat_pred_direct_rec")
  else if canonical == ``Nat.sub then
    let val ← Meta.withLocalDeclD `a natTy fun a =>
      Meta.withLocalDeclD `b natTy fun b => do
        let motive ← Meta.withLocalDeclD `_ natTy fun n => Meta.mkLambdaFVars #[n] natTy
        let step ← Meta.withLocalDeclD `_ natTy fun n =>
          Meta.withLocalDeclD `ih natTy fun ih =>
            Meta.mkLambdaFVars #[n, ih] (mkApp (mkConst ``Nat.pred) ih)
        Meta.mkLambdaFVars #[a, b] (mkAppN natRecType #[motive, a, step, b])
    return some (val, "nat_sub_direct_rec")
  else if canonical == ``Nat.ble then
    let natToBool := Expr.forallE `_ natTy boolTy .default
    let val ← Meta.withLocalDeclD `a natTy fun a => do
      let motiveA ← Meta.withLocalDeclD `_ natTy fun k => Meta.mkLambdaFVars #[k] natToBool
      let baseA ← Meta.withLocalDeclD `_ natTy fun b => Meta.mkLambdaFVars #[b] bTrue
      let stepA ← Meta.withLocalDeclD `_ natTy fun k =>
        Meta.withLocalDeclD `ih natToBool fun ih =>
          Meta.withLocalDeclD `b natTy fun b => do
            let motiveB ← Meta.withLocalDeclD `_ natTy fun j => Meta.mkLambdaFVars #[j] boolTy
            let stepB ← Meta.withLocalDeclD `b' natTy fun b' =>
              Meta.withLocalDeclD `_ihB boolTy fun ihB =>
                Meta.mkLambdaFVars #[b', ihB] (mkApp ih b')
            Meta.mkLambdaFVars #[k, ih, b] (mkAppN natRecType #[motiveB, bFalse, stepB, b])
      Meta.mkLambdaFVars #[a] (mkAppN natRecType #[motiveA, baseA, stepA, a])
    return some (val, "nat_ble_direct_rec")
  else if canonical == ``Nat.beq then
    let natToBool := Expr.forallE `_ natTy boolTy .default
    let val ← Meta.withLocalDeclD `a natTy fun a => do
      let motiveA ← Meta.withLocalDeclD `_ natTy fun k => Meta.mkLambdaFVars #[k] natToBool
      let baseA ← Meta.withLocalDeclD `b natTy fun b => do
        let motiveB ← Meta.withLocalDeclD `_ natTy fun j => Meta.mkLambdaFVars #[j] boolTy
        let stepB ← Meta.withLocalDeclD `_ natTy fun b' =>
          Meta.withLocalDeclD `_ihB boolTy fun ihB =>
            Meta.mkLambdaFVars #[b', ihB] bFalse
        Meta.mkLambdaFVars #[b] (mkAppN natRecType #[motiveB, bTrue, stepB, b])
      let stepA ← Meta.withLocalDeclD `_ natTy fun k =>
        Meta.withLocalDeclD `ih natToBool fun ih =>
          Meta.withLocalDeclD `b natTy fun b => do
            let motiveB ← Meta.withLocalDeclD `_ natTy fun j => Meta.mkLambdaFVars #[j] boolTy
            let stepB ← Meta.withLocalDeclD `b' natTy fun b' =>
              Meta.withLocalDeclD `_ihB boolTy fun ihB =>
                Meta.mkLambdaFVars #[b', ihB] (mkApp ih b')
            Meta.mkLambdaFVars #[k, ih, b] (mkAppN natRecType #[motiveB, bFalse, stepB, b])
      Meta.mkLambdaFVars #[a] (mkAppN natRecType #[motiveA, baseA, stepA, a])
    return some (val, "nat_beq_direct_rec")
  else if canonical == ``Nat.eq_of_beq_eq_true then
    let eqNat (a b : Expr) := mkAppN (mkConst ``Eq [Level.succ Level.zero]) #[natTy, a, b]
    let eqBool (a b : Expr) := mkAppN (mkConst ``Eq [Level.succ Level.zero]) #[boolTy, a, b]
    let beqApp (a b : Expr) := mkApp2 (mkConst ``Nat.beq) a b
    let reflNat (a : Expr) := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) natTy a
    let congrSucc (a b h : Expr) :=
      mkAppN (mkConst ``congrArg [Level.succ Level.zero, Level.succ Level.zero]) #[natTy, natTy, a, b, succ, h]
    let boolNoConf (P a b h : Expr) :=
      mkAppN (mkConst ``Bool.noConfusion [Level.zero]) #[P, a, b, h]
    let motiveA ← Meta.withLocalDeclD `a natTy fun a =>
      Meta.withLocalDeclD `b natTy fun b =>
        Meta.withLocalDeclD `h (eqBool (beqApp a b) bTrue) fun h => do
          let body ← Meta.mkForallFVars #[b, h] (eqNat a b)
          Meta.mkLambdaFVars #[a] body
    let baseA ← Meta.withLocalDeclD `b natTy fun b => do
      let motive0 ← Meta.withLocalDeclD `b' natTy fun b' =>
        Meta.withLocalDeclD `h (eqBool (beqApp zero b') bTrue) fun h => do
          let body ← Meta.mkForallFVars #[h] (eqNat zero b')
          Meta.mkLambdaFVars #[b'] body
      let zCase ← Meta.withLocalDeclD `h (eqBool (beqApp zero zero) bTrue) fun h =>
        Meta.mkLambdaFVars #[h] (reflNat zero)
      let sCase ← Meta.withLocalDeclD `b' natTy fun b' => do
        let ih0Ty ← Meta.withLocalDeclD `h (eqBool (beqApp zero b') bTrue) fun h =>
          Meta.mkForallFVars #[h] (eqNat zero b')
        Meta.withLocalDeclD `_ih ih0Ty fun ih =>
          Meta.withLocalDeclD `h (eqBool (beqApp zero (mkApp succ b')) bTrue) fun h =>
            Meta.mkLambdaFVars #[b', ih, h] (boolNoConf (eqNat zero (mkApp succ b')) bFalse bTrue h)
      Meta.mkLambdaFVars #[b] (mkAppN natRecProp #[motive0, zCase, sCase, b])
    let stepA ← Meta.withLocalDeclD `a natTy fun a => do
      let ihTy ← Meta.withLocalDeclD `b natTy fun b =>
        Meta.withLocalDeclD `h (eqBool (beqApp a b) bTrue) fun h =>
          Meta.mkForallFVars #[b, h] (eqNat a b)
      Meta.withLocalDeclD `ih ihTy fun ih =>
        Meta.withLocalDeclD `b natTy fun b => do
          let sa := mkApp succ a
          let motiveS ← Meta.withLocalDeclD `b' natTy fun b' =>
            Meta.withLocalDeclD `h (eqBool (beqApp sa b') bTrue) fun h => do
              let body ← Meta.mkForallFVars #[h] (eqNat sa b')
              Meta.mkLambdaFVars #[b'] body
          let zCase ← Meta.withLocalDeclD `h (eqBool (beqApp sa zero) bTrue) fun h =>
            Meta.mkLambdaFVars #[h] (boolNoConf (eqNat sa zero) bFalse bTrue h)
          let sCase ← Meta.withLocalDeclD `b' natTy fun b' => do
            let ihSTy ← Meta.withLocalDeclD `h (eqBool (beqApp sa b') bTrue) fun h =>
              Meta.mkForallFVars #[h] (eqNat sa b')
            Meta.withLocalDeclD `_ih2 ihSTy fun ih2 =>
              Meta.withLocalDeclD `h (eqBool (beqApp sa (mkApp succ b')) bTrue) fun h =>
                Meta.mkLambdaFVars #[b', ih2, h] (congrSucc a b' (mkApp2 ih b' h))
          Meta.mkLambdaFVars #[a, ih, b] (mkAppN natRecProp #[motiveS, zCase, sCase, b])
    let val ← Meta.withLocalDecl `a .implicit natTy fun a =>
      Meta.withLocalDecl `b .implicit natTy fun b =>
        Meta.withLocalDeclD `h (eqBool (beqApp a b) bTrue) fun h =>
          Meta.mkLambdaFVars #[a, b, h] (mkAppN natRecProp #[motiveA, baseA, stepA, a, b, h])
    return some (val, "nat_eq_of_beq_direct_rec")
  else
    return none

def isTransparentEqCombinator (c : Name) : Bool :=
  c == ``Eq.symm || c == ``congrArg || c == ``Eq.trans || c == ``heq_of_eq

partial def hasReflHead (e : Expr) : Bool :=
  match e with
  | .mdata _ b => hasReflHead b
  | .lam _ _ b _ => hasReflHead b
  | .letE _ _ _ b _ => hasReflHead b
  | _ =>
    let fn := e.getAppFn
    match fn with
    | .const n _ =>
      if n == ``Eq.refl || n == ``rfl || n == ``HEq.refl then true
      else if n == ``And.intro || n == ``Prod.mk || n == ``PProd.mk then
        e.getAppArgs.any hasReflHead
      else false
    | _ => false

def singleCtorStructInfo? (ty : Expr) :
    MetaM (Option (Name × InductiveVal × ConstructorVal × RecursorVal × List Level × Array Expr)) := do
  let tyW ← Meta.whnfD ty
  let (fn, args) := tyW.getAppFnArgs
  let env ← getEnv
  let some (.inductInfo ind) := env.find? fn | return none
  if ind.all.length != 1 || ind.isNested || ind.isRec || ind.ctors.length != 1 || ind.numIndices != 0 then
    return none
  if args.size != ind.numParams then
    return none
  let ctorName := ind.ctors.head!
  let some (.ctorInfo ctor) := env.find? ctorName | return none
  let recName := mkRecName fn
  let some (.recInfo recInfo) := env.find? recName | return none
  return some (fn, ind, ctor, recInfo, tyW.getAppFn.constLevels!, args)

partial def buildUnitEqProof? (expectedTy : Expr) : MetaM (Option Expr) := do
  let expW ← Meta.whnfD expectedTy
  match expW with
  | .forallE n d b bi =>
    Meta.withLocalDecl n bi d fun x => do
      let some inner ← buildUnitEqProof? (b.instantiate1 x) | return none
      return some (← Meta.mkLambdaFVars #[x] inner)
  | _ =>
    let (fn, args) := expW.getAppFnArgs
    if fn != ``Eq || args.size != 3 then
      return none
    let tyW ← Meta.whnfD args[0]!
    let (tyFn, _) := tyW.getAppFnArgs
    if tyFn != ``PUnit then
      return none
    let lvls := tyW.getAppFn.constLevels!
    if lvls.length != 1 then return none
    let uLvl := lvls.head!
    let lhs := args[1]!
    let rhs := args[2]!
    let puTy := mkConst ``PUnit [uLvl]
    let puVal := mkConst ``PUnit.unit [uLvl]
    let eqPU (a b : Expr) := mkAppN (mkConst ``Eq [uLvl]) #[puTy, a, b]
    let reflPU := mkApp2 (mkConst ``Eq.refl [uLvl]) puTy puVal
    let mRhs ← Meta.withLocalDeclD `y puTy fun y => Meta.mkLambdaFVars #[y] (eqPU puVal y)
    let inner := mkAppN (mkConst ``PUnit.rec [Level.zero, uLvl]) #[mRhs, reflPU, rhs]
    let mLhs ← Meta.withLocalDeclD `x puTy fun x => Meta.mkLambdaFVars #[x] (eqPU x rhs)
    return some (mkAppN (mkConst ``PUnit.rec [Level.zero, uLvl]) #[mLhs, inner, lhs])

partial def desugarStructEta (e : Expr) (expectedTy : Expr) : MetaM (Expr × Bool) := do
  -- Any proof whose expected type reduces to `∀ ..., Eq PUnit.{u} lhs rhs` can be
  -- replaced directly by the eta-free `PUnit.rec` proof without relying on Unit/PUnit eta.
  if let some proof ← buildUnitEqProof? expectedTy then
    return (proof, true)
  match e with
  | .mdata _ b => desugarStructEta b expectedTy
  | .lam n d b bi =>
    let expW ← Meta.whnfD expectedTy
    match expW with
    | .forallE _ _ eb _ =>
      let mut wrapped : Option Expr := none
      if eb.hasLooseBVar 0 then
        if let some (sName, ind, ctor, recInfo, sLvls, sParams) ← singleCtorStructInfo? d then
          let shouldWrap := (sName == ``Unit || sName == ``PUnit) || hasReflHead b
          if shouldWrap then
            wrapped ← Meta.withLocalDecl n bi d fun x => do
              let ebInst := eb.instantiate1 x
              let sortTy ← Meta.whnfD (← Meta.inferType ebInst)
              match sortTy with
              | .sort motiveLvl =>
                let largeElim := recInfo.levelParams.length == ind.levelParams.length + 1
                if largeElim || motiveLvl.isZero then
                  let motive ← Meta.mkLambdaFVars #[x] ebInst
                  let recLvls := if largeElim then motiveLvl :: sLvls else sLvls
                  let mut ctorCt := ctor.type.instantiateLevelParams ctor.levelParams sLvls
                  let mut okParams := true
                  for p in sParams do
                    match ctorCt with
                    | .forallE _ _ cb _ => ctorCt := cb.instantiate1 p
                    | _ => okParams := false
                  if okParams then
                    let rec buildMinor (i : Nat) (fvars : Array Expr) (ct : Expr) : MetaM (Option Expr) := do
                      if i == ctor.numFields then
                        let ctorApp := mkAppN (mkConst ctor.name sLvls) (sParams ++ fvars)
                        let (body', _) ← desugarStructEta (b.instantiate1 ctorApp) (eb.instantiate1 ctorApp)
                        return some (← Meta.mkLambdaFVars fvars body')
                      else
                        match ct with
                        | .forallE fn' fd' fb' bi' =>
                          Meta.withLocalDecl fn' bi' fd' fun fv =>
                            buildMinor (i + 1) (fvars.push fv) (fb'.instantiate1 fv)
                        | _ => return none
                    if let some minor ← buildMinor 0 #[] ctorCt then
                      let recApp := mkAppN (mkConst recInfo.name recLvls) (sParams ++ #[motive, minor, x])
                      return some (← Meta.mkLambdaFVars #[x] recApp)
                return none
              | _ => return none
      if let some w := wrapped then
        return (w, true)
      Meta.withLocalDecl n bi d fun x => do
        let (b', ch) ← desugarStructEta (b.instantiate1 x) (eb.instantiate1 x)
        if ch then
          return (.lam n d (b'.abstract #[x]) bi, true)
        return (e, false)
    | _ => return (e, false)
  | .letE n d v b nondep =>
    let (v', ch1) ← desugarStructEta v d
    Meta.withLetDecl n d v' (nondep := nondep) fun x => do
      let (b', ch2) ← desugarStructEta (b.instantiate1 x) expectedTy
      if ch1 || ch2 then
        return (.letE n d v' (b'.abstract #[x]) nondep, true)
      return (e, false)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut fnTy ← Meta.inferType fn
    let mut newArgs := args
    let mut anyCh := false
    for i in [:args.size] do
      let fnTyW ← Meta.whnfD fnTy
      match fnTyW with
      | .forallE _ argExpTy restTy _ =>
        let (ai', ch) ← desugarStructEta args[i]! argExpTy
        if ch then
          newArgs := newArgs.set! i ai'
          anyCh := true
        fnTy := restTy.instantiate1 args[i]!
      | _ => break
    if anyCh then
      return (mkAppN fn newArgs, true)
    return (e, false)
  | _ => return (e, false)

-- Safe O(|DAG|) memoized tree/DAG size, Prop-branch outlining, and scoped let-sharing CSE
-- to prevent exponential DAG-to-tree blowup and monolithic proof-term budget exhaustion.
structure CseStats where
  sizes : Std.HashMap Expr (Nat × Nat) := {} -- (dagSz, treeSz)
  inDeg : Std.HashMap Expr Nat := {}
  deriving Inhabited

partial def collectCseStats (e : Expr) : StateM CseStats (Nat × Nat) := do
  let st ← get
  if let some sz := st.sizes.get? e then
    if !e.hasLooseBVars then
      modify fun s => { s with inDeg := s.inDeg.insert e (s.inDeg.getD e 0 + 1) }
    return sz
  let (dSz, tSz) ←
    match e with
    | .mdata _ b => collectCseStats b
    | .app f a => do
      let (fd, ft) ← collectCseStats f
      let (ad, aTree) ← collectCseStats a
      pure (min 1000000 (1 + fd + ad), min 10000000 (1 + ft + aTree))
    | .lam _ d b _ => do
      let (dd, dt) ← collectCseStats d
      let (bd, bt) ← collectCseStats b
      pure (min 1000000 (1 + dd + bd), min 10000000 (1 + dt + bt))
    | .forallE _ d b _ => do
      let (dd, dt) ← collectCseStats d
      let (bd, bt) ← collectCseStats b
      pure (min 1000000 (1 + dd + bd), min 10000000 (1 + dt + bt))
    | .letE _ d v b _ => do
      let (dd, dt) ← collectCseStats d
      let (vd, vt) ← collectCseStats v
      let (bd, bt) ← collectCseStats b
      pure (min 1000000 (1 + dd + vd + bd), min 10000000 (1 + dt + vt + bt))
    | .proj _ _ b => do
      let (bd, bt) ← collectCseStats b
      pure (min 1000000 (1 + bd), min 10000000 (1 + bt))
    | _ => pure (1, 1)
  modify fun s => {
    sizes := s.sizes.insert e (dSz, tSz)
    inDeg := if !e.hasLooseBVars then s.inDeg.insert e (s.inDeg.getD e 0 + 1) else s.inDeg
  }
  return (dSz, tSz)

partial def replaceWithMap (repl : Std.HashMap Expr Expr) (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some r := repl.get? e then
    return r
  if let some cached := (← get).get? e then
    return cached
  let res ←
    match e with
    | .mdata md b => pure (.mdata md (← replaceWithMap repl b))
    | .app f a => pure (.app (← replaceWithMap repl f) (← replaceWithMap repl a))
    | .lam n d b bi => pure (.lam n (← replaceWithMap repl d) (← replaceWithMap repl b) bi)
    | .forallE n d b bi => pure (.forallE n (← replaceWithMap repl d) (← replaceWithMap repl b) bi)
    | .letE n d v b nondep => pure (.letE n (← replaceWithMap repl d) (← replaceWithMap repl v) (← replaceWithMap repl b) nondep)
    | .proj s i b => pure (.proj s i (← replaceWithMap repl b))
    | _ => pure e
  modify fun m => m.insert e res
  return res

def applyReplMap (repl : Std.HashMap Expr Expr) (e : Expr) : Expr :=
  (replaceWithMap repl e).run' {}

def cseScope (body : Expr) : LowerM Expr := do
  let ((_, totalTree), st) := (collectCseStats body).run {}
  if totalTree <= 800 then
    return body
  let mut cands : Array (Nat × Nat × Expr) := #[]
  for (sub, deg) in st.inDeg.toList do
    if deg >= 2 && !sub.hasLooseBVars && sub != body then
      let isCompound := match sub with
        | .app .. | .lam .. | .forallE .. => true
        | _ => false
      if isCompound then
        let (_, tSz) := st.sizes.getD sub (1, 1)
        if tSz >= 12 then
          cands := cands.push ((deg - 1) * tSz, tSz, sub)
  if cands.isEmpty then
    return body
  -- Pick top 200 by saved tree nodes, then sort ascending by tree size for topological let order.
  let top := (cands.qsort (fun a b => a.1 > b.1)).extract 0 200
  let ordered := top.qsort (fun a b => a.2.1 < b.2.1)
  let rec bindLoop (idx : Nat) (repl : Std.HashMap Expr Expr) (fvars : Array Expr) : LowerM Expr := do
    if idx >= ordered.size then
      let body' := applyReplMap repl body
      Meta.mkLetFVars fvars body'
    else
      let orig := ordered[idx]!.2.2
      let val' := applyReplMap repl orig
      let tyOpt : Option Expr ←
        try
          let ty ← Meta.inferType val'
          if ty.hasLooseBVars || ty.hasMVar then pure none else pure (some ty)
        catch _ =>
          pure none
      match tyOpt with
      | none => bindLoop (idx + 1) repl fvars
      | some ty =>
        let ty' ← lowerExpr (applyReplMap repl ty)
        Meta.withLetDecl (Name.mkSimple s!"_cse_{idx}") ty' val' fun fv =>
          bindLoop (idx + 1) (repl.insert orig fv) (fvars.push fv)
  bindLoop 0 {} #[]

partial def cseBranches (depth : Nat) (e : Expr) : LowerM Expr := do
  if depth == 0 then return e
  let (_, totalTree) := ((collectCseStats e).run {}).1
  if totalTree <= 800 then
    return e
  match e with
  | .mdata md b => return .mdata md (← cseBranches depth b)
  | .lam .. =>
    Meta.lambdaTelescope e fun xs body => do
      let body1 ← cseBranches (depth - 1) body
      let body2 ← cseScope body1
      Meta.mkLambdaFVars xs body2
  | .letE n d v b nondep =>
    let v' ← cseBranches (depth - 1) v
    Meta.withLetDecl n d v' (nondep := nondep) fun x => do
      let b' ← cseBranches (depth - 1) (b.instantiate1 x)
      return .letE n d v' (b'.abstract #[x]) nondep
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut newArgs := args
    let mut anyCh := false
    for i in [:args.size] do
      let ai := args[i]!
      let (_, aiTree) := ((collectCseStats ai).run {}).1
      if aiTree > 800 then
        let ai' ← cseBranches (depth - 1) ai
        newArgs := newArgs.set! i ai'
        anyCh := true
    let cur := if anyCh then mkAppN fn newArgs else e
    cseScope cur
  | _ => return e

partial def cseExpr (e : Expr) : LowerM Expr := do
  let (_, totalTree) := ((collectCseStats e).run {}).1
  if totalTree <= 800 then
    return e
  cseBranches 32 e

partial def collectFVarNamesLoop (e : Expr) : StateM (NameSet × Std.HashMap Expr Bool) Unit := do
  if !e.hasFVar then return
  let (_, seen) ← get
  if seen.contains e then return
  modify fun (fvs, s) => (fvs, s.insert e true)
  match e with
  | .fvar fv => modify fun (fvs, s) => (fvs.insert fv.name, s)
  | .mdata _ b => collectFVarNamesLoop b
  | .app f a => collectFVarNamesLoop f; collectFVarNamesLoop a
  | .lam _ d b _ => collectFVarNamesLoop d; collectFVarNamesLoop b
  | .forallE _ d b _ => collectFVarNamesLoop d; collectFVarNamesLoop b
  | .letE _ d v b _ => collectFVarNamesLoop d; collectFVarNamesLoop v; collectFVarNamesLoop b
  | .proj _ _ b => collectFVarNamesLoop b
  | _ => pure ()

def collectFVarNames (e : Expr) : NameSet :=
  ((collectFVarNamesLoop e).run ({}, {})).2.1

def nameSetsOverlap (a b : NameSet) : Bool :=
  a.foldl (fun acc n => acc || b.contains n) false

def exprHasSynthConst (synthDefs : Std.HashMap Name SynthDef) (e : Expr) : Bool :=
  e.foldConsts false fun n acc => acc || synthDefs.contains n

partial def outlinePropBranches (depth : Nat) (levelParams : List Name)
    (lamFVars : Array Expr) (letFVarNames : NameSet) (e : Expr) : LowerM Expr := do
  if depth == 0 then return e
  let (_, totalTree) := ((collectCseStats e).run {}).1
  if totalTree <= 4000 then
    return e
  match e with
  | .mdata md b => return .mdata md (← outlinePropBranches depth levelParams lamFVars letFVarNames b)
  | .lam .. =>
    Meta.lambdaTelescope e fun xs body => do
      let body' ← outlinePropBranches (depth - 1) levelParams (lamFVars ++ xs) letFVarNames body
      Meta.mkLambdaFVars xs body'
  | .letE n d v b nondep =>
    let v' ← outlinePropBranches (depth - 1) levelParams lamFVars letFVarNames v
    Meta.withLetDecl n d v' (nondep := nondep) fun x => do
      let b' ← outlinePropBranches (depth - 1) levelParams lamFVars (letFVarNames.insert x.fvarId!.name) (b.instantiate1 x)
      return .letE n d v' (b'.abstract #[x]) nondep
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut newArgs := args
    let mut anyCh := false
    for i in [:args.size] do
      let ai := args[i]!
      let (_, aiTree) := ((collectCseStats ai).run {}).1
      if aiTree > 1500 then
        let st ← get
        let mut outlined : Option Expr := none
        if !exprHasSynthConst st.synthDefs ai then
          let mut needed := collectFVarNames ai
          if !nameSetsOverlap needed letFVarNames then
            let mut okTypes := true
            for j in [:lamFVars.size] do
              let idx := lamFVars.size - 1 - j
              let fv := lamFVars[idx]!
              if needed.contains fv.fvarId!.name then
                let fvTy ← Meta.inferType fv
                let tyFvs := collectFVarNames fvTy
                if nameSetsOverlap tyFvs letFVarNames then
                  okTypes := false
                  break
                needed := tyFvs.foldl (fun acc n => acc.insert n) needed
            if okTypes then
              let usedFVars := lamFVars.filter fun fv => needed.contains fv.fvarId!.name
              let isPropRet ←
                try
                  let aiTy ← Meta.inferType ai
                  Meta.forallTelescope aiTy fun _ ret => Meta.isProp ret
                catch _ =>
                  pure false
              if isPropRet then
                let rawVal ← Meta.mkLambdaFVars usedFVars ai
                let rawTy ← Meta.inferType rawVal
                let outlinedVal ← outlinePropBranches (depth - 1) levelParams #[] {} rawVal
                let prevExtra := (← get).extraDeps
                modify fun s => { s with extraDeps := {} }
                let ty' ← lowerExpr rawTy
                let subExtra := (← get).extraDeps
                modify fun s => { s with extraDeps := prevExtra }
                let val' ← cseExpr outlinedVal
                let subIdx := (← get).nextSubIdx
                let helperName := (← read).currentDecl ++ Name.mkSimple s!"_sub_{subIdx}"
                modify fun s => { s with nextSubIdx := subIdx + 1 }
                let mut deps := val'.foldConsts (ty'.foldConsts ({} : NameSet) (fun n s => s.insert n)) (fun n s => s.insert n)
                deps := subExtra.foldl (fun acc d => acc.insert d) deps
                let modName := (← read).currentModule
                modify fun s => {
                  s with
                  synthDefs := s.synthDefs.insert helperName {
                    name := helperName
                    module := modName
                    kind := "thm"
                    transparent := false
                    levelParams := levelParams
                    ty := ty'
                    val := val'
                    deps := deps.toArray
                  }
                  synthOrder := s.synthOrder.push helperName
                }
                let lvls := levelParams.map Level.param
                outlined := some (mkAppN (mkConst helperName lvls) usedFVars)
        match outlined with
        | some callExpr =>
          newArgs := newArgs.set! i callExpr
          anyCh := true
        | none =>
          let ai' ← outlinePropBranches (depth - 1) levelParams lamFVars letFVarNames ai
          newArgs := newArgs.set! i ai'
          anyCh := true
    return if anyCh then mkAppN fn newArgs else e
  | _ => return e

def buildBcRightValEqKfreeVal (origTy : Expr) : MetaM (Option Expr) := do
  -- `bcRight_val_eq_of_eq` has 16 binders:
  -- F A D C H K E v w1 w2 hw eq1 eq2 val1 val2 heq
  Meta.forallBoundedTelescope origTy (some 16) fun xs bodyTy => do
    if xs.size != 16 then return none
    let env ← getEnv
    let bcRightName := `Becoming.OplaxHistory.BCRight
    let bcMkName := `Becoming.OplaxHistory.BCRight.mk
    if !env.contains bcRightName || !env.contains bcMkName then return none
    let F := xs[0]!; let A := xs[1]!; let D := xs[2]!; let C := xs[3]!
    let H := xs[4]!; let K := xs[5]!; let E := xs[6]!; let v := xs[7]!
    let w1 := xs[8]!; let w2 := xs[9]!; let hw := xs[10]!
    let eq1 := xs[11]!; let eq2 := xs[12]!; let val1 := xs[13]!; let val2 := xs[14]!; let heq := xs[15]!
    let wTy ← Meta.inferType w1
    let restTy ← Meta.mkForallFVars #[eq2, val2, heq] bodyTy
    let motive ← Meta.mkLambdaFVars #[w2, hw] restTy
    let rflW1 := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) wTy w1
    let branchTy := (restTy.replaceFVar w2 w1).replaceFVar hw rflW1
    let branch ← Meta.forallBoundedTelescope branchTy (some 3) fun ys _ => do
      let eq2' := ys[0]!; let val2' := ys[1]!; let heq' := ys[2]!
      let bcTy := mkAppN (mkConst bcRightName) #[F, A, D, C, H, K, E, v]
      let lhsMk := mkAppN (mkConst bcMkName) #[F, A, D, C, H, K, E, v, w1, eq1, val1]
      let rhsMk := mkAppN (mkConst bcMkName) #[F, A, D, C, H, K, E, v, w1, eq2', val2']
      let ew1 := mkApp E w1
      -- Eliminate `heq' : lhsMk = rhsMk` into `HEq val1 b.val` via `Eq.rec`, then `eq_of_heq`!
      let heqMotive ← Meta.withLocalDeclD `b bcTy fun b => do
        let eqB := mkAppN (mkConst ``Eq [Level.succ Level.zero]) #[bcTy, lhsMk, b]
        Meta.withLocalDeclD `_hb eqB fun hb => do
          let bw := Expr.proj bcRightName 0 b
          let bval := Expr.proj bcRightName 2 b
          let res := mkAppN (mkConst ``HEq [Level.succ Level.zero]) #[ew1, val1, mkApp E bw, bval]
          Meta.mkLambdaFVars #[b, hb] res
      let heqReflVal1 := mkApp2 (mkConst ``HEq.refl [Level.succ Level.zero]) ew1 val1
      let hValHeq := mkAppN (mkConst ``Eq.rec [Level.zero, Level.succ Level.zero])
        #[bcTy, lhsMk, heqMotive, heqReflVal1, rhsMk, heq']
      let eqProof := mkAppN (mkConst ``eq_of_heq [Level.succ Level.zero]) #[ew1, val1, val2', hValHeq]
      Meta.mkLambdaFVars ys eqProof
    let recApp := mkAppN (mkConst ``Eq.rec [Level.zero, Level.succ Level.zero])
      #[wTy, w1, motive, branch, w2, hw]
    let full := mkAppN recApp #[eq2, val2, heq]
    return some (← Meta.mkLambdaFVars xs full)

partial def normalizeLevel (l : Level) : Level :=
  match l with
  | .zero => .zero
  | .param n => .param n
  | .mvar id => .mvar id
  | .succ a => .succ (normalizeLevel a)
  | .max a b =>
    let a' := normalizeLevel a
    let b' := normalizeLevel b
    if a' == .zero then b'
    else if b' == .zero then a'
    else if a' == b' then a'
    else .max a' b'
  | .imax a b =>
    let a' := normalizeLevel a
    let b' := normalizeLevel b
    match b' with
    | .zero => .zero
    | .succ _ => normalizeLevel (.max a' b')
    | _ =>
      if a' == .zero || a' == .succ .zero then b'
      else if a' == b' then a'
      else .imax a' b'

def levelToJsonNorm (lparams : List Name) : Level → Json
  | .zero => Json.arr #[Json.str "zero"]
  | .succ l => Json.arr #[Json.str "succ", levelToJsonNorm lparams l]
  | .max a b => Json.arr #[Json.str "max", levelToJsonNorm lparams a, levelToJsonNorm lparams b]
  | .imax a b => Json.arr #[Json.str "imax", levelToJsonNorm lparams a, levelToJsonNorm lparams b]
  | .param n =>
    match lparams.idxOf? n with
    | some idx => Json.arr #[Json.str "param", Json.num idx]
    | none => Json.arr #[Json.str "bad_param", Json.str n.toString]
  | .mvar _ => Json.arr #[Json.str "mvar"]

def levelToJson (lparams : List Name) (l : Level) : Json :=
  levelToJsonNorm lparams (normalizeLevel l)

partial def exprToJson (env : Environment) (lparams : List Name) (e : Expr) : Json :=
  match e with
  | .sort l => Json.arr #[Json.str "sort", levelToJson lparams l]
  | .bvar i => Json.arr #[Json.str "var", Json.num i]
  | .const c lvls =>
    let lvls' :=
      match env.find? c with
      | some (.recInfo r) =>
        let indName := r.all.head!
        match env.find? indName with
        | some (.inductInfo ind) =>
          if r.levelParams.length == ind.levelParams.length + 1 && !lvls.isEmpty then
            lvls.tail! ++ [lvls.head!]
          else lvls
        | _ => lvls
      | _ => lvls
    Json.arr #[Json.str "const", Json.str c.toString, Json.arr (lvls'.toArray.map (levelToJson lparams))]
  | .forallE _ d b _ =>
    Json.arr #[Json.str "pi", exprToJson env lparams d, exprToJson env lparams b]
  | .lam _ d b _ =>
    Json.arr #[Json.str "lam", exprToJson env lparams d, exprToJson env lparams b]
  | .app f a =>
    Json.arr #[Json.str "app", exprToJson env lparams f, exprToJson env lparams a]
  | .letE _ d v b _ =>
    Json.arr #[Json.str "let", exprToJson env lparams d, exprToJson env lparams v, exprToJson env lparams b]
  | _ => Json.arr #[Json.str "err", Json.str (toString e)]

def classifyRejectBucket (msg : String) : String :=
  if msg.startsWith "string_lit" then "string_lit"
  else if msg.startsWith "proj" then "proj"
  else if msg.startsWith "nested_ind" || msg.startsWith "mutual_ind" then "nested_ind"
  else if msg.startsWith "propext" then "propext"
  else if msg.startsWith "Classical.choice" then "classical_choice"
  else if msg.startsWith "Quot" then "quot"
  else if msg.startsWith "sorryAx" then "sorry"
  else if msg.startsWith "unsafe" || msg.startsWith "implemented_by" || msg.startsWith "opaque" then "other"
  else "other"

def detectProvenance (env : Environment) (c : Name) (ci : ConstantInfo) : (String × Array String) := Id.run do
  let mut grades : Array String := #[]
  let tyConsts := ci.type.foldConsts ({} : NameSet) (fun n s => s.insert n)
  let allConsts := match ci with
    | .defnInfo v => v.value.foldConsts tyConsts (fun n s => s.insert n)
    | .thmInfo v => v.value.foldConsts tyConsts (fun n s => s.insert n)
    | _ => tyConsts
  if c == `Daoli.DSL.Reading || allConsts.contains `Daoli.DSL.Reading then
    grades := grades.push "reading"
  if c == `Daoli.DSL.Offer || allConsts.contains `Daoli.DSL.Offer then
    grades := grades.push "offer"
  if c == `Daoli.DSL.CheckedMonitor || allConsts.contains `Daoli.DSL.CheckedMonitor || allConsts.contains `Daoli.DSL.CheckedMonitor.atTime then
    grades := grades.push "empirical"
  let stratum :=
    if grades.contains "reading" then "U"
    else if grades.contains "offer" then "S3"
    else if grades.contains "empirical" then "S2"
    else "S1"
  let _ := env
  return (stratum, grades)

def checkProvenanceExtLoaded (env : Environment) : IO Bool := do
  let exts ← persistentEnvExtensionsRef.get
  let mut loaded := exts.any (fun e => e.name.toString.contains "Daoli.DSL" && e.name.toString.contains "provenance")
  if !loaded then
    for md in env.header.moduleData do
      if md.entries.any (fun (n, _) => n.toString.contains "provenance") then
        loaded := true
  return loaded

def canonConst (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo v) => v.induct
  | some (.recInfo v) => v.all.head!
  | _ => n

def emitSynthDeclJson (env : Environment) (sd : SynthDef) : Json :=
  let canonDeps := sd.deps.foldl (fun (acc : NameSet) d =>
    let dc := canonConst env d
    if dc == sd.name then acc else acc.insert dc) {}
  let baseFields : List (String × Json) := [
    ("name", Json.str sd.name.toString),
    ("kind", Json.str sd.kind),
    ("module", Json.str sd.module.toString),
    ("is_target", Json.bool false),
    ("declared_stratum", Json.str "S1"),
    ("provenance_grades", Json.arr #[]),
    ("axioms", Json.arr #[]),
    ("twin_applied", Json.null),
    ("ok", Json.bool true),
    ("reject_reason", Json.null),
    ("reject_bucket", Json.null),
    ("level_params", Json.num sd.levelParams.length),
    ("eff_params", Json.num 0),
    ("totality", Json.str "Total"),
    ("deps", Json.arr (canonDeps.toArray.map (Json.str ∘ Name.toString))),
    ("ty", exprToJson env sd.levelParams sd.ty),
    ("val", exprToJson env sd.levelParams sd.val)
  ]
  let fields :=
    if sd.kind == "def" then ("transparent", Json.bool sd.transparent) :: baseFields
    else baseFields
  Json.mkObj fields

def processDecl (env : Environment) (modMap : Std.HashMap Name Name) (ctx : LowerCtx)
    (targets : NameSet) (c : Name) : MetaM (Array Json × Option String) := do
  let canonical := canonConst env c
  let some ci := env.find? canonical
    | return (#[], some s!"missing_const:{canonical}")
  let mName := modMap.getD canonical `Init
  let (stratum, grades) := detectProvenance env canonical ci
  if ci.isUnsafe then
    return (#[Json.mkObj [
      ("name", Json.str canonical.toString), ("kind", Json.str "rejected"),
      ("module", Json.str mName.toString), ("is_target", Json.bool (targets.contains canonical)),
      ("declared_stratum", Json.str stratum), ("provenance_grades", Json.arr (grades.map Json.str)),
      ("ok", Json.bool false), ("reject_reason", Json.str s!"unsafe:{canonical}"), ("reject_bucket", Json.str "other")
    ]], some s!"unsafe:{canonical}")
  if (Compiler.getImplementedBy? env canonical).isSome then
    return (#[Json.mkObj [
      ("name", Json.str canonical.toString), ("kind", Json.str "rejected"),
      ("module", Json.str mName.toString), ("is_target", Json.bool (targets.contains canonical)),
      ("declared_stratum", Json.str stratum), ("provenance_grades", Json.arr (grades.map Json.str)),
      ("ok", Json.bool false), ("reject_reason", Json.str s!"implemented_by:{canonical}"), ("reject_bucket", Json.str "other")
    ]], some s!"implemented_by:{canonical}")

  let runLower {α} (act : LowerM α) : MetaM (Except String (α × LowerState)) := do
    try
      let (v, st) ← (act.run { ctx with currentDecl := canonical, currentModule := mName }).run ({} : LowerState)
      return .ok (v, st)
    catch e =>
      return .error (← e.toMessageData.toString)

  let emitReject (reason bucket : String) (axioms : Array String := #[]) : Json :=
    Json.mkObj [
      ("name", Json.str canonical.toString), ("kind", Json.str "rejected"),
      ("module", Json.str mName.toString), ("is_target", Json.bool (targets.contains canonical)),
      ("declared_stratum", Json.str stratum), ("provenance_grades", Json.arr (grades.map Json.str)),
      ("axioms", Json.arr (axioms.map Json.str)),
      ("ok", Json.bool false), ("reject_reason", Json.str reason), ("reject_bucket", Json.str bucket)
    ]

  -- Fast fail-closed axiom check via Lean's kernel axiom collector before walking large external cones.
  let axs ← Lean.collectAxioms canonical
  let axStrs := axs.map (·.toString)
  if !axs.isEmpty then
    let primary :=
      if axs.contains ``sorryAx then "sorryAx"
      else if axs.contains ``Classical.choice then "Classical.choice"
      else if axs.contains ``Quot.sound then "Quot.sound"
      else if axs.contains ``propext then "propext"
      else s!"axiom:{axs[0]!}"
    let bucket :=
      if primary == "sorryAx" then "sorry"
      else if primary == "Classical.choice" then "classical_choice"
      else if primary == "Quot.sound" then "quot"
      else if primary == "propext" then "propext"
      else "other"
    return (#[emitReject primary bucket axStrs], some primary)

  match ci with
  | .axiomInfo _ =>
    let msg :=
      if canonical == ``sorryAx then "sorryAx"
      else if canonical == ``propext then "propext"
      else if canonical == ``Classical.choice then "Classical.choice"
      else s!"axiom:{canonical}"
    return (#[emitReject msg (classifyRejectBucket msg) #[canonical.toString]], some msg)
  | .opaqueInfo _ =>
    return (#[emitReject s!"opaque:{canonical}" "other"], some s!"opaque:{canonical}")
  | .quotInfo _ =>
    return (#[emitReject s!"Quot:{canonical}" "quot" #[canonical.toString]], some s!"Quot:{canonical}")
  | .inductInfo ind =>
    if ind.all.length > 1 then
      return (#[emitReject s!"mutual_ind:{canonical}" "nested_ind"], some s!"mutual_ind:{canonical}")
    if ind.isNested then
      return (#[emitReject s!"nested_ind:{canonical}" "nested_ind"], some s!"nested_ind:{canonical}")
    let res ← runLower do
      let ty' ← lowerExpr ind.type
      let mut dset := ty'.foldConsts ({} : NameSet) (fun n s => s.insert n)
      let mut cArr : Array Json := #[]
      for cname in ind.ctors do
        let some (.ctorInfo cinfo) := env.find? cname | throwError "missing_ctor:{cname}"
        let cty' ← lowerExpr cinfo.type
        dset := cty'.foldConsts dset (fun n s => s.insert n)
        cArr := cArr.push (Json.mkObj [("name", Json.str cname.toString), ("ty", exprToJson env ind.levelParams cty')])
      pure (ty', cArr, dset)
    match res with
    | .error err => return (#[emitReject err (classifyRejectBucket err)], some err)
    | .ok ((ty', cArr, dset), lst) =>
      let mut allDeps := lst.extraDeps.foldl (fun acc d => acc.insert d) dset
      allDeps := allDeps.foldl (fun acc d =>
        let dc := canonConst env d
        if dc == canonical then acc else acc.insert dc) {}
      let mut out := #[]
      for sdName in lst.synthOrder do
        if let some sd := lst.synthDefs.get? sdName then
          out := out.push (emitSynthDeclJson env sd)
      let recName := mkRecName canonical
      out := out.push (Json.mkObj [
        ("name", Json.str canonical.toString),
        ("kind", Json.str "ind"),
        ("module", Json.str mName.toString),
        ("is_target", Json.bool (targets.contains canonical)),
        ("declared_stratum", Json.str stratum),
        ("provenance_grades", Json.arr (grades.map Json.str)),
        ("axioms", Json.arr #[]),
        ("twin_applied", Json.null),
        ("ok", Json.bool true),
        ("reject_reason", Json.null),
        ("reject_bucket", Json.null),
        ("level_params", Json.num ind.levelParams.length),
        ("eff_params", Json.num 0),
        ("num_params", Json.num ind.numParams),
        ("mutual_count", Json.num 1),
        ("rec_name", Json.str recName.toString),
        ("totality", Json.str "Total"),
        ("deps", Json.arr (allDeps.toArray.map (Json.str ∘ Name.toString))),
        ("ty", exprToJson env ind.levelParams ty'),
        ("ctors", Json.arr cArr)
      ])
      return (out, none)
  | .defnInfo v =>
    if v.safety != .safe then
      return (#[emitReject s!"unsafe:{canonical}" "other"], some s!"unsafe:{canonical}")
    let mut valExpr := v.value
    let mut twinTag : Option String := none
    if ctx.useTwins then
      if let some (twinVal, tag) ← buildNatDirectRecTwin? canonical then
        let twinTy ← Meta.inferType twinVal
        let defEqOk ← Meta.isDefEq twinTy v.type
        let resEq ← runLower do
          if !defEqOk then
            throwError s!"twin_statement_mismatch:{canonical}_defeq"
          let origTyL ← lowerExpr v.type
          let twinTyL ← lowerExpr twinTy
          if (exprToJson env v.levelParams origTyL).compress != (exprToJson env v.levelParams twinTyL).compress then
            throwError s!"twin_statement_mismatch:{canonical}"
          pure twinVal
        match resEq with
        | .ok (tv, _) =>
          valExpr := tv
          twinTag := some tag
        | .error err =>
          return (#[emitReject err "other"], some err)
      else
        let (rewritten, ch) ← desugarStructEta valExpr v.type
        if ch then
          let twinTy ← Meta.inferType rewritten
          let defEqOk ← Meta.isDefEq twinTy v.type
          if defEqOk then
            valExpr := rewritten
            twinTag := some "struct_eta_free"
    let ownProj? := if twinTag.isNone then findOwnProjTarget? env canonical v else none
    let res ← runLower do
      let ty' ← lowerExpr v.type
      let val' ←
        match ownProj? with
        | some (structName, idx) =>
          let (_, recVal) ← buildProjRecTerm structName idx v.levelParams
          pure recVal
        | none =>
          let valLow ← lowerExpr valExpr
          let valOut ← outlinePropBranches 24 v.levelParams #[] {} valLow
          cseExpr valOut
      pure (ty', val')
    match res with
    | .error err => return (#[emitReject err (classifyRejectBucket err)], some err)
    | .ok ((ty', val'), lst) =>
      let mut dset := val'.foldConsts (ty'.foldConsts ({} : NameSet) (fun n s => s.insert n)) (fun n s => s.insert n)
      dset := lst.extraDeps.foldl (fun acc d => acc.insert d) dset
      let mut canonDeps : NameSet := {}
      for d in dset do
        let dc := canonConst env d
        if dc != canonical then canonDeps := canonDeps.insert dc
      let mut out := #[]
      for sdName in lst.synthOrder do
        if let some sd := lst.synthDefs.get? sdName then
          out := out.push (emitSynthDeclJson env sd)
      out := out.push (Json.mkObj [
        ("name", Json.str canonical.toString),
        ("kind", Json.str "def"),
        ("module", Json.str mName.toString),
        ("is_target", Json.bool (targets.contains canonical)),
        ("declared_stratum", Json.str stratum),
        ("provenance_grades", Json.arr (grades.map Json.str)),
        ("axioms", Json.arr #[]),
        ("twin_applied", match twinTag with | some s => Json.str s | none => Json.null),
        ("ok", Json.bool true),
        ("reject_reason", Json.null),
        ("reject_bucket", Json.null),
        ("level_params", Json.num v.levelParams.length),
        ("eff_params", Json.num 0),
        ("transparent", Json.bool true),
        ("totality", Json.str "Total"),
        ("deps", Json.arr (canonDeps.toArray.map (Json.str ∘ Name.toString))),
        ("ty", exprToJson env v.levelParams ty'),
        ("val", exprToJson env v.levelParams val')
      ])
      return (out, none)
  | .thmInfo v =>
    let mut valExpr := v.value
    let mut twinTag : Option String := none
    let mut emitAsTransparentDef := false
    if ctx.useTwins then
      if canonical == ``eq_of_heq && v.levelParams.length == 1 then
        let u := Level.param v.levelParams.head!
        let sortU := Expr.sort u
        let expectedTy ← Meta.withLocalDecl `α .implicit sortU fun α =>
          Meta.withLocalDecl `a .implicit α fun a =>
            Meta.withLocalDecl `b .implicit α fun b => do
              let heqT := mkAppN (mkConst ``HEq [u]) #[α, a, α, b]
              Meta.withLocalDecl `h .default heqT fun h => do
                let eqT := mkAppN (mkConst ``Eq [u]) #[α, a, b]
                Meta.mkForallFVars #[α, a, b, h] eqT
        let kfreeVal ← buildEqOfHeqKfreeVal v.levelParams.head! v.type
        let kfreeTy ← Meta.inferType kfreeVal
        let defEqOk ← Meta.isDefEq kfreeTy expectedTy
        let resEq ← runLower do
          if !defEqOk then
            throwError "twin_statement_mismatch:eq_of_heq_defeq"
          let origTyL ← lowerExpr v.type
          let twinTyL ← lowerExpr expectedTy
          if (exprToJson env v.levelParams origTyL).compress != (exprToJson env v.levelParams twinTyL).compress then
            throwError "twin_statement_mismatch:eq_of_heq"
          pure kfreeVal
        match resEq with
        | .ok (kv, _) =>
          valExpr := kv
          twinTag := some "eq_of_heq_kfree"
          emitAsTransparentDef := true
        | .error err =>
          return (#[emitReject err "other"], some err)
      else if canonical == ``Nat.eq_of_beq_eq_true then
        if let some (twinVal, tag) ← buildNatDirectRecTwin? canonical then
          let twinTy ← Meta.inferType twinVal
          let defEqOk ← Meta.isDefEq twinTy v.type
          let resEq ← runLower do
            if !defEqOk then
              throwError "twin_statement_mismatch:Nat.eq_of_beq_eq_true_defeq"
            let origTyL ← lowerExpr v.type
            let twinTyL ← lowerExpr twinTy
            if (exprToJson env v.levelParams origTyL).compress != (exprToJson env v.levelParams twinTyL).compress then
              throwError "twin_statement_mismatch:Nat.eq_of_beq_eq_true"
            pure twinVal
          match resEq with
          | .ok (tv, _) =>
            valExpr := tv
            twinTag := some tag
            emitAsTransparentDef := true
          | .error err =>
            return (#[emitReject err "other"], some err)
      else if isTransparentEqCombinator canonical then
        emitAsTransparentDef := true
        twinTag := some "eq_combinator_transparent"
      else if canonical == `Becoming.OplaxHistory.bcRight_val_eq_of_eq then
        if let some kfreeVal ← buildBcRightValEqKfreeVal v.type then
          let twinTy ← Meta.inferType kfreeVal
          let defEqOk ← Meta.isDefEq twinTy v.type
          let resEq ← runLower do
            if !defEqOk then
              throwError "twin_statement_mismatch:bcRight_val_eq_of_eq_defeq"
            let origTyL ← lowerExpr v.type
            let twinTyL ← lowerExpr twinTy
            if (exprToJson env v.levelParams origTyL).compress != (exprToJson env v.levelParams twinTyL).compress then
              throwError "twin_statement_mismatch:bcRight_val_eq_of_eq"
            pure kfreeVal
          match resEq with
          | .ok (kv, _) =>
            valExpr := kv
            twinTag := some "bcRight_val_eq_kfree"
          | .error err =>
            return (#[emitReject err "other"], some err)
      else if canonical == `Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant ||
              canonical == `Becoming.Kernel.DissipativeOpen.cyclic_scale_pair_dissipative_invariant then
        let (rewritten, ch) ← rewriteProdRecLet v.value
        if ch then
          let twinTy ← Meta.inferType rewritten
          let resEq ← runLower do
            let origTyL ← lowerExpr v.type
            let twinTyL ← lowerExpr twinTy
            if (exprToJson env v.levelParams origTyL).compress != (exprToJson env v.levelParams twinTyL).compress then
              throwError s!"twin_statement_mismatch:{canonical}"
            pure rewritten
          match resEq with
          | .ok (rv, _) =>
            valExpr := rv
            twinTag := some "prod_eta_free"
          | .error err =>
            return (#[emitReject err "other"], some err)
      else
        let (rewritten, ch) ← desugarStructEta valExpr v.type
        if ch then
          let twinTy ← Meta.inferType rewritten
          let defEqOk ← Meta.isDefEq twinTy v.type
          if defEqOk then
            valExpr := rewritten
            twinTag := some "struct_eta_free"
    let res ← runLower do
      let ty' ← lowerExpr v.type
      let valLow ← lowerExpr valExpr
      let valOut ← outlinePropBranches 24 v.levelParams #[] {} valLow
      let val' ← cseExpr valOut
      pure (ty', val')
    match res with
    | .error err => return (#[emitReject err (classifyRejectBucket err)], some err)
    | .ok ((ty', val'), lst) =>
      let mut dset := val'.foldConsts (ty'.foldConsts ({} : NameSet) (fun n s => s.insert n)) (fun n s => s.insert n)
      dset := lst.extraDeps.foldl (fun acc d => acc.insert d) dset
      let mut canonDeps : NameSet := {}
      for d in dset do
        let dc := canonConst env d
        if dc != canonical then canonDeps := canonDeps.insert dc
      let mut out := #[]
      for sdName in lst.synthOrder do
        if let some sd := lst.synthDefs.get? sdName then
          out := out.push (emitSynthDeclJson env sd)
      let kindStr := if emitAsTransparentDef then "def" else "thm"
      let mut fields : List (String × Json) := [
        ("name", Json.str canonical.toString),
        ("kind", Json.str kindStr),
        ("module", Json.str mName.toString),
        ("is_target", Json.bool (targets.contains canonical)),
        ("declared_stratum", Json.str stratum),
        ("provenance_grades", Json.arr (grades.map Json.str)),
        ("axioms", Json.arr #[]),
        ("twin_applied", match twinTag with | some s => Json.str s | none => Json.null),
        ("ok", Json.bool true),
        ("reject_reason", Json.null),
        ("reject_bucket", Json.null),
        ("level_params", Json.num v.levelParams.length),
        ("eff_params", Json.num 0),
        ("totality", Json.str "Total"),
        ("deps", Json.arr (canonDeps.toArray.map (Json.str ∘ Name.toString))),
        ("ty", exprToJson env v.levelParams ty'),
        ("val", exprToJson env v.levelParams val')
      ]
      if emitAsTransparentDef then
        fields := ("transparent", Json.bool true) :: fields
      out := out.push (Json.mkObj fields)
      return (out, none)
  | _ =>
    return (#[emitReject s!"unsupported_kind:{canonical}" "other"], some s!"unsupported_kind:{canonical}")

structure CliOpts where
  modules : Array Name := #[]
  decls : Array Name := #[]
  outPath : Option String := none
  all0ax : Bool := false
  strCap : Nat := 0
  useTwins : Bool := true
  allowStd3 : Bool := false
  includeHelpers : Bool := false
  strictExit : Bool := false

def parseArgs (args : List String) : IO CliOpts := do
  let mut opts : CliOpts := {}
  let mut positional : Array String := #[]
  let mut rest := args
  while !rest.isEmpty do
    let a := rest.head!
    rest := rest.tail!
    if a == "--all-0ax" then
      opts := { opts with all0ax := true }
    else if a == "--no-twins" then
      opts := { opts with useTwins := false }
    else if a == "--allow-std3" then
      opts := { opts with allowStd3 := true }
    else if a == "--include-helpers" then
      opts := { opts with includeHelpers := true }
    else if a == "--strict-exit" then
      opts := { opts with strictExit := true }
    else if a == "--out" then
      let some p := rest.head? | throw (IO.userError "--out requires a path")
      rest := rest.tail!
      opts := { opts with outPath := some p }
    else if a == "--str-cap" then
      let some s := rest.head? | throw (IO.userError "--str-cap requires a number")
      rest := rest.tail!
      let some n := s.toNat? | throw (IO.userError s!"Invalid --str-cap {s}")
      opts := { opts with strCap := n }
    else if a == "--modules" then
      let some s := rest.head? | throw (IO.userError "--modules requires comma-separated names")
      rest := rest.tail!
      for part in s.splitOn "," do
        if !part.isEmpty then
          opts := { opts with modules := opts.modules.push part.toName }
    else
      positional := positional.push a
  if opts.all0ax && opts.modules.isEmpty then
    opts := { opts with modules := l0Modules }
  else if !positional.isEmpty then
    opts := { opts with modules := opts.modules.push positional[0]!.toName }
    for i in [1:positional.size] do
      opts := { opts with decls := opts.decls.push positional[i]!.toName }
  if opts.modules.isEmpty then
    throw (IO.userError "Usage: Dump.lean [--all-0ax] [--modules M1,M2] [--out FILE] [<Module> [<Decl>...]]")
  return opts

end LeanToDcert

def main (args : List String) : IO UInt32 := do
  let opts ← LeanToDcert.parseArgs args
  initSearchPath (← findSysroot)
  let imports := opts.modules.map fun m => { module := m : Import }
  let env ← importModules imports {} 0
  let provLoaded ← LeanToDcert.checkProvenanceExtLoaded env
  let modSet : NameSet := opts.modules.foldl (fun s m => s.insert m) {}
  let mut modMap : Std.HashMap Name Name := {}
  let mut seeds : Array Name := #[]
  for mIdx in [:env.header.moduleNames.size] do
    let mName := env.header.moduleNames[mIdx]!
    let modData := env.header.moduleData[mIdx]!
    for c in modData.constNames do
      modMap := modMap.insert c mName
      if opts.decls.isEmpty && modSet.contains mName then
        if let some ci := env.find? c then
          let isSeedKind := match ci with | .thmInfo _ | .defnInfo _ => true | _ => false
          if isSeedKind && (opts.includeHelpers || !LeanToDcert.isModuleHelperSeed env c ci) then
            seeds := seeds.push c
  if !opts.decls.isEmpty then
    seeds := opts.decls

  let targetSet : NameSet := seeds.foldl (fun s n => s.insert (LeanToDcert.canonConst env n)) {}
  let lowerCtx : LeanToDcert.LowerCtx := {
    strCap := opts.strCap
    useTwins := opts.useTwins
    allowStd3 := opts.allowStd3
    modMap := modMap
  }
  let coreCtx : Core.Context := { fileName := "Dump.lean", fileMap := default }
  let coreState : Core.State := { env := env }

  let mut visited : NameSet := {}
  let mut queue : List Name := seeds.toList
  let mut declMap : Std.HashMap String Json := {}
  let mut hadReject := false

  while !queue.isEmpty do
    let c := queue.head!
    queue := queue.tail!
    let canon := LeanToDcert.canonConst env c
    if visited.contains canon then continue
    visited := visited.insert canon
    if c != canon then visited := visited.insert c
    let ((items, errOpt), _) ← (LeanToDcert.processDecl env modMap lowerCtx targetSet canon).toIO coreCtx coreState
    if errOpt.isSome then
      hadReject := true
    for j in items do
      let some jName := (j.getObjValAs? String "name").toOption | continue
      if !declMap.contains jName then
        declMap := declMap.insert jName j
        if let .ok depsArr := j.getObjValAs? (Array String) "deps" then
          for dStr in depsArr do
            let dName := dStr.toName
            let dCanon := LeanToDcert.canonConst env dName
            if !visited.contains dCanon && !declMap.contains dCanon.toString then
              queue := dCanon :: queue

  let mut declsArr : Array Json := #[]
  for (_, j) in declMap.toList do
    declsArr := declsArr.push j
  let rootObj := Json.mkObj [
    ("schema_version", Json.str "lean-to-dcert-v1"),
    ("goal_source", Json.str "lean-exported"),
    ("provenance_ext_loaded", Json.bool provLoaded),
    ("modules", Json.arr (opts.modules.map (Json.str ∘ Name.toString))),
    ("targets", Json.arr (seeds.map (fun s => Json.str (LeanToDcert.canonConst env s).toString))),
    ("decls", Json.arr declsArr)
  ]
  let outStr := rootObj.compress
  match opts.outPath with
  | some p => IO.FS.writeFile p outStr
  | none => IO.println outStr
  if opts.strictExit && hadReject then
    return 1
  return 0
