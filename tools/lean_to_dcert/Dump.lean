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
  deriving Inhabited

structure LowerState where
  synthDefs : Std.HashMap Name SynthDef := {}
  synthOrder : Array Name := #[]
  extraDeps : NameSet := {}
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

mutual
partial def ensureProjDef (structName : Name) (idx : Nat) : LowerM Name := do
  let projName := structName ++ Name.mkSimple s!"_proj_{idx}"
  let st ← get
  if st.synthDefs.contains projName then
    return projName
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
  let lvls := ind.levelParams.map Level.param
  let recName := mkRecName structName
  let some (.recInfo recInfo) := env.find? recName
    | throwError "proj:missing_rec:{recName}"
  let (projTy, projVal) ← Meta.forallBoundedTelescope ind.type (some ind.numParams) fun pVars _ => do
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
    Meta.withLocalDecl n bi d' fun fvar => do
      let b' ← lowerExpr (b.instantiate1 fvar)
      return .lam n d' (b'.abstract #[fvar]) bi
  | .forallE n d b bi =>
    let d' ← lowerExpr d
    Meta.withLocalDecl n bi d' fun fvar => do
      let b' ← lowerExpr (b.instantiate1 fvar)
      return .forallE n d' (b'.abstract #[fvar]) bi
  | .letE n d v b nondep =>
    let d' ← lowerExpr d
    let v' ← lowerExpr v
    Meta.withLetDecl n d' v' (nondep := nondep) fun fvar => do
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
    let projName ← ensureProjDef structName idx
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

def levelToJson (lparams : List Name) : Level → Json
  | .zero => Json.arr #[Json.str "zero"]
  | .succ l => Json.arr #[Json.str "succ", levelToJson lparams l]
  | .max a b => Json.arr #[Json.str "max", levelToJson lparams a, levelToJson lparams b]
  | .imax a b => Json.arr #[Json.str "imax", levelToJson lparams a, levelToJson lparams b]
  | .param n =>
    match lparams.idxOf? n with
    | some idx => Json.arr #[Json.str "param", Json.num idx]
    | none => Json.arr #[Json.str "bad_param", Json.str n.toString]
  | .mvar _ => Json.arr #[Json.str "mvar"]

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
  Json.mkObj [
    ("name", Json.str sd.name.toString),
    ("kind", Json.str "def"),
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
    ("transparent", Json.bool true),
    ("totality", Json.str "Total"),
    ("deps", Json.arr (canonDeps.toArray.map (Json.str ∘ Name.toString))),
    ("ty", exprToJson env sd.levelParams sd.ty),
    ("val", exprToJson env sd.levelParams sd.val)
  ]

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
      let (v, st) ← (act.run ctx).run ({} : LowerState)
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
    let res ← runLower do
      let ty' ← lowerExpr v.type
      let val' ← lowerExpr v.value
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
        ("twin_applied", Json.null),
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
    let res ← runLower do
      let ty' ← lowerExpr v.type
      let val' ← lowerExpr valExpr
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
        ("kind", Json.str "thm"),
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
      ])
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
