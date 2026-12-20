import Lean

/-!
# Kernel-Backed Declaration & Binder Exporter (`Dao.Tools.PhiExport`)

CLI tool inspecting elaborated Lean 4 declarations directly from the Lean kernel
environment (`Environment`, `ConstantInfo`, `Expr`, `collectAxioms`,
`Meta.forallTelescope`, `isStructure`, `getStructureFieldsFlattened`) and emitting
deterministic JSON to stdout.

Usage (from `formal/`):
  ./lakew env lean --run Dao/Tools/PhiExport.lean --module <ModuleName> [--prefix <NsPrefix>] [--decl <Name>] [--pretty]
  ./lakew env lean --run Dao/Tools/PhiExport.lean --file <Path> [--prefix <NsPrefix>] [--decl <Name>] [--pretty]
-/

namespace Dao.Tools.PhiExport

open Lean

inductive InputSource where
  | module (modName : String)
  | file (path : System.FilePath)
  deriving Inhabited

structure CliConfig where
  source : InputSource
  nsPrefix : Option String := none
  declFilter : Option String := none
  pretty : Bool := false
  deriving Inhabited

structure DiagMessage where
  severity : String
  line : Nat := 0
  column : Nat := 0
  message : String
  deriving Inhabited

private def diagToJson (d : DiagMessage) : Json :=
  Json.mkObj [
    ("severity", Json.str d.severity),
    ("line", Json.num d.line),
    ("column", Json.num d.column),
    ("message", Json.str d.message)
  ]

private def parseCliArgs (args : List String) : Except String CliConfig := do
  let mut modOpt : Option String := none
  let mut fileOpt : Option System.FilePath := none
  let mut prefixOpt : Option String := none
  let mut declOpt : Option String := none
  let mut prettyFlag : Bool := false
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--module" :: v :: tl =>
      modOpt := some v
      rest := tl
    | "--file" :: v :: tl =>
      fileOpt := some ⟨v⟩
      rest := tl
    | "--prefix" :: v :: tl =>
      prefixOpt := some v
      rest := tl
    | "--decl" :: v :: tl =>
      declOpt := some v
      rest := tl
    | "--pretty" :: tl =>
      prettyFlag := true
      rest := tl
    | "--help" :: _ | "-h" :: _ =>
      throw "usage: PhiExport (--module <ModuleName> | --file <Path>) [--prefix <NsPrefix>] [--decl <Name>] [--pretty]"
    | flag :: _ =>
      throw s!"unknown or incomplete CLI argument: {flag}"
    | [] => break
  match modOpt, fileOpt with
  | some m, none =>
    if m.isEmpty then
      throw "--module requires a non-empty module name"
    return {
      source := .module m
      nsPrefix := prefixOpt
      declFilter := declOpt
      pretty := prettyFlag
    }
  | none, some p =>
    if p.toString.isEmpty then
      throw "--file requires a non-empty file path"
    return {
      source := .file p
      nsPrefix := prefixOpt
      declFilter := declOpt
      pretty := prettyFlag
    }
  | some _, some _ =>
    throw "specify exactly one of --module or --file, not both"
  | none, none =>
    throw "missing required --module <ModuleName> or --file <Path>"

private def nameFromDotString (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => if seg.isEmpty then acc else Name.str acc seg) .anonymous

private def declBelongsToModule (env : Environment) (targetMod : Name) (declName : Name) : Bool :=
  let modName : Name :=
    match env.getModuleIdxFor? declName with
    | some idx => env.header.moduleNames[idx.toNat]!
    | none => env.mainModule
  modName == targetMod

private def matchesPrefix (pfx : String) (declName : Name) : Bool :=
  let s := declName.toString
  if pfx.endsWith "." then
    s.startsWith pfx
  else
    s == pfx || s.startsWith (pfx ++ ".")

private def declKindString (env : Environment) (declName : Name) : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => if isStructure env declName then "structure" else "inductive"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

private def binderInfoString : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- Checks whether `e` contains a `forallE` (arrow/pi) after unfolding reducible/`abbrev` definitions. -/
private partial def exprHasForallEMeta (e : Expr) (seen : Std.HashSet Expr := {}) : MetaM Bool := do
  if seen.contains e then
    return false
  let seen := seen.insert e
  match e with
  | .forallE _ _ _ _ => return true
  | _ =>
    let eRed ←
      if !e.hasLooseBVars then
        Meta.withTransparency .reducible (Meta.whnf e)
      else
        pure e
    if eRed != e && seen.contains eRed then
      return false
    let seen := seen.insert eRed
    match eRed with
    | .forallE _ _ _ _ => return true
    | .app f a =>
      if (← exprHasForallEMeta f seen) then
        return true
      exprHasForallEMeta a seen
    | .lam n dom body bi =>
      if (← exprHasForallEMeta dom seen) then
        return true
      Meta.withLocalDecl n bi dom fun fv =>
        exprHasForallEMeta (body.instantiate1 fv) seen
    | .letE n ty val body _ =>
      if (← exprHasForallEMeta ty seen) then
        return true
      if (← exprHasForallEMeta val seen) then
        return true
      Meta.withLetDecl n ty val fun fv =>
        exprHasForallEMeta (body.instantiate1 fv) seen
    | .mdata _ b => exprHasForallEMeta b seen
    | .proj _ _ s => exprHasForallEMeta s seen
    | _ => return false

private def isAuxEqLemmaName (n : Name) : Bool :=
  match n with
  | .str _ s => s == "eq_def" || s == "eq_unfold" || s.startsWith "eq_"
  | _ => false

private def isRecHelperSuffixName (n : Name) : Bool :=
  match n with
  | .str _ s => s == "_f" || s == "_unary" || s == "_mutual"
  | _ => false

private def isWellFoundedFixConst (c : Name) : Bool :=
  c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || c == ``WellFounded.fixF

private partial def isRecursiveWalk (env : Environment) (targetMod : Name) (rootDecl : Name)
    (curName : Name) (e : Expr) (visited : NameSet) : (Bool × NameSet) :=
  let consts := e.foldConsts (#[] : Array Name) (fun n acc => acc.push n)
  consts.foldl (init := (false, visited)) fun (found, vis) c =>
    if found then
      (true, vis)
    else if c == rootDecl || c == curName || c == curName ++ `_f || c == curName ++ `_unary ||
        isRecHelperSuffixName c || isWellFoundedFixConst c then
      (true, vis)
    else
      match env.find? c with
      | some (.recInfo rv) =>
        match env.find? rv.getMajorInduct with
        | some (.inductInfo iv) => if iv.isRec then (true, vis) else (false, vis)
        | _ => (true, vis)
      | some auxInfo =>
        if !vis.contains c && declBelongsToModule env targetMod c then
          let isScopedAux :=
            rootDecl.isPrefixOf c && !(auxInfo matches .thmInfo _) && !isAuxEqLemmaName c
          let isMutualAux := isRecHelperSuffixName c
          if isScopedAux || isMutualAux then
            let visNext := vis.insert c
            let (foundT, visT) := isRecursiveWalk env targetMod rootDecl c auxInfo.type visNext
            if foundT then
              (true, visT)
            else
              match auxInfo.value? (allowOpaque := true) with
              | some auxVal => isRecursiveWalk env targetMod rootDecl c auxVal visT
              | none => (false, visT)
          else
            (false, vis)
        else
          (false, vis)
      | none => (false, vis)

private def isRecursiveDecl (env : Environment) (targetMod : Name) (declName : Name)
    (cinfo : ConstantInfo) : Bool :=
  match cinfo with
  | .inductInfo iv => iv.isRec
  | .recInfo _ => true
  | .opaqueInfo _ => (env.find? (declName ++ `_unsafe_rec)).isSome
  | _ =>
    let visited0 : NameSet := ({} : NameSet).insert declName
    let (foundType, visited1) := isRecursiveWalk env targetMod declName declName cinfo.type visited0
    if foundType then
      true
    else
      match cinfo.value? (allowOpaque := true) with
      | some val => (isRecursiveWalk env targetMod declName declName val visited1).1
      | none => false

private partial def unwrapLet (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ val b _ => unwrapLet (b.instantiate1 val)
  | e' => e'

private partial def classifyTypeHead (body : Expr) : MetaM String := do
  let bodyU := unwrapLet body
  Meta.forallTelescope bodyU fun _ inner => do
    let e := unwrapLet inner
    let fn := e.getAppFn.consumeMData
    match fn with
    | .const fnName _ =>
      if fnName == ``And then return "And"
      if fnName == ``Eq then return "Eq"
      if fnName == ``Or then return "Or"
      if fnName == ``Exists then return "Exists"
      if fnName == ``Not then return "Not"
      if fnName == ``Iff then return "Iff"
      let isP ← Meta.isProp e
      if isP then
        return s!"PropConst:{fnName}"
      else
        return fnName.toString
    | .sort lvl =>
      if lvl.isZero then return "Prop" else return "Type"
    | .fvar _ => return "FVar"
    | .bvar _ => return "BVar"
    | .proj tName _ _ => return s!"Proj:{tName}"
    | .lam _ _ _ _ => return "Lambda"
    | _ => return "Other"

/-- Reduces beta, zeta (`let`/`have`), kernel `.proj`, and projection functions (`And.left`, `Prod.fst`, etc.). -/
private partial def reduceExprDeep (e : Expr) : MetaM Expr := do
  let e1 ← Core.betaReduce e
  let e2 ← Meta.zetaReduce e1
  Meta.transform e2
    (post := fun sub => do
      let sub := sub.consumeMData
      let fn := sub.getAppFn
      if let .const fnName _ := fn then
        if let some pinfo ← Lean.getProjectionFnInfo? fnName then
          let args := sub.getAppArgs
          if args.size > pinfo.numParams then
            let env ← getEnv
            if let some (.ctorInfo ci) := env.find? pinfo.ctorName then
              let targetWhnf ← Meta.whnfCore args[pinfo.numParams]!
              let projExpr := Expr.proj ci.induct pinfo.i targetWhnf
              if let some reduced ← Meta.reduceProj? projExpr then
                let restArgs := args.extract (pinfo.numParams + 1) args.size
                return .done (← reduceExprDeep (mkAppN reduced restArgs))
      if let .proj tName idx target := sub then
        let targetWhnf ← Meta.whnfCore target
        let projExpr := Expr.proj tName idx targetWhnf
        if let some reduced ← Meta.reduceProj? projExpr then
          return .done (← reduceExprDeep reduced)
      if sub.isHeadBetaTarget then
        return .done (← reduceExprDeep (← Core.betaReduce sub))
      if sub.isLet then
        return .done (← reduceExprDeep (← Meta.zetaReduce sub))
      return .done sub)

private inductive ConclTree where
  | leaf (expr : Expr)
  | andNode (lhs rhs : ConclTree)
  deriving Inhabited

private partial def buildConclTree (e : Expr) : ConclTree :=
  let e := unwrapLet e
  match e with
  | .app (.app (.const ``And _) lhs) rhs =>
    .andNode (buildConclTree lhs) (buildConclTree rhs)
  | _ => .leaf e

private partial def splitTreeWithProof (t : ConclTree) (pOpt : Option Expr) :
    List (Expr × Option Expr) :=
  match t with
  | .leaf e => [(e, pOpt)]
  | .andNode lhs rhs =>
    match pOpt with
    | some p =>
      let p' := p.consumeMData
      if p'.isAppOfArity ``And.intro 4 then
        let proofLeft := p'.appFn!.appArg!
        let proofRight := p'.appArg!
        splitTreeWithProof lhs (some proofLeft) ++ splitTreeWithProof rhs (some proofRight)
      else
        splitTreeWithProof lhs none ++ splitTreeWithProof rhs none
    | none =>
      splitTreeWithProof lhs none ++ splitTreeWithProof rhs none

private def ppExprSingleLine (e : Expr) : MetaM String := do
  let fmt ← Meta.ppExpr e
  return (fmt.pretty (width := 10000)).replace "\n" " "

private def collectSortedAxioms (declName : Name) : CoreM (Array String) := do
  let axs ← Lean.collectAxioms declName
  let strs := (axs.map (·.toString)).qsort (· < ·)
  let mut uniq : Array String := #[]
  for s in strs do
    if uniq.isEmpty || uniq[uniq.size - 1]! != s then
      uniq := uniq.push s
  return uniq

private def computeReducedValue (cinfo : ConstantInfo) (fvars : Array Expr) : MetaM (Option Expr) := do
  match cinfo.value? (allowOpaque := true) with
  | none => return none
  | some val =>
    let appVal := mkAppN val fvars
    return some (← reduceExprDeep appVal)

private def computeStructureFieldTypes (env : Environment) (declName : Name)
    (structFields : Array Name) : MetaM (Array Json) := do
  let mut out : Array Json := #[]
  for fieldName in structFields do
    let owner := (Lean.findField? env declName fieldName).getD declName
    let some projFn := getProjFnForField? env owner fieldName
      | throwError s!"missing projection function for structure field {fieldName} on {declName}"
    let some projCInfo := env.find? projFn
      | throwError s!"missing projection constant {projFn} on {declName}"
    let numParams ← match (← getProjectionFnInfo? projFn) with
      | some pinfo => pure pinfo.numParams
      | none =>
        match env.find? owner with
        | some (.inductInfo iv) => pure iv.numParams
        | _ => throwError s!"missing projection info for {projFn}"
    let tyStr ← Meta.forallBoundedTelescope projCInfo.type (some (numParams + 1)) fun _ fieldTy => do
      let fieldTyZ ← Meta.zetaReduce fieldTy
      ppExprSingleLine fieldTyZ
    out := out.push <| Json.mkObj [
      ("name", Json.str fieldName.toString),
      ("typePretty", Json.str tyStr)
    ]
  return out

private def collectMatchedBinders (binderMeta : Array (Nat × String × String × FVarId))
    (fvarSet : FVarIdSet) : (Array Json × Array Json × Array Json) := Id.run do
  let mut fvarIds : Array Json := #[]
  let mut names : Array Json := #[]
  let mut indices : Array Json := #[]
  for (i, fidStr, uNameStr, fid) in binderMeta do
    if fvarSet.contains fid then
      fvarIds := fvarIds.push (Json.str fidStr)
      names := names.push (Json.str uNameStr)
      indices := indices.push (Json.num i)
  return (fvarIds, names, indices)

private def inspectDeclaration (env : Environment) (targetMod : Name) (declName : Name)
    (cinfo : ConstantInfo) : CoreM (Bool × Array String × Json) := do
  let kindStr := declKindString env declName cinfo
  let isRec := isRecursiveDecl env targetMod declName cinfo
  let rawStructFields : Array Name :=
    if isStructure env declName then
      getStructureFieldsFlattened env declName
    else
      #[]
  let structFields := rawStructFields.map (·.toString)
  try
    let axioms ← collectSortedAxioms declName
    let (typeHead, conclPretty, bindersJson, conclUsedFVars, valUsedFVars, bodyUsedBinders,
        proofBranchesResolved, branchUsedBinders, structFieldTypes) ←
      Meta.MetaM.run' do
        let sfTypes ←
          if isStructure env declName then
            computeStructureFieldTypes env declName rawStructFields
          else
            pure #[]
        Meta.forallTelescope cinfo.type fun fvars body => do
          let bodyZeta ← reduceExprDeep body
          let tHead ← classifyTypeHead bodyZeta
          let conclPrettyStr ← ppExprSingleLine bodyZeta
          let conclFVarSet := (Lean.collectFVars {} bodyZeta).fvarSet
          let valRedOpt ← computeReducedValue cinfo fvars
          let valFVarSet := match valRedOpt with
            | some r => (Lean.collectFVars {} r).fvarSet
            | none => {}
          let mut bindersArr : Array Json := #[]
          let mut conclUsedArr : Array Json := #[]
          let mut valUsedArr : Array Json := #[]
          let mut bodyUsedArr : Array Json := #[]
          let mut binderMeta : Array (Nat × String × String × FVarId) := #[]
          for i in [0 : fvars.size] do
            let fv := fvars[i]!
            let fid := fv.fvarId!
            let ld ← fid.getDecl
            let fidStr := fid.name.toString
            let uNameStr := ld.userName.toString
            let biStr := binderInfoString ld.binderInfo
            let isInst := ld.binderInfo == .instImplicit
            let isHO ← exprHasForallEMeta ld.type
            let ppStr ← ppExprSingleLine ld.type
            bindersArr := bindersArr.push <| Json.mkObj [
              ("index", Json.num i),
              ("fvarId", Json.str fidStr),
              ("name", Json.str uNameStr),
              ("binderInfo", Json.str biStr),
              ("isInstImplicit", Json.bool isInst),
              ("isHigherOrderArrow", Json.bool isHO),
              ("typePretty", Json.str ppStr)
            ]
            binderMeta := binderMeta.push (i, fidStr, uNameStr, fid)
            if conclFVarSet.contains fid then
              conclUsedArr := conclUsedArr.push (Json.str fidStr)
              bodyUsedArr := bodyUsedArr.push <| Json.mkObj [
                ("index", Json.num i),
                ("fvarId", Json.str fidStr),
                ("name", Json.str uNameStr)
              ]
            if valFVarSet.contains fid then
              valUsedArr := valUsedArr.push (Json.str fidStr)
          let mut branchArr : Array Json := #[]
          let mut allBranchesResolved := false
          if tHead == "And" then
            let tree := buildConclTree bodyZeta
            let pairs := splitTreeWithProof tree valRedOpt
            allBranchesResolved := !pairs.isEmpty && pairs.all (fun (_, pOpt) => pOpt.isSome)
            let mut branchIndex : Nat := 0
            for (br, pOpt) in pairs do
              let brHead ← classifyTypeHead br
              let brConclSet := (Lean.collectFVars {} br).fvarSet
              let (conclIds, conclNames, conclIdxs) := collectMatchedBinders binderMeta brConclSet
              let brProofSet := match pOpt with
                | some p => (Lean.collectFVars {} p).fvarSet
                | none => {}
              let (proofIds, proofNames, proofIdxs) := collectMatchedBinders binderMeta brProofSet
              branchArr := branchArr.push <| Json.mkObj [
                ("branchIndex", Json.num branchIndex),
                ("typeHead", Json.str brHead),
                ("proofBranchesResolved", Json.bool pOpt.isSome),
                ("conclusionFVarIds", Json.arr conclIds),
                ("conclusionNames", Json.arr conclNames),
                ("conclusionIndices", Json.arr conclIdxs),
                ("proofFVarIds", Json.arr proofIds),
                ("proofNames", Json.arr proofNames),
                ("proofIndices", Json.arr proofIdxs),
                ("fvarIds", Json.arr conclIds),
                ("names", Json.arr conclNames),
                ("indices", Json.arr conclIdxs)
              ]
              branchIndex := branchIndex + 1
          return (tHead, conclPrettyStr, bindersArr, conclUsedArr, valUsedArr, bodyUsedArr,
            allBranchesResolved, branchArr, sfTypes)
    let j := Json.mkObj [
      ("elaborated", Json.bool true),
      ("inspectionErrors", Json.arr #[]),
      ("declName", Json.str declName.toString),
      ("declKind", Json.str kindStr),
      ("axioms", Json.arr (axioms.map Json.str)),
      ("typeHead", Json.str typeHead),
      ("conclusionPretty", Json.str conclPretty),
      ("isRecursive", Json.bool isRec),
      ("binders", Json.arr bindersJson),
      ("conclusionUsedFVars", Json.arr conclUsedFVars),
      ("valueUsedFVars", Json.arr valUsedFVars),
      ("bodyUsedBinders", Json.arr bodyUsedBinders),
      ("proofBranchesResolved", Json.bool proofBranchesResolved),
      ("branchUsedBinders", Json.arr branchUsedBinders),
      ("structureFields", Json.arr (structFields.map Json.str)),
      ("structureFieldTypes", Json.arr structFieldTypes)
    ]
    return (true, #[], j)
  catch e =>
    let msg ← e.toMessageData.toString
    let errMsg := s!"inspection error on {declName}: {msg}"
    let j := Json.mkObj [
      ("elaborated", Json.bool false),
      ("inspectionErrors", Json.arr #[Json.str errMsg]),
      ("declName", Json.str declName.toString),
      ("declKind", Json.str kindStr),
      ("axioms", Json.arr #[]),
      ("typeHead", Json.str "InspectionError"),
      ("conclusionPretty", Json.str ""),
      ("isRecursive", Json.bool isRec),
      ("binders", Json.arr #[]),
      ("conclusionUsedFVars", Json.arr #[]),
      ("valueUsedFVars", Json.arr #[]),
      ("bodyUsedBinders", Json.arr #[]),
      ("proofBranchesResolved", Json.bool false),
      ("branchUsedBinders", Json.arr #[]),
      ("structureFields", Json.arr (structFields.map Json.str)),
      ("structureFieldTypes", Json.arr #[])
    ]
    return (false, #[errMsg], j)

private def collectTargetDecls (env : Environment) (targetMod : Name) (cfg : CliConfig) :
    Array (Name × ConstantInfo) := Id.run do
  let mut matched : Array (Name × ConstantInfo) := #[]
  for (declName, cinfo) in env.constants do
    if declBelongsToModule env targetMod declName && !declName.isInternalDetail then
      let keepPrefix := match cfg.nsPrefix with
        | some pfx => matchesPrefix pfx declName
        | none => true
      let keepDecl := match cfg.declFilter with
        | some d => declName.toString == d
        | none => true
      if keepPrefix && keepDecl then
        matched := matched.push (declName, cinfo)
  return matched.qsort (fun a b => a.1.toString < b.1.toString)

private def exportFromEnv (env : Environment) (targetMod : Name) (cfg : CliConfig) :
    IO (Bool × Array DiagMessage × Array Json) := do
  let decls := collectTargetDecls env targetMod cfg
  let ctx : Core.Context := { fileName := "<PhiExport>", fileMap := default }
  let st : Core.State := { env := env }
  let ((allOk, errMsgs, items), _) ← Core.CoreM.toIO (ctx := ctx) (s := st) do
    let mut okAcc := true
    let mut diags : Array DiagMessage := #[]
    let mut outItems : Array Json := #[]
    for (declName, cinfo) in decls do
      let (okDecl, errsDecl, declJson) ← inspectDeclaration env targetMod declName cinfo
      if !okDecl then
        okAcc := false
        for em in errsDecl do
          diags := diags.push { severity := "error", message := em }
      outItems := outItems.push declJson
    return (okAcc, diags, outItems)
  return (allOk, errMsgs, items)

private def parseLeanJsonDiagnostics (stdout : String) (stderr : String) :
    (Array DiagMessage × Array DiagMessage) := Id.run do
  let mut errs : Array DiagMessage := #[]
  let mut warns : Array DiagMessage := #[]
  for rawLine in stdout.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if !line.isEmpty then
      match Json.parse line with
      | .ok j =>
        let sev := match j.getObjValAs? String "severity" with | .ok s => s | .error _ => "error"
        let msg := match j.getObjValAs? String "data" with | .ok s => s | .error _ => line
        let (ln, col) := match j.getObjVal? "pos" with
          | .ok posJ =>
            let l := match posJ.getObjValAs? Nat "line" with | .ok n => n | .error _ => 0
            let c := match posJ.getObjValAs? Nat "column" with | .ok n => n | .error _ => 0
            (l, c)
          | .error _ => (0, 0)
        let diag : DiagMessage := { severity := sev, line := ln, column := col, message := msg }
        if sev == "error" then
          errs := errs.push diag
        else if sev == "warning" then
          warns := warns.push diag
      | .error _ =>
        errs := errs.push { severity := "error", message := line }
  let errTrim := stderr.trimAscii.toString
  if !errTrim.isEmpty then
    errs := errs.push { severity := "error", message := errTrim }
  return (errs, warns)

private def formatOutput (j : Json) (pretty : Bool) : String :=
  if pretty then j.pretty 2 else j.compress

private def errorResult (sourceStr targetStr : String) (errs warns : Array DiagMessage)
    (decls : Array Json := #[]) : Json :=
  Json.mkObj [
    ("elaborated", Json.bool false),
    ("source", Json.str sourceStr),
    ("target", Json.str targetStr),
    ("errors", Json.arr (errs.map diagToJson)),
    ("warnings", Json.arr (warns.map diagToJson)),
    ("declarations", Json.arr decls)
  ]

private def okResult (sourceStr targetStr modStr : String) (warns : Array DiagMessage)
    (decls : Array Json) : Json :=
  Json.mkObj [
    ("elaborated", Json.bool true),
    ("source", Json.str sourceStr),
    ("target", Json.str targetStr),
    ("module", Json.str modStr),
    ("warnings", Json.arr (warns.map diagToJson)),
    ("declarations", Json.arr decls)
  ]

private def runModuleExport (cfg : CliConfig) (modStr : String) : IO (Bool × Json) := do
  let targetMod := nameFromDotString modStr
  try
    let sysroot ← findSysroot
    initSearchPath sysroot
    let env ← importModules #[{ module := targetMod }] {} (loadExts := false)
    let (allOk, inspErrs, decls) ← exportFromEnv env targetMod cfg
    if !allOk then
      return (false, errorResult "module" modStr inspErrs #[] decls)
    return (true, okResult "module" modStr modStr #[] decls)
  catch e =>
    let err : DiagMessage := { severity := "error", message := toString e }
    return (false, errorResult "module" modStr #[err] #[])

private def runFileExport (cfg : CliConfig) (filePath : System.FilePath) : IO (Bool × Json) := do
  if !(← filePath.pathExists) then
    let err : DiagMessage := { severity := "error", message := s!"file not found: {filePath}" }
    return (false, errorResult "file" filePath.toString #[err] #[])
  let contents ← try
    IO.FS.readFile filePath
  catch e =>
    let err : DiagMessage := { severity := "error", message := s!"failed to read {filePath}: {e}" }
    return (false, errorResult "file" filePath.toString #[err] #[])
  let tmpDir ← IO.FS.createTempDir
  try
    let tmpLean := tmpDir / "PhiTarget.lean"
    let tmpOlean := tmpDir / "PhiTarget.olean"
    IO.FS.writeFile tmpLean contents
    let proc ← IO.Process.output {
      cmd := "lean"
      args := #["--root", tmpDir.toString, "-o", tmpOlean.toString, "--json", tmpLean.toString]
    }
    let (errs, warns) := parseLeanJsonDiagnostics proc.stdout proc.stderr
    let oleanExists ← tmpOlean.pathExists
    if proc.exitCode != 0 || !errs.isEmpty || !oleanExists then
      let finalErrs :=
        if errs.isEmpty then
          #[{ severity := "error", message := s!"lean exited with code {proc.exitCode}" : DiagMessage }]
        else
          errs
      return (false, errorResult "file" filePath.toString finalErrs warns)
    let sysroot ← findSysroot
    initSearchPath sysroot [tmpDir]
    let targetMod : Name := `PhiTarget
    let env ← importModules #[{ module := targetMod }] {} (loadExts := false)
    let (allOk, inspErrs, decls) ← exportFromEnv env targetMod cfg
    if !allOk then
      return (false, errorResult "file" filePath.toString inspErrs warns decls)
    return (true, okResult "file" filePath.toString targetMod.toString warns decls)
  catch e =>
    let err : DiagMessage := { severity := "error", message := toString e }
    return (false, errorResult "file" filePath.toString #[err] #[])
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

def runMain (args : List String) : IO UInt32 := do
  match parseCliArgs args with
  | .error msg =>
    let err : DiagMessage := { severity := "error", message := msg }
    IO.println (formatOutput (errorResult "cli" "" #[err] #[]) false)
    return 1
  | .ok cfg =>
    let (ok, payload) ← match cfg.source with
      | .module modStr => runModuleExport cfg modStr
      | .file filePath => runFileExport cfg filePath
    IO.println (formatOutput payload cfg.pretty)
    return if ok then 0 else 1

end Dao.Tools.PhiExport

def main (args : List String) : IO UInt32 :=
  Dao.Tools.PhiExport.runMain args
