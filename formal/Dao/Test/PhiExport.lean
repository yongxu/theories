import Lean

/-!
# Kernel-Backed Declaration & Binder Exporter (`Dao.Test.PhiExport`)

CLI tool inspecting elaborated Lean 4 declarations directly from the Lean kernel
environment (`Environment`, `ConstantInfo`, `Expr`, `collectAxioms`,
`Meta.forallTelescope`, `isStructure`, `getStructureFieldsFlattened`) and emitting
deterministic JSON to stdout.

Usage (from `formal/`):
  ./lakew env lean --run Dao/Test/PhiExport.lean --module <ModuleName> [--prefix <NsPrefix>] [--decl <Name>] [--pretty]
  ./lakew env lean --run Dao/Test/PhiExport.lean --file <Path> [--prefix <NsPrefix>] [--decl <Name>] [--pretty]
-/

namespace Dao.Test.PhiExport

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

private partial def exprHasForallE : Expr → Bool
  | .forallE _ _ _ _ => true
  | .app f a => exprHasForallE f || exprHasForallE a
  | .lam _ dom body _ => exprHasForallE dom || exprHasForallE body
  | .letE _ ty val body _ => exprHasForallE ty || exprHasForallE val || exprHasForallE body
  | .mdata _ b => exprHasForallE b
  | .proj _ _ s => exprHasForallE s
  | _ => false

private partial def exprHasRecRef (env : Environment) (declName : Name) (e : Expr) : Bool :=
  let fName := declName ++ `_f
  let unaryName := declName ++ `_unary
  let consts := e.foldConsts (#[] : Array Name) (fun n acc => acc.push n)
  consts.any fun c =>
    if c == declName || c == fName || c == unaryName || c == ``WellFounded.fix then
      true
    else
      match env.find? c with
      | some (.recInfo rv) =>
        match env.find? rv.getMajorInduct with
        | some (.inductInfo iv) => iv.isRec
        | _ => true
      | _ =>
        let cs := c.toString
        cs.endsWith ".brecOn" || cs.endsWith ".below"

private def isRecursiveDecl (env : Environment) (declName : Name) (cinfo : ConstantInfo) : Bool :=
  match cinfo with
  | .inductInfo iv => iv.isRec
  | .recInfo _ => true
  | _ =>
    if exprHasRecRef env declName cinfo.type then
      true
    else
      match cinfo.value? (allowOpaque := true) with
      | some val => exprHasRecRef env declName val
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
      let isP ← try Meta.isProp e catch _ => pure false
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

private partial def splitAndBranchesCore (e : Expr) : List Expr :=
  let e := unwrapLet e
  match e with
  | .app (.app (.const ``And _) lhs) rhs =>
    splitAndBranchesCore lhs ++ splitAndBranchesCore rhs
  | _ => [e]

private def splitAndBranches (e : Expr) : MetaM (List Expr) :=
  return splitAndBranchesCore e

private def collectSortedAxioms (declName : Name) : CoreM (Array String) := do
  let axs ← Lean.collectAxioms declName
  let strs := (axs.map (·.toString)).qsort (· < ·)
  let mut uniq : Array String := #[]
  for s in strs do
    if uniq.isEmpty || uniq[uniq.size - 1]! != s then
      uniq := uniq.push s
  return uniq

private def computeValueUsedFVarIds (cinfo : ConstantInfo) (fvars : Array Expr) : MetaM FVarIdSet := do
  match cinfo.value? (allowOpaque := true) with
  | none => return {}
  | some val =>
    try
      let appVal := mkAppN val fvars
      let red1 ← Core.betaReduce appVal
      let red2 ← Meta.zetaReduce red1
      let red ← Core.betaReduce red2
      return (Lean.collectFVars {} red).fvarSet
    catch _ =>
      return (Lean.collectFVars {} val).fvarSet

private def inspectDeclaration (env : Environment) (declName : Name) (cinfo : ConstantInfo) : CoreM Json := do
  let axioms ← collectSortedAxioms declName
  let kindStr := declKindString env declName cinfo
  let isRec := isRecursiveDecl env declName cinfo
  let structFields : Array String :=
    if isStructure env declName then
      (getStructureFieldsFlattened env declName).map (·.toString)
    else
      #[]
  let (typeHead, bindersJson, conclUsedFVars, valUsedFVars, bodyUsedBinders, branchUsedBinders) ←
    Meta.MetaM.run' do
      Meta.forallTelescope cinfo.type fun fvars body => do
        let tHead ← classifyTypeHead body
        let conclFVarSet := (Lean.collectFVars {} body).fvarSet
        let valFVarSet ← computeValueUsedFVarIds cinfo fvars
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
          let isHO := exprHasForallE ld.type
          let ppFmt ← try Meta.ppExpr ld.type catch _ => pure (format (repr ld.type))
          let ppStr := (ppFmt.pretty (width := 10000)).replace "\n" " "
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
        if tHead == "And" then
          let branches ← splitAndBranches body
          let mut bIdx : Nat := 0
          for br in branches do
            let brHead ← classifyTypeHead br
            let brFVarSet := (Lean.collectFVars {} br).fvarSet
            let mut brFVarIds : Array Json := #[]
            let mut brNames : Array Json := #[]
            let mut brIndices : Array Json := #[]
            for (i, fidStr, uNameStr, fid) in binderMeta do
              if brFVarSet.contains fid then
                brFVarIds := brFVarIds.push (Json.str fidStr)
                brNames := brNames.push (Json.str uNameStr)
                brIndices := brIndices.push (Json.num i)
            branchArr := branchArr.push <| Json.mkObj [
              ("branchIndex", Json.num bIdx),
              ("typeHead", Json.str brHead),
              ("fvarIds", Json.arr brFVarIds),
              ("names", Json.arr brNames),
              ("indices", Json.arr brIndices)
            ]
            bIdx := bIdx + 1
        return (tHead, bindersArr, conclUsedArr, valUsedArr, bodyUsedArr, branchArr)
  return Json.mkObj [
    ("elaborated", Json.bool true),
    ("declName", Json.str declName.toString),
    ("declKind", Json.str kindStr),
    ("axioms", Json.arr (axioms.map Json.str)),
    ("typeHead", Json.str typeHead),
    ("isRecursive", Json.bool isRec),
    ("binders", Json.arr bindersJson),
    ("conclusionUsedFVars", Json.arr conclUsedFVars),
    ("valueUsedFVars", Json.arr valUsedFVars),
    ("bodyUsedBinders", Json.arr bodyUsedBinders),
    ("branchUsedBinders", Json.arr branchUsedBinders),
    ("structureFields", Json.arr (structFields.map Json.str))
  ]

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
    IO (Array Json) := do
  let decls := collectTargetDecls env targetMod cfg
  let ctx : Core.Context := { fileName := "<PhiExport>", fileMap := default }
  let st : Core.State := { env := env }
  let (out, _) ← Core.CoreM.toIO (ctx := ctx) (s := st) do
    let mut items : Array Json := #[]
    for (declName, cinfo) in decls do
      items := items.push (← inspectDeclaration env declName cinfo)
    return items
  return out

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

private def errorResult (sourceStr targetStr : String) (errs warns : Array DiagMessage) : Json :=
  Json.mkObj [
    ("elaborated", Json.bool false),
    ("source", Json.str sourceStr),
    ("target", Json.str targetStr),
    ("errors", Json.arr (errs.map diagToJson)),
    ("warnings", Json.arr (warns.map diagToJson)),
    ("declarations", Json.arr #[])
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
    let decls ← exportFromEnv env targetMod cfg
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
    let decls ← exportFromEnv env targetMod cfg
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

end Dao.Test.PhiExport

def main (args : List String) : IO UInt32 :=
  Dao.Test.PhiExport.runMain args
