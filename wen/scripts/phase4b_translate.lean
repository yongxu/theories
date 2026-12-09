import Lean

/- Host-side extraction of closed terms from the pinned Lean environment. The
   resulting declarations are untrusted inputs to the independent μCIC checker.
   The proof files themselves import only Init. -/
namespace Phase4BTranslate
open Lean Meta

private def tag (s : String) (args : Array Json := #[]) : Json :=
  .arr (#[Json.str s] ++ args)

private def levelTerm (params : List Name) : Level → Except String Json
  | .zero => return tag "zero"
  | .succ l => return tag "succ" #[← levelTerm params l]
  | .max a b => return tag "max" #[← levelTerm params a, ← levelTerm params b]
  | .imax a b => return tag "imax" #[← levelTerm params a, ← levelTerm params b]
  | .param n => do
    let some idx := params.idxOf? n | throw s!"unbound universe {n}"
    return tag "param" #[toJson idx]
  | .mvar _ => throw "unresolved universe"

private structure Extraction where
  params : List Name
  refs : IO.Ref (Array Name)

private def encLevel (x : Extraction) (l : Level) : MetaM Json :=
  ofExcept (levelTerm x.params l)

private def natTerm (n : Nat) : Expr :=
  if n < 128 then Nat.repeat (mkApp (mkConst ``Nat.succ)) n (mkConst ``Nat.zero)
  else Id.run do
    -- Use a logarithmic closed term rather than materializing a unary literal.
    let half := natTerm (n / 2)
    let twice := mkApp2 (mkConst ``Nat.add) (.bvar 0) (.bvar 0)
    let body := if n % 2 == 0 then twice else mkApp (mkConst ``Nat.succ) twice
    return .letE `half (mkConst ``Nat) half body false
termination_by n
decreasing_by omega

/-- Eliminate a primitive projection by a one-constructor recursor. In the
    dependent case, preceding field projections in the motive are translated
    in the same way. The number of fields traversed decreases. -/
private def project (indName : Name) (idx : Nat) (e : Expr) : MetaM Expr := do
  let .inductInfo iv ← getConstInfo indName | throwError "expected structure {indName}"
  let [ctorName] := iv.ctors | throwError "expected one constructor for projection {indName}"
  let ty ← whnf (← inferType e)
  let .const _ levels := ty.getAppFn | throwError "unexpected major type for {indName}"
  let params := ty.getAppArgs
  unless params.size == iv.numParams do throwError "indexed projection {indName}"
  let ctor := mkAppN (.const ctorName levels) params
  let minor ← forallTelescopeReducing (← inferType ctor) fun xs _ => do
    let some field := xs[idx]? | throwError "bad projection {indName}.{idx}"
    mkLambdaFVars xs field
  let (motive, u) ← withLocalDeclD `major ty fun v => do
    let fieldTy ← inferType (.proj indName idx v)
    return (← mkLambdaFVars #[v] fieldTy, ← getLevel fieldTy)
  let recName := indName ++ `rec
  let recInfo ← getConstInfo recName
  let recLevels := if recInfo.levelParams.length == levels.length then levels else u :: levels
  return mkAppN (.const recName recLevels) (params ++ #[motive, minor, e])

private partial def term (x : Extraction) (scope : List FVarId) (e : Expr) : MetaM Json := do
  let recur := term x scope
  match e with
  | .sort l => return tag "sort" #[← encLevel x l]
  | .fvar f =>
    let some idx := scope.idxOf? f | throwError "unbound local"
    return tag "var" #[toJson idx]
  | .const n levels =>
    x.refs.modify fun refs => if refs.contains n then refs else refs.push n
    let mut ls := levels
    if let .recInfo rv ← getConstInfo n then
      let iv ← getConstInfo rv.getMajorInduct
      if ls.length == iv.levelParams.length + 1 then ls := ls.tail! ++ [ls.head!]
    return tag "const" #[toJson n.toString, .arr (← ls.toArray.mapM (encLevel x))]
  | .forallE n d b bi | .lam n d b bi =>
    let hd ← recur d
    let tl ← withLocalDecl n bi d fun v => term x (v.fvarId! :: scope) (b.instantiate1 v)
    return tag (if e.isLambda then "lam" else "pi") #[hd, tl]
  | .app f a => return tag "app" #[← recur f, ← recur a]
  | .letE n ty v b _ =>
    let dt ← recur ty
    let val ← recur v
    let body ← withLetDecl n ty v fun f => term x (f.fvarId! :: scope) (b.instantiate1 f)
    return tag "let" #[dt, val, body]
  | .mdata _ v => recur v
  | .proj ind idx s => recur (← project ind idx s)
  | .lit (.natVal n) => recur (natTerm n)
  | .lit (.strVal s) => do
    let chars := s.toList.map fun c => mkApp (mkConst ``Char.ofNat) (natTerm c.toNat)
    recur (mkApp (mkConst ``String.ofList) (← mkListLit (mkConst ``Char) chars))
  | _ => throwError "unexpected open expression {e}"

private structure Output where
  seen : NameSet := {}
  decls : Array Json := #[]

private partial def visit (out : IO.Ref Output) (name : Name) : MetaM Unit := do
  if (← out.get).seen.contains name then return
  let info ← getConstInfo name
  match info with
  | .ctorInfo c => return ← visit out c.induct
  | .recInfo r => return ← visit out r.getMajorInduct
  | _ => pure ()
  out.modify fun st => { st with seen := st.seen.insert name }
  let refs ← IO.mkRef #[]
  let x := { params := info.levelParams, refs : Extraction }
  let node ← try
    let head := [("name", toJson name.toString),
                 ("levels", toJson (info.levelParams.map Name.toString)), ("type", ← term x [] info.type)]
    match info with
    | .inductInfo iv =>
      unless iv.all == [name] && iv.numNested == 0 && !iv.isUnsafe do
        throwError "unsupported mutual, nested or unsafe inductive {name}"
      let ctors ← iv.ctors.mapM fun c => do
        return Json.mkObj [("name", toJson c.toString), ("type", ← term x [] (← getConstInfo c).type)]
      pure <| Json.mkObj <| head ++ [("kind", Json.str "ind"), ("ctors", toJson ctors),
        ("rec", toJson (name ++ `rec).toString), ("numParams", toJson iv.numParams)]
    | .defnInfo dv =>
      unless dv.safety == .safe do throwError "unsafe or partial definition {name}"
      pure <| Json.mkObj <| head ++ [("kind", Json.str "def"), ("body", ← term x [] dv.value)]
    | .thmInfo tv =>
      pure <| Json.mkObj <| head ++ [("kind", Json.str "thm"), ("body", ← term x [] tv.value)]
    | .opaqueInfo ov =>
      if ov.isUnsafe then throwError "unsafe opaque {name}"
      pure <| Json.mkObj <| head ++ [("kind", Json.str "def"), ("body", ← term x [] ov.value)]
    | _ => throwError "unsupported or bodyless declaration {name}"
  catch ex => throwError "exporting {name}: {ex.toMessageData}"
  for dep in ← refs.get do
    try visit out dep
    catch ex => throwError "{name} → {ex.toMessageData}"
  out.modify fun st => {st with decls := st.decls.push node}

def extract (roots : List Name) : MetaM Json := do
  let out ← IO.mkRef {}
  for root in roots do visit out root
  return .arr (← out.get).decls

end Phase4BTranslate

open Lean in
unsafe def main (args : List String) : IO Unit := do
  let mod :: dst :: roots := args | throw <| IO.userError "usage: MODULE OUTPUT ROOT..."
  if roots.isEmpty then throw <| IO.userError "missing root"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := ({} : Options).set `maxRecDepth (8192 : Nat)
  let env ← importModules #[{module := mod.toName}] opts (loadExts := true)
  let action := Phase4BTranslate.extract (roots.map String.toName)
  let (result, _) ← action.run'.toIO {fileName := "<proof export>", fileMap := default, options := opts, maxRecDepth := 8192} {env}
  IO.FS.writeFile dst result.compress
