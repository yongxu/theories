import Lean
import Dao.Core.WenSemantics.XingUnifiedMeta

/-!
Standalone Lean 4 parity runner for `xing-shared-vectors/v1`.

Reads the exact JSON vector file emitted by
`wen/crates/daoli-wen-referee/examples/xing_shared_vectors.rs`, lowers every
neutral AST term / context / signature / inductive environment directly into
`Dao.Core.WenSemantics.XingUnifiedMeta`, genuinely executes:
- `uInferFuel` / `uConvFuel` for `"term"` vectors
- `uConvFuel` (backed by `uWhnfFuel`) for `"conv"` vectors
- a local strict-positivity check built from `XingUnifiedMeta.mentionsSelf` / `allClean` for
  `"ind_decl"` vectors (`canLargeElim` is evaluated but does not affect the verdict; the
  `large_elim` flags are read from the vector file)

Prints deterministic JSON verdicts with ZERO hardcoded expected answers and
WITHOUT reading `rust_wen_li` or `rust_referee` fields.
-/

open Lean
open Dao.Core.WenSemantics.XingUnifiedMeta

private def parseNat (j : Json) (field : String) : Except String Nat := do
  let v ← j.getObjVal? field
  v.getNat?

private def parseBool (j : Json) (field : String) : Except String Bool := do
  let v ← j.getObjVal? field
  v.getBool?

private def parseStr (j : Json) (field : String) : Except String String := do
  let v ← j.getObjVal? field
  v.getStr?

private def parseArr (j : Json) (field : String) : Except String (Array Json) := do
  let v ← j.getObjVal? field
  v.getArr?

private partial def parseLevel (j : Json) : Except String XingLevel := do
  let k ← parseStr j "k"
  match k with
  | "zero" => pure .zero
  | "param" => do
    let i ← parseNat j "i"
    pure (.param i)
  | "succ" => do
    let a ← j.getObjVal? "a"
    pure (.succ (← parseLevel a))
  | "max" => do
    let a ← j.getObjVal? "a"
    let b ← j.getObjVal? "b"
    pure (.max (← parseLevel a) (← parseLevel b))
  | "imax" => do
    let a ← j.getObjVal? "a"
    let b ← j.getObjVal? "b"
    pure (.imax (← parseLevel a) (← parseLevel b))
  | other => throw s!"unknown level tag: {other}"

private def parseLevels (j : Json) (field : String) : Except String (List XingLevel) := do
  let arr ← parseArr j field
  arr.toList.mapM parseLevel

private partial def parseTm (j : Json) : Except String UTm := do
  let k ← parseStr j "k"
  match k with
  | "var" => pure (.var (← parseNat j "i"))
  | "sort" => pure (.sort (← parseLevel (← j.getObjVal? "l")))
  | "const" => pure (.const (← parseNat j "id") (← parseLevels j "lvls"))
  | "ind" => pure (.ind (← parseNat j "tag") (← parseLevels j "lvls"))
  | "pi" => pure (.pi (← parseTm (← j.getObjVal? "dom")) (← parseTm (← j.getObjVal? "cod")))
  | "lam" => pure (.lam (← parseTm (← j.getObjVal? "dom")) (← parseTm (← j.getObjVal? "body")))
  | "app" => pure (.app (← parseTm (← j.getObjVal? "fun")) (← parseTm (← j.getObjVal? "arg")))
  | "let" =>
    pure (.letBind
      (← parseTm (← j.getObjVal? "ty"))
      (← parseTm (← j.getObjVal? "val"))
      (← parseTm (← j.getObjVal? "body")))
  | "fix" => pure (.fix (← parseTm (← j.getObjVal? "ty")) (← parseTm (← j.getObjVal? "body")))
  | "ctor" => do
    let argsArr ← parseArr j "args"
    let args ← argsArr.toList.mapM parseTm
    pure (.ctor (← parseNat j "tag") (← parseNat j "ci") (← parseLevels j "lvls") args)
  | "rec" => do
    let minsArr ← parseArr j "minors"
    let mins ← minsArr.toList.mapM parseTm
    pure (.recTm
      (← parseNat j "tag")
      (← parseLevel (← j.getObjVal? "ml"))
      (← parseLevels j "lvls")
      (← parseTm (← j.getObjVal? "motive"))
      mins
      (← parseTm (← j.getObjVal? "major")))
  | other => throw s!"unknown term tag: {other}"

private def parseCtxEntry (j : Json) : Except String CtxEntry := do
  let k ← parseStr j "k"
  match k with
  | "bind" => pure (.bind (← parseTm (← j.getObjVal? "ty")))
  | "defn" => pure (.defn (← parseTm (← j.getObjVal? "ty")) (← parseTm (← j.getObjVal? "val")))
  | other => throw s!"unknown ctx entry tag: {other}"

private def parseFieldSpec (j : Json) : Except String FieldSpec := do
  let k ← parseStr j "k"
  match k with
  | "non_rec" =>
    pure (.nonRec (← parseTm (← j.getObjVal? "ty")) (← parseLevel (← j.getObjVal? "lvl")))
  | "direct_rec" => pure .directRec
  | "pos_arrow" => do
    let ds ← (← parseArr j "doms").toList.mapM parseTm
    let ls ← parseLevels j "dom_lvls"
    pure (.posArrow ds ls)
  | other => throw s!"unknown field spec tag: {other}"

private def parseIndEntry (j : Json) : Except String (Nat × IndEntry) := do
  let tag ← parseNat j "tag"
  let arityLvl ← parseLevel (← j.getObjVal? "arity_lvl")
  let largeElim ← parseBool j "large_elim"
  let ctorsArr ← parseArr j "ctors"
  let ctors ← ctorsArr.toList.mapM fun cj => do
    let fsArr ← cj.getArr?
    let fs ← fsArr.toList.mapM parseFieldSpec
    pure ({ fields := fs } : CtorSpec)
  pure (tag, { arityLvl, ctors, largeElim })

private def wallOfBits (bits : Nat) : WallMask :=
  { yan  := (bits &&& 1) != 0
  , yuan := (bits &&& 2) != 0
  , wen  := (bits &&& 4) != 0
  , yun  := (bits &&& 8) != 0 }

private structure ConstRecord where
  id : Nat
  arity : Nat
  ty : UTm
  defTm : Option UTm
  wall : WallMask

private def parseConstEntry (j : Json) : Except String ConstRecord := do
  let id ← parseNat j "id"
  let arity ← parseNat j "arity"
  let ty ← parseTm (← j.getObjVal? "ty")
  let defJson ← j.getObjVal? "def"
  let defTm ← if defJson.isNull then pure none else pure (some (← parseTm defJson))
  let wallBits ← parseNat j "wall"
  pure { id, arity, ty, defTm, wall := wallOfBits wallBits }

private partial def parseIndTy (j : Json) : Except String IndTy := do
  let k ← parseStr j "k"
  match k with
  | "sort" => pure (.sort (← parseLevel (← j.getObjVal? "l")))
  | "var" => pure (.var (← parseNat j "i"))
  | "self_ind" => pure .selfInd
  | "base" => pure (.base (← parseNat j "id"))
  | "pi" => pure (.pi (← parseIndTy (← j.getObjVal? "dom")) (← parseIndTy (← j.getObjVal? "cod")))
  | "app" => pure (.app (← parseIndTy (← j.getObjVal? "fun")) (← parseIndTy (← j.getObjVal? "arg")))
  | other => throw s!"unknown ind_ty tag: {other}"

private def collectApps : IndTy → IndTy × List IndTy
  | .app f a =>
    let (head, args) := collectApps f
    (head, args ++ [a])
  | other => (other, [])

/-- Computable strict-positivity decision matching `XingUnifiedMeta.StrictPos`
    directly using `XingUnifiedMeta.mentionsSelf` and `XingUnifiedMeta.allClean`. -/
private def checkStrictPosBool (nArgs : Nat) : IndTy → Bool
  | .pi d c => (!mentionsSelf d) && checkStrictPosBool nArgs c
  | t =>
    if !mentionsSelf t then
      true
    else
      let (head, args) := collectApps t
      match head with
      | .selfInd => natEqBool args.length nArgs && allClean args
      | _ => false

private def buildEnv (entries : List (Nat × IndEntry)) : IndEnv :=
  fun tag =>
    match entries.find? (fun p => p.1 == tag) with
    | some (_, e) => some e
    | none => none

private def buildSig (recs : List ConstRecord) : Sig :=
  { arity := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.arity
      | none => 0
  , tyOf := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => some r.ty
      | none => none
  , defOf := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.defTm
      | none => none
  , wallOf := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.wall
      | none => WallMask.li }

private def evalVector (env : IndEnv) (sig : Sig) (fuel : Nat) (vj : Json) : Except String Json := do
  let id ← parseStr vj "id"
  let kind ← parseStr vj "kind"
  let wallBits ← parseNat vj "wall"
  let w := wallOfBits wallBits
  let ctxArr ← parseArr vj "ctx"
  let ctx ← ctxArr.toList.mapM parseCtxEntry
  let (accepted, reason) ←
    match kind with
    | "term" => do
      let term ← parseTm (← vj.getObjVal? "term")
      let expJson ← vj.getObjVal? "expected_ty"
      match uInferFuel env sig w ctx fuel term with
      | none => pure (false, "uInferFuel_rejected")
      | some inferred =>
        if expJson.isNull then
          pure (true, "uInferFuel_accepted")
        else
          let expTy ← parseTm expJson
          if uConvFuel env sig ctx fuel inferred expTy then
            pure (true, "uInferFuel_and_uConvFuel_accepted")
          else
            pure (false, "uConvFuel_type_mismatch")
    | "conv" => do
      let lhs ← parseTm (← vj.getObjVal? "lhs")
      let rhs ← parseTm (← vj.getObjVal? "rhs")
      if uConvFuel env sig ctx fuel lhs rhs then
        pure (true, "uConvFuel_accepted")
      else
        pure (false, "uConvFuel_rejected")
    | "ind_decl" => do
      let arityLvl ← parseLevel (← vj.getObjVal? "arity_lvl")
      let ctorsArr ← parseArr vj "ctors"
      let ctors ← ctorsArr.toList.mapM parseIndTy
      let singletonAllProp ← parseBool vj "singleton_all_prop"
      let spOk := ctors.all (checkStrictPosBool 0)
      let _large := canLargeElim arityLvl ctors.length singletonAllProp
      if spOk then
        pure (true, "strict_pos_accepted")
      else
        pure (false, "strict_pos_rejected")
    | other => throw s!"unknown vector kind: {other}"
  pure <| Json.mkObj [
    ("id", Json.str id),
    ("kind", Json.str kind),
    ("accepted", Json.bool accepted),
    ("reason", Json.str reason)
  ]

def main (args : List String) : IO UInt32 := do
  let path ← match args with
    | [p] => pure p
    | _ =>
      IO.eprintln "usage: xing_parity_runner.lean <vectors.json>"
      return 2
  let raw ← IO.FS.readFile path
  let doc ← match Json.parse raw with
    | .ok j => pure j
    | .error e =>
      IO.eprintln s!"json parse error: {e}"
      return 2
  let result : Except String Json := do
    let fuel ← parseNat doc "fuel"
    let envEntries ← (← parseArr doc "env").toList.mapM parseIndEntry
    let sigRecs ← (← parseArr doc "sig").toList.mapM parseConstEntry
    let env := buildEnv envEntries
    let sig := buildSig sigRecs
    let vecs ← parseArr doc "vectors"
    let verdicts ← vecs.toList.mapM (evalVector env sig fuel)
    pure <| Json.mkObj [
      ("schema", Json.str "xing-lean-verdicts/v1"),
      ("total", Json.num verdicts.length),
      ("verdicts", Json.arr verdicts.toArray)
    ]
  match result with
  | .ok out =>
    IO.println out.pretty
    return 0
  | .error e =>
    IO.eprintln s!"runner error: {e}"
    return 1
