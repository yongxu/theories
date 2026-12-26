import Lean
import Dao.Core

/-!
Premise extraction for the stable laws (report mode; reads the compiled environment, proves nothing).

Run from `formal/`, with the oleans built:

  SPINE_EXTRACT_OUT=<absolute path of the json> \
    lake +leanprover/lean4:v4.30.0-rc2 env lean ../docs/design/formal-spine-review/tools/extract_laws.lean

The meaning of every field is fixed in `../extract/README.md`; keep the two in step.
-/

open Lean Meta

namespace SpineExtract

/-- The stable list of `SPINE-REVIEW.zh.md` §8.9. -/
def stableLaws : Array Name := #[
  `Dao.Core.Observation.Closed,
  `Dao.Core.Observation.FiberSplit,
  `Dao.Core.Observation.agreeRefutesClosedCert,
  `Dao.Core.Observation.closedIffNotFiberSplit,
  `Dao.Core.Observation.readsOffIffFibers,
  `Dao.Core.Observation.exactSummaryIffFibers,
  `Dao.Core.Observation.realizedQuotientExistsIff,
  `Dao.Core.Observation.Frontier,
  `Dao.Core.Observation.leastOfRoom,
  `Dao.Core.Observation.optimaLackIffBounded,
  `Dao.Core.Unfolding.Process,
  `Dao.Core.Unfolding.Trace,
  `Dao.Core.Unfolding.Reach,
  `Dao.Core.Unfolding.projectionExactIff,
  `Dao.Core.Unfolding.localExactIffTraceExact,
  `Dao.Core.Persistence.Gfp,
  `Dao.Core.Persistence.guardBoxOp,
  `Dao.Core.Persistence.ViabilityKernel,
  `Dao.Core.Persistence.kernelIffGfp,
  `Dao.Core.Persistence.kernelIffCert,
  `Dao.Core.Persistence.gfpFixed,
  `Dao.Core.Boundaries.ParamIndep,
  `Dao.Core.Boundaries.ParamIndep.entailsIffUniversal,
  `Dao.Core.Boundaries.ParamIndep.notEntails,
  `Dao.Core.Boundaries.prefixFactoredClosed,
  `Dao.Core.Boundaries.paramIndepIffClosed,
  `Dao.Core.Boundaries.soundPrefixMonitorPassesBad,
  `Dao.Core.Composition.totalRefutesCrossedRelations,
  `Dao.Core.Composition.totalSafeIffNested,
  `Dao.Core.Openness.gapUnsaid,
  `Dao.Core.Openness.Unfolds.neverReturns,
  `Dao.Core.ScaleUnit.twistHolonomyRefutesGlobalSection,
  `Dao.Core.CausalCompression.minimalCausalQuotientUniversal
]

def isDaoThm (env : Environment) (c : Name) : Bool :=
  (`Dao).isPrefixOf c &&
    (match env.find? c with
     | some (.thmInfo _) => true
     | _ => false)

/-- Inline `let`/`have`, drop metadata, inline the declaration's own auxiliary constants,
beta-reduce, and reduce a projection of an explicit `And.intro`. -/
def norm (self : Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let e ← Core.transform e
    (pre := fun e => do
      match e with
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | .mdata _ b => return .visit b
      | .const c ls =>
        if c != self && self.isPrefixOf c then
          match env.find? c with
          | some ci =>
            match ci.value? (allowOpaque := true) with
            | some v => return .visit (v.instantiateLevelParams ci.levelParams ls)
            | none => return .continue
          | none => return .continue
        else return .continue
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

/-- Occurrences of `x` in `e`: (all, those that are a bare argument of an applied `Dao` theorem). -/
partial def occ (env : Environment) (x : FVarId) (e : Expr) : Nat × Nat :=
  match e with
  | .fvar y => if y == x then (1, 0) else (0, 0)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let (thm, init) : Bool × (Nat × Nat) :=
      match fn with
      | .const c _ => (isDaoThm env c, (0, 0))
      | _ => (false, occ env x fn)
    args.foldl (init := init) fun (t, p) a =>
      match a with
      | .fvar y => if y == x then (t + 1, if thm then p + 1 else p) else (t, p)
      | _ => let (t', p') := occ env x a; (t + t', p + p')
  | .lam _ d b _ => let (a, b1) := occ env x d; let (c, d1) := occ env x b; (a + c, b1 + d1)
  | .forallE _ d b _ => let (a, b1) := occ env x d; let (c, d1) := occ env x b; (a + c, b1 + d1)
  | .letE _ t v b _ =>
    let (a1, a2) := occ env x t; let (b1, b2) := occ env x v; let (c1, c2) := occ env x b
    (a1 + b1 + c1, a2 + b2 + c2)
  | .mdata _ b => occ env x b
  | .proj _ _ b => occ env x b
  | _ => (0, 0)

/-- Maximal applications in `e` whose head is a `Dao` theorem. -/
partial def daoApps (env : Environment) (e : Expr) (acc : Array (Name × Array Expr)) :
    Array (Name × Array Expr) :=
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let acc := match fn with
      | .const c _ => if isDaoThm env c then acc.push (c, args) else acc
      | _ => daoApps env fn acc
    args.foldl (fun acc a => daoApps env a acc) acc
  | .const c _ => if isDaoThm env c then acc.push (c, #[]) else acc
  | .lam _ d b _ => daoApps env b (daoApps env d acc)
  | .forallE _ d b _ => daoApps env b (daoApps env d acc)
  | .letE _ t v b _ => daoApps env b (daoApps env v (daoApps env t acc))
  | .mdata _ b => daoApps env b acc
  | .proj _ _ b => daoApps env b acc
  | _ => acc

partial def leaves (ty pf : Expr) (path : String) : MetaM (Array (String × Expr × Expr)) := do
  if ty.isAppOfArity ``And 2 && pf.isAppOfArity ``And.intro 4 then
    let l ← leaves (ty.getArg! 0) (pf.getArg! 2) (path ++ "1")
    let r ← leaves (ty.getArg! 1) (pf.getArg! 3) (path ++ "2")
    return l ++ r
  else if ty.isAppOfArity ``Iff 2 && pf.isAppOfArity ``Iff.intro 4 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    let l ← leaves (mkForall `h .default a b) (pf.getArg! 2) (path ++ "→")
    let r ← leaves (mkForall `h .default b a) (pf.getArg! 3) (path ++ "←")
    return l ++ r
  else
    return #[(path, ty, pf)]

def pp (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty (width := 100)

def binderStr : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "inst_implicit"

def str (s : String) : Json := Json.str s

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).toString
  | none => "?"

def theoremJson (n : Name) (ci : ConstantInfo) (value : Expr) : MetaM (List (String × Json)) := do
  let env ← getEnv
  forallTelescope ci.type fun xs concl => do
    let body ← norm n (mkAppN value xs).headBeta
    let nameOf (x : Expr) : MetaM String := do return (← x.fvarId!.getDecl).userName.toString
    -- telescope
    let mut tele : Array Json := #[]
    let mut props : Array Expr := #[]
    let mut idx := 0
    for x in xs do
      let decl ← x.fvarId!.getDecl
      let ty ← inferType x
      let isP ← isProp ty
      if isP then props := props.push x
      let (total, passed) := occ env x.fvarId! body
      let status :=
        if total == 0 then "unused"
        else if isP && passed == total then "passed_through"
        else "used"
      let mut laterTypes := false
      for y in xs do
        if (← inferType y).containsFVar x.fvarId! then laterTypes := true
      tele := tele.push <| Json.mkObj [
        ("index", toJson idx),
        ("name", str decl.userName.toString),
        ("binder", str (binderStr decl.binderInfo)),
        ("sort", str (if isP then "premise" else "carrier")),
        ("type", str (← pp ty)),
        ("status", str status),
        ("occurrences", toJson total),
        ("occurrences_as_bare_argument_of_a_dao_theorem", toJson passed),
        ("occurs_in_other_binder_types", Json.bool laterTypes),
        ("occurs_in_conclusion", Json.bool (concl.containsFVar x.fvarId!))]
      idx := idx + 1
    -- conjuncts and premise-connected groups
    let lv ← leaves concl body ""
    let mut rows : Array (String × Array String) := #[]
    let mut conj : Array Json := #[]
    for (path, ty, pf) in lv do
      let mut used : Array String := #[]
      for p in props do
        if pf.containsFVar p.fvarId! then used := used.push (← nameOf p)
      let label := if path == "" then "·" else path
      rows := rows.push (label, used)
      conj := conj.push <| Json.mkObj [
        ("path", str label),
        ("statement", str (← pp ty)),
        ("premises_used", Json.arr (used.map str))]
    let mut comp : Array Nat := Array.range rows.size
    for _ in [0:rows.size] do
      for i in [0:rows.size] do
        for j in [0:rows.size] do
          if rows[i]!.2.any (rows[j]!.2.contains ·) then
            let m := min comp[i]! comp[j]!
            comp := (comp.set! i m).set! j m
    let mut groups : Array Json := #[]
    for g in comp.toList.eraseDups do
      let mut members : Array Json := #[]
      for i in [0:rows.size] do
        if comp[i]! == g then members := members.push (str rows[i]!.1)
      groups := groups.push (Json.arr members)
    -- mother laws applied
    let apps := (daoApps env body #[]).filter (fun (c, _) => c != n)
    let mut mothers : Array Json := #[]
    let mut seen : Array Name := #[]
    for (c, _) in apps do
      if seen.contains c then continue
      seen := seen.push c
      let some cci := env.find? c | continue
      let params ← forallTelescope cci.type fun ys _ => ys.mapM fun y => do
        return ((← y.fvarId!.getDecl).userName.toString, ← isProp (← inferType y))
      let mut uses : Array Json := #[]
      let mut count := 0
      for (c', args) in apps do
        if c' != c then continue
        count := count + 1
        if count > 4 then continue
        let mut pas : Array Json := #[]
        for i in [0:params.size] do
          let (pname, isP) := params[i]!
          if isP then
            let how : Json ←
              if h : i < args.size then
                let a := args[i]
                if a.isFVar && xs.contains a then
                  pure <| Json.mkObj [("how", str "passed_through"), ("premise", str (← nameOf a))]
                else pure <| Json.mkObj [("how", str "constructed")]
              else pure <| Json.mkObj [("how", str "left_open")]
            pas := pas.push <| Json.mkObj [("position", toJson i), ("parameter", str pname), ("argument", how)]
        uses := uses.push (Json.arr pas)
      mothers := mothers.push <| Json.mkObj [
        ("name", str c.toString),
        ("module", str (moduleOf env c)),
        ("role", str (if (env.getProjectionFnInfo? c).isSome then "premise_field_of_a_structure" else "theorem")),
        ("applied_at_head", Json.bool (body.getAppFn.isConstOf c)),
        ("applications", toJson count),
        ("premise_arguments", Json.arr uses)]
    let ax ← collectAxioms n
    return [
      ("kind", str "theorem"),
      ("statement", str (← pp ci.type)),
      ("telescope", Json.arr tele),
      ("conclusion", str (← pp concl)),
      ("conjuncts", Json.arr conj),
      ("premise_connected_groups", Json.arr groups),
      ("dao_theorems_applied", Json.arr mothers),
      ("axioms", Json.arr (ax.map fun a => str a.toString))]

def lawJson (n : Name) : MetaM Json := do
  let env ← getEnv
  let some ci := env.find? n
    | return Json.mkObj [("name", str n.toString), ("error", str "not found in the environment")]
  let base : List (String × Json) := [("name", str n.toString), ("module", str (moduleOf env n))]
  match ci with
  | .thmInfo tv => return Json.mkObj (base ++ (← theoremJson n ci tv.value))
  | .defnInfo dv =>
    return Json.mkObj (base ++ [
      ("kind", str (if isStructure env n then "structure" else "definition")),
      ("statement", str (← pp ci.type)),
      ("value", str (← pp dv.value))])
  | .inductInfo iv =>
    let mut ctors : Array Json := #[]
    for c in iv.ctors do
      let some cci := env.find? c | continue
      ctors := ctors.push <| Json.mkObj [("name", str c.toString), ("type", str (← pp cci.type))]
    return Json.mkObj (base ++ [
      ("kind", str (if isStructure env n then "structure" else "inductive")),
      ("statement", str (← pp ci.type)),
      ("fields", Json.arr (if isStructure env n then (getStructureFields env n).map fun f => str f.toString else #[])),
      ("constructors", Json.arr ctors)])
  | _ => return Json.mkObj (base ++ [("kind", str "other"), ("statement", str (← pp ci.type))])

end SpineExtract

open SpineExtract in
#eval show MetaM Unit from do
  let mut laws : Array Json := #[]
  for n in stableLaws do
    laws := laws.push (← lawJson n)
  let out := Json.mkObj [
    ("schema", Json.str "spine-extract/v1"),
    ("toolchain", Json.str Lean.versionString),
    ("laws", Json.arr laws)]
  let path := (← IO.getEnv "SPINE_EXTRACT_OUT").getD "stable-laws.json"
  IO.FS.writeFile path (out.pretty ++ "\n")
  IO.println s!"wrote {laws.size} entries to {path}"
