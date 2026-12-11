import WenBridges.Export.NativeCorpus
import Dao.Core.Observation
import Lean

/-!
# Shared parts of the Wen ↔ Dao bridges

Two halves, kept apart:

* **Logic** (`WenBridges.Iff*`, `WenBridges.C1ObsP1.*`): zero-axiom theorems. The congruences for
  Lean's own connectives, then the *data bridges*: for every connective or definition of the Wen
  export that occurs in a bridged statement, a theorem that it is equivalent to Lean's / Dao's own,
  proved from constructors and recursors. No `propext`, `funext`, `Classical`, `simp`.
* **Guard** (`WenBridges.Guard.*`): meta code run by each bridge file's `#eval`. It reads the
  environment, proves nothing, and fails the compilation when a bridge does not hold up (see
  `WenBridges.Guard.run`).

The Wen side is the referee's export `WenBridges.Export.NativeCorpus` (`wen/bridges/export/`). The
referee writes the cone of every exported theorem into its own namespace
`WenCone.<theorem>.DaoliKernelV2Export`, named by the theorem's English name, with its own copies of
`False`, `Not`, `And`, …; a data bridge is therefore per namespace. The law 闭蕴破证
`agree_refutes_closed_cert` (unit `C1-OBS-P1`) has its cone in `WenCone.agree_refutes_closed_cert`.
-/

namespace WenBridges

universe u v

/-! ## Congruences for Lean's connectives (zero-axiom) -/

theorem iffRefl (a : Prop) : a ↔ a := ⟨fun h => h, fun h => h⟩

theorem iffTrans {a b c : Prop} (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c :=
  ⟨fun h => h₂.mp (h₁.mp h), fun h => h₁.mpr (h₂.mpr h)⟩

theorem impCongr {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') : (a → b) ↔ (a' → b') :=
  ⟨fun f x => hb.mp (f (ha.mpr x)), fun f x => hb.mpr (f (ha.mp x))⟩

theorem forallCongr {α : Sort u} {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    (∀ x, p x) ↔ (∀ x, q x) :=
  ⟨fun f x => (h x).mp (f x), fun f x => (h x).mpr (f x)⟩

theorem andCongr {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') : (a ∧ b) ↔ (a' ∧ b') :=
  ⟨fun h => ⟨ha.mp h.1, hb.mp h.2⟩, fun h => ⟨ha.mpr h.1, hb.mpr h.2⟩⟩

theorem notCongr {a a' : Prop} (h : a ↔ a') : ¬ a ↔ ¬ a' :=
  ⟨fun f x => f (h.mpr x), fun f x => f (h.mp x)⟩

/-! ## Data bridges for the cone of 闭蕴破证, unit C1-OBS-P1 (`WenCone.agree_refutes_closed_cert`) -/

namespace C1ObsP1

/-- Wen `False` (an inductive with no constructor) is Lean's `False`. -/
theorem falseIff : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False) h⟩

/-- Wen `Not p` (`p → Wen False`) is Lean's `¬ p`. -/
theorem notIff (p : Prop) : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h x => falseIff.mp (h x), fun h x => falseIff.mpr (h x)⟩

/-- Wen `And` (its own two-field inductive) is Lean's `And`. -/
theorem andIff (a b : Prop) : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b)
      (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And a b)
      (fun x y => WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And.intro a b x y) h⟩

/-- Wen 框 `Box` is `Dao.Core.Observation.Box`. -/
theorem boxIff {S : Type u} (R : S → S → Prop) (P : S → Prop) (x : S) :
    WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Box S R P x ↔ Dao.Core.Observation.Box R P x :=
  ⟨fun h y hxy => h y hxy, fun h y hxy => h y hxy⟩

/-- Wen 闭 `Closed` is `Dao.Core.Observation.Closed`. -/
theorem closedIff {S : Type u} (R : S → S → Prop) (P : S → Prop) :
    WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Closed S R P ↔ Dao.Core.Observation.Closed R P :=
  ⟨fun h x hx => (boxIff R P x).mp (h x hx), fun h x hx => (boxIff R P x).mpr (h x hx)⟩

/-- Congruence form of `notIff`. -/
theorem notBridge {p p' : Prop} (h : p ↔ p') : WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not p ↔ ¬ p' :=
  iffTrans (notIff p) (notCongr h)

/-- Congruence form of `andIff`. -/
theorem andBridge {a a' b b' : Prop} (ha : a ↔ a') (hb : b ↔ b') :
    WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And a b ↔ (a' ∧ b') :=
  iffTrans (andIff a b) (andCongr ha hb)

/-- The data bridges of this cone, as recorded in the ledger: (Wen name, Lean/Dao name, theorem). -/
def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.False, ``False, ``falseIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.And, ``And, ``andIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Box, ``Dao.Core.Observation.Box, ``boxIff),
  (``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.Closed, ``Dao.Core.Observation.Closed, ``closedIff)]

/-- Congruence helpers used by the entry-wise equivalences (also axiom-checked). -/
def helpers : List Lean.Name := [``notBridge, ``andBridge]

end C1ObsP1

/-! ## Guard (meta; reads the environment, proves nothing) -/

namespace Guard

open Lean Meta

/-- One entry of a law's telescope, or its conclusion, on both sides. The indices are binder
positions (the conclusion's index is the number of binders); the guard checks each of them against
the real telescopes, and each Dao name against the Dao theorem's binder name. -/
structure Entry where
  /-- `carrier`, `premise` or `conclusion`. -/
  sort : String
  wenIndex : Nat
  wenName : String
  daoIndex : Nat
  daoName : String
  /-- For premises and the conclusion: the restated predicates and their entry-wise equivalence
  (all three required). Carriers leave them anonymous. -/
  wenEntry : Lean.Name := .anonymous
  daoEntry : Lean.Name := .anonymous
  equiv : Lean.Name := .anonymous

structure Spec where
  id : String
  wenZh : String
  wenEn : String
  wenUnit : String
  wenFile : String
  wenCoreFile : String
  wenThm : Lean.Name
  daoThm : Lean.Name
  daoFile : String
  /-- The `And` of the Wen side, its intro and projections, for reading conclusion leaves. -/
  wenAnd : Lean.Name
  wenAndIntro : Lean.Name
  wenAndLeft : Lean.Name
  wenAndRight : Lean.Name
  wenStatement : Lean.Name
  daoStatement : Lean.Name
  wenStatementIsExport : Lean.Name
  daoStatementIsDao : Lean.Name
  entries : List Entry
  dataBridges : List (Lean.Name × Lean.Name × Lean.Name)
  helpers : List Lean.Name
  /-- Point 5: the Dao statement from the Wen theorem, and the Wen statement from the Dao theorem. -/
  daoFromWen : Lean.Name
  wenFromDao : Lean.Name

/-- One side's view of an entry. -/
structure SideEntry where
  sort : String
  index : Nat
  name : String
  entry : Lean.Name

def Entry.side (e : Entry) (wen : Bool) : SideEntry :=
  if wen then ⟨e.sort, e.wenIndex, e.wenName, e.wenEntry⟩
  else ⟨e.sort, e.daoIndex, e.daoName, e.daoEntry⟩

def sideName (wen : Bool) : String := if wen then "Wen" else "Dao"

/-- Every constant reachable from `start` through types and values (transitively). -/
partial def reach (env : Environment) (start : Lean.Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Lean.Name := #[start]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
  return seen

/-- The theorems an entry-wise equivalence, data bridge or helper may reach: those of the bridge
file being compiled, those of `WenBridges.Common`, and structure projections (`Iff.mp`, …). Any
other theorem (the bridged theorems, their copies in other export namespaces, Dao lemmas) is
refused. -/
def allowedTheorem (env : Environment) (c : Lean.Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some idx => env.header.moduleNames[idx.toNat]! == `WenBridges.Common || env.isProjectionFn c

/-- Binder names and binder infos erased, metadata dropped: the comparison used for statements. -/
partial def canon : Expr → Expr
  | .forallE _ d b _ => .forallE `x (canon d) (canon b) .default
  | .lam _ d b _ => .lam `x (canon d) (canon b) .default
  | .app f a => .app (canon f) (canon a)
  | .mdata _ e => canon e
  | .letE _ t v b nd => .letE `x (canon t) (canon v) (canon b) nd
  | .proj s i e => .proj s i (canon e)
  | e => e

def isPremise (e : Expr) : MetaM Bool := do isProp (← inferType e)

/-- Reduce `left A B (intro A B x y) rest…` to `x rest…` (and `right` to `y rest…`) for each
`(left, right, intro)` given, and `Expr.proj` of Lean's `And.intro`. -/
def reduceProj (projs : List (Lean.Name × Lean.Name × Lean.Name)) (e : Expr) : Expr := Id.run do
  let f := e.getAppFn
  let args := e.getAppArgs
  for (l, r, intro) in projs do
    if (f.isConstOf l || f.isConstOf r) && args.size ≥ 3 && args[2]!.isAppOfArity intro 4 then
      let pick := if f.isConstOf l then args[2]!.getArg! 2 else args[2]!.getArg! 3
      return mkAppN pick (args.extract 3 args.size)
  match e with
  | .proj ``And i s => if s.isAppOfArity ``And.intro 4 then s.getArg! (2 + i) else e
  | _ => e

/-- Copied in spirit from `docs/design/formal-spine-review/tools/extract_laws.lean` (`norm`):
inline `let`, drop metadata, inline the declaration's own auxiliary constants (`self.match_1` …),
beta-reduce, and reduce the side's `And` projections of an explicit intro. -/
def norm (self : Lean.Name) (projs : List (Lean.Name × Lean.Name × Lean.Name)) (e : Expr) :
    MetaM Expr := do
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
  let e ← Core.transform e (post := fun e => return .done (reduceProj projs e))
  Core.betaReduce e

/-- Conclusion leaves along an `and`/`and.intro` tree (the extractor's `leaves`, with the `And`
of the side as a parameter). -/
partial def leaves (andN introN : Lean.Name) (ty pf : Expr) (path : String) :
    Array (String × Expr × Expr) :=
  if ty.isAppOfArity andN 2 && pf.isAppOfArity introN 4 then
    leaves andN introN (ty.getArg! 0) (pf.getArg! 2) (path ++ "1") ++
      leaves andN introN (ty.getArg! 1) (pf.getArg! 3) (path ++ "2")
  else #[(if path == "" then "·" else path, ty, pf)]

/-- Premise-usage reading of a theorem: (premise indices unused in the proof,
per conclusion leaf the premise indices it uses). -/
def reading (thm andN introN : Lean.Name) (projs : List (Lean.Name × Lean.Name × Lean.Name)) :
    MetaM (Array Nat × Array (String × Array Nat)) := do
  let some ci := (← getEnv).find? thm | throwError "bridge guard: {thm} not found"
  let some value := ci.value? (allowOpaque := true) | throwError "bridge guard: {thm} has no value"
  forallTelescope ci.type fun xs concl => do
    let body ← norm thm projs (mkAppN value xs).headBeta
    let mut unused := #[]
    let mut prems := #[]
    for i in [0:xs.size] do
      if ← isPremise xs[i]! then
        prems := prems.push i
        if !body.containsFVar xs[i]!.fvarId! then unused := unused.push i
    let mut out := #[]
    for (path, _, pf) in leaves andN introN concl body "" do
      out := out.push (path, prems.filter fun i => pf.containsFVar xs[i]!.fvarId!)
    return (unused, out)

def jstr (s : String) : Json := .str s
def jname (n : Lean.Name) : Json := .str n.toString

/-- Positions among `xs` of the arguments of `e`; each must be a variable of the telescope. -/
def argPositions (what : String) (xs : Array Expr) (e : Expr) : MetaM (Array Nat) := do
  let mut out := #[]
  for a in e.getAppArgs do
    match xs.findIdx? (· == a) with
    | some k => out := out.push k
    | none => throwError "bridge guard: {what}: argument {a} is not a variable of the telescope"
  return out

/-- Check a restated statement against the theorem it restates, and one side's entries against the
real telescope. The statement's value, with the bridge file's own entry predicates unfolded, must
be the theorem's type up to binder names and binder infos (no other unfolding, no coercion). Then,
binder by binder: exactly one entry has this side's index there; its sort agrees with the binder
(`premise` iff Prop-sorted); its name is the binder name in `names`; a premise's type is its
recorded entry predicate applied to variables of the telescope. The conclusion entry has index =
number of binders and the conclusion is its predicate so applied. Returns, for each premise and
the conclusion, its index and the binder positions of its arguments. -/
def checkStatement (wen : Bool) (stmt thm : Lean.Name) (entries : List SideEntry)
    (names : List Lean.Name) (ownPrefix : Lean.Name) : MetaM (List (Nat × Array Nat)) := do
  let env ← getEnv
  let side := sideName wen
  let some sci := env.find? stmt | throwError "bridge guard: {stmt} not found"
  let some tci := env.find? thm | throwError "bridge guard: {thm} not found"
  let some sv := sci.value? | throwError "bridge guard: {stmt} is not a definition"
  unless sci.levelParams.length == tci.levelParams.length do
    throwError "bridge guard: {stmt} and {thm} have different universe arity"
  let tty := tci.type.instantiateLevelParams tci.levelParams (sci.levelParams.map Level.param)
  let expanded ← deltaExpand sv (fun c => ownPrefix.isPrefixOf c)
  unless canon expanded == canon tty do
    throwError "bridge guard: the restated {stmt} is not the type of {thm}{indentExpr expanded}\nvs{indentExpr tty}"
  for e in entries do
    unless e.sort == "carrier" || e.sort == "premise" || e.sort == "conclusion" do
      throwError "bridge guard: unknown entry sort {e.sort}"
    if e.sort != "carrier" && (e.entry.isAnonymous || (env.find? e.entry).isNone) then
      throwError "bridge guard: {side} {e.sort} {e.name} has no restated entry predicate"
  forallTelescope sv fun xs concl => do
    let n := xs.size
    unless entries.length == n + 1 do
      throwError "bridge guard: {side}: {entries.length} entries for {n} binders and a conclusion"
    let mut out := []
    for i in [0:n] do
      let es := entries.filter (·.index == i)
      let some e := es.head? | throwError "bridge guard: {side} binder #{i} has no entry"
      unless es.length == 1 do throwError "bridge guard: {side} binder #{i} has {es.length} entries"
      let prem ← isPremise xs[i]!
      unless (e.sort == "premise") == prem && e.sort != "conclusion" do
        throwError "bridge guard: {side} entry {e.name} at #{i} is recorded as {e.sort}, the binder is {if prem then "a premise" else "a carrier"}"
      unless names[i]?.map (·.toString) == some e.name do
        throwError "bridge guard: {side} entry #{i} is named {e.name}, the binder is {names[i]?}"
      if prem then
        let ty ← inferType xs[i]!
        unless ty.getAppFn.isConstOf e.entry do
          throwError "bridge guard: {side} premise #{i} of {stmt} is not the recorded entry {e.entry}"
        out := out ++ [(i, ← argPositions s!"{side} premise #{i}" xs ty)]
    let some ce := entries.find? (·.sort == "conclusion")
      | throwError "bridge guard: {side}: no conclusion entry"
    unless ce.index == n do
      throwError "bridge guard: {side} conclusion index is {ce.index}, the telescope has {n} binders"
    unless concl.getAppFn.isConstOf ce.entry do
      throwError "bridge guard: conclusion of {stmt} is not the recorded entry {ce.entry}"
    out := out ++ [(n, ← argPositions s!"{side} conclusion" xs concl)]
    return out

/-- Point 4, mechanically: the type of `e.equiv` is `∀ carriers, wenEntry … ↔ daoEntry …` with no
Prop-sorted binder (so it is not stated under the hypotheses); the Wen side's arguments are
distinct binders of the equivalence, in the pattern the Wen statement uses for this entry
(`wenArgs`), and the Dao side's arguments are their image under the recorded correspondence, in
the pattern the Dao statement uses (`daoArgs`). -/
def checkEquiv (e : Entry) (wenArgs daoArgs : Array Nat) (wenToDao : Nat → Option Nat) :
    MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? e.equiv | throwError "bridge guard: {e.equiv} not found"
  unless ci matches .thmInfo _ do throwError "bridge guard: {e.equiv} is not a theorem"
  forallTelescope ci.type fun ys body => do
    for y in ys do
      if ← isPremise y then
        throwError "bridge guard: {e.equiv} has a hypothesis binder; an entry-wise equivalence is stated over the carriers only"
    unless body.isAppOfArity ``Iff 2 do throwError "bridge guard: {e.equiv} is not an Iff"
    let a := body.getArg! 0
    let b := body.getArg! 1
    unless a.getAppFn.isConstOf e.wenEntry do
      throwError "bridge guard: left side of {e.equiv} is not {e.wenEntry}"
    unless b.getAppFn.isConstOf e.daoEntry do
      throwError "bridge guard: right side of {e.equiv} is not {e.daoEntry}"
    let aPos ← argPositions s!"{e.equiv} (Wen side)" ys a
    let bPos ← argPositions s!"{e.equiv} (Dao side)" ys b
    unless aPos.size == wenArgs.size do
      throwError "bridge guard: {e.equiv} applies {e.wenEntry} to {aPos.size} arguments, the Wen statement to {wenArgs.size}"
    -- each binder of the equivalence stands for the Wen binder it is passed as
    let mut toWen : Array (Option Nat) := .replicate ys.size none
    for k in [0:aPos.size] do
      match toWen[aPos[k]!]! with
      | none => toWen := toWen.set! aPos[k]! (some wenArgs[k]!)
      | some w =>
        unless w == wenArgs[k]! do
          throwError "bridge guard: {e.equiv}: its Wen side does not follow the Wen statement's argument pattern"
    let used := toWen.filterMap id
    unless used.size == ys.size && used.toList.eraseDups.length == used.size do
      throwError "bridge guard: {e.equiv}: every binder must be a distinct argument of {e.wenEntry}"
    let mut image := #[]
    for k in bPos do
      let some w := toWen[k]! | throwError "bridge guard: {e.equiv}: unmapped binder"
      let some d := wenToDao w | throwError "bridge guard: Wen binder #{w} has no Dao counterpart"
      image := image.push d
    unless image == daoArgs do
      throwError "bridge guard: {e.equiv}: the Dao side's arguments {image} are not the image of the Wen side's under the entry correspondence ({daoArgs} in the Dao statement)"

/-- Point 5, mechanically: `n` is a theorem whose type is the constant `stmt`, whose closure
reaches every name in `uses` and does not reach `avoid`. -/
def checkTransport (n stmt avoid : Lean.Name) (uses : List Lean.Name) : MetaM Unit := do
  let env ← getEnv
  let some ci := env.find? n | throwError "bridge guard: {n} not found"
  unless ci matches .thmInfo _ do throwError "bridge guard: {n} is not a theorem"
  unless ci.type.isConstOf stmt do throwError "bridge guard: {n} does not state {stmt}"
  let r := reach env n
  for u in uses do
    unless r.contains u do throwError "bridge guard: transport {n} does not use {u}"
  if r.contains avoid then throwError "bridge guard: transport {n} reaches {avoid}"

/-- Run every mechanical check of a bridge; on success, write its record as JSON to
`$WEN_BRIDGES_REPORT_DIR/<id>.json` when that variable is set. -/
def run (s : Spec) (ownPrefix : Lean.Name) : MetaM Unit := do
  let env ← getEnv
  -- (2), (3), (7): the restated statements are the two theorems' types, and the recorded entries
  -- (positions, sorts, names, predicates) are the real telescopes
  let some dci := env.find? s.daoThm | throwError "bridge guard: {s.daoThm} not found"
  let some wsci := env.find? s.wenStatement | throwError "bridge guard: {s.wenStatement} not found"
  let some wsv := wsci.value? | throwError "bridge guard: {s.wenStatement} is not a definition"
  -- the export's binders are `x0, x1, …`: Wen names are checked against the restatement here and
  -- against the Wen source by the verifier
  let wenPat ← checkStatement true s.wenStatement s.wenThm (s.entries.map (·.side true))
    wsv.getForallBinderNames ownPrefix
  let daoPat ← checkStatement false s.daoStatement s.daoThm (s.entries.map (·.side false))
    dci.type.getForallBinderNames ownPrefix
  for (stmt, thm, n) in [(s.wenStatement, s.wenThm, s.wenStatementIsExport),
                         (s.daoStatement, s.daoThm, s.daoStatementIsDao)] do
    let some ci := env.find? n | throwError "bridge guard: {n} not found"
    unless ci.type.isConstOf stmt do throwError "bridge guard: {n} does not state {stmt}"
    let some v := ci.value? (allowOpaque := true) | throwError "bridge guard: {n} has no value"
    unless v.getAppFn.isConstOf thm && v.getAppNumArgs == 0 do
      throwError "bridge guard: {n} is not the bare constant {thm}"
  let wenToDao (i : Nat) : Option Nat := (s.entries.find? (·.wenIndex == i)).map (·.daoIndex)
  -- (4) every premise and the conclusion has an entry-wise equivalence of the right type
  let tied := s.entries.filter (·.sort != "carrier")
  for e in tied do
    if e.equiv.isAnonymous then throwError "bridge guard: entry {e.wenName} has no equivalence"
    let some (_, wa) := wenPat.find? (·.1 == e.wenIndex)
      | throwError "bridge guard: no Wen pattern for {e.wenName}"
    let some (_, da) := daoPat.find? (·.1 == e.daoIndex)
      | throwError "bridge guard: no Dao pattern for {e.daoName}"
    checkEquiv e wa da wenToDao
  let equivs := tied.map (·.equiv)
  -- (6) the entry-wise equivalences, data bridges and helpers reach neither theorem, nor any
  -- theorem declared outside this file and `WenBridges.Common` (projections excepted)
  let guarded := equivs ++ s.dataBridges.map (·.2.2) ++ s.helpers
  for n in guarded do
    let r := reach env n
    for bad in [s.wenThm, s.daoThm] do
      if r.contains bad then
        throwError "bridge guard: {n} reaches {bad}; an entry-wise equivalence must not use either theorem"
    for c in r do
      if let some (.thmInfo _) := env.find? c then
        unless allowedTheorem env c do
          throwError "bridge guard: {n} reaches the theorem {c}, declared outside this bridge and WenBridges.Common"
  -- (5) each transport states its statement, uses the other side's theorem and every
  -- equivalence, and does not use its own side's theorem
  checkTransport s.daoFromWen s.daoStatement s.daoThm (s.wenThm :: equivs)
  checkTransport s.wenFromDao s.wenStatement s.wenThm (s.daoThm :: equivs)
  -- (6) axioms of every bridge theorem
  let allThms := guarded ++ [s.daoFromWen, s.wenFromDao, s.wenStatementIsExport, s.daoStatementIsDao]
  let mut axJson := #[]
  for n in allThms do
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "bridge guard: {n} depends on axioms {ax}"
    axJson := axJson.push (Json.mkObj [("theorem", jname n), ("axioms", .arr #[])])
  -- usage cross-check under the entry correspondence. It compares the two proofs, not the two
  -- statements: recorded, never a failure of the bridge.
  let (wUnused, wLeaves) ← reading s.wenThm s.wenAnd s.wenAndIntro
    [(s.wenAndLeft, s.wenAndRight, s.wenAndIntro)]
  let (dUnused, dLeaves) ← reading s.daoThm ``And ``And.intro
    [(``And.left, ``And.right, ``And.intro)]
  let nameD (i : Nat) : String := ((s.entries.find? (·.daoIndex == i)).map (·.daoName)).getD s!"#{i}"
  let mapSet (a : Array Nat) : MetaM (Array Nat) := do
    let mut out := #[]
    for i in a do
      let some d := wenToDao i | throwError "bridge guard: Wen premise #{i} has no entry"
      out := out.push d
    return out.qsort (· < ·)
  let sortA (a : Array Nat) : Array Nat := a.qsort (· < ·)
  let wUnusedD ← mapSet wUnused
  let unusedAgree := wUnusedD == sortA dUnused
  let mut leafJson := #[]
  let mut leavesAgree := true
  for i in [0:max wLeaves.size dLeaves.size] do
    let wl := wLeaves[i]?
    let dl := dLeaves[i]?
    let wu ← match wl with
      | some (_, u) => mapSet u
      | none => pure #[]
    let du := match dl with
      | some (_, u) => sortA u
      | none => #[]
    let same := match wl, dl with
      | some (wp, _), some (dp, _) => wp == dp && wu == du
      | _, _ => false
    leavesAgree := leavesAgree && same
    leafJson := leafJson.push <| Json.mkObj [
      ("wen_path", match wl with | some (p, _) => jstr p | none => .null),
      ("dao_path", match dl with | some (p, _) => jstr p | none => .null),
      ("wen_premises_used_as_dao_names", .arr (wu.map (jstr ∘ nameD))),
      ("dao_premises_used", .arr (du.map (jstr ∘ nameD))),
      ("agree", .bool same)]
  let usageAgree := unusedAgree && leavesAgree
  unless usageAgree do
    IO.println s!"bridge {s.id}: premise usage differs across the two proofs (unused agree: {unusedAgree}, leaves agree: {leavesAgree}); recorded, not a failure"
  -- record
  let entryJson := s.entries.toArray.map fun e => Json.mkObj [
    ("sort", jstr e.sort),
    ("wen", Json.mkObj [("index", toJson e.wenIndex), ("name", jstr e.wenName),
                        ("restated_as", if e.wenEntry.isAnonymous then .null else jname e.wenEntry)]),
    ("dao", Json.mkObj [("index", toJson e.daoIndex), ("name", jstr e.daoName),
                        ("restated_as", if e.daoEntry.isAnonymous then .null else jname e.daoEntry)]),
    ("equivalence", if e.equiv.isAnonymous then .null else jname e.equiv)]
  let rec_ := Json.mkObj [
    ("id", jstr s.id),
    ("wen", Json.mkObj [("name_zh", jstr s.wenZh), ("name_en", jstr s.wenEn), ("unit", jstr s.wenUnit),
                        ("file", jstr s.wenFile), ("wen_core_file", jstr s.wenCoreFile),
                        ("exported_as", jname s.wenThm)]),
    ("dao", Json.mkObj [("name", jname s.daoThm), ("file", jstr s.daoFile)]),
    ("entries", .arr entryJson),
    ("bridge_theorems", Json.mkObj [
      ("1_data_bridges", .arr (s.dataBridges.toArray.map fun (w, d, t) =>
          Json.mkObj [("wen", jname w), ("lean_or_dao", jname d), ("theorem", jname t)])),
      ("1_helpers", .arr (s.helpers.toArray.map jname)),
      ("2_wen_statement", jname s.wenStatement),
      ("2_wen_statement_is_the_export", jname s.wenStatementIsExport),
      ("3_dao_statement", jname s.daoStatement),
      ("3_dao_statement_is_dao", jname s.daoStatementIsDao),
      ("4_entrywise_equivalences", .arr (equivs.toArray.map jname)),
      ("5_transports", Json.mkObj [("dao_from_wen", jname s.daoFromWen),
                                   ("wen_from_dao", jname s.wenFromDao)])]),
    ("guard", Json.mkObj [
      ("statements_match_theorem_types", .bool true),
      ("entries_match_both_telescopes", .bool true),
      ("equivalence_types_match_entries", .bool true),
      ("transports_state_the_statements_and_use_the_right_theorem", .bool true),
      ("equivalences_reach_no_outside_theorem", .bool true)]),
    ("axioms", .arr axJson),
    ("usage_cross_check", Json.mkObj [
      ("wen_unused_premises_as_dao_names", .arr (wUnusedD.map (jstr ∘ nameD))),
      ("dao_unused_premises", .arr ((sortA dUnused).map (jstr ∘ nameD))),
      ("leaves", .arr leafJson),
      ("agree", .bool usageAgree)])]
  if let some dir ← IO.getEnv "WEN_BRIDGES_REPORT_DIR" then
    IO.FS.writeFile (System.FilePath.mk dir / s!"{s.id}.json") (rec_.pretty ++ "\n")
  IO.println s!"bridge {s.id}: guard passed"

end Guard

end WenBridges
