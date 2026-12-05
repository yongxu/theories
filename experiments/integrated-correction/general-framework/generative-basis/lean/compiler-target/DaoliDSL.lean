import CompilerTarget
import Lean

/-!
# Daoli Isolated Surface DSL (`Daoli.DSL`)

Unilaterally imports `CompilerTarget` and `Lean` for surface-language syntax, macros,
elaboration, and compile-time provenance/Firewall-2/Rule-2 enforcement.
Never imported by `CompilerTarget`, `CompilerTarget.Periphery`, or `CompilerTarget.Way`.
-/

namespace Daoli.DSL

open Lean Elab Command
open Becoming.PremiseRecognition

abbrev CausalPolicy := ConstructiveSynthesis.ReflectiveCapture.CausalPolicy

structure Reading where
  src_span : String
  Δ_premise : List String
  «正读» : String
  «竞读» : String

structure Offer where
  text : String
  mechanism_hooks : List String := []

structure CheckedMonitor {S O : Type} (adopted : List Offer)
    (premise : (Nat → S) → Prop) (observe : S → O) where
  monitor : PremiseMonitor O
  sound : MonitorSound premise observe monitor

def CheckedMonitor.atTime {S O : Type} {p : (Nat → S) → Prop} {o : S → O}
    {vs : List Offer} (m : CheckedMonitor vs p o) (tr : Nat → S) (t : Nat) :
    Becoming.Undecided.Value :=
  monitorVerdict m.monitor (tracePrefix (upStreamOf o tr) t)

declare_syntax_cat prcPrem
syntax "(" binderIdent " : " term ")" : prcPrem
syntax binderIdent " : " term : prcPrem
syntax term : prcPrem

scoped syntax:10 (priority := high)
  "前[" sepBy(prcPrem, ";") "]" " ⊩ " term:10 : term

macro_rules
  | `(前[$ps:prcPrem;*] ⊩ $c) => do
    let mut body := c
    for p in ps.getElems.reverse do
      match p with
      | `(prcPrem| ($x:ident : $t:term))
      | `(prcPrem| $x:ident : $t:term) => body ← `(∀ ($x : $t), $body)
      | `(prcPrem| (_ : $t:term))
      | `(prcPrem| _ : $t:term) => body ← `($t → $body)
      | `(prcPrem| $t:term) => body ← `($t → $body)
      | _ => Macro.throwUnsupported
    return body

private inductive Grade where
  | reading | offer | empirical | observation
  deriving BEq, Inhabited

private structure Origin where
  grade : Grade
  decl : Name
  deriving BEq, Inhabited

private abbrev Marks := NameMap (Array Origin)
private abbrev Entry := Name × Origin

private def insertMark (marks : Marks) (e : Entry) : Marks :=
  let xs := marks.find? e.1 |>.getD #[]
  if xs.contains e.2 then marks else marks.insert e.1 (xs.push e.2)

/-- Propagate through kernel dependencies, including ordinary Lean aliases and
opaque proofs. Each pair of a declaration and an origin enters the worklist once. -/
private partial def closeMarks (env : Environment) (seeds : Marks) : Marks := Id.run do
  let users := env.checked.get.constants.foldStage2
    (fun (acc : NameMap (Array Name)) n ci => Id.run do
      let mut acc := acc
      for dep in ci.getUsedConstantsAsSet do
        acc := acc.insert dep ((acc.find? dep |>.getD #[]).push n)
      return acc) {}
  let mut marks := seeds
  let mut todo : Array Entry := #[]
  for (n, xs) in seeds do
    for x in xs do todo := todo.push (n, x)
  while !todo.isEmpty do
    let (n, x) := todo.back!
    todo := todo.pop
    for user in users.find? n |>.getD #[] do
      unless (marks.find? user |>.getD #[]).contains x do
        marks := insertMark marks (user, x)
        todo := todo.push (user, x)
  return marks

-- Compute export summaries while private implementation bodies are available.
private initialize provenance : PersistentEnvExtension Entry Entry Marks ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun modules =>
      pure <| modules.foldl (fun s es => es.foldl insertMark s) {}
    addEntryFn := insertMark
    exportEntriesFnEx := fun env seeds => Id.run do
      let mut entries := #[]
      for (n, xs) in closeMarks env seeds do
        unless env.isImportedConst n do
          for x in xs do entries := entries.push (n, x)
      return .uniform entries
  }

private partial def termRefs (tree : InfoTree) (acc : NameSet) : NameSet := Id.run do
  match tree with
  | .hole _ => return acc
  | .context _ t => return termRefs t acc
  | .node i ts =>
    let acc := match i with
      | .ofTermInfo ti => acc ++ ti.expr.getUsedConstantsAsSet
      | _ => acc
    return ts.foldl (fun s t => termRefs t s) acc

private partial def collectAdoptedOffers (closed : Marks) (e : Expr) :
    MetaM (NameSet × Array String) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``List.nil 1 then
    return ({}, #[])
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← Meta.withTransparency .reducible (Meta.whnf (e.getArg! 1))
    let tl := e.getArg! 2
    let (allowed, invalid) ← collectAdoptedOffers closed tl
    match hd.consumeMData.getAppFn.constName? with
    | some c =>
      if (closed.find? c |>.getD #[]).contains ⟨.offer, c⟩ then
        return (allowed.insert c, invalid)
      else
        return (allowed, invalid.push (toString c))
    | none =>
      return (allowed, invalid.push "<non-offer>")
  else
    return ({}, #[])

private inductive Check where
  | plain
  | source (grade : Grade)
  | law (std3 : Bool)
  | runMonitor
  | measurement (adopted : Array Ident)

-- Check both the elaboration and the stored declaration. The former preserves
-- dependencies in DSL subterms that elaboration removes from the final expression.
private def declareChecked (n : Ident) (cmd : Command) (check : Check) :
    CommandElabM Unit := do
  let old ← getEnv
  try
    let trees ← getResetInfoTrees
    try
      withoutCommandIncrementality true <| withEnableInfoTree true <|
        withScope (fun s => { s with opts := Elab.async.set s.opts false }) <|
          elabCommand cmd
      if (← get).messages.hasErrors then
        setEnv old
        return
      let decl ← resolveGlobalConstNoOverload n
      let env ← getEnv
      let closed := closeMarks env (provenance.getState env)
      let info := (← getInfoState).substituteLazy.get
      let refs := info.trees.foldl
        (fun acc t => termRefs (t.substitute info.assignment) acc)
        (({} : NameSet).insert decl)
      let mut own := #[]
      for r in refs do
        for x in closed.find? r |>.getD #[] do
          unless own.contains x do own := own.push x

      match check with
      | .law _ | .measurement _ | .runMonitor =>
        if let some x := own.find? (·.grade == .reading) then
          throwErrorAt n "E-READ-IMPORT: {x.decl}"
      | _ => pure ()

      match check with
      | .plain => pure ()
      | .source g => own := own.push ⟨g, decl⟩
      | .runMonitor =>
        let ci ← getConstInfo decl
        let some val := ci.value?
          | throwErrorAt n "expected definition for runMonitor"
        let (oName?, allowed, invalid) ← liftTermElabM do
          Meta.lambdaTelescope val fun _ body => do
            let body := body.consumeMData
            unless body.isAppOfArity ``CheckedMonitor.atTime 8 do
              throwErrorAt n "expected CheckedMonitor.atTime application"
            let oExpr := body.getArg! 3
            let vsExpr := body.getArg! 4
            let oName? := oExpr.consumeMData.getAppFn.constName?
            let (allowed, invalid) ← collectAdoptedOffers closed vsExpr
            return (oName?, allowed, invalid)
        let some o := oName?
          | throwErrorAt n "UNMONITORED: expected a declared observation map"
        unless (closed.find? o |>.getD #[]).contains ⟨.observation, o⟩ do
          throwErrorAt n "UNMONITORED: {o} is not a declared observation map"
        for x in own do
          if x.grade == .offer && !allowed.contains x.decl then
            throwErrorAt n "E-FW2-TAINT-DROP: {x.decl}"
        if let some (bad : String) := invalid[0]? then
          throwErrorAt n "expected a declared offer: {bad}"
        own := own.push ⟨.empirical, decl⟩
      | .law std3 =>
        if let some x := own.find? (·.grade != .observation) then
          throwErrorAt n "non-S1 dependency: {x.decl}"
        for ax in ← collectAxioms decl do
          unless std3 && #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwErrorAt n "axiom outside the declared law profile: {ax}"
      | .measurement ids =>
        let mut t := (← getConstInfo decl).type
        while t.isForall do t := t.bindingBody!
        let some o := t.appArg!.getAppFn.constName?
          | throwErrorAt n "UNMONITORED: expected a declared observation map"
        unless (closed.find? o |>.getD #[]).contains ⟨.observation, o⟩ do
          throwErrorAt n "UNMONITORED: {o} is not a declared observation map"
        let mut allowed : NameSet := {}
        for id in ids do
          let v ← resolveGlobalConstNoOverload id
          unless (closed.find? v |>.getD #[]).contains ⟨.offer, v⟩ do
            throwErrorAt id "expected a declared offer"
          allowed := allowed.insert v
        for x in own do
          if x.grade == .offer && !allowed.contains x.decl then
            throwErrorAt n "E-FW2-TAINT-DROP: {x.decl}"
        own := own.push ⟨.empirical, decl⟩

      for x in own do modifyEnv (provenance.addEntry · (decl, x))
    finally
      modifyInfoState fun s => { s with trees := trees ++ s.trees }
  catch e =>
    setEnv old
    throw e

scoped macro "系 " bs:bracketedBinder+ : command => `(variable $bs*)

scoped syntax withPosition("系 " ident " : " term) : command
macro_rules
  | `(系 $n : $t) => `(variable ($n : $t))

scoped syntax withPosition("系 " ident " : " term " := " term) : command
scoped syntax withPosition("系 " ident " := " term) : command
elab_rules : command
  | `(系 $n : $t := $v) => do declareChecked n (← `(def $n : $t := $v)) .plain
  | `(系 $n := $v) => do declareChecked n (← `(def $n := $v)) .plain

private def suffixed (n : Ident) (s : String) : Ident :=
  mkIdentFrom n (n.getId.appendAfter s)

-- The auxiliary coupling and handoff declarations return structures. Their
-- outer binders are the section parameters generalized by Lean.
private def sectionRef (id : Ident) : CommandElabM Term := do
  let cn ← resolveGlobalConstNoOverload id
  let mut t := (← getConstInfo cn).type
  let mut args : Array Term := #[]
  while t.isForall do
    let arg ← if t.binderInfo.isInstImplicit then `(inferInstance)
      else pure (⟨(mkIdentFrom id t.bindingName!).raw⟩ : Term)
    args := args.push arg
    t := t.bindingBody!
  `(@$id $args*)

private def atomicDecls (act : CommandElabM Unit) : CommandElabM Unit := do
  let old ← getEnv
  try
    act
    if (← get).messages.hasErrors then setEnv old
  catch e =>
    setEnv old
    throw e

scoped syntax withPosition("耦 " ident " := " term " ⊗[" term "] " term
  (" using " term ", " term)?) : command
elab_rules : command
  | `(耦 $n := $l ⊗[$a] $r $[using $m, $h]?) => atomicDecls do
    let m := m.getD (mkIdentFrom n `M)
    let h := h.getD (mkIdentFrom n `hI)
    let sys := suffixed n "_sys"
    declareChecked sys
      (← `(abbrev $sys := Daoli.Target.coupledPairScale $m $h $l $r)) .plain
    unless (← get).messages.hasErrors do
      let applied ← sectionRef sys
      declareChecked n (← `(abbrev $n := ($applied).toProcess $a)) .plain

scoped syntax withPosition("映[obs] " ident " : " term:26 " → " term " := " term) :
  command
scoped syntax withPosition("映[模] " ident " : " term " ⟶[" term "] " term " := " term) :
  command
scoped syntax withPosition("映[撤] " ident " : " term:26 " → " term " := " term
  " revocable[" term "," term "," term "," term "] " "by " tacticSeq) : command
elab_rules : command
  | `(映[obs] $n : $s → $o := $f) => do
    declareChecked n (← `(def $n : $s → $o := $f)) (.source .observation)
  | `(映[模] $n : $p ⟶[$m] $q := $v) => do
    declareChecked n
      (← `(def $n : Becoming.Kernel.Enriched.VSimulation $m $p $q := $v)) .plain
  | `(映[撤] $n : $c → $s := $f revocable[$p,$q,$s₀,$c₀] by $pf) => atomicDecls do
    let cert := suffixed n "_handoff"
    declareChecked cert (← `(def $cert : Daoli.Target.HandoffMap $p $q $s₀ $c₀ :=
      ⟨($f : $c → $s), by $pf⟩)) .plain
    unless (← get).messages.hasErrors do
      let applied ← sectionRef cert
      declareChecked n (← `(def $n := ($applied).proj)) .plain

scoped macro atomic("策" notFollowedBy(ident " := ")) : term =>
  `(Daoli.DSL.CausalPolicy)

scoped syntax withPosition("策 " ident " := " term) : command
elab_rules : command
  | `(策 $n := $v) => do
    declareChecked n (← `(def $n : Daoli.DSL.CausalPolicy := $v)) .plain

declare_syntax_cat prcProfile
syntax "[S1/0ax]" : prcProfile
syntax "[S1/Std3]" : prcProfile

scoped syntax withPosition("律 " ident (prcProfile)? bracketedBinder*
  " : " term " := " term) : command
elab_rules : command
  | `(律 $n $[$profile:prcProfile]? $bs:bracketedBinder* : $t := $v) => do
    let std3 := profile.any fun p => p.raw[0].getAtomVal == "[S1/Std3]"
    declareChecked n (← `(theorem $n $bs* : $t := $v)) (.law std3)

scoped syntax withPosition("测 " ident (" adopting[" ident,+ "]")? " : " term
  " via " term "," term " := " term) : command
elab_rules : command
  | `(测 $n $[adopting[$vs:ident,*]]? : $p via $o, $m := $h) => do
    let ids := vs.map (·.getElems) |>.getD #[]
    declareChecked n
      (← `(def $n : CheckedMonitor [$ids,*] $p $o := ⟨$m, $h⟩))
      (.measurement ids)

scoped syntax withPosition("监 " ident " : " term " via " term "," term " := " term) :
  command
macro_rules
  | `(监 $n : $p via $o, $m := $h) => `(测 $n : $p via $o, $m := $h)

scoped syntax withPosition("行 " ident " := " term " from " term " via " term " to " term) :
  command
elab_rules : command
  | `(行 $n := $p from $s via $acts to $t) => do
    declareChecked n (← `(def $n : Prop := Generative.Trace $p $s $acts $t)) .plain

scoped syntax withPosition("行(监 " term ") " ident " := " term " at " term) : command
elab_rules : command
  | `(行(监 $m) $n := $tr at $t) => do
    declareChecked n (← `(def $n := CheckedMonitor.atTime $m $tr $t)) .runMonitor

scoped elab "读 " n:ident " {" &"src_span" " := " src:str ","
    &"Δ_premise" " := " "[" delta:str,+ "]" "," "正读" " := " pos:str ","
    "竞读" " := " rival:str "}" : command => do
  for s in #[src, pos, rival] ++ delta.getElems do
    if s.getString.trimAscii.isEmpty then throwErrorAt s "empty reading field"
  declareChecked n (← `(def $n : Reading := ⟨$src, [$delta,*], $pos, $rival⟩))
    (.source .reading)

declare_syntax_cat prcOfferField
syntax ident " := " term : prcOfferField

scoped syntax "愿 " ident " {" sepBy1(prcOfferField, ",") "}" : command
elab_rules : command
  | `(愿 $n { $fields:prcOfferField,* }) => do
    let mut fs : Array (TSyntax `Lean.Parser.Term.structInstField) := #[]
    for field in fields.getElems do
      let `(prcOfferField| $k:ident := $v:term) := field | throwUnsupportedSyntax
      if k.getId == `lean_anchors then
        throwErrorAt k "STRATUM3_LEAN_ANCHOR_FORBIDDEN"
      fs := fs.push (← `(Lean.Parser.Term.structInstField| $k:ident := $v))
    declareChecked n (← `(def $n : Offer := { $fs:structInstField,* })) (.source .offer)

end Daoli.DSL
