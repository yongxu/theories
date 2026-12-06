import CompilerTarget
import DaoliDSL.Notation
import DaoliDSL.Glyphs
import DaoliDSL.Object
import Lean

/-!
# Daoli Isolated Surface DSL (`Daoli.DSL`)

Unilaterally imports `CompilerTarget`, `DaoliDSL.Notation`, `DaoliDSL.Glyphs`, `DaoliDSL.Object`, and `Lean`
for surface-language syntax, macros, elaboration, zero-constant `MetadataExt` (`愿 [S3]` / `读 [U]`),
Chinese tactic aliases, bare CJK `wenIdent` heads, and compile-time provenance/Firewall-2/Rule-2 enforcement.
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
  deriving Repr, Inhabited, BEq

structure Offer where
  text : String
  mechanism_hooks : List String := []
  deriving Repr, Inhabited, BEq

structure CheckedMonitor {S O : Type} (adopted : List Name)
    (premise : (Nat → S) → Prop) (observe : S → O) where
  monitor : PremiseMonitor O
  sound : MonitorSound premise observe monitor

def CheckedMonitor.atTime {S O : Type} {p : (Nat → S) → Prop} {o : S → O}
    {vs : List Name} (m : CheckedMonitor vs p o) (tr : Nat → S) (t : Nat) :
    Becoming.Undecided.Value :=
  monitorVerdict m.monitor (tracePrefix (upStreamOf o tr) t)

private inductive Grade where
  | reading | offer | empirical | observation
  deriving BEq, Inhabited

private def Grade.label : Grade → String
  | .reading => "reading"
  | .offer => "offer"
  | .empirical => "empirical"
  | .observation => "observation"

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

private inductive MetadataEntry where
  | offer (name : Name) (val : Offer)
  | reading (name : Name) (val : Reading)
  deriving Inhabited, BEq

private structure MetadataState where
  offers : NameMap Offer := {}
  readings : NameMap Reading := {}
  localEntries : Array MetadataEntry := #[]
  deriving Inhabited

private def insertMetadataImported (s : MetadataState) (e : MetadataEntry) : MetadataState :=
  match e with
  | .offer n v => { s with offers := s.offers.insert n v }
  | .reading n v => { s with readings := s.readings.insert n v }

private def insertMetadataLocal (s : MetadataState) (e : MetadataEntry) : MetadataState :=
  let s := insertMetadataImported s e
  { s with localEntries := s.localEntries.push e }

-- Zero-constant metadata extension for Stratum-3 `愿 [S3]` offers and Stratum-U `读 [U]` readings.
private initialize metadataExt : PersistentEnvExtension MetadataEntry MetadataEntry MetadataState ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun modules =>
      pure <| modules.foldl (fun s es => es.foldl insertMetadataImported s) {}
    addEntryFn := insertMetadataLocal
    exportEntriesFnEx := fun _ s => .uniform s.localEntries
  }

/-- Public read-only provenance lookup returning `(gradeStr, originDecl)` pairs for `n`. -/
def provenanceOf (env : Environment) (n : Name) : Array (String × Name) := Id.run do
  let mut out : Array (String × Name) := #[]
  for o in (provenance.getState env).find? n |>.getD #[] do
    let pair := (o.grade.label, o.decl)
    unless out.contains pair do out := out.push pair
  let metaState := metadataExt.getState env
  if metaState.offers.contains n then
    let pair := ("offer", n)
    unless out.contains pair do out := out.push pair
  if metaState.readings.contains n then
    let pair := ("reading", n)
    unless out.contains pair do out := out.push pair
  return out

private partial def resolveMetaName {α : Type} (m : NameMap α) (currNs : Name) (raw : Name) : Option Name :=
  if currNs.isAnonymous then
    if m.contains raw then some raw else none
  else
    let qualified := currNs ++ raw
    if m.contains qualified then some qualified
    else resolveMetaName m currNs.getPrefix raw

private partial def termRefs (tree : InfoTree) (acc : NameSet) : NameSet := Id.run do
  match tree with
  | .hole _ => return acc
  | .context _ t => return termRefs t acc
  | .node i ts =>
    let acc := match i with
      | .ofTermInfo ti => acc ++ ti.expr.getUsedConstantsAsSet
      | _ => acc
    return ts.foldl (fun s t => termRefs t s) acc

private partial def extractStrLit (e : Expr) : MetaM String := do
  let e ← Meta.whnf e
  match e with
  | .lit (.strVal s) => return s
  | _ =>
    if e.isAppOfArity ``String.append 2 then
      return (← extractStrLit (e.getArg! 0)) ++ (← extractStrLit (e.getArg! 1))
    throwError "expected string literal"

private partial def extractStrList (e : Expr) : MetaM (List String) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``List.nil 1 then
    return []
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← extractStrLit (e.getArg! 1)
    let tl ← extractStrList (e.getArg! 2)
    return hd :: tl
  else
    throwError "expected list of string literals"

private partial def extractNatLit (e : Expr) : MetaM Nat := do
  let e ← Meta.whnf e
  match e with
  | .lit (.natVal n) => return n
  | _ =>
    if e.isAppOfArity ``Nat.zero 0 then
      return 0
    else if e.isAppOfArity ``Nat.succ 1 then
      return (← extractNatLit (e.getArg! 0)) + 1
    throwError "expected Nat literal"

private partial def extractNameLit (e : Expr) : MetaM Name := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``Name.anonymous 0 then
    return .anonymous
  else if e.isAppOfArity ``Name.str 2 then
    return .str (← extractNameLit (e.getArg! 0)) (← extractStrLit (e.getArg! 1))
  else if e.isAppOfArity ``Name.num 2 then
    return .num (← extractNameLit (e.getArg! 0)) (← extractNatLit (e.getArg! 1))
  else if e.isAppOfArity ``Name.mkSimple 1 then
    return .mkSimple (← extractStrLit (e.getArg! 0))
  else
    throwError "expected Name literal"

private partial def collectAdoptedOffers (env : Environment) (e : Expr) :
    MetaM (NameSet × Array String) := do
  let e ← Meta.whnf e
  if e.isAppOfArity ``List.nil 1 then
    return ({}, #[])
  else if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    let tl := e.getArg! 2
    let (allowed, invalid) ← collectAdoptedOffers env tl
    try
      let c ← extractNameLit hd
      if (metadataExt.getState env).offers.contains c then
        return (allowed.insert c, invalid)
      else
        return (allowed, invalid.push (toString c))
    catch _ =>
      return (allowed, invalid.push "<non-offer>")
  else
    return ({}, #[])

private partial def collectIdentRefs (stx : Syntax) (acc : Array Ident := #[]) : Array Ident :=
  match stx with
  | .ident .. => acc.push ⟨stx⟩
  | .node _ _ args => args.foldl (fun a child => collectIdentRefs child a) acc
  | _ => acc

private inductive Check where
  | plain
  | source (grade : Grade)
  | law (std3 : Bool)
  | runMonitor
  | measurement (adopted : Array Ident)
  | boundedEmp (adopted : Array Ident)

private def resolveDeclaredOffers (env : Environment) (currNs : Name) (ids : Array Ident) :
    CommandElabM (Array Name × NameSet) := do
  let offers := (metadataExt.getState env).offers
  let mut resolved : Array Name := #[]
  let mut allowed : NameSet := {}
  for id in ids do
    let some v := resolveMetaName offers currNs id.getId
      | throwErrorAt id "expected a declared offer"
    unless allowed.contains v do
      resolved := resolved.push v
      allowed := allowed.insert v
  return (resolved, allowed)

private def precheckMetadataRefs (n : Ident) (cmd : Command) (check : Check)
    (allowedOffers : NameSet) : CommandElabM Unit := do
  let env ← getEnv
  let currNs ← getCurrNamespace
  let metaState := metadataExt.getState env
  let identRefs := collectIdentRefs cmd
  for id in identRefs do
    if id.getId != n.getId then
      if let some rName := resolveMetaName metaState.readings currNs id.getId then
        match check with
        | .law _ | .measurement _ | .runMonitor | .boundedEmp _ =>
          throwErrorAt id "E-READ-IMPORT: {rName}"
        | _ => pure ()
      if let some oName := resolveMetaName metaState.offers currNs id.getId then
        match check with
        | .law _ =>
          throwErrorAt id "non-S1 dependency: {oName}"
        | .measurement _ | .runMonitor | .boundedEmp _ =>
          unless allowedOffers.contains oName do
            throwErrorAt id "E-FW2-TAINT-DROP: {oName}"
        | _ => pure ()

-- Check both the elaboration and the stored declaration. The former preserves
-- dependencies in DSL subterms that elaboration removes from the final expression.
private def declareChecked (n : Ident) (cmd : Command) (check : Check) :
    CommandElabM Unit := do
  let old ← getEnv
  try
    let currNs ← getCurrNamespace
    let (adoptedNames, preAllowed) ← match check with
      | .measurement ids | .boundedEmp ids => resolveDeclaredOffers old currNs ids
      | _ => pure (#[], {})
    precheckMetadataRefs n cmd check preAllowed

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
      | .law _ | .measurement _ | .runMonitor | .boundedEmp _ =>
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
            let (allowed, invalid) ← collectAdoptedOffers env vsExpr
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
      | .measurement _ =>
        let mut t := (← getConstInfo decl).type
        while t.isForall do t := t.bindingBody!
        let some o := t.appArg!.getAppFn.constName?
          | throwErrorAt n "UNMONITORED: expected a declared observation map"
        unless (closed.find? o |>.getD #[]).contains ⟨.observation, o⟩ do
          throwErrorAt n "UNMONITORED: {o} is not a declared observation map"
        for x in own do
          if x.grade == .offer && !preAllowed.contains x.decl then
            throwErrorAt n "E-FW2-TAINT-DROP: {x.decl}"
        for v in adoptedNames do
          let orig : Origin := ⟨.offer, v⟩
          unless own.contains orig do own := own.push orig
        own := own.push ⟨.empirical, decl⟩
      | .boundedEmp _ =>
        for x in own do
          if x.grade == .offer && !preAllowed.contains x.decl then
            throwErrorAt n "E-FW2-TAINT-DROP: {x.decl}"
        for v in adoptedNames do
          let orig : Origin := ⟨.offer, v⟩
          unless own.contains orig do own := own.push orig
        own := own.push ⟨.empirical, decl⟩

      for x in own do modifyEnv (provenance.addEntry · (decl, x))
    finally
      modifyInfoState fun s => { s with trees := trees ++ s.trees }
  catch e =>
    setEnv old
    throw e

/-! ## `wenIdent` Parser for Bare CJK Declaration Heads -/

private def isHan (c : Char) : Bool :=
  let n := c.toNat
  (0x4E00 ≤ n && n ≤ 0x9FFF) ||
  (0x3400 ≤ n && n ≤ 0x4DBF) ||
  (0xF900 ≤ n && n ≤ 0xFAFF) ||
  (0x20000 ≤ n && n ≤ 0x2A6DF)

private def isWenIdRest (c : Char) : Bool :=
  isHan c || Parser.isIdRest c

partial def wenIdentFn : Parser.ParserFn := fun c s =>
  let i := s.pos
  if h : c.atEnd i then s.mkEOIError ["identifier"]
  else
    let curr := c.get' i h
    if Parser.isIdFirst curr || Parser.isIdBeginEscape curr then
      Parser.identFn c s
    else if isHan curr then
      let startPos := i
      let s := Parser.takeWhileFn isWenIdRest c (s.next' c i h)
      let stopPos := s.pos
      let rawVal := c.substring startPos stopPos
      let val := Name.mkSimple (c.extract startPos stopPos)
      let s := Parser.whitespace c s
      let trailingStopPos := s.pos
      let leading := c.mkEmptySubstringAt startPos
      let trailing := c.substring (startPos := stopPos) (stopPos := trailingStopPos)
      let info := SourceInfo.original leading startPos trailing stopPos
      s.pushSyntax (mkIdent info rawVal val)
    else
      s.mkUnexpectedError "expected identifier"

def wenIdentNoAntiquot : Parser.Parser := {
  info := { firstTokens := .epsilon }
  fn := wenIdentFn
}

def wenIdent : Parser.Parser :=
  Parser.withAntiquot (Parser.mkAntiquot "ident" identKind (anonymous := true)) wenIdentNoAntiquot

@[combinator_formatter wenIdentNoAntiquot]
def wenIdentNoAntiquot.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.identNoAntiquot.formatter

@[combinator_parenthesizer wenIdentNoAntiquot]
def wenIdentNoAntiquot.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.identNoAntiquot.parenthesizer

/-! ## Core Surface Commands (`系` / `耦` / `映` / `策` / `律` / `测` / `监` / `行`) -/

scoped macro "系 " bs:bracketedBinder+ : command => `(variable $bs*)

scoped syntax withPosition("系 " wenIdent " : " term) : command
macro_rules
  | `(系 $n : $t) => `(variable ($n : $t))

scoped syntax withPosition("系 " wenIdent " : " term " := " term) : command
scoped syntax withPosition("系 " wenIdent " := " term) : command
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

scoped syntax withPosition("耦 " wenIdent " := " term " ⊗[" term "] " term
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

scoped syntax withPosition("映[obs] " wenIdent " : " term:26 " → " term " := " term) :
  command
scoped syntax withPosition("映[模] " wenIdent " : " term " ⟶[" term "] " term " := " term) :
  command
scoped syntax withPosition("映[撤] " wenIdent " : " term:26 " → " term " := " term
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

scoped syntax withPosition("策 " wenIdent " := " term) : command
elab_rules : command
  | `(策 $n := $v) => do
    declareChecked n (← `(def $n : Daoli.DSL.CausalPolicy := $v)) .plain

declare_syntax_cat prcProfile
syntax "[S1/0ax]" : prcProfile
syntax "[S1/Std3]" : prcProfile

private def isStd3Profile (p1 p2 : Option (TSyntax `prcProfile)) : Bool :=
  (p1.any fun p => p.raw[0].getAtomVal == "[S1/Std3]") ||
  (p2.any fun p => p.raw[0].getAtomVal == "[S1/Std3]")

scoped syntax withPosition("律 " (atomic(prcProfile))? wenIdent (prcProfile)? bracketedBinder*
  " : " term " := " term) : command
elab_rules : command
  | `(律 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* : $t := $v) => do
    let std3 := isStd3Profile p1 p2
    declareChecked n (← `(theorem $n $bs* : $t := $v)) (.law std3)

private partial def nameToTerm (n : Name) : CommandElabM Term := do
  match n with
  | .anonymous => `(Lean.Name.anonymous)
  | .str p s =>
    let pt ← nameToTerm p
    let st := Syntax.mkStrLit s
    `(Lean.Name.str $pt $st)
  | .num p k =>
    let pt ← nameToTerm p
    let kt := Syntax.mkNumLit (toString k)
    `(Lean.Name.num $pt $kt)

scoped syntax withPosition("测 " wenIdent (" adopting[" wenIdent,+ "]")? " : " term
  " via " term "," term " := " term) : command
elab_rules : command
  | `(测 $n $[adopting[$vs,*]]? : $p via $o, $m := $h) => do
    let ids := vs.map (·.getElems) |>.getD #[]
    let env ← getEnv
    let currNs ← getCurrNamespace
    let (resolved, _) ← resolveDeclaredOffers env currNs ids
    let nameTerms ← resolved.mapM nameToTerm
    declareChecked n
      (← `(def $n : CheckedMonitor [$nameTerms,*] $p $o := ⟨$m, $h⟩))
      (.measurement ids)

scoped syntax withPosition("监 " wenIdent " : " term " via " term "," term " := " term) :
  command
macro_rules
  | `(监 $n : $p via $o, $m := $h) => `(测 $n : $p via $o, $m := $h)

scoped syntax withPosition("行 " wenIdent " := " term " from " term " via " term " to " term) :
  command
elab_rules : command
  | `(行 $n := $p from $s via $acts to $t) => do
    declareChecked n (← `(def $n : Prop := Generative.Trace $p $s $acts $t)) .plain

scoped syntax withPosition("行(监 " term ") " wenIdent " := " term " at " term) : command
elab_rules : command
  | `(行(监 $m) $n := $tr at $t) => do
    declareChecked n (← `(def $n := CheckedMonitor.atTime $m $tr $t)) .runMonitor

/-! ## Additional Surface Commands (`界` / `构` / `型` / `定` / `限 [用]`) -/

declare_syntax_cat prcCtor
syntax (ppDedent(ppLine) "| " wenIdent bracketedBinder* (" : " term)?) : prcCtor

private def elabStructDecl (std3 : Bool) (n : Ident)
    (bs : TSyntaxArray `Lean.Parser.Term.bracketedBinder)
    (t : Option Term) (fs : TSyntax `Lean.Parser.Command.structFields) : CommandElabM Unit := do
  let ctorNone : Option (TSyntax `Lean.Parser.Command.structCtor) := none
  let cmd ← if std3 then `(structure $n $bs* $[: $t]? where $[$ctorNone]? $fs)
            else `(set_option genInjectivity false in structure $n $bs* $[: $t]? where $[$ctorNone]? $fs)
  declareChecked n cmd (.law std3)

private def elabInductiveDecl (std3 : Bool) (n : Ident)
    (bs : TSyntaxArray `Lean.Parser.Term.bracketedBinder)
    (t : Option Term) (cs : TSyntaxArray `prcCtor) : CommandElabM Unit := do
  let mut ctors : Array (TSyntax `Lean.Parser.Command.ctor) := #[]
  for c in cs do
    match c with
    | `(prcCtor| | $cid:ident $cbs:bracketedBinder* $[: $ct]?) =>
      let sig ← if let some ct := ct then
        `(Lean.Parser.Command.optDeclSig| $cbs* : $ct)
      else
        `(Lean.Parser.Command.optDeclSig| $cbs*)
      let rawCtor := mkNode ``Lean.Parser.Command.ctor
        #[mkNullNode, mkAtom "| ", mkNullNode, cid.raw, sig.raw]
      ctors := ctors.push ⟨rawCtor⟩
    | _ => throwUnsupportedSyntax
  let cmd ← if std3 then `(inductive $n $bs* $[: $t]? where $ctors*)
            else `(set_option genInjectivity false in inductive $n $bs* $[: $t]? where $ctors*)
  declareChecked n cmd (.law std3)

scoped syntax withPosition("定 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " := " term) : command
elab_rules : command
  | `(定 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? := $v) => do
    let std3 := isStd3Profile p1 p2
    let cmd ← if std3 then `(def $n $bs* $[: $t]? := $v)
              else `(set_option genInjectivity false in def $n $bs* $[: $t]? := $v)
    declareChecked n cmd (.law std3)

scoped syntax withPosition("界 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " := " term) : command
scoped syntax withPosition("界 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " where " Lean.Parser.Command.structFields) : command
scoped syntax withPosition("界 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " 曰 " Lean.Parser.Command.structFields) : command
elab_rules : command
  | `(界 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? := $v) => do
    let std3 := isStd3Profile p1 p2
    let cmd ← if std3 then `(def $n $bs* $[: $t]? := $v)
              else `(set_option genInjectivity false in def $n $bs* $[: $t]? := $v)
    declareChecked n cmd (.law std3)
  | `(界 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? where $fs) => do
    elabStructDecl (isStd3Profile p1 p2) n bs t fs
  | `(界 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? 曰 $fs) => do
    elabStructDecl (isStd3Profile p1 p2) n bs t fs

scoped syntax withPosition("构 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " where " Lean.Parser.Command.structFields) : command
scoped syntax withPosition("构 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " 曰 " Lean.Parser.Command.structFields) : command
elab_rules : command
  | `(构 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? where $fs) => do
    elabStructDecl (isStd3Profile p1 p2) n bs t fs
  | `(构 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? 曰 $fs) => do
    elabStructDecl (isStd3Profile p1 p2) n bs t fs

scoped syntax withPosition("型 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " where " prcCtor*) : command
scoped syntax withPosition("型 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " 曰 " prcCtor*) : command
scoped syntax withPosition("型 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " := " prcCtor*) : command
elab_rules : command
  | `(型 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? where $cs:prcCtor*) => do
    elabInductiveDecl (isStd3Profile p1 p2) n bs t cs
  | `(型 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? 曰 $cs:prcCtor*) => do
    elabInductiveDecl (isStd3Profile p1 p2) n bs t cs
  | `(型 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? := $cs:prcCtor*) => do
    elabInductiveDecl (isStd3Profile p1 p2) n bs t cs

declare_syntax_cat prcYongTag
syntax "[用]" : prcYongTag

scoped syntax withPosition("限 " prcYongTag wenIdent (" adopting[" wenIdent,+ "]")?
  bracketedBinder* (" : " term)? " := " term) : command
scoped syntax withPosition("限 " (atomic(prcProfile))? wenIdent (prcProfile)?
  bracketedBinder* (" : " term)? " := " term) : command
elab_rules : command
  | `(限 $_:prcYongTag $n $[adopting[$vs,*]]? $bs:bracketedBinder* $[: $t]? := $v) => do
    let ids := vs.map (·.getElems) |>.getD #[]
    declareChecked n (← `(def $n $bs* $[: $t]? := $v)) (.boundedEmp ids)
  | `(限 $[$p1:prcProfile]? $n $[$p2:prcProfile]? $bs:bracketedBinder* $[: $t]? := $v) => do
    let std3 := isStd3Profile p1 p2
    let cmd ← if std3 then `(def $n $bs* $[: $t]? := $v)
              else `(set_option genInjectivity false in def $n $bs* $[: $t]? := $v)
    declareChecked n cmd (.law std3)

/-! ## Zero-Constant `MetadataExt` Commands (`读 [U]` & `愿 [S3]`) + Inspection -/

private def checkUnusedMetaName (n : Ident) (decl : Name) : CommandElabM Unit := do
  let env ← getEnv
  if (env.find? decl).isSome then
    throwErrorAt n "declaration already exists in Lean environment: {decl}"
  let st := metadataExt.getState env
  if st.offers.contains decl || st.readings.contains decl then
    throwErrorAt n "metadata declaration already exists: {decl}"

declare_syntax_cat prcUTag
syntax "[U]" : prcUTag

declare_syntax_cat prcS3Tag
syntax "[S3]" : prcS3Tag

scoped elab "读 " (prcUTag)? n:wenIdent (prcUTag)? " {" &"src_span" " := " src:str ","
    &"Δ_premise" " := " "[" delta:str,+ "]" "," "正读" " := " pos:str ","
    "竞读" " := " rival:str "}" : command => do
  for s in #[src, pos, rival] ++ delta.getElems do
    if s.getString.trimAscii.isEmpty then throwErrorAt s "empty reading field"
  let decl := (← getCurrNamespace) ++ n.getId
  checkUnusedMetaName n decl
  let val : Reading := {
    src_span := src.getString
    Δ_premise := delta.getElems.toList.map (·.getString)
    «正读» := pos.getString
    «竞读» := rival.getString
  }
  modifyEnv (metadataExt.addEntry · (.reading decl val))

declare_syntax_cat prcOfferField
syntax ident " := " term : prcOfferField

scoped syntax "愿 " (prcS3Tag)? wenIdent (prcS3Tag)? " {" sepBy1(prcOfferField, ",") "}" : command
elab_rules : command
  | `(愿 $[$_t1:prcS3Tag]? $n $[$_t2:prcS3Tag]? { $fields:prcOfferField,* }) => do
    let mut fs : Array (TSyntax `Lean.Parser.Term.structInstField) := #[]
    for field in fields.getElems do
      let `(prcOfferField| $k:ident := $v:term) := field | throwUnsupportedSyntax
      if k.getId == `lean_anchors then
        throwErrorAt k "STRATUM3_LEAN_ANCHOR_FORBIDDEN"
      fs := fs.push (← `(Lean.Parser.Term.structInstField| $k:ident := $v))
    let decl := (← getCurrNamespace) ++ n.getId
    checkUnusedMetaName n decl
    let stx ← `({ $fs:structInstField,* } : Daoli.DSL.Offer)
    let val ← liftTermElabM do
      let e ← Term.elabTermEnsuringType stx (mkConst ``Offer)
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← Meta.whnf e
      unless e.isAppOfArity ``Offer.mk 2 do
        throwErrorAt n "expected Offer constructor"
      let text ← extractStrLit (e.getArg! 0)
      let hooks ← extractStrList (e.getArg! 1)
      return ({ text := text, mechanism_hooks := hooks } : Offer)
    modifyEnv (metadataExt.addEntry · (.offer decl val))

scoped syntax "#daoli_offer" (ppSpace wenIdent)? : command
elab_rules : command
  | `(#daoli_offer $n) => do
    let env ← getEnv
    let currNs ← getCurrNamespace
    let offers := (metadataExt.getState env).offers
    let some resolved := resolveMetaName offers currNs n.getId
      | throwErrorAt n "unknown Daoli [S3] offer: {n.getId}"
    let some val := offers.find? resolved
      | throwErrorAt n "unknown Daoli [S3] offer: {n.getId}"
    logInfo m!"{resolved} : Offer := {repr val}"
  | `(#daoli_offer) => do
    let offers := (metadataExt.getState (← getEnv)).offers
    let mut lines : Array String := #[]
    for (k, v) in offers do
      lines := lines.push s!"{k} : {repr v}"
    let msg := if lines.isEmpty then "(no Daoli [S3] offers)" else String.intercalate "\n" lines.toList
    logInfo m!"{msg}"

scoped syntax "#daoli_reading" (ppSpace wenIdent)? : command
elab_rules : command
  | `(#daoli_reading $n) => do
    let env ← getEnv
    let currNs ← getCurrNamespace
    let readings := (metadataExt.getState env).readings
    let some resolved := resolveMetaName readings currNs n.getId
      | throwErrorAt n "unknown Daoli [U] reading: {n.getId}"
    let some val := readings.find? resolved
      | throwErrorAt n "unknown Daoli [U] reading: {n.getId}"
    logInfo m!"{resolved} : Reading := {repr val}"
  | `(#daoli_reading) => do
    let readings := (metadataExt.getState (← getEnv)).readings
    let mut lines : Array String := #[]
    for (k, v) in readings do
      lines := lines.push s!"{k} : {repr v}"
    let msg := if lines.isEmpty then "(no Daoli [U] readings)" else String.intercalate "\n" lines.toList
    logInfo m!"{msg}"

/-! ## Chinese Proof Term & Tactic Aliases -/

declare_syntax_cat daoliTacticToken
scoped syntax "引" : daoliTacticToken
scoped syntax "施" : daoliTacticToken
scoped syntax "确" : daoliTacticToken
scoped syntax "分" : daoliTacticToken
scoped syntax "归" : daoliTacticToken
scoped syntax "自反" : daoliTacticToken
scoped syntax "决" : daoliTacticToken
scoped syntax "改写" : daoliTacticToken
scoped syntax "化" : daoliTacticToken
scoped syntax "算" : daoliTacticToken
scoped syntax "得" : daoliTacticToken
scoped syntax "链" : daoliTacticToken

scoped macro "证 " t:tacticSeq : term => `(by $t)

scoped syntax "引" notFollowedBy("|") (ppSpace colGt (wenIdent <|> term:max))* : tactic
macro_rules
  | `(tactic| 引) => `(tactic| intro)
  | `(tactic| 引 $xs*) => do
    let ts := xs.map fun x => (⟨x.raw⟩ : Term)
    `(tactic| intro $ts*)

scoped macro "施 " t:term : tactic => `(tactic| apply $t)
scoped macro "确 " t:term : tactic => `(tactic| exact $t)

scoped syntax "分 " Lean.Parser.Tactic.elimTarget,+ (" using " term)?
    (Lean.Parser.Tactic.inductionAlts)? : tactic
macro_rules
  | `(tactic| 分 $ts,* $[using $u]? $[$alts]?) => `(tactic| cases $ts,* $[using $u]? $[$alts]?)

scoped syntax "归 " Lean.Parser.Tactic.elimTarget,+ (" using " term)?
    (Lean.Parser.Tactic.inductionAlts)? : tactic
macro_rules
  | `(tactic| 归 $ts,* $[using $u]? $[$alts]?) => `(tactic| induction $ts,* $[using $u]? $[$alts]?)

scoped macro "自反" : tactic => `(tactic| rfl)
scoped macro "决" cfg:Lean.Parser.Tactic.optConfig : tactic => `(tactic| decide $cfg)

scoped syntax "改写" Lean.Parser.Tactic.optConfig Lean.Parser.Tactic.rwRuleSeq : tactic
scoped syntax "改写" Lean.Parser.Tactic.optConfig Lean.Parser.Tactic.rwRuleSeq
    Lean.Parser.Tactic.location : tactic
macro_rules
  | `(tactic| 改写 $cfg [$rs,*]) => `(tactic| rw $cfg [$rs,*])
  | `(tactic| 改写 $cfg [$rs,*] $loc:location) => `(tactic| rw $cfg [$rs,*] $loc:location)

scoped syntax "化" Lean.Parser.Tactic.optConfig (Lean.Parser.Tactic.discharger)? (&" only")?
    (" [" withoutPosition((Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
      Lean.Parser.Tactic.simpLemma),*,?) "]")?
    (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| 化 $cfg $[$dis]? $[only%$o]? $[[$args,*]]? $[$loc]?) =>
    `(tactic| simp $cfg $[$dis]? $[only%$o]? $[[$args,*]]? $[$loc]?)

scoped macro "算" : tactic => `(tactic| first | rfl | decide | omega)

scoped syntax "得" Lean.Parser.Term.letDecl : tactic
macro_rules
  | `(tactic| 得 $d:letDecl) => `(tactic| have $d:letDecl)

scoped macro "链" steps:Lean.calcSteps : tactic => `(tactic| calc $steps)
scoped macro "链" steps:Lean.calcSteps : term => `(calc $steps)

end Daoli.DSL
