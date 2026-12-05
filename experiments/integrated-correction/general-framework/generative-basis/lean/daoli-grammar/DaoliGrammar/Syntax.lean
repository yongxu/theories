/-
Cognitive-Generative Grammar (CGG v1.0) — Syntax, Stratified Types,
Taint Lattice, Loss Tags, RoleSlot/Stratum/Taint Unification, and PRC2 Embedding.
Init-only (0 axioms).
-/
import DaoliGrammar.Substrate

set_option genInjectivity false

namespace CognitiveGrammar

abbrev natEq := CognitiveSubstrate.natEq
abbrev natLe := CognitiveSubstrate.natLe
abbrev natMin := CognitiveSubstrate.natMin
abbrev natMax := CognitiveSubstrate.nmax

inductive Stratum where
  | s1
  | s2
  | s3
  | u

def Stratum.le (a b : Stratum) : Bool :=
  match a with
  | .s1 => true
  | .s2 => match b with | .s1 => false | .s2 => true | .s3 => true | .u => true
  | .s3 => match b with | .s1 => false | .s2 => false | .s3 => true | .u => true
  | .u => match b with | .s1 => false | .s2 => false | .s3 => false | .u => true

def Stratum.join (a b : Stratum) : Stratum :=
  match a with
  | .u => .u
  | .s3 => match b with | .u => .u | .s1 => .s3 | .s2 => .s3 | .s3 => .s3
  | .s2 => match b with | .u => .u | .s3 => .s3 | .s1 => .s2 | .s2 => .s2
  | .s1 => b

/-- Kernel-aligned 4-stratum tag (`DaoliUCIC.Stratum` / frozen `daoli-kernel::Stratum`). -/
inductive KernelStratum where
  | S1
  | S2
  | S3
  | U

def embedStratum : KernelStratum → Stratum
  | .S1 => .s1
  | .S2 => .s2
  | .S3 => .s3
  | .U => .u

def projectStratum : Stratum → KernelStratum
  | .s1 => .S1
  | .s2 => .S2
  | .s3 => .S3
  | .u => .U

theorem projectStratum_embedStratum (s : KernelStratum) :
    projectStratum (embedStratum s) = s := by
  cases s <;> rfl

theorem embedStratum_projectStratum (s : Stratum) :
    embedStratum (projectStratum s) = s := by
  cases s <;> rfl

/-- Partial stratum order (`S1 ≤ S2 ≤ S3` and `U ≤ U`, while `U` is isolated from `S1/S2/S3`). -/
def KernelStratum.le (a b : KernelStratum) : Bool :=
  match a with
  | .S1 => match b with | .S1 => true | .S2 => true | .S3 => true | .U => false
  | .S2 => match b with | .S1 => false | .S2 => true | .S3 => true | .U => false
  | .S3 => match b with | .S1 => false | .S2 => false | .S3 => true | .U => false
  | .U => match b with | .S1 => false | .S2 => false | .S3 => false | .U => true

/-- Isolated `U` join: `S1 ≤ S2 ≤ S3` forms a join-semilattice; joining `U` with any non-`U` returns `none`. -/
def KernelStratum.joinIsolated? (a b : KernelStratum) : Option KernelStratum :=
  match a with
  | .S1 => match b with | .S1 => some .S1 | .S2 => some .S2 | .S3 => some .S3 | .U => none
  | .S2 => match b with | .S1 => some .S2 | .S2 => some .S2 | .S3 => some .S3 | .U => none
  | .S3 => match b with | .S1 => some .S3 | .S2 => some .S3 | .S3 => some .S3 | .U => none
  | .U => match b with | .U => some .U | .S1 => none | .S2 => none | .S3 => none

theorem kernelStratum_joinIsolated_forbids_mixed_u (s : KernelStratum) (hNonU : s ≠ .U) :
    KernelStratum.joinIsolated? .U s = none ∧ KernelStratum.joinIsolated? s .U = none := by
  cases s with
  | S1 => exact ⟨rfl, rfl⟩
  | S2 => exact ⟨rfl, rfl⟩
  | S3 => exact ⟨rfl, rfl⟩
  | U => exact absurd rfl hNonU

def memNat (x : Nat) (xs : List Nat) : Bool :=
  match xs with
  | [] => false
  | y :: ys =>
    match natEq x y with
    | true => true
    | false => memNat x ys

def subsetNat (xs ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => memNat x ys && subsetNat rest ys

structure Taint where
  stratum : Stratum
  offers : List Nat
  effVars : List Nat

def Taint.cleanS1 : Taint :=
  { stratum := .s1, offers := [], effVars := [] }

def Taint.isCleanS1 (t : Taint) : Bool :=
  match t.stratum with
  | .s1 =>
    match t.offers with
    | [] =>
      match t.effVars with
      | [] => true
      | _ :: _ => false
    | _ :: _ => false
  | .s2 => false
  | .s3 => false
  | .u => false

def Taint.le (a b : Taint) : Bool :=
  Stratum.le a.stratum b.stratum &&
    subsetNat a.offers b.offers &&
    subsetNat a.effVars b.effVars

def Taint.join (a b : Taint) : Taint :=
  { stratum := Stratum.join a.stratum b.stratum
    offers := a.offers ++ b.offers
    effVars := a.effVars ++ b.effVars }

/-- Kernel-aligned `TaintEffect` mirroring `DaoliUCIC.TaintEffect` without import cycle. -/
structure KernelTaintEffect where
  stratum : KernelStratum
  offers : List Nat
  effVars : List Nat

def embedTaint (k : KernelTaintEffect) : Taint :=
  { stratum := embedStratum k.stratum, offers := k.offers, effVars := k.effVars }

def projectTaint (t : Taint) : KernelTaintEffect :=
  { stratum := projectStratum t.stratum, offers := t.offers, effVars := t.effVars }

theorem projectTaint_embedTaint (k : KernelTaintEffect) :
    projectTaint (embedTaint k) = k := by
  cases k with
  | mk s o e =>
    cases s <;> rfl

theorem embedTaint_projectTaint (t : Taint) :
    embedTaint (projectTaint t) = t := by
  cases t with
  | mk s o e =>
    cases s <;> rfl

def KernelTaintEffect.forbidReadingU (k : KernelTaintEffect) : Bool :=
  match k.stratum with
  | .S1 => true
  | .S2 => true
  | .S3 => true
  | .U => false

theorem embedTaint_forbids_u (k : KernelTaintEffect) :
    k.forbidReadingU = false ↔ (embedTaint k).stratum = .u := by
  cases k with
  | mk s o e =>
    cases s <;> constructor <;> intro h <;> first | rfl | cases h

inductive LossTag where
  | exact
  | coarsened
  | finiteWindow (horizon : Nat)

def LossTag.le (a b : LossTag) : Bool :=
  match a with
  | .exact => true
  | .coarsened =>
    match b with
    | .exact => false
    | .coarsened => true
    | .finiteWindow _ => true
  | .finiteWindow m =>
    match b with
    | .exact => false
    | .coarsened => false
    | .finiteWindow n => natLe n m

def LossTag.join (a b : LossTag) : LossTag :=
  match a with
  | .exact => b
  | .coarsened =>
    match b with
    | .exact => .coarsened
    | .coarsened => .coarsened
    | .finiteWindow h => .finiteWindow h
  | .finiteWindow h1 =>
    match b with
    | .exact => .finiteWindow h1
    | .coarsened => .finiteWindow h1
    | .finiteWindow h2 => .finiteWindow (natMin h1 h2)

inductive RoleSlot where
  | agent
  | patient
  | subject
  | means
  | target
  | context
  | rel
  | scale
  | domain
  | result
  | body

/-- Frozen 8-variant kernel `RoleSlot` (`DaoliUCIC.RoleSlot` / `daoli-kernel::RoleSlot`). -/
inductive KernelRoleSlot where
  | any
  | premise
  | witness
  | domain
  | value
  | proof
  | motive
  | elim

/-- Fine 23-variant surface `RoleSlot` aligned with `daoli/zh_grammar.py`. -/
inductive ZhRoleSlot where
  | subject | agent | patient | means | target | live | summary | ctx
  | rel | step_rel | src | dst | scale | left | right | head | «mod»
  | pred | domain | body | arg | result | value

/-- Lossless disambiguation sub-tag recovering all `11` `RoleSlot`s from `8` `KernelRoleSlot`s. -/
inductive RoleSubTag where
  | primary
  | subjectSub
  | relSub
  | scaleSub

def embedRoleSlot : KernelRoleSlot → RoleSlot
  | .any => .body
  | .premise => .context
  | .witness => .agent
  | .domain => .domain
  | .value => .patient
  | .proof => .means
  | .motive => .target
  | .elim => .result

def projectRoleSlot : RoleSlot → KernelRoleSlot
  | .body => .any
  | .context => .premise
  | .agent => .witness
  | .domain => .domain
  | .patient => .value
  | .means => .proof
  | .target => .motive
  | .result => .elim
  | .subject => .domain
  | .rel => .premise
  | .scale => .domain

def roleSubTag : RoleSlot → RoleSubTag
  | .agent => .primary
  | .patient => .primary
  | .subject => .subjectSub
  | .means => .primary
  | .target => .primary
  | .context => .primary
  | .rel => .relSub
  | .scale => .scaleSub
  | .domain => .primary
  | .result => .primary
  | .body => .primary

def restoreRoleSlot11 (k : KernelRoleSlot) (tag : RoleSubTag) : RoleSlot :=
  match k with
  | .domain =>
    match tag with
    | .subjectSub => .subject
    | .scaleSub => .scale
    | .primary => embedRoleSlot .domain
    | .relSub => embedRoleSlot .domain
  | .premise =>
    match tag with
    | .relSub => .rel
    | .primary => embedRoleSlot .premise
    | .subjectSub => embedRoleSlot .premise
    | .scaleSub => embedRoleSlot .premise
  | .any => embedRoleSlot .any
  | .witness => embedRoleSlot .witness
  | .value => embedRoleSlot .value
  | .proof => embedRoleSlot .proof
  | .motive => embedRoleSlot .motive
  | .elim => embedRoleSlot .elim

def projectZhRoleSlot : ZhRoleSlot → RoleSlot
  | .subject => .subject
  | .agent => .agent
  | .patient => .patient
  | .means => .means
  | .target => .target
  | .live => .context
  | .summary => .result
  | .ctx => .context
  | .rel => .rel
  | .step_rel => .rel
  | .src => .agent
  | .dst => .patient
  | .scale => .scale
  | .left => .agent
  | .right => .patient
  | .head => .subject
  | .«mod» => .context
  | .pred => .body
  | .domain => .domain
  | .body => .body
  | .arg => .patient
  | .result => .result
  | .value => .patient

theorem projectRoleSlot_embedRoleSlot (k : KernelRoleSlot) :
    projectRoleSlot (embedRoleSlot k) = k := by
  cases k <;> rfl

theorem embedRoleSlot_inj {k₁ k₂ : KernelRoleSlot}
    (h : embedRoleSlot k₁ = embedRoleSlot k₂) : k₁ = k₂ := by
  have h' : projectRoleSlot (embedRoleSlot k₁) = projectRoleSlot (embedRoleSlot k₂) :=
    congrArg projectRoleSlot h
  rw [projectRoleSlot_embedRoleSlot k₁, projectRoleSlot_embedRoleSlot k₂] at h'
  exact h'

theorem restoreRoleSlot11_roundtrip (r : RoleSlot) :
    restoreRoleSlot11 (projectRoleSlot r) (roleSubTag r) = r := by
  cases r <;> rfl

/-- Orthogonal Wall 3 algebraic generator family (`K_1..K_5` + separated `K_6a/b/c`). -/
inductive Wall3Generator where
  | leaf
  | k1
  | k2
  | k3
  | k4
  | k5
  | k6a
  | k6b
  | k6c

/-- Canonical `ConstId 1..23` symbol table matching `wall3_glyph_algebra.json#ucic_combinator_symbol_table`. -/
inductive CombinatorSymbol where
  | coreRoot       -- 1: Core.Root
  | k1Pi           -- 2: K1.Pi
  | k1Lam          -- 3: K1.Lam
  | k1App          -- 4: K1.App
  | k1Let          -- 5: K1.Let
  | k2SigmaRefine  -- 6: K2.SigmaRefine
  | k2Restrict     -- 7: K2.Restrict
  | k2ProjDom      -- 8: K2.ProjDom
  | k2ProjCod      -- 9: K2.ProjCod
  | k3Prod         -- 10: K3.Prod
  | k3Meet         -- 11: K3.Meet
  | k3Swap         -- 12: K3.Swap
  | k4ContextEq    -- 13: K4.ContextEq
  | k4ExactSummary -- 14: K4.ExactSummary
  | k4FiberPin     -- 15: K4.FiberPin
  | k4OpSeq        -- 16: K4.OpSeq
  | k5Lfp          -- 17: K5.Lfp
  | k5Gfp          -- 18: K5.Gfp
  | k5Box          -- 19: K5.Box
  | k5Reach        -- 20: K5.Reach
  | k6aMonitorFW1  -- 21: K6a.MonitorFW1
  | k6bOfferFW2    -- 22: K6b.OfferFW2
  | k6cQuoteWall4  -- 23: K6c.QuoteWall4

def CombinatorSymbol.constId : CombinatorSymbol → Nat
  | .coreRoot => 1
  | .k1Pi => 2
  | .k1Lam => 3
  | .k1App => 4
  | .k1Let => 5
  | .k2SigmaRefine => 6
  | .k2Restrict => 7
  | .k2ProjDom => 8
  | .k2ProjCod => 9
  | .k3Prod => 10
  | .k3Meet => 11
  | .k3Swap => 12
  | .k4ContextEq => 13
  | .k4ExactSummary => 14
  | .k4FiberPin => 15
  | .k4OpSeq => 16
  | .k5Lfp => 17
  | .k5Gfp => 18
  | .k5Box => 19
  | .k5Reach => 20
  | .k6aMonitorFW1 => 21
  | .k6bOfferFW2 => 22
  | .k6cQuoteWall4 => 23

def CombinatorSymbol.ofConstId? : Nat → Option CombinatorSymbol
  | 0 => none
  | 1 => some .coreRoot
  | 2 => some .k1Pi
  | 3 => some .k1Lam
  | 4 => some .k1App
  | 5 => some .k1Let
  | 6 => some .k2SigmaRefine
  | 7 => some .k2Restrict
  | 8 => some .k2ProjDom
  | 9 => some .k2ProjCod
  | 10 => some .k3Prod
  | 11 => some .k3Meet
  | 12 => some .k3Swap
  | 13 => some .k4ContextEq
  | 14 => some .k4ExactSummary
  | 15 => some .k4FiberPin
  | 16 => some .k4OpSeq
  | 17 => some .k5Lfp
  | 18 => some .k5Gfp
  | 19 => some .k5Box
  | 20 => some .k5Reach
  | 21 => some .k6aMonitorFW1
  | 22 => some .k6bOfferFW2
  | 23 => some .k6cQuoteWall4
  | _ + 24 => none

def CombinatorSymbol.algebraGroup : CombinatorSymbol → Wall3Generator
  | .coreRoot => .leaf
  | .k1Pi => .k1
  | .k1Lam => .k1
  | .k1App => .k1
  | .k1Let => .k1
  | .k2SigmaRefine => .k2
  | .k2Restrict => .k2
  | .k2ProjDom => .k2
  | .k2ProjCod => .k2
  | .k3Prod => .k3
  | .k3Meet => .k3
  | .k3Swap => .k3
  | .k4ContextEq => .k4
  | .k4ExactSummary => .k4
  | .k4FiberPin => .k4
  | .k4OpSeq => .k4
  | .k5Lfp => .k5
  | .k5Gfp => .k5
  | .k5Box => .k5
  | .k5Reach => .k5
  | .k6aMonitorFW1 => .k6a
  | .k6bOfferFW2 => .k6b
  | .k6cQuoteWall4 => .k6c

def CombinatorSymbol.symbolName : CombinatorSymbol → String
  | .coreRoot => "Core.Root"
  | .k1Pi => "K1.Pi"
  | .k1Lam => "K1.Lam"
  | .k1App => "K1.App"
  | .k1Let => "K1.Let"
  | .k2SigmaRefine => "K2.SigmaRefine"
  | .k2Restrict => "K2.Restrict"
  | .k2ProjDom => "K2.ProjDom"
  | .k2ProjCod => "K2.ProjCod"
  | .k3Prod => "K3.Prod"
  | .k3Meet => "K3.Meet"
  | .k3Swap => "K3.Swap"
  | .k4ContextEq => "K4.ContextEq"
  | .k4ExactSummary => "K4.ExactSummary"
  | .k4FiberPin => "K4.FiberPin"
  | .k4OpSeq => "K4.OpSeq"
  | .k5Lfp => "K5.Lfp"
  | .k5Gfp => "K5.Gfp"
  | .k5Box => "K5.Box"
  | .k5Reach => "K5.Reach"
  | .k6aMonitorFW1 => "K6a.MonitorFW1"
  | .k6bOfferFW2 => "K6b.OfferFW2"
  | .k6cQuoteWall4 => "K6c.QuoteWall4"

theorem combinatorSymbol_ofConstId_roundtrip (s : CombinatorSymbol) :
    CombinatorSymbol.ofConstId? s.constId = some s := by
  cases s <;> rfl

inductive Family where
  | substrateDyn
  | composeCoupling
  | boundaryQual
  | projectionRole
  | coarsePackage
  | higherReify
  | iterModalFixed
  | immanentFirewall

inductive RedupMode where
  | gfpRenewal
  | traceInd
  | scaleTower
  | eachCount
  | tentative

inductive CGGType where
  | carrier (name : String)
  | prop
  | dyn (dom cod : CGGType)
  | rel (src dst : CGGType)
  | sub (base : CGGType) (predName : String)
  | quot (microTy macroTy : CGGType) (projName : String)
  | reified (inner : CGGType)
  | tower (level : Nat) (base : CGGType)
  | contexted (inner : CGGType) (ctxName : String)
  | offer (id : Nat)

def CGGType.orderLevel : CGGType → Nat
  | .carrier _ => 0
  | .prop => 0
  | .dyn a b => natMax a.orderLevel b.orderLevel + 1
  | .rel a b => natMax a.orderLevel b.orderLevel + 1
  | .sub b _ => b.orderLevel
  | .quot microTy macroTy _ => natMax microTy.orderLevel macroTy.orderLevel + 1
  | .reified inner => inner.orderLevel + 1
  | .tower k base => base.orderLevel + k
  | .contexted inner _ => inner.orderLevel
  | .offer _ => 0

inductive CGGExpr where
  | var (idx : Nat)
  | root (name : String) (t : Taint)
  | seq (lhs rhs : CGGExpr)
  | meet (lhs rhs : CGGExpr)
  | prod (lhs rhs : CGGExpr)
  | converse (inner : CGGExpr)
  | mutual (inner : CGGExpr)
  | guard (pred base : CGGExpr)
  | restrict (domainPred body : CGGExpr)
  | domProj (relExpr : CGGExpr)
  | codProj (relExpr : CGGExpr)
  | bearer (predExpr : CGGExpr)
  | roleApp (role : RoleSlot) (fn arg : CGGExpr)
  | classPack (eqRel : CGGExpr)
  | contPack (relExpr classExpr : CGGExpr)
  | closedPack (relExpr predExpr : CGGExpr)
  | quotPack (projName : String) (inner : CGGExpr)
  | reify (dynExpr : CGGExpr)
  | unfold (objExpr : CGGExpr)
  | metaLift (transform body : CGGExpr)
  | reach (relExpr : CGGExpr)
  | box (relExpr predExpr : CGGExpr)
  | dia (relExpr predExpr : CGGExpr)
  | lfp (opExpr : CGGExpr)
  | gfp (opExpr : CGGExpr)
  | redup (mode : RedupMode) (inner : CGGExpr)
  | atCtx (ctxName : String) (inner : CGGExpr)
  | monitor (monName : String) (horizon : Nat) (inner : CGGExpr)
  | offerNode (id : Nat) (label : String)

def CGGExpr.family : CGGExpr → Family
  | .var _ | .root _ _ => .substrateDyn
  | .seq _ _ | .meet _ _ | .prod _ _ | .converse _ | .mutual _ => .composeCoupling
  | .guard _ _ | .restrict _ _ => .boundaryQual
  | .domProj _ | .codProj _ | .bearer _ | .roleApp _ _ _ => .projectionRole
  | .classPack _ | .contPack _ _ | .closedPack _ _ | .quotPack _ _ => .coarsePackage
  | .reify _ | .unfold _ | .metaLift _ _ => .higherReify
  | .reach _ | .box _ _ | .dia _ _ | .lfp _ | .gfp _ | .redup _ _ => .iterModalFixed
  | .atCtx _ _ | .monitor _ _ _ | .offerNode _ _ => .immanentFirewall

def CGGExpr.taint : CGGExpr → Taint
  | .var _ => Taint.cleanS1
  | .root _ t => t
  | .seq a b => Taint.join a.taint b.taint
  | .meet a b => Taint.join a.taint b.taint
  | .prod a b => Taint.join a.taint b.taint
  | .converse e => e.taint
  | .mutual e => e.taint
  | .guard p b => Taint.join p.taint b.taint
  | .restrict d b => Taint.join d.taint b.taint
  | .domProj r => r.taint
  | .codProj r => r.taint
  | .bearer p => p.taint
  | .roleApp _ f a => Taint.join f.taint a.taint
  | .classPack e => e.taint
  | .contPack r c => Taint.join r.taint c.taint
  | .closedPack r p => Taint.join r.taint p.taint
  | .quotPack _ e => e.taint
  | .reify e => e.taint
  | .unfold e => e.taint
  | .metaLift f b => Taint.join f.taint b.taint
  | .reach r => r.taint
  | .box r p => Taint.join r.taint p.taint
  | .dia r p => Taint.join r.taint p.taint
  | .lfp f => f.taint
  | .gfp f => f.taint
  | .redup _ e => e.taint
  | .atCtx _ e => e.taint
  | .monitor _ _ e => Taint.join { stratum := .s2, offers := [], effVars := [] } e.taint
  | .offerNode id _ => { stratum := .s3, offers := [id], effVars := [] }

def CGGExpr.loss : CGGExpr → LossTag
  | .var _ | .root _ _ => .exact
  | .seq a b => LossTag.join a.loss b.loss
  | .meet a b => LossTag.join a.loss b.loss
  | .prod a b => LossTag.join a.loss b.loss
  | .converse e => e.loss
  | .mutual e => e.loss
  | .guard p b => LossTag.join p.loss b.loss
  | .restrict d b => LossTag.join d.loss b.loss
  | .domProj r => r.loss
  | .codProj r => r.loss
  | .bearer p => p.loss
  | .roleApp _ f a => LossTag.join f.loss a.loss
  | .classPack e => LossTag.join .coarsened e.loss
  | .contPack r c => LossTag.join .coarsened (LossTag.join r.loss c.loss)
  | .closedPack r p => LossTag.join r.loss p.loss
  | .quotPack _ e => LossTag.join .coarsened e.loss
  | .reify e => e.loss
  | .unfold e => e.loss
  | .metaLift f b => LossTag.join f.loss b.loss
  | .reach r => r.loss
  | .box r p => LossTag.join r.loss p.loss
  | .dia r p => LossTag.join r.loss p.loss
  | .lfp f => f.loss
  | .gfp f => f.loss
  | .redup _ e => e.loss
  | .atCtx _ e => e.loss
  | .monitor _ h e => LossTag.join (.finiteWindow h) e.loss
  | .offerNode _ _ => .exact

def CGGExpr.isCleanS1 (e : CGGExpr) : Bool :=
  e.taint.isCleanS1

inductive PRC2Constr where
  | modify
  | object
  | subjectPred
  | resultative
  | coordinate

def embedPRC2 : PRC2Constr → CGGExpr → CGGExpr → CGGExpr
  | .modify, modExpr, headExpr => .guard modExpr headExpr
  | .object, predExpr, patExpr => .roleApp .patient predExpr patExpr
  | .subjectPred, subjExpr, predExpr => .roleApp .subject predExpr subjExpr
  | .resultative, actExpr, resExpr => .seq actExpr (.codProj resExpr)
  | .coordinate, lhs, rhs => .prod lhs rhs

end CognitiveGrammar
