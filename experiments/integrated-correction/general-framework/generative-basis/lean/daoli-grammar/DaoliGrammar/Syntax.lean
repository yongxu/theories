/-
Cognitive-Generative Grammar (CGG v1.0) — Syntax, Stratified Types,
Taint Lattice, Loss Tags, and PRC2 Embedding.
Init-only (0 axioms).
-/
import Init

set_option genInjectivity false

namespace CognitiveGrammar

def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | m + 1, n + 1 => natEq m n

def natLe : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | m + 1, n + 1 => natLe m n

def natMin (a b : Nat) : Nat :=
  match natLe a b with
  | true => a
  | false => b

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

def natMax (a b : Nat) : Nat :=
  match natLe a b with
  | true => b
  | false => a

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
