/-
Cognitive-Generative Grammar (CGG v1.0) — Taint-Preserving Lowering to 7-Constructor μCIC.
Init-only (0 axioms: []).
-/
import DaoliGrammar.Metatheory

set_option genInjectivity false

namespace CognitiveGrammar

inductive UCICTerm where
  | sort (level : Nat)
  | var (idx : Nat)
  | const (id : Nat) (eff : Taint)
  | pi (domEff latentEff : Taint) (dom cod : UCICTerm)
  | lam (domEff captureEff : Taint) (dom body : UCICTerm)
  | app (fn arg : UCICTerm)
  | letIn (dom val body : UCICTerm)

def ucicTaint : UCICTerm → Taint
  | .sort _ => Taint.cleanS1
  | .var _ => Taint.cleanS1
  | .const _ eff => eff
  | .pi d l dom cod => Taint.join (Taint.join d l) (Taint.join (ucicTaint dom) (ucicTaint cod))
  | .lam d c dom body => Taint.join (Taint.join d c) (Taint.join (ucicTaint dom) (ucicTaint body))
  | .app f a => Taint.join (ucicTaint f) (ucicTaint a)
  | .letIn d v b => Taint.join (ucicTaint d) (Taint.join (ucicTaint v) (ucicTaint b))

def isCleanS1UCIC (t : UCICTerm) : Bool :=
  (ucicTaint t).isCleanS1

private def symAppEff (sym : CombinatorSymbol) (t : Taint) (arg : UCICTerm) : UCICTerm :=
  .app (.const sym.constId t) arg

private def symApp (sym : CombinatorSymbol) (arg : UCICTerm) : UCICTerm :=
  symAppEff sym Taint.cleanS1 arg

private def symApp2 (sym : CombinatorSymbol) (a b : UCICTerm) : UCICTerm :=
  .app (.app (.const sym.constId Taint.cleanS1) a) b

def lowerToUCIC : CGGExpr → UCICTerm
  | .var i => .var i
  | .root _ t => .const CombinatorSymbol.coreRoot.constId t
  | .seq a b => symApp2 .k4OpSeq (lowerToUCIC a) (lowerToUCIC b)
  | .meet a b => symApp2 .k3Meet (lowerToUCIC a) (lowerToUCIC b)
  | .prod a b => symApp2 .k3Prod (lowerToUCIC a) (lowerToUCIC b)
  | .converse e => symApp .k3Swap (lowerToUCIC e)
  | .mutual e => symApp .k3Meet (lowerToUCIC e)
  | .guard p b => symApp2 .k2Restrict (lowerToUCIC p) (lowerToUCIC b)
  | .restrict d b => symApp2 .k2Restrict (lowerToUCIC d) (lowerToUCIC b)
  | .domProj r => symApp .k2ProjDom (lowerToUCIC r)
  | .codProj r => symApp .k2ProjCod (lowerToUCIC r)
  | .bearer p => symApp .k2SigmaRefine (lowerToUCIC p)
  | .roleApp _ f a => .app (lowerToUCIC f) (lowerToUCIC a)
  | .classPack e => symApp .k4FiberPin (lowerToUCIC e)
  | .contPack r c => symApp2 .k4OpSeq (lowerToUCIC r) (lowerToUCIC c)
  | .closedPack r p => symApp2 .k4ExactSummary (lowerToUCIC r) (lowerToUCIC p)
  | .quotPack _ e => symApp .k4ExactSummary (lowerToUCIC e)
  | .reify e => .lam Taint.cleanS1 (e.taint) (.sort 1) (lowerToUCIC e)
  | .unfold e => symApp .k1App (lowerToUCIC e)
  | .metaLift f b => .app (lowerToUCIC f) (lowerToUCIC b)
  | .reach r => symApp .k5Reach (lowerToUCIC r)
  | .box r p => symApp2 .k5Box (lowerToUCIC r) (lowerToUCIC p)
  | .dia r p => symApp2 .k5Box (lowerToUCIC r) (lowerToUCIC p)
  | .lfp f => symApp .k5Lfp (lowerToUCIC f)
  | .gfp f => symApp .k5Gfp (lowerToUCIC f)
  | .redup _ e => symApp .k5Reach (lowerToUCIC e)
  | .atCtx _ e => symApp .k4ContextEq (lowerToUCIC e)
  | .monitor _ _ e =>
    symAppEff .k6aMonitorFW1 { stratum := .s2, offers := [], effVars := [] } (lowerToUCIC e)
  | .offerNode id _ =>
    .const CombinatorSymbol.k6bOfferFW2.constId { stratum := .s3, offers := [id], effVars := [] }

/-- Lowering from canonical Wall 3 AST onto `UCICTerm` via named `CombinatorSymbol` `1..23`. -/
def lowerWall3ToUCIC : Wall3AST → UCICTerm
  | .atom sym _ st => .const sym.constId { stratum := st, offers := [], effVars := [] }
  | .appPi fn arg => symApp2 .k1App (lowerWall3ToUCIC fn) (lowerWall3ToUCIC arg)
  | .sigmaRefine d c _ => symApp2 .k2SigmaRefine (lowerWall3ToUCIC d) (lowerWall3ToUCIC c)
  | .prodSym l r t =>
    .app (.app (.const CombinatorSymbol.k3Prod.constId t) (lowerWall3ToUCIC l)) (lowerWall3ToUCIC r)
  | .quotientFiber b _ => symApp .k4ExactSummary (lowerWall3ToUCIC b)
  | .fixpoint s st => symApp2 .k5Gfp (lowerWall3ToUCIC s) (lowerWall3ToUCIC st)
  | .fw1Gate _ b =>
    symAppEff .k6aMonitorFW1 { stratum := .s2, offers := [], effVars := [] } (lowerWall3ToUCIC b)
  | .fw2Gate p b =>
    symAppEff .k6bOfferFW2 { stratum := .s3, offers := [p], effVars := [] } (lowerWall3ToUCIC b)
  | .wall4Gate _ b =>
    symApp .k6cQuoteWall4 (lowerWall3ToUCIC b)

/-- `K_6c` (`wall4Gate`) never conflates Wall-4 quotation with untrusted `Stratum.u` input reading. -/
theorem lowerWall3_wall4Gate_not_u (s : Nat) (b : Wall3AST)
    (hb : (ucicTaint (lowerWall3ToUCIC b)).stratum = .s1) :
    (ucicTaint (lowerWall3ToUCIC (.wall4Gate s b))).stratum ≠ .u := by
  change (Taint.join Taint.cleanS1 (ucicTaint (lowerWall3ToUCIC b))).stratum ≠ .u
  cases h : ucicTaint (lowerWall3ToUCIC b) with
  | mk st offs effs =>
    have hst : st = .s1 := by
      have : (ucicTaint (lowerWall3ToUCIC b)).stratum = st := by rw [h]
      exact this.symm.trans hb
    subst hst
    intro hContra
    cases hContra

private theorem taint_le_join_right {a x y : Taint}
    (h : Taint.le a y = true) : Taint.le a (Taint.join x y) = true :=
  taint_le_trans h (taint_join_le_right x y)

private theorem subsetNat_append_both {a b c : List Nat}
    (h1 : subsetNat a c = true) (h2 : subsetNat b c = true) :
    subsetNat (a ++ b) c = true :=
  Becoming.ListTests.all_true_iff.mpr fun _ hx =>
    (Becoming.ListTests.mem_append_iff.mp hx).elim (Becoming.ListTests.all_mem h1) (Becoming.ListTests.all_mem h2)

private theorem taint_join_mono {a1 a2 b1 b2 : Taint}
    (h1 : Taint.le a1 b1 = true) (h2 : Taint.le a2 b2 = true) :
    Taint.le (Taint.join a1 a2) (Taint.join b1 b2) = true := by
  cases a1 with | mk sa1 oa1 ea1 =>
  cases a2 with | mk sa2 oa2 ea2 =>
  cases b1 with | mk sb1 ob1 eb1 =>
  cases b2 with | mk sb2 ob2 eb2 =>
  have p1 := Becoming.ListTests.and_true_iff.mp h1
  have q1 := Becoming.ListTests.and_true_iff.mp p1.1
  have p2 := Becoming.ListTests.and_true_iff.mp h2
  have q2 := Becoming.ListTests.and_true_iff.mp p2.1
  apply Becoming.ListTests.and_true_iff.mpr
  constructor
  · apply Becoming.ListTests.and_true_iff.mpr
    constructor
    · have hs1 := q1.1
      have hs2 := q2.1
      cases sa1 <;> cases sa2 <;> cases sb1 <;> cases sb2 <;>
        first | rfl | exact Bool.noConfusion hs1 | exact Bool.noConfusion hs2
    · exact subsetNat_append_both
        (subsetNat_trans q1.2 (subsetNat_append_left ob1 ob2))
        (subsetNat_trans q2.2 (subsetNat_append_right ob1 ob2))
  · exact subsetNat_append_both
      (subsetNat_trans p1.2 (subsetNat_append_left eb1 eb2))
      (subsetNat_trans p2.2 (subsetNat_append_right eb1 eb2))

theorem lowering_preserves_taint (e : CGGExpr) :
    Taint.le e.taint (ucicTaint (lowerToUCIC e)) = true := by
  induction e with
  | var _ => exact taint_le_refl _
  | root _ _ => exact taint_le_refl _
  | seq _ _ iha ihb => exact taint_join_mono (taint_le_join_right iha) ihb
  | meet _ _ iha ihb => exact taint_join_mono (taint_le_join_right iha) ihb
  | prod _ _ iha ihb => exact taint_join_mono (taint_le_join_right iha) ihb
  | converse _ ihe => exact taint_le_join_right ihe
  | «mutual» _ ihe => exact taint_le_join_right ihe
  | guard _ _ ihp ihb => exact taint_join_mono (taint_le_join_right ihp) ihb
  | restrict _ _ ihd ihb => exact taint_join_mono (taint_le_join_right ihd) ihb
  | domProj _ ihr => exact taint_le_join_right ihr
  | codProj _ ihr => exact taint_le_join_right ihr
  | bearer _ ihp => exact taint_le_join_right ihp
  | roleApp _ _ _ ihf iha => exact taint_join_mono ihf iha
  | classPack _ ihe => exact taint_le_join_right ihe
  | contPack _ _ ihr ihc => exact taint_join_mono (taint_le_join_right ihr) ihc
  | closedPack _ _ ihr ihp => exact taint_join_mono (taint_le_join_right ihr) ihp
  | quotPack _ _ ihe => exact taint_le_join_right ihe
  | reify _ ihe => exact taint_le_join_right (taint_le_join_right ihe)
  | unfold _ ihe => exact taint_le_join_right ihe
  | metaLift _ _ ihf ihb => exact taint_join_mono ihf ihb
  | reach _ ihr => exact taint_le_join_right ihr
  | box _ _ ihr ihp => exact taint_join_mono (taint_le_join_right ihr) ihp
  | dia _ _ ihr ihp => exact taint_join_mono (taint_le_join_right ihr) ihp
  | lfp _ ihf => exact taint_le_join_right ihf
  | gfp _ ihf => exact taint_le_join_right ihf
  | redup _ _ ihe => exact taint_le_join_right ihe
  | atCtx _ _ ihe => exact taint_le_join_right ihe
  | monitor _ _ _ ihe => exact taint_join_mono (taint_le_refl _) ihe
  | offerNode _ _ => exact taint_le_refl _

private theorem cleanS1_of_join_left {a b : Taint}
    (h : (Taint.join a b).isCleanS1 = true) : a.isCleanS1 = true := by
  cases a with | mk sa oa ea =>
  cases b with | mk sb ob eb =>
  cases sa <;> cases oa <;> cases ea <;> cases sb <;> cases ob <;> cases eb <;>
    first | rfl | exact Bool.noConfusion h

private theorem cleanS1_of_join_right {a b : Taint}
    (h : (Taint.join a b).isCleanS1 = true) : b.isCleanS1 = true := by
  cases a with | mk sa oa ea =>
  cases b with | mk sb ob eb =>
  cases sa <;> cases oa <;> cases ea <;> cases sb <;> cases ob <;> cases eb <;>
    first | rfl | exact Bool.noConfusion h

theorem lowering_preserves_cleanS1 (e : CGGExpr) (h : e.isCleanS1 = true) :
    isCleanS1UCIC (lowerToUCIC e) = true := by
  induction e with
  | var _ => rfl
  | root _ _ => exact h
  | seq _ _ iha ihb =>
    exact cleanS1_join (cleanS1_join rfl (iha (cleanS1_of_join_left h)))
      (ihb (cleanS1_of_join_right h))
  | meet _ _ iha ihb =>
    exact cleanS1_join (cleanS1_join rfl (iha (cleanS1_of_join_left h)))
      (ihb (cleanS1_of_join_right h))
  | prod _ _ iha ihb =>
    exact cleanS1_join (cleanS1_join rfl (iha (cleanS1_of_join_left h)))
      (ihb (cleanS1_of_join_right h))
  | converse _ ihe => exact cleanS1_join rfl (ihe h)
  | «mutual» _ ihe => exact cleanS1_join rfl (ihe h)
  | guard _ _ ihp ihb =>
    exact cleanS1_join (cleanS1_join rfl (ihp (cleanS1_of_join_left h)))
      (ihb (cleanS1_of_join_right h))
  | restrict _ _ ihd ihb =>
    exact cleanS1_join (cleanS1_join rfl (ihd (cleanS1_of_join_left h)))
      (ihb (cleanS1_of_join_right h))
  | domProj _ ihr => exact cleanS1_join rfl (ihr h)
  | codProj _ ihr => exact cleanS1_join rfl (ihr h)
  | bearer _ ihp => exact cleanS1_join rfl (ihp h)
  | roleApp _ _ _ ihf iha =>
    exact cleanS1_join (ihf (cleanS1_of_join_left h)) (iha (cleanS1_of_join_right h))
  | classPack _ ihe => exact cleanS1_join rfl (ihe h)
  | contPack _ _ ihr ihc =>
    exact cleanS1_join (cleanS1_join rfl (ihr (cleanS1_of_join_left h)))
      (ihc (cleanS1_of_join_right h))
  | closedPack _ _ ihr ihp =>
    exact cleanS1_join (cleanS1_join rfl (ihr (cleanS1_of_join_left h)))
      (ihp (cleanS1_of_join_right h))
  | quotPack _ _ ihe => exact cleanS1_join rfl (ihe h)
  | reify _ ihe => exact cleanS1_join (cleanS1_join rfl h) (cleanS1_join rfl (ihe h))
  | unfold _ ihe => exact cleanS1_join rfl (ihe h)
  | metaLift _ _ ihf ihb =>
    exact cleanS1_join (ihf (cleanS1_of_join_left h)) (ihb (cleanS1_of_join_right h))
  | reach _ ihr => exact cleanS1_join rfl (ihr h)
  | box _ _ ihr ihp =>
    exact cleanS1_join (cleanS1_join rfl (ihr (cleanS1_of_join_left h)))
      (ihp (cleanS1_of_join_right h))
  | dia _ _ ihr ihp =>
    exact cleanS1_join (cleanS1_join rfl (ihr (cleanS1_of_join_left h)))
      (ihp (cleanS1_of_join_right h))
  | lfp _ ihf => exact cleanS1_join rfl (ihf h)
  | gfp _ ihf => exact cleanS1_join rfl (ihf h)
  | redup _ _ ihe => exact cleanS1_join rfl (ihe h)
  | atCtx _ _ ihe => exact cleanS1_join rfl (ihe h)
  | monitor _ _ e _ =>
    cases he : e.taint with | mk se oe ee =>
    change (Taint.join { stratum := .s2, offers := [], effVars := [] } e.taint).isCleanS1 = true at h
    rw [he] at h
    cases se <;> exact Bool.noConfusion h
  | offerNode _ _ => exact Bool.noConfusion h

end CognitiveGrammar
