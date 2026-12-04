/-
Cognitive-Generative Grammar (CGG v1.0) — Taint-Preserving Lowering to 7-Constructor μCIC.
Init-only (0 axioms: []).
-/
import CognitiveGrammar.Metatheory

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

private def tagApp (tag : Nat) (t : Taint) (arg : UCICTerm) : UCICTerm :=
  .app (.const tag t) arg

private def tagApp2 (tag : Nat) (t : Taint) (a b : UCICTerm) : UCICTerm :=
  .app (.app (.const tag t) a) b

def lowerToUCIC : CGGExpr → UCICTerm
  | .var i => .var i
  | .root _ t => .const 1 t
  | .seq a b => tagApp2 2 Taint.cleanS1 (lowerToUCIC a) (lowerToUCIC b)
  | .meet a b => tagApp2 3 Taint.cleanS1 (lowerToUCIC a) (lowerToUCIC b)
  | .prod a b => tagApp2 4 Taint.cleanS1 (lowerToUCIC a) (lowerToUCIC b)
  | .converse e => tagApp 5 Taint.cleanS1 (lowerToUCIC e)
  | .mutual e => tagApp 6 Taint.cleanS1 (lowerToUCIC e)
  | .guard p b => tagApp2 7 Taint.cleanS1 (lowerToUCIC p) (lowerToUCIC b)
  | .restrict d b => tagApp2 8 Taint.cleanS1 (lowerToUCIC d) (lowerToUCIC b)
  | .domProj r => tagApp 9 Taint.cleanS1 (lowerToUCIC r)
  | .codProj r => tagApp 10 Taint.cleanS1 (lowerToUCIC r)
  | .bearer p => tagApp 11 Taint.cleanS1 (lowerToUCIC p)
  | .roleApp _ f a => .app (lowerToUCIC f) (lowerToUCIC a)
  | .classPack e => tagApp 12 Taint.cleanS1 (lowerToUCIC e)
  | .contPack r c => tagApp2 13 Taint.cleanS1 (lowerToUCIC r) (lowerToUCIC c)
  | .closedPack r p => tagApp2 14 Taint.cleanS1 (lowerToUCIC r) (lowerToUCIC p)
  | .quotPack _ e => tagApp 15 Taint.cleanS1 (lowerToUCIC e)
  | .reify e => .lam Taint.cleanS1 (e.taint) (.sort 1) (lowerToUCIC e)
  | .unfold e => tagApp 16 Taint.cleanS1 (lowerToUCIC e)
  | .metaLift f b => .app (lowerToUCIC f) (lowerToUCIC b)
  | .reach r => tagApp 17 Taint.cleanS1 (lowerToUCIC r)
  | .box r p => tagApp2 18 Taint.cleanS1 (lowerToUCIC r) (lowerToUCIC p)
  | .dia r p => tagApp2 19 Taint.cleanS1 (lowerToUCIC r) (lowerToUCIC p)
  | .lfp f => tagApp 20 Taint.cleanS1 (lowerToUCIC f)
  | .gfp f => tagApp 21 Taint.cleanS1 (lowerToUCIC f)
  | .redup _ e => tagApp 22 Taint.cleanS1 (lowerToUCIC e)
  | .atCtx _ e => tagApp 23 Taint.cleanS1 (lowerToUCIC e)
  | .monitor _ _ e =>
    tagApp 24 { stratum := .s2, offers := [], effVars := [] } (lowerToUCIC e)
  | .offerNode id _ =>
    .const 25 { stratum := .s3, offers := [id], effVars := [] }

private theorem taint_le_join_right {a x y : Taint}
    (h : Taint.le a y = true) : Taint.le a (Taint.join x y) = true :=
  taint_le_trans h (taint_join_le_right x y)

private theorem subsetNat_append_both {a b c : List Nat}
    (h1 : subsetNat a c = true) (h2 : subsetNat b c = true) :
    subsetNat (a ++ b) c = true := by
  induction a with
  | nil => exact h2
  | cons x xs ih =>
    have hp := bool_and_true.mp h1
    apply bool_and_true.mpr
    exact ⟨hp.1, ih hp.2⟩

private theorem taint_join_mono {a1 a2 b1 b2 : Taint}
    (h1 : Taint.le a1 b1 = true) (h2 : Taint.le a2 b2 = true) :
    Taint.le (Taint.join a1 a2) (Taint.join b1 b2) = true := by
  cases a1 with | mk sa1 oa1 ea1 =>
  cases a2 with | mk sa2 oa2 ea2 =>
  cases b1 with | mk sb1 ob1 eb1 =>
  cases b2 with | mk sb2 ob2 eb2 =>
  have p1 := bool_and_true.mp h1
  have q1 := bool_and_true.mp p1.1
  have p2 := bool_and_true.mp h2
  have q2 := bool_and_true.mp p2.1
  apply bool_and_true.mpr
  constructor
  · apply bool_and_true.mpr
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
