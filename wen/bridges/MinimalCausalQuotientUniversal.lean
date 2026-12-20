import WenBridges.Common
import Dao.Core.Structure.CausalCompression

/-!
# Bridge: 极小因果商 `minimal_causal_quotient_universal` ← `Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal`

Grade (c), **instance** at `Type 0` (see `wen/bridges/README.md`). Packages the Wen passive step
`st : S → S` and surgical map `dos : I → S → S` into a single-channel `CausalCompressionSystem`
with `Idx := Unit`, `Val := fun _ => Unit`, `Mech := Option I` (`none` = passive `st`,
`some i` = surgical `dos i`), `causalScope := fun _ _ => True`, and
`interventions := fun _ m => match m with | none => False | some _ => True`, making
`ModularWriteIsolated` hold unconditionally.

Wen side: `wen/wen-native/03_c3_compression_and_iso.wenz`, unit `C5-ATTN-COMP`
(`wen/wen-core/03_c3_compression_and_iso.wenc`), exported into
`WenCone.minimal_causal_quotient_universal.DaoliKernelV2Export.minimal_causal_quotient_universal`.
Dao side: `formal/Dao/Core/Structure/CausalCompression.lean`.
-/

namespace WenBridges.MinimalCausalQuotientUniversal

open WenBridges
open Dao.Core.Structure.CausalCompression
open Dao.Core.Structure.SurgicalIntervention

noncomputable section
set_option linter.unusedVariables false

open WenCone.minimal_causal_quotient_universal.DaoliKernelV2Export renaming
  Eq → WEq, And → WAnd, and_left → wand_left, and_right → wand_right,
  Prod → WProd, Exists → WExists, prod_fst → wprod_fst, prod_snd → wprod_snd,
  MonotoneOp → WMonotoneOp, PostFixed → WPostFixed, Gfp → WGfp,
  HasSection → WHasSection, RespectsKer → WRespectsKer,
  StatePair → WStatePair, pair_fst → wpair_fst, pair_snd → wpair_snd, pair_mk → wpair_mk,
  causal_bisim_step → wcausal_bisim_step, CausalEquiv → WCausalEquiv,
  IsCausalQuotient → WIsCausalQuotient

private theorem eqSymm {α : Type} {x y : α} (h : x = y) : y = x :=
  Eq.rec (motive := fun z _ => z = x) (Eq.refl x) h

private theorem eqTrans {α : Type} {x y z : α} (h₁ : x = y) (h₂ : y = z) : x = z :=
  Eq.rec (motive := fun w _ => x = w) h₁ h₂

private theorem congrArg' {α β : Type} (f : α → β) {x y : α} (h : x = y) : f x = f y :=
  Eq.rec (motive := fun z _ => f x = f z) (Eq.refl (f x)) h

theorem eqIff {α : Type} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

theorem andIff (a b : Prop) : WAnd a b ↔ (a ∧ b) :=
  ⟨fun h => WAnd.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => WAnd a b) (fun x y => WAnd.intro a b x y) h⟩

theorem existsIff {α : Sort _} (p : α → Prop) : WExists α p ↔ ∃ x, p x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, p x) (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => WExists α p) (fun x hx => WExists.intro α p x hx) h⟩

private def toPair {S : Type} (p : WStatePair S) : S × S :=
  WProd.rec (motive := fun _ => S × S) (fun a b => (a, b)) p

private def fromPair {S : Type} (p : S × S) : WStatePair S :=
  WProd.mk S S p.1 p.2

private theorem toFromPair {S : Type} (p : S × S) : toPair (fromPair p) = p :=
  Prod.rec (motive := fun p => toPair (fromPair p) = p) (fun _ _ => Eq.refl _) p

private theorem fromToPair {S : Type} (p : WStatePair S) : fromPair (toPair p) = p :=
  WProd.rec (motive := fun p => fromPair (toPair p) = p) (fun _ _ => Eq.refl _) p

private def mkSystem (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) :
    CausalCompressionSystem S Unit Unit (fun _ => Unit) (Option I) Out where
  modular := {
    channel := fun _ _ => ()
    mech := fun _ => none
    stepOf := fun f s => match f () with
      | none => st s
      | some i => dos i s
    override := fun _ _ m' _ => m'
    overrideEq := fun _ _ _ => Eq.refl _
    overrideNe := fun _ i _ j hNe =>
      PUnit.rec (motive := fun a => j ≠ a → _)
        (fun h => PUnit.rec (motive := fun b => b ≠ () → _)
          (fun h' => False.rec _ (h' (Eq.refl ()))) j h) i hNe
  }
  sys := fun _ => none
  causalScope := fun _ _ => True
  interventions := fun _ m => match m with | none => False | some _ => True
  eval := ev
  quot := fun _ => ()
  codebookCost := 0
  evalStepCost := fun _ => 0
  compressedStepCost := fun _ => 0

private theorem bisimStepIff (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin)
    (R : WStatePair S → Prop) (R' : S × S → Prop)
    (hR : ∀ p, R (fromPair p) ↔ R' p) (p : S × S) :
    wcausal_bisim_step S Out I ev st dos R (fromPair p) ↔
      causalBisimStep (mkSystem S Out I ev st dos QMin qMin) R' p :=
  ⟨fun h =>
     WAnd.rec (motive := fun _ => causalBisimStep (mkSystem S Out I ev st dos QMin qMin) R' p)
       (fun hEval hRest =>
         WAnd.rec (motive := fun _ => causalBisimStep (mkSystem S Out I ev st dos QMin qMin) R' p)
           (fun hPass hDo =>
             ⟨(eqIff _ _).mp hEval,
              (hR (st p.1, st p.2)).mp hPass,
              fun _ m' hm' =>
                Option.rec
                  (motive := fun m => (match m with | none => False | some _ => True) →
                    R' (doStep (mkSystem S Out I ev st dos QMin qMin).modular
                          (mkSystem S Out I ev st dos QMin qMin).sys () m p.1,
                        doStep (mkSystem S Out I ev st dos QMin qMin).modular
                          (mkSystem S Out I ev st dos QMin qMin).sys () m p.2))
                  (fun hFalse => False.rec _ hFalse)
                  (fun i _ => (hR (dos i p.1, dos i p.2)).mp (hDo i))
                  m' hm'⟩)
           hRest)
       h,
   fun ⟨hEval, hPass, hDo⟩ =>
     WAnd.intro _ _
       ((eqIff _ _).mpr hEval)
       (WAnd.intro _ _
         ((hR (st p.1, st p.2)).mpr hPass)
         (fun i => (hR (dos i p.1, dos i p.2)).mpr (hDo () (some i) True.intro)))⟩

theorem causalEquivIff (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (s t : S) :
    WCausalEquiv S Out I ev st dos s t ↔
      CausalEquiv (mkSystem S Out I ev st dos QMin qMin) s t :=
  ⟨fun h =>
     Exists.rec
       (motive := fun _ => CausalEquiv (mkSystem S Out I ev st dos QMin qMin) s t)
       (fun (K : WStatePair S → Prop) hK =>
         WAnd.rec
           (motive := fun _ => CausalEquiv (mkSystem S Out I ev st dos QMin qMin) s t)
           (fun hPost hst =>
             ⟨fun p => K (fromPair p),
              fun p hp =>
                (bisimStepIff S Out I ev st dos QMin qMin K (fun p => K (fromPair p))
                  (fun _ => iffRefl _) p).mp (hPost (fromPair p) hp),
              hst⟩)
           hK)
       ((existsIff (α := WStatePair S → Prop)
         (fun K =>
           WAnd (WPostFixed (WStatePair S) (wcausal_bisim_step S Out I ev st dos) K)
             (K (wpair_mk S s t)))).mp h),
   fun ⟨K', hPost', hst'⟩ =>
     WExists.intro (WStatePair S → Prop) _ (fun q => K' (toPair q))
       (WAnd.intro _ _
         (fun q hq =>
           let hp : K' (toPair q) := hq
           let hStep := (bisimStepIff S Out I ev st dos QMin qMin (fun q => K' (toPair q)) K'
             (fun p => Eq.rec (motive := fun z _ => K' z ↔ K' p) (iffRefl (K' p)) (eqSymm (toFromPair p)))
             (toPair q)).mpr (hPost' (toPair q) hp)
           Eq.rec (motive := fun z _ => wcausal_bisim_step S Out I ev st dos (fun q => K' (toPair q)) z)
             hStep (fromToPair q))
         hst')⟩

private theorem passiveClosedOfFib {S Q : Type} {q : S → Q} {step : S → S}
    (hFib : ∀ s s', q s = q s' → q (step s) = q (step s')) :
    PassiveClosed q step :=
  fun k y z ⟨s, t, hs, hst, ht⟩ ⟨s', t', hs', hst', ht'⟩ =>
    let hq : q s = q s' := eqTrans hs (eqSymm hs')
    let hStep : q (step s) = q (step s') := hFib s s' hq
    let htStep : q t = q (step s) := congrArg' q hst
    let ht'Step : q t' = q (step s') := congrArg' q hst'
    eqTrans (eqSymm ht) (eqTrans htStep (eqTrans hStep (eqTrans (eqSymm ht'Step) ht')))

private theorem fibOfPassiveClosed {S Q : Type} {q : S → Q} {step : S → S}
    (hPass : PassiveClosed q step) :
    ∀ s s', q s = q s' → q (step s) = q (step s') :=
  fun s s' hq =>
    hPass (q s) (q (step s)) (q (step s'))
      ⟨s, step s, Eq.refl _, Eq.refl _, Eq.refl _⟩
      ⟨s', step s', eqSymm hq, Eq.refl _, Eq.refl _⟩

theorem isCausalQuotientIff (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (Q' : Type) (q : S → Q') :
    WIsCausalQuotient S Out I Q' ev st dos q ↔
      IsCausalQuotient (mkSystem S Out I ev st dos QMin qMin) q :=
  ⟨fun hq =>
     { evalClosed := fun s t hEq =>
         (eqIff _ _).mp ((andIff _ _).mp (hq s t ((eqIff _ _).mpr hEq))).1
       passiveClosed := passiveClosedOfFib fun s t hEq =>
         (eqIff _ _).mp
           ((andIff _ _).mp ((andIff _ _).mp (hq s t ((eqIff _ _).mpr hEq))).2).1
       surgicalClosed := fun _ m' hm' s t hEq =>
         Option.rec
           (motive := fun m => (match m with | none => False | some _ => True) →
             q (doStep (mkSystem S Out I ev st dos QMin qMin).modular
                  (mkSystem S Out I ev st dos QMin qMin).sys () m s) =
             q (doStep (mkSystem S Out I ev st dos QMin qMin).modular
                  (mkSystem S Out I ev st dos QMin qMin).sys () m t))
           (fun hFalse => False.rec _ hFalse)
           (fun i _ =>
             (eqIff _ _).mp
               (((andIff _ _).mp ((andIff _ _).mp (hq s t ((eqIff _ _).mpr hEq))).2).2 i))
           m' hm' },
   fun hq s t hEq =>
     let hEq' := (eqIff _ _).mp hEq
     WAnd.intro _ _
       ((eqIff _ _).mpr (hq.evalClosed s t hEq'))
       (WAnd.intro _ _
         ((eqIff _ _).mpr (fibOfPassiveClosed hq.passiveClosed s t hEq'))
         (fun i => (eqIff _ _).mpr (hq.surgicalClosed () (some i) True.intro s t hEq')))⟩

namespace WenEntry

def hReal (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) : Prop :=
  ∀ (s t : S), WAnd (WEq QMin (qMin s) (qMin t) → WCausalEquiv S Out I ev st dos s t)
    (WCausalEquiv S Out I ev st dos s t → WEq QMin (qMin s) (qMin t))

def conclusion (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) : Prop :=
  WAnd
    (∀ (Q : Type) (q : S → Q), WIsCausalQuotient S Out I Q ev st dos q → WRespectsKer S Q QMin q qMin)
    (WAnd
      (WIsCausalQuotient S Out I QMin ev st dos qMin)
      (∀ (Q : Type) (q : S → Q) (sec : Q → S),
        WIsCausalQuotient S Out I Q ev st dos q → WHasSection S Q q sec →
          WAnd
            (∀ (s : S), WEq QMin (qMin s) (qMin (sec (q s))))
            (∀ (g : Q → QMin),
              (∀ (s : S), WEq QMin (qMin s) (g (q s))) →
              ∀ (k : Q), WEq QMin (g k) (qMin (sec k)))))

end WenEntry

def WenStatement : Prop :=
  ∀ (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin)
    (hReal : WenEntry.hReal S Out I ev st dos QMin qMin),
    WenEntry.conclusion S Out I ev st dos QMin qMin

theorem wenStatementIsExport : WenStatement :=
  @WenCone.minimal_causal_quotient_universal.DaoliKernelV2Export.minimal_causal_quotient_universal

namespace DaoEntry

universe u v w z q x u' x'

def hIso {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) : Prop :=
  ModularWriteIsolated C.modular C.sys C.causalScope C.interventions

def hRealizes {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    {Out : Type q} (C : CausalCompressionSystem S Q Idx Val Mech Out)
    {QMin : Type u'} (qMin : S → QMin) : Prop :=
  ∀ s t, qMin s = qMin t ↔ CausalEquiv C s t

def conclusion {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    {Out : Type q} (C : CausalCompressionSystem S Q Idx Val Mech Out)
    {QMin : Type u'} (qMin : S → QMin) : Prop :=
  (∀ {Q' : Type x'} (q : S → Q'), IsCausalQuotient C q → ∀ s t, q s = q t → qMin s = qMin t) ∧
  IsCausalQuotient C qMin ∧
  (∀ secMin : QMin → S, (∀ k, qMin (secMin k) = k) →
    ModularSurgicalQuotient qMin C.modular C.sys C.causalScope C.interventions) ∧
  (∀ {Q' : Type x'} (q : S → Q') (sec : Q' → S),
    IsCausalQuotient C q → (∀ k, q (sec k) = k) →
    ∃ factor : Q' → QMin,
      (∀ s, qMin s = factor (q s)) ∧
      (∀ g : Q' → QMin, (∀ s, qMin s = g (q s)) → ∀ k, g k = factor k)) ∧
  (∀ {Q' : Type x'} (q : S → Q') {reps : List S} {ys : List Q'},
    IsCausalQuotient C q → Dao.Core.Kernel.Arithmetic.DistinctUnder (CausalEquiv C) reps →
    (∀ s, s ∈ reps → q s ∈ ys) →
    reps.length ≤ ys.length)

end DaoEntry

def DaoStatement.{i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈} : Prop :=
  ∀ {S : Type i₁} {Q : Type i₆} {Idx : Type i₂} {Val : Idx → Type i₃} {Mech : Type i₄}
    {Out : Type i₅} (C : CausalCompressionSystem S Q Idx Val Mech Out),
    DaoEntry.hIso C →
    ∀ {QMin : Type i₇} (qMin : S → QMin), DaoEntry.hRealizes C qMin →
    DaoEntry.conclusion.{i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈} C qMin

theorem daoStatementIsDao :
    DaoStatement.{u₁, u₂, u₃, u₄, u₅, u₆, u₇, u₈} :=
  @Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal

/-! ### Substitutions and glue over the Wen telescope -/

def σS (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Type := S

def σQ (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Type := Unit

def σIdx (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Type := Unit

def σVal (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Unit → Type := fun _ => Unit

def σMech (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Type := Option I

def σOut (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Type := Out

def σC (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    CausalCompressionSystem S Unit Unit (fun _ => Unit) (Option I) Out :=
  mkSystem S Out I ev st dos QMin qMin

def σQMin (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    Type := QMin

def σqMin (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    S → QMin := qMin

theorem hIsoGlue (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    DaoEntry.hIso (mkSystem S Out I ev st dos QMin qMin) :=
  ⟨fun _ => True.intro, fun _ _ _ _ _ hNot => False.rec _ (hNot True.intro)⟩

theorem hRealizesGlue (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin) :
    DaoEntry.hRealizes (mkSystem S Out I ev st dos QMin qMin) qMin :=
  fun s t =>
    ⟨fun hEq => (causalEquivIff S Out I ev st dos QMin qMin s t).mp
        (((andIff _ _).mp (hReal s t)).1 ((eqIff _ _).mpr hEq)),
     fun hCE => (eqIff _ _).mp
        (((andIff _ _).mp (hReal s t)).2 ((causalEquivIff S Out I ev st dos QMin qMin s t).mpr hCE))⟩

theorem conclusionGlue (S Out I : Type) (ev : S → Out) (st : S → S) (dos : I → S → S)
    (QMin : Type) (qMin : S → QMin) (hReal : WenEntry.hReal S Out I ev st dos QMin qMin)
    (h : DaoEntry.conclusion.{0, 0, 0, 0, 0, 0, 0, 0} (mkSystem S Out I ev st dos QMin qMin) qMin) :
    WenEntry.conclusion S Out I ev st dos QMin qMin :=
  WAnd.intro _ _
    (fun Q q hq s t hKer =>
      (eqIff _ _).mpr
        (h.1 q ((isCausalQuotientIff S Out I ev st dos QMin qMin Q q).mp hq) s t ((eqIff _ _).mp hKer)))
    (WAnd.intro _ _
      ((isCausalQuotientIff S Out I ev st dos QMin qMin QMin qMin).mpr h.2.1)
      (fun Q q sec hq hSec =>
        let hSec' : ∀ k, q (sec k) = k := fun k => (eqIff _ _).mp (hSec k)
        let hQuot' : IsCausalQuotient (mkSystem S Out I ev st dos QMin qMin) q :=
          (isCausalQuotientIff S Out I ev st dos QMin qMin Q q).mp hq
        Exists.rec
          (motive := fun _ =>
            WAnd
              (∀ (s : S), WEq QMin (qMin s) (qMin (sec (q s))))
              (∀ (g : Q → QMin),
                (∀ (s : S), WEq QMin (qMin s) (g (q s))) →
                ∀ (k : Q), WEq QMin (g k) (qMin (sec k))))
          (fun (factor : Q → QMin) hFactor =>
            let hFactorSec : ∀ k, qMin (sec k) = factor k := fun k =>
              eqTrans (hFactor.1 (sec k)) (congrArg' factor (hSec' k))
            WAnd.intro _ _
              (fun s =>
                (eqIff _ _).mpr (eqTrans (hFactor.1 s) (eqSymm (hFactorSec (q s)))))
              (fun g hg k =>
                (eqIff _ _).mpr
                  (eqTrans (hFactor.2 g (fun s => (eqIff _ _).mp (hg s)) k) (eqSymm (hFactorSec k)))))
          (h.2.2.2.1 q sec hQuot' hSec')))

theorem wenFromDao : WenStatement :=
  fun S Out I ev st dos QMin qMin hReal =>
    conclusionGlue S Out I ev st dos QMin qMin hReal
      (@Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal.{0, 0, 0, 0, 0, 0, 0, 0}
        (σS S Out I ev st dos QMin qMin hReal)
        (σQ S Out I ev st dos QMin qMin hReal)
        (σIdx S Out I ev st dos QMin qMin hReal)
        (σVal S Out I ev st dos QMin qMin hReal)
        (σMech S Out I ev st dos QMin qMin hReal)
        (σOut S Out I ev st dos QMin qMin hReal)
        (σC S Out I ev st dos QMin qMin hReal)
        (hIsoGlue S Out I ev st dos QMin qMin hReal)
        (σQMin S Out I ev st dos QMin qMin hReal)
        (σqMin S Out I ev st dos QMin qMin hReal)
        (hRealizesGlue S Out I ev st dos QMin qMin hReal))

open WenBridges.Guard in
def spec : Spec where
  id := "minimal_causal_quotient_universal"
  wenZh := "极小因果商"
  wenEn := "minimal_causal_quotient_universal"
  wenUnit := "C5-ATTN-COMP"
  wenFile := "wen/wen-native/03_c3_compression_and_iso.wenz"
  wenCoreFile := "wen/wen-core/03_c3_compression_and_iso.wenc"
  daoFile := "formal/Dao/Core/Structure/CausalCompression.lean"
  wenThm := ``WenCone.minimal_causal_quotient_universal.DaoliKernelV2Export.minimal_causal_quotient_universal
  daoThm := ``Dao.Core.Structure.CausalCompression.minimalCausalQuotientUniversal
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``wand_left
  wenAndRight := ``wand_right
  grade := "c"
  relation := "instance"
  specialised := "Specialise Dao CausalCompressionSystem at Type 0 with Idx := Unit, Val := fun _ => Unit, Mech := Option I (none = passive st, some i = surgical dos i), and causalScope := True so ModularWriteIsolated holds trivially."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Out" },
    { sort := "carrier", index := 2, name := "I" },
    { sort := "carrier", index := 3, name := "ev" },
    { sort := "carrier", index := 4, name := "st" },
    { sort := "carrier", index := 5, name := "dos" },
    { sort := "carrier", index := 6, name := "QMin" },
    { sort := "carrier", index := 7, name := "qMin" },
    { sort := "premise", index := 8, name := "hReal", entry := ``WenEntry.hReal },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "Q", glue := ``σQ },
    { sort := "carrier", index := 2, name := "Idx", glue := ``σIdx },
    { sort := "carrier", index := 3, name := "Val", glue := ``σVal },
    { sort := "carrier", index := 4, name := "Mech", glue := ``σMech },
    { sort := "carrier", index := 5, name := "Out", glue := ``σOut },
    { sort := "carrier", index := 6, name := "C", glue := ``σC },
    { sort := "premise", index := 7, name := "hIso", entry := ``DaoEntry.hIso, glue := ``hIsoGlue },
    { sort := "carrier", index := 8, name := "QMin", glue := ``σQMin },
    { sort := "carrier", index := 9, name := "qMin", glue := ``σqMin },
    { sort := "premise", index := 10, name := "hRealizes", entry := ``DaoEntry.hRealizes, glue := ``hRealizesGlue },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WAnd, ``And, ``andIff),
    (``WExists, ``Exists, ``existsIff),
    (``WCausalEquiv, ``CausalEquiv, ``causalEquivIff),
    (``WIsCausalQuotient, ``IsCausalQuotient, ``isCausalQuotientIff)]
  helpers := [``eqSymm, ``eqTrans, ``congrArg', ``toPair, ``fromPair, ``toFromPair, ``fromToPair,
    ``mkSystem, ``bisimStepIff, ``passiveClosedOfFib, ``fibOfPassiveClosed]

#eval WenBridges.Guard.run spec `WenBridges.MinimalCausalQuotientUniversal

#print axioms eqIff
#print axioms andIff
#print axioms existsIff
#print axioms causalEquivIff
#print axioms isCausalQuotientIff
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hIsoGlue
#print axioms hRealizesGlue
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.MinimalCausalQuotientUniversal
