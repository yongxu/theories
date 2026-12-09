import WenLi.Laws
import WenLi.GluingBundle
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.Kernel.Diagonal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import DaoliNativeKernel
import DaoliGrammar.FiniteBasisRefinement

set_option genInjectivity false

/-!
# WenLi.Pillars — Downward Bridge Theorems to `Becoming`, `DaoliNativeKernel`, and `WFB1` (`0` axioms)

Connects the purified `WenLi` Laws (`境 · 衡 · 迭 · 格`) downward to existing `main` pillars
with **zero edits** to any target module:
1. **Four Pillars (`P1–P4`) → `Becoming.Kernel.*`:**
   - `P1` (`观与盲`): `p1_adjoint_gap_refutes_closed_cert`, `p1_lue_iff_exact_summary`;
   - `P2` (`存与耗`): `p2_gfp_viable_iff_modal_gfp`, `p2_cyclic_dissipative_viable`;
   - `P3` (`合与阻`): `p3_gluing_crossed_refutes_total`, `p3_he_er_bu_tong_witness`,
     `p3_twisted_bundle_no_global_section`;
   - `P4` (`展与开`): `p4_diagonal_forces_stratification`, `p4_dao_ke_dao_homogeneous`.
2. **Firewalls → `Becoming.FinitePrefixFirewall` & `Becoming.EvaluativeIndependence`:**
   - `bridge_finitePrefix_to_queV`, `bridge_evaluativeIndependence_to_wall2`.
3. **`DaoliNativeKernel` (`字 × 数学`):**
   - `bridge_lueV_iff_native_closed`, `bridge_wall2_iff_native_du`,
     `bridge_gfpViable_iff_native_he`, `bridge_queV_to_native_si_mang`.
4. **`DaoliGrammar.FiniteBasisRefinement` (`WFB1`):**
   - Exact bijection `EpistemicStatus ↔ TriState` (`epistemicToTriState`, `triStateToEpistemic`,
     `epistemic_triState_bijection`, `epistemic_triState_native_huni`);
   - Exact equivalences `lueV_iff_wfb1_fiberConstInScope`,
     `queV_exists_iff_wfb1_fiberSplitInScope`, and `soundStatus_implies_wfb1_soundState`.
-/

namespace WenLi

open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Enriched
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

universe u v w z v₂ w₂ z₂

/-! ## 1. Four Pillars (`P1–P4`) → `Becoming.Kernel.*` -/

theorem p1_adjoint_gap_refutes_closed_cert {S : Type u} {Q : Type v}
    (q : S → Q) (P : S → Prop) (b : Q)
    (hQ : QueV ⟨q⟩ P b)
    (cert : S → Prop) (hClosed : Closed (ViewAgree ⟨q⟩) cert) :
    ¬ ((∀ s, P s → cert s) ∧ (∀ s, cert s → P s)) := by
  obtain ⟨e₁, e₂, he₁, he₂, hp₁, hnp₂⟩ := (queV_iff_split ⟨q⟩ P b).mp hQ
  have hAg : ViewAgree ⟨q⟩ e₁ e₂ := he₁.trans he₂.symm
  exact (agree_refutes_closed_cert hAg hp₁ hnp₂ cert hClosed).2.2

theorem p1_lue_iff_exact_summary {C : Type u} {S : Type v} {Q : Type w}
    (live : C → S → Prop) (q : S → Q) :
    ExactSummary live q ↔ ∀ c : C, LueV ⟨q⟩ (live c) :=
  exactSummary_iff_closed_fibers live q

theorem p2_gfp_viable_iff_modal_gfp {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    GfpViable (procStepRel P) guard s ↔
    (Gfp (guardBoxOp (procStepRel P) guard) s ∧
     ∀ t, (∃ as, Trace P s as t) → guard t) := by
  have hG := gfp_step_viability P guard s
  constructor
  · intro ⟨I, hIs, hSub, hCl⟩
    have hPost : PostFixed (guardBoxOp (procStepRel P) guard) I :=
      (soundFor_iff_postFixed (Agree := procStepRel P) (T := guard) (S := I)).mp ⟨hCl, hSub⟩
    have hBest : Gfp (guardBoxOp (procStepRel P) guard) s := gfp_greatest hPost s hIs
    exact ⟨hBest, hG.mp hBest⟩
  · intro ⟨hBest, _⟩
    refine ⟨Gfp (guardBoxOp (procStepRel P) guard), hBest, ?_, ?_⟩
    · exact (best_soundFor (Agree := procStepRel P) (T := guard)).2
    · exact (best_soundFor (Agree := procStepRel P) (T := guard)).1

theorem p2_cyclic_dissipative_viable {V : Type u} {M : OrderedScale V}
    (hI : Interchange M) (hCancel : RightCancellative M)
    {X₁ : Type v} {U₁ : Type w} {Y₁ : Type z}
    {X₂ : Type v₂} {U₂ : Type w₂} {Y₂ : Type z₂}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allowed : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
        (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) :
    let P := (coupledScalePair hI D₁ D₂).toProcess Allowed
    let G : (X₁ × X₂) → Prop := fun p => M.le (M.add (D₁.storage p.1) (D₂.storage p.2)) R
    (∀ p, G p → GfpViable (procStepRel P) G p) ∧
    (∀ x₁ x₂ x₁' x₂' us, G (x₁, x₂) → Trace P (x₁, x₂) us (x₁', x₂') → G (x₁', x₂')) := by
  intro P G
  have hInv := cyclic_scale_pair_dissipative_invariant hI hCancel D₁ D₂ Allowed R hCyclicNeutral
  refine ⟨fun p hp => ?_, hInv.2.2⟩
  exact (p2_gfp_viable_iff_modal_gfp P G p).mpr
    ⟨hInv.2.1 p.1 p.2 hp, (gfp_step_viability P G p).mp (hInv.2.1 p.1 p.2 hp)⟩

theorem p3_gluing_crossed_refutes_total {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop) (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx : C, live ctx x → live ctx y) :=
  total_refutes_crossed_relations live le hTotal hCA hCnB hDB hDnA

theorem p3_he_er_bu_tong_witness :
    let v₁ : View Bool Bool := ⟨fun b => b⟩
    let v₂ : View Bool Bool := ⟨fun b => !b⟩
    (∃ g : GluedView v₁ v₂, g.left ≠ g.right) ∧
    (¬ ∃ g : GluedView v₁ v₂, g.left = g.right) :=
  ⟨⟨⟨false, true, rfl⟩, Bool.noConfusion⟩,
   fun ⟨⟨e₁, e₂, hGlue⟩, hEq⟩ => by
     cases e₂ with
     | false => exact Bool.noConfusion (hEq.symm.trans hGlue)
     | true => exact Bool.noConfusion (hEq.symm.trans hGlue)⟩

/-- Any locally-covered `HorizonAtlas` carrying a `TwistHolonomy` loop admits neither a global
section nor a flat context-free `LueV` summary (unifying `P3` obstruction with `P1` blindness). -/
theorem p3_twisted_bundle_no_global_section
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (tw : TwistHolonomy A) :
    ¬ GlobalSection A ∧
    ∀ σ : (k : Patch) → LocalSection A k, ¬ LueV (patchForgetView A) (FlatSectionPred σ) := by
  have hNo : ¬ GlobalSection A := twistHolonomy_refutes_globalSection tw
  exact ⟨hNo, fun σ => (twisted_atlas_refutes_flat_lueV hLoc home hCov hNo σ).1⟩

theorem p4_diagonal_forces_stratification {A : Type u} {B : Type v}
    {same : B → B → Prop} {f : B → B} (moves : Moves same f) (ψ : A → A → B) :
    ¬ Says same ψ (gap f ψ) :=
  gap_unsaid moves ψ

theorem p4_dao_ke_dao_homogeneous {Code : Type u} (eval : Code → Code → Prop) :
    ¬ ∃ c : Code, ∀ x : Code, (eval c x ↔ ¬ eval x x) :=
  claims_gap eval

/-! ## 2. Firewalls → `Becoming.FinitePrefixFirewall` & `Becoming.EvaluativeIndependence` -/

theorem bridge_finitePrefix_to_queV {S : Type u} (T : Nat)
    {Eternal : (Nat → S) → Prop} {q₀ : Fin T → S}
    (hQ : QueV (prefixView T) Eternal q₀)
    (cert : (Nat → S) → Prop) (hClosed : Closed (ViewAgree (prefixView T)) cert) :
    ¬ ((∀ tr, Eternal tr → cert tr) ∧ (∀ tr, cert tr → Eternal tr)) := by
  obtain ⟨tr₁, tr₂, h1, h2, hYes, hNo⟩ := (queV_iff_split (prefixView T) Eternal q₀).mp hQ
  exact (agree_refutes_exact_classifier (Agree := ViewAgree (prefixView T))
    (h1.trans h2.symm) hYes hNo cert hClosed).2.2

theorem bridge_evaluativeIndependence_to_wall2 {D : Type u} {V : Type v}
    (law : D → V → Prop) :
    Independent law ↔ LueV (forgetValView : View (D × V) D) (fun p => law p.1 p.2) :=
  (wall2_forgetVal_iff_paramIndep law).symm

/-! ## 3. Downward Bridge → `DaoliNativeKernel` (`字 × 数学`) -/

theorem bridge_lueV_iff_native_closed {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    LueV v A ↔ Daoli.Native.«闭» (ViewAgree v) A :=
  Iff.rfl

theorem bridge_wall2_iff_native_du {D : Type u} {V : Type v} (law : D → V → Prop) :
    LueV (forgetValView : View (D × V) D) (fun p => law p.1 p.2) ↔ Daoli.Native.«独» law :=
  wall2_forgetVal_iff_paramIndep law

theorem bridge_gfpViable_iff_native_he {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (s : S) :
    GfpViable (procStepRel P) guard s ↔
    Daoli.Native.«核» (Daoli.Native.«守步» (procStepRel P) guard) s :=
  ⟨fun h => (p2_gfp_viable_iff_modal_gfp P guard s).mp h |>.1,
   fun h => (p2_gfp_viable_iff_modal_gfp P guard s).mpr ⟨h, (gfp_step_viability P guard s).mp h⟩⟩

theorem bridge_queV_to_native_si_mang {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A cert : Inner → Prop) {b : Outer}
    (hQ : QueV v A b) (hClosed : Daoli.Native.«闭» (ViewAgree v) cert) :
    ¬ (∀ u, cert u ↔ A u) := by
  obtain ⟨e₁, e₂, h1, h2, hA1, hNA2⟩ := (queV_iff_split v A b).mp hQ
  exact Daoli.Native.«四盲合一».{u, 0, 0}.1 (h1.trans h2.symm) hA1 hNA2 hClosed

/-! ## 4. Downward Bridge → `DaoliGrammar.FiniteBasisRefinement` (`EpistemicStatus ↔ WFB1.TriState`) -/

/-- Forward map of the exact L1 bijection `EpistemicStatus ↔ WFB1.TriState`. -/
def epistemicToTriState : EpistemicStatus → DaoliGrammar.FiniteBasisRefinement.TriState
  | .ding => .preserved
  | .lue => .safelyOmitted
  | .que => .needsGuidance

/-- Inverse map of the exact L1 bijection `WFB1.TriState ↔ EpistemicStatus`. -/
def triStateToEpistemic : DaoliGrammar.FiniteBasisRefinement.TriState → EpistemicStatus
  | .preserved => .ding
  | .safelyOmitted => .lue
  | .needsGuidance => .que

/-- **Exact L1 Bijection (`epistemic_triState_bijection`, `0` axioms):**
`WenLi.EpistemicStatus {ding, lue, que}` is in strict 1-to-1 bijection with
`DaoliGrammar.FiniteBasisRefinement.TriState {preserved, safelyOmitted, needsGuidance}`. -/
theorem epistemic_triState_bijection :
    (∀ e : EpistemicStatus, triStateToEpistemic (epistemicToTriState e) = e) ∧
    (∀ t : DaoliGrammar.FiniteBasisRefinement.TriState,
      epistemicToTriState (triStateToEpistemic t) = t) :=
  ⟨fun e => by cases e <;> rfl, fun t => by cases t <;> rfl⟩

/-- Native `Daoli.Native.«互逆»` packaging of the L1 `EpistemicStatus ↔ TriState` bijection. -/
theorem epistemic_triState_native_huni :
    Daoli.Native.«互逆» epistemicToTriState triStateToEpistemic :=
  epistemic_triState_bijection

theorem lueV_iff_wfb1_fiberConstInScope {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    LueV v A ↔ DaoliGrammar.FiniteBasisRefinement.FiberConstInScope v.proj A :=
  ⟨fun hL x y hEq => ⟨fun hx => hL x hx y hEq, fun hy => hL y hy x hEq.symm⟩,
   fun hC x hx y hEq => (hC x y hEq).mp hx⟩

theorem queV_exists_iff_wfb1_fiberSplitInScope {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) :
    (∃ b : Outer, QueV v A b) ↔ DaoliGrammar.FiniteBasisRefinement.FiberSplitInScope v.proj A :=
  ⟨fun ⟨_, ⟨x, hx, hAx⟩, ⟨y, hy, hNAy⟩⟩ => ⟨x, y, hx.trans hy.symm, hAx, hNAy⟩,
   fun ⟨x, y, hEq, hAx, hNAy⟩ => ⟨v.proj x, ⟨x, rfl, hAx⟩, ⟨y, hEq.symm, hNAy⟩⟩⟩

theorem soundStatus_implies_wfb1_soundState {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) (b : Outer) (st : EpistemicStatus)
    (hS : SoundStatus v A b st) :
    DaoliGrammar.FiniteBasisRefinement.SoundState v.proj A (epistemicToTriState st) := by
  cases st with
  | ding => exact trivial
  | lue => exact (lueV_iff_wfb1_fiberConstInScope v A).mp hS
  | que => exact trivial

end WenLi
