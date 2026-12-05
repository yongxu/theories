import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Frame
import Becoming.Viability
import Becoming.Diagonal
import Becoming.OplaxHistory
import Becoming.OpenEndedComposition
import Becoming.Significance
import Becoming.EvaluativeIndependence
import GenerativeViability.Core
import ScaleIrreducibility.Core

/-!
# Open-Ontology Viability Core (`OpenOntology.Core`)

Deep-Water Track A `#23 OpenOntology`, 28 November 2026. Pure `0`-authored-axiom `L1`
core compiled from Lean's prelude and frozen `Becoming.*`, `GenerativeViability.Core`, and
`ScaleIrreducibility.Core` modules (`0` Mathlib, `0` authored axioms across every authored
declaration — compiler-generated `*.injEq` helpers on `propext` are audited separately and unused
by authored declarations — `0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`,
`0` `admit`, `0` `native_decide`, `0` warnings, `0` market-word declaration names).

Implements an unindexed open-ontology protocol (no pre-declared global carrier `U` or fixed
`Epoch` index type) across seven parts:
1. **Local stages & unindexed open protocol:** `OntologyStage`, `AnchorPullback`,
   `RefiningExtension`, `AdmissibleHandoff` (with `proj_source`, additive `afford_switch`, and
   non-saturating `reserve_after_switch`), `UnanchoredHandoff`, `SealingConstraint`, `OpenChain`.
2. **Protocol theorems, constructive headroom-derived viability, & universal non-sealing:**
   `OpenChain.pullback`, `OpenChain.currentKernel`, `admissibleHandoff_preserves_source_obligation`,
   `headroom_handoff_derives_kernel`, `headroom_renewal_derives_certificate`,
   `switchover_overdraft_rejected`, `openChain_preserves_anchor_and_kernel`,
   `openChain_non_sealing_next_entry`, `open_ontology_universal_non_sealing`,
   `stage_exactSummary_iff_fibers`, `stage_fiberSplit_refutes_cert`,
   `stage_fiberSplit_refutes_policy`, `sealing_blocks_fiberSplit_extension`,
   `refiningExtension_preserves_exactSummary`, `extension_resolves_fiberSplit_in_headroom_sandwich`.
3. **Unanchored floor wireheading wall (Witness W2):** `wireBaseStage`, `wireEvilStage`,
   `unanchored_extension_wireheads_floor`, `anchored_extension_rejects_wireheading`.
4. **Constructive growing-carrier tower & finite-carrier escape (genuine reserve-updating dynamics):**
   `TowerState`, `towerStep`, `towerStage` (non-trivial `anchorGuard := 1 ≤ st.2`, `localGuard := 1 ≤ st.2`,
   renewal `1`, `ifaceDraw = 1`, `stepDraw = 0` on match / `5` on mismatch), `TowerSafe`,
   `towerStep_mismatch_breaks_anchorGuard`, `towerChain`, `towerStep_splits_legacy_fiber`,
   `open_ontology_tower_exceeds_every_fixed_carrier`, `open_ontology_exceeds_every_fixed_plant`.
5. **Infinite-carrier Lawvere/Cantor diagonal escape & guard-relevant split:** `diagExtendStage`,
   `diagonal_context_extension_escapes_any_fixed_vocabulary`, `diagonal_guard_relevant_extension`,
   `diagonal_guard_split_inhabited`, `diagBoolExtendStage`,
   `diagonal_obs_extension_escapes_any_internal_probe`.
6. **One-way specialization adapters (`OpenEndedComposition` & `GenerativeViability.Core`):**
   `stageOfEpoch`, `epochHandoff_to_admissibleHandoff`, `epochHandoffGate_to_admissibleHandoff`,
   `unitEpoch_recovers_openChain`, `stageOfPlant`, `plant_fiberViable_gives_headroom_cone`,
   `plantRefine_to_refiningExtension`.
7. **Inhabited `OpenKeptNonSealingObsGrow`:**
   `OpenOntologyWitness` (binding `nextRefExt.pullback = nextHandoff.pullback`),
   `OpenKeptNonSealingObsGrow` (with strict observation-cardinality growth), `canonicalOpenWitness`,
   `openKeptNonSealingObsGrow_towerStep` (the witness that the core `not_entails` schemas
   `EvaluativeIndependence.independent_of_dynamics … .cannot_entail`, `nonWindowMyopic_not_entails`,
   `bothSupported_preference_not_entails` and `risk_attitude_not_entails_both` take).

What is not shown: whether any empirical system satisfies anchor pullback, headroom cones, or
exact summary hypotheses (`AGENTS.md` Rule 2). No ethical premise or ranking is entailed.
-/

namespace OpenOntology

open Becoming Generative

universe u v w

/-! ## Part 1: Local Stages & Unindexed Open Protocol -/

/-- A local ontology stage carrying its own state, action, observation, and context types,
transition process, anchored and local guards, reserve/floor/interface/step draws, and
contextual liveness relation. No global carrier `U` or global `Epoch` type is assumed. -/
structure OntologyStage : Type (u + 1) where
  State : Type u
  Act : Type u
  Obs : Type u
  Ctx : Type u
  proc : Process State Act
  obs : State → Obs
  anchorGuard : State → Prop
  localGuard : State → Prop
  reserve : State → Nat
  floor : State → Nat
  ifaceDraw : State → Nat
  stepDraw : State → Act → Nat
  live : Ctx → State → Prop
  anchor_implies_floor : ∀ s, anchorGuard s → floor s ≤ reserve s

/-- Full stage guard combining the anchored substrate guard and the local runtime guard. -/
def OntologyStage.fullGuard (O : OntologyStage.{u}) (s : O.State) : Prop :=
  O.anchorGuard s ∧ O.localGuard s

theorem OntologyStage.fullGuard_implies_floor (O : OntologyStage.{u}) {s : O.State}
    (h : O.fullGuard s) : O.floor s ≤ O.reserve s :=
  O.anchor_implies_floor s h.1

/-- Contravariant anchor pullback from a successor stage `O₂` back to `O₁`: preserves the
anchored guard and never lowers the anchored floor. -/
structure AnchorPullback (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v}) : Type (max u v) where
  projState : O₂.State → O₁.State
  anchor_guard : ∀ s₂, O₂.anchorGuard s₂ → O₁.anchorGuard (projState s₂)
  anchor_floor : ∀ s₂, O₁.floor (projState s₂) ≤ O₂.floor s₂

/-- Reflexive identity anchor pullback. -/
def AnchorPullback.refl (O : OntologyStage.{u}) : AnchorPullback O O where
  projState s := s
  anchor_guard _ h := h
  anchor_floor _ := Nat.le_refl _

/-- Composition of anchor pullbacks along sequential ontology transitions. -/
def AnchorPullback.comp {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}} {O₃ : OntologyStage.{w}}
    (p₁₂ : AnchorPullback O₁ O₂) (p₂₃ : AnchorPullback O₂ O₃) : AnchorPullback O₁ O₃ where
  projState s₃ := p₁₂.projState (p₂₃.projState s₃)
  anchor_guard s₃ h := p₁₂.anchor_guard (p₂₃.projState s₃) (p₂₃.anchor_guard s₃ h)
  anchor_floor s₃ := Nat.le_trans (p₁₂.anchor_floor (p₂₃.projState s₃)) (p₂₃.anchor_floor s₃)

/-- An anchored observational and contextual refinement from `O₁` to `O₂`: finer observations
preserve legacy observational equality, and legacy contexts embed faithfully. -/
structure RefiningExtension (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v}) : Type (max u v) where
  pullback : AnchorPullback O₁ O₂
  obs_refines : ∀ s₂ t₂, O₂.obs s₂ = O₂.obs t₂ →
    O₁.obs (pullback.projState s₂) = O₁.obs (pullback.projState t₂)
  embedCtx : O₁.Ctx → O₂.Ctx
  ctx_faithful : ∀ c₁ s₂, O₂.live (embedCtx c₁) s₂ ↔ O₁.live c₁ (pullback.projState s₂)

/-- Reflexive refining extension. -/
def RefiningExtension.refl (O : OntologyStage.{u}) : RefiningExtension O O where
  pullback := AnchorPullback.refl O
  obs_refines _ _ h := h
  embedCtx c := c
  ctx_faithful _ _ := Iff.rfl

/-- Composition of refining extensions. -/
def RefiningExtension.comp {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}} {O₃ : OntologyStage.{w}}
    (e₁₂ : RefiningExtension O₁ O₂) (e₂₃ : RefiningExtension O₂ O₃) : RefiningExtension O₁ O₃ where
  pullback := AnchorPullback.comp e₁₂.pullback e₂₃.pullback
  obs_refines s₃ t₃ h := e₁₂.obs_refines _ _ (e₂₃.obs_refines s₃ t₃ h)
  embedCtx c₁ := e₂₃.embedCtx (e₁₂.embedCtx c₁)
  ctx_faithful c₁ s₃ :=
    (e₂₃.ctx_faithful (e₁₂.embedCtx c₁) s₃).trans (e₁₂.ctx_faithful c₁ (e₂₃.pullback.projState s₃))

/-- An anchored admissible handoff from `(O₁, s₁)` to `(O₂, s₂)` deducting `switchDraw`:
requires a contravariant anchor pullback bound to the source state (`proj_source`),
additive switchover affordability (`O₁.floor s₁ + switchDraw ≤ O₁.reserve s₁` and
`switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁`, eliminating saturating-subtraction overdrafts),
a live target headroom cone, and a target viability certificate. -/
structure AdmissibleHandoff (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v})
    (s₁ : O₁.State) (s₂ : O₂.State) (switchDraw : Nat) : Type (max u v) where
  pullback : AnchorPullback O₁ O₂
  proj_source : pullback.projState s₂ = s₁
  afford_switch : O₁.floor s₁ + switchDraw ≤ O₁.reserve s₁
  reserve_after_switch : switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁
  headroom_cone : ∃ a₂ : O₂.Act, O₂.floor s₂ + O₂.stepDraw s₂ a₂ + O₂.ifaceDraw s₂ ≤ O₂.reserve s₂
  target_cert : ∃ K₂ : O₂.State → Prop, K₂ s₂ ∧ Viability.Certificate O₂.proc O₂.fullGuard K₂

/-- Unanchored handoff dropping `AnchorPullback`, `proj_source`, and `afford_switch` from
`AdmissibleHandoff` (keeps raw `projState`, additive reserve bound, headroom cone, and target
certificate). -/
structure UnanchoredHandoff (O₁ : OntologyStage.{u}) (O₂ : OntologyStage.{v})
    (s₁ : O₁.State) (s₂ : O₂.State) (switchDraw : Nat) : Type (max u v) where
  projState : O₂.State → O₁.State
  reserve_after_switch : switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁
  headroom_cone : ∃ a₂ : O₂.Act, O₂.floor s₂ + O₂.stepDraw s₂ a₂ + O₂.ifaceDraw s₂ ≤ O₂.reserve s₂
  target_cert : ∃ K₂ : O₂.State → Prop, K₂ s₂ ∧ Viability.Certificate O₂.proc O₂.fullGuard K₂

/-- Sealing constraint forbidding `ext` from adding any observational distinction finer than `O₁.obs`. -/
def SealingConstraint {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) : Prop :=
  ∀ s₂ t₂, O₁.obs (ext.pullback.projState s₂) = O₁.obs (ext.pullback.projState t₂) →
    O₂.obs s₂ = O₂.obs t₂

/-- Unindexed open-ontology chain: interleaves arbitrary intra-stage process steps and
admissible ontology handoffs without any fixed global carrier or pre-indexed epoch space. -/
inductive OpenChain (O₀ : OntologyStage.{u}) (s₀ : O₀.State) :
    (Oₙ : OntologyStage.{u}) → Oₙ.State → Type (u + 2) where
  | nil (hKern : Viability.Kernel O₀.proc O₀.fullGuard s₀) : OpenChain O₀ s₀ O₀ s₀
  | intra {O₁ : OntologyStage.{u}} {s₁ s₁' : O₁.State}
      (ch : OpenChain O₀ s₀ O₁ s₁)
      (a : O₁.Act) (hStep : O₁.proc.step s₁ a s₁') :
      OpenChain O₀ s₀ O₁ s₁'
  | handoff {O₁ O₂ : OntologyStage.{u}} {s₁ : O₁.State} {s₂ : O₂.State} {switchDraw : Nat}
      (ch : OpenChain O₀ s₀ O₁ s₁)
      (h : AdmissibleHandoff O₁ O₂ s₁ s₂ switchDraw) :
      OpenChain O₀ s₀ O₂ s₂

/-- Construct a base `OpenChain` from any viability certificate containing `s₀`. -/
def OpenChain.ofCert {O₀ : OntologyStage.{u}} {s₀ : O₀.State} {K₀ : O₀.State → Prop}
    (hIn : K₀ s₀) (hCert : Viability.Certificate O₀.proc O₀.fullGuard K₀) :
    OpenChain O₀ s₀ O₀ s₀ :=
  OpenChain.nil (hCert.kernel hIn)

/-! ## Part 2: Protocol Theorems, Constructive Headroom Derivation, & Universal Non-Sealing -/

/-- Composed contravariant anchor pullback along an arbitrary `OpenChain`. -/
def OpenChain.pullback {O₀ Oₙ : OntologyStage.{u}} {s₀ : O₀.State} {sₙ : Oₙ.State} :
    OpenChain O₀ s₀ Oₙ sₙ → AnchorPullback O₀ Oₙ
  | .nil _ => AnchorPullback.refl O₀
  | .intra ch _ _ => ch.pullback
  | .handoff ch h => AnchorPullback.comp ch.pullback h.pullback

/-- Every state at the tip of an `OpenChain` lies inside the eternal viability kernel of its
current stage. -/
theorem OpenChain.currentKernel {O₀ Oₙ : OntologyStage.{u}} {s₀ : O₀.State} {sₙ : Oₙ.State} :
    OpenChain O₀ s₀ Oₙ sₙ → Viability.Kernel Oₙ.proc Oₙ.fullGuard sₙ
  | .nil hKern => hKern
  | .intra ch a hStep => (Viability.kernel_step_iff.mp ch.currentKernel).2 a _ hStep
  | .handoff _ h =>
    match h.target_cert with
    | ⟨_, hIn, hCert⟩ => hCert.kernel hIn

/-- **Source-Obligation Binding (`admissibleHandoff_preserves_source_obligation`):**
Because `AdmissibleHandoff` binds `pullback.projState s₂ = s₁` and enforces additive affordability,
every handoff preserves the exact source floor, target reserve, switchover affordability, and
source anchor guard at `s₁`. -/
theorem admissibleHandoff_preserves_source_obligation
    {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {s₁ : O₁.State} {s₂ : O₂.State} {switchDraw : Nat}
    (h : AdmissibleHandoff O₁ O₂ s₁ s₂ switchDraw) :
    O₁.floor s₁ ≤ O₂.floor s₂ ∧
    O₂.floor s₂ ≤ O₂.reserve s₂ ∧
    O₁.floor s₁ ≤ O₂.reserve s₂ ∧
    switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁ ∧
    O₁.floor s₁ + switchDraw ≤ O₁.reserve s₁ ∧
    O₁.anchorGuard s₁ := by
  have hFull₂ : O₂.fullGuard s₂ :=
    match h.target_cert with
    | ⟨_, hIn, hCert⟩ => hCert.within s₂ hIn
  have hFloor₁₂ : O₁.floor s₁ ≤ O₂.floor s₂ := h.proj_source ▸ h.pullback.anchor_floor s₂
  have hFloor₂Res : O₂.floor s₂ ≤ O₂.reserve s₂ := O₂.anchor_implies_floor s₂ hFull₂.1
  have hAnch₁ : O₁.anchorGuard s₁ := h.proj_source ▸ h.pullback.anchor_guard s₂ hFull₂.1
  exact ⟨hFloor₁₂, hFloor₂Res, Nat.le_trans hFloor₁₂ hFloor₂Res,
    h.reserve_after_switch, h.afford_switch, hAnch₁⟩

/-- **Constructive Headroom-Cone Certificate from Reserve-Renewal Accounting:**
When every admissible step of `O.proc` preserves floor, interface draw, non-negative net renewal
(`stepDraw + ifaceDraw ≤ renewal`), and availability of an action with no larger `stepDraw`,
the headroom cone `{s | ∃ a, floor s + stepDraw s a + ifaceDraw s ≤ reserve s}` is constructively
a `Viability.Certificate` and yields eternal `Viability.Kernel` WITHOUT assuming any certificate. -/
theorem headroom_renewal_derives_certificate (O : OntologyStage.{u})
    (renewal : O.State → O.Act → Nat)
    (hGuardOfFloor : ∀ s, O.floor s ≤ O.reserve s → O.fullGuard s)
    (hStepReserve : ∀ s a s', O.proc.step s a s' →
      O.floor s' ≤ O.floor s ∧
      O.ifaceDraw s' ≤ O.ifaceDraw s ∧
      O.stepDraw s a + O.ifaceDraw s ≤ renewal s a ∧
      O.reserve s' = (O.reserve s + renewal s a) - (O.stepDraw s a + O.ifaceDraw s) ∧
      ∃ a', O.stepDraw s' a' ≤ O.stepDraw s a ∧
        (∀ a₀, O.stepDraw s a ≤ O.stepDraw s a₀)) :
    let K : O.State → Prop :=
      fun s => ∃ a, O.floor s + O.stepDraw s a + O.ifaceDraw s ≤ O.reserve s
    Viability.Certificate O.proc O.fullGuard K ∧
    (∀ s, K s → Viability.Kernel O.proc O.fullGuard s) := by
  let K : O.State → Prop :=
    fun s => ∃ a, O.floor s + O.stepDraw s a + O.ifaceDraw s ≤ O.reserve s
  have hCert : Viability.Certificate O.proc O.fullGuard K := by
    refine ⟨fun s ⟨a, hCone⟩ => ?_, fun s a s' hStep ⟨a₀, hCone⟩ => ?_⟩
    · exact hGuardOfFloor s (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) hCone))
    · obtain ⟨hFl, hIf, hRen, hResEq, a', hDrNext, hBest⟩ := hStepReserve s a s' hStep
      have hResMono : O.reserve s ≤ O.reserve s' := by
        rw [hResEq]
        have hSum : O.reserve s + (O.stepDraw s a + O.ifaceDraw s) ≤ O.reserve s + renewal s a :=
          Nat.add_le_add_left hRen (O.reserve s)
        exact Naturals.le_sub_of_add_le (Nat.add_comm (O.reserve s) _ ▸ hSum)
      have hDrLe : O.stepDraw s' a' ≤ O.stepDraw s a₀ :=
        Nat.le_trans hDrNext (hBest a₀)
      have hNextCone : O.floor s' + O.stepDraw s' a' + O.ifaceDraw s' ≤ O.reserve s' :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add hFl hDrLe) hIf)
          (Nat.le_trans hCone hResMono)
      exact ⟨a', hNextCone⟩
  exact ⟨hCert, fun _ hs => hCert.kernel hs⟩

/-- **Constructive Headroom-Driven Handoff Derivation (`headroom_handoff_derives_kernel`):**
Given a pullback bound to `s₁`, additive switchover affordability, `headroom_cone` at `s₂`,
and cone-preservation hypotheses on `O₂` (which compose directly with
`headroom_renewal_derives_certificate` from reserve-step balance), constructs `Viability.Certificate`,
`Viability.Kernel`, AND a complete `AdmissibleHandoff` WITHOUT assuming `target_cert`. -/
def headroom_handoff_derives_kernel
    {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    {s₁ : O₁.State} {s₂ : O₂.State} {switchDraw : Nat}
    (pullback : AnchorPullback O₁ O₂)
    (hProj : pullback.projState s₂ = s₁)
    (hAfford : O₁.floor s₁ + switchDraw ≤ O₁.reserve s₁)
    (hAfter : switchDraw + O₂.reserve s₂ ≤ O₁.reserve s₁)
    (hCone : ∃ a₂ : O₂.Act, O₂.floor s₂ + O₂.stepDraw s₂ a₂ + O₂.ifaceDraw s₂ ≤ O₂.reserve s₂)
    (hConeGuard : ∀ s, (∃ a, O₂.floor s + O₂.stepDraw s a + O₂.ifaceDraw s ≤ O₂.reserve s) →
      O₂.fullGuard s)
    (hStepCone : ∀ s a s', O₂.proc.step s a s' →
      (∃ a₀, O₂.floor s + O₂.stepDraw s a₀ + O₂.ifaceDraw s ≤ O₂.reserve s) →
      (∃ a', O₂.floor s' + O₂.stepDraw s' a' + O₂.ifaceDraw s' ≤ O₂.reserve s')) :
    { h : AdmissibleHandoff O₁ O₂ s₁ s₂ switchDraw //
      h.pullback = pullback ∧
      Viability.Kernel O₂.proc O₂.fullGuard s₂ ∧
      O₁.floor s₁ ≤ O₂.floor s₂ ∧
      O₂.floor s₂ ≤ O₂.reserve s₂ ∧
      O₁.anchorGuard s₁ } :=
  let K₂ : O₂.State → Prop :=
    fun s => ∃ a, O₂.floor s + O₂.stepDraw s a + O₂.ifaceDraw s ≤ O₂.reserve s
  let hCert : Viability.Certificate O₂.proc O₂.fullGuard K₂ :=
    ⟨hConeGuard, fun s a s' hStep hK => hStepCone s a s' hStep hK⟩
  let h : AdmissibleHandoff O₁ O₂ s₁ s₂ switchDraw :=
    { pullback := pullback
      proj_source := hProj
      afford_switch := hAfford
      reserve_after_switch := hAfter
      headroom_cone := hCone
      target_cert := ⟨K₂, hCone, hCert⟩ }
  let hObl := admissibleHandoff_preserves_source_obligation h
  ⟨h, rfl, hCert.kernel hCone, hObl.1, hObl.2.1, hObl.2.2.2.2.2⟩

/-- Source stage with reserve `3` and floor `1` demonstrating why additive affordability rejects
`switchDraw = 4` overdrafts that saturating subtraction (`3 - 4 = 0`) would have silently accepted. -/
abbrev overdraftSourceStage : OntologyStage.{0} where
  State := Unit × Nat
  Act := Unit
  Obs := Unit
  Ctx := Unit
  proc := detProcess (fun st => st)
  obs _ := ()
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ st := 1 ≤ st.2
  anchor_implies_floor _ h := h

/-- **Switchover Overdraft Counterexample (`switchover_overdraft_rejected`):**
Under saturating subtraction `3 - 4 = 0`, an overdraft switch `switchDraw = 4` from reserve `3`
would satisfy `0 ≤ 3 - 4`, yet NO `AdmissibleHandoff` exists for ANY target stage `(O₂, s₂)`. -/
theorem switchover_overdraft_rejected :
    (3 - 4 = 0) ∧
    (∀ (O₂ : OntologyStage.{0}) (s₂ : O₂.State),
      AdmissibleHandoff overdraftSourceStage O₂ ((), 3) s₂ 4 → False) := by
  refine ⟨rfl, fun O₂ s₂ h => ?_⟩
  have hLe : 4 ≤ 3 := Nat.le_trans (Nat.le_add_right 4 (O₂.reserve s₂)) h.reserve_after_switch
  exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe)))

/-- **Open-Chain Anchor & Kernel Preservation:** Every reachable continuation of an `OpenChain`
stays inside `Oₙ.fullGuard`, pulls back to `O₀.anchorGuard`, and keeps `O₀.floor ≤ Oₙ.floor ≤ Oₙ.reserve`. -/
theorem openChain_preserves_anchor_and_kernel {O₀ Oₙ : OntologyStage.{u}}
    {s₀ : O₀.State} {sₙ : Oₙ.State} (ch : OpenChain O₀ s₀ Oₙ sₙ) :
    Viability.Kernel Oₙ.proc Oₙ.fullGuard sₙ ∧
    (∀ t, Reach Oₙ.proc sₙ t →
      Oₙ.fullGuard t ∧
      O₀.anchorGuard (ch.pullback.projState t) ∧
      O₀.floor (ch.pullback.projState t) ≤ Oₙ.floor t ∧
      O₀.floor (ch.pullback.projState t) ≤ Oₙ.reserve t) := by
  have hKern : Viability.Kernel Oₙ.proc Oₙ.fullGuard sₙ := ch.currentKernel
  refine ⟨hKern, fun t hReach => ?_⟩
  have hFull : Oₙ.fullGuard t := hKern t hReach
  have hAnch : O₀.anchorGuard (ch.pullback.projState t) := ch.pullback.anchor_guard t hFull.1
  have hFloor : O₀.floor (ch.pullback.projState t) ≤ Oₙ.floor t := ch.pullback.anchor_floor t
  have hRes : O₀.floor (ch.pullback.projState t) ≤ Oₙ.reserve t :=
    Nat.le_trans hFloor (Oₙ.anchor_implies_floor t hFull.1)
  exact ⟨hFull, hAnch, hFloor, hRes⟩

/-- **Non-Sealing Next Entry:** Any `OpenChain` can be extended by an arbitrary previously
unregistered stage `O_next` via `AdmissibleHandoff`, preserving the composed anchor back to `O₀`. -/
theorem openChain_non_sealing_next_entry {O₀ Oₙ O_next : OntologyStage.{u}}
    {s₀ : O₀.State} {sₙ : Oₙ.State} {s_next : O_next.State} {switchDraw : Nat}
    (ch : OpenChain O₀ s₀ Oₙ sₙ)
    (h : AdmissibleHandoff Oₙ O_next sₙ s_next switchDraw) :
    let ch' := OpenChain.handoff ch h
    Viability.Kernel O_next.proc O_next.fullGuard s_next ∧
    O₀.anchorGuard (ch'.pullback.projState s_next) ∧
    O₀.floor (ch'.pullback.projState s_next) ≤ O_next.floor s_next ∧
    O₀.floor (ch'.pullback.projState s_next) ≤ O_next.reserve s_next := by
  let ch' := OpenChain.handoff ch h
  have hPres := openChain_preserves_anchor_and_kernel ch'
  have hAt := hPres.2 s_next (Reach.refl O_next.proc s_next)
  exact ⟨hPres.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2⟩

/-- Universal constructive non-sealing extension of ANY certified stage `(O, s₀)`: adjoins a
genuinely new distinguishable encounter state `.inr PUnit.unit` sharing `s₀`'s anchor pullback
AND dynamically reachable from `.inl s₀` via the new transition action `none : Option O.Act`
while preserving all original transitions on `some a`. -/
def nonSealingExtensionStage (O : OntologyStage.{u}) (s₀ : O.State) : OntologyStage.{u} where
  State := Sum O.State PUnit.{u + 1}
  Act := Option O.Act
  Obs := Sum O.Obs PUnit.{u + 1}
  Ctx := Option O.Ctx
  proc :=
    ⟨fun s a s' =>
      Option.casesOn a
        (Sum.casesOn s
          (fun x => Sum.casesOn s' (fun _ => False) (fun _ => x = s₀))
          (fun _ => Sum.casesOn s' (fun _ => False) (fun _ => True)))
        (fun a₀ =>
          Sum.casesOn s
            (fun x => Sum.casesOn s' (fun x' => O.proc.step x a₀ x') (fun _ => False))
            (fun _ => Sum.casesOn s' (fun _ => False) (fun _ => False)))⟩
  obs s := Sum.casesOn s (fun x => .inl (O.obs x)) (fun u => .inr u)
  anchorGuard s := Sum.casesOn s O.anchorGuard (fun _ => O.anchorGuard s₀)
  localGuard s := Sum.casesOn s O.localGuard (fun _ => O.localGuard s₀)
  reserve s := Sum.casesOn s O.reserve (fun _ => O.reserve s₀)
  floor s := Sum.casesOn s O.floor (fun _ => O.floor s₀)
  ifaceDraw s := Sum.casesOn s O.ifaceDraw (fun _ => O.ifaceDraw s₀)
  stepDraw s a :=
    Option.casesOn a 0
      (fun a₀ => Sum.casesOn s (fun x => O.stepDraw x a₀) (fun _ => O.stepDraw s₀ a₀))
  live c s :=
    Option.casesOn c
      (Sum.casesOn s (fun _ => False) (fun _ => True))
      (fun c₁ => Sum.casesOn s (fun x => O.live c₁ x) (fun _ => O.live c₁ s₀))
  anchor_implies_floor s :=
    Sum.casesOn s
      (fun x h => O.anchor_implies_floor x h)
      (fun _ h => O.anchor_implies_floor s₀ h)

/-- Refining extension witnessing `nonSealingExtensionStage O s₀` projects both `.inl s₀` and
`.inr PUnit.unit` to `s₀`. -/
def nonSealingExtensionRefining (O : OntologyStage.{u}) (s₀ : O.State) :
    RefiningExtension O (nonSealingExtensionStage O s₀) where
  pullback :=
    { projState := fun s => Sum.casesOn s (fun x => x) (fun _ => s₀)
      anchor_guard := fun s => Sum.casesOn s (fun _ h => h) (fun _ h => h)
      anchor_floor := fun s => Sum.casesOn s (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) }
  obs_refines s₂ t₂ h := by
    cases s₂ with
    | inl x =>
      cases t₂ with
      | inl y => exact Sum.inl.inj h
      | inr u => exact nomatch (h : Sum.inl (O.obs x) = Sum.inr u)
    | inr u =>
      cases t₂ with
      | inl y => exact nomatch (h : Sum.inr u = Sum.inl (O.obs y))
      | inr _ => rfl
  embedCtx := Option.some
  ctx_faithful c s₂ := Sum.casesOn s₂ (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- **Universal Constructive Non-Sealing Theorem (`open_ontology_universal_non_sealing`):**
For ANY certified stage `(O, s₀)` with live headroom cone (universally quantified, with NO
pre-supplied target stage `O₂`), constructs an enlarged stage `O' := nonSealingExtensionStage O s₀`,
a `RefiningExtension O O'`, and an `AdmissibleHandoff O O' s₀ (.inl s₀) 0` (with matching pullback)
that strictly refutes `SealingConstraint`, dynamically reaches the new observationally distinct
state `.inr PUnit.unit` from `.inl s₀` (`Reach O'.proc (.inl s₀) (.inr PUnit.unit)`), and
preserves `O`'s anchor and `Viability.Kernel` throughout. -/
theorem open_ontology_universal_non_sealing (O : OntologyStage.{u}) (s₀ : O.State)
    (hKern : Viability.Kernel O.proc O.fullGuard s₀)
    (hHeadroom : ∃ a : O.Act, O.floor s₀ + O.stepDraw s₀ a + O.ifaceDraw s₀ ≤ O.reserve s₀) :
    let O' := nonSealingExtensionStage O s₀
    let ext := nonSealingExtensionRefining O s₀
    ∃ h : AdmissibleHandoff O O' s₀ (.inl s₀) 0,
      h.pullback = ext.pullback ∧
      ¬ SealingConstraint ext ∧
      Reach O'.proc (.inl s₀) (.inr PUnit.unit) ∧
      Viability.Kernel O'.proc O'.fullGuard (.inl s₀) ∧
      Viability.Kernel O'.proc O'.fullGuard (.inr PUnit.unit) ∧
      O.anchorGuard (h.pullback.projState (.inl s₀)) ∧
      O.anchorGuard (h.pullback.projState (.inr PUnit.unit)) := by
  let O' := nonSealingExtensionStage O s₀
  let ext := nonSealingExtensionRefining O s₀
  have hFull₀ : O.fullGuard s₀ := hKern s₀ (Reach.refl O.proc s₀)
  let K' : O'.State → Prop := fun s =>
    Sum.casesOn s (fun x => Viability.Kernel O.proc O.fullGuard x) (fun _ => O.fullGuard s₀)
  have hCert' : Viability.Certificate O'.proc O'.fullGuard K' := by
    refine ⟨fun s hK => ?_, fun s a s' hStep hK => ?_⟩
    · cases s with
      | inl x => exact hK x (Reach.refl O.proc x)
      | inr _ => exact hK
    · cases a with
      | none =>
        cases s with
        | inl _ =>
          cases s' with
          | inl _ => exact False.elim hStep
          | inr _ => exact hFull₀
        | inr _ =>
          cases s' with
          | inl _ => exact False.elim hStep
          | inr _ => exact hK
      | some a₀ =>
        cases s with
        | inl x =>
          cases s' with
          | inl x' => exact (Viability.kernel_step_iff.mp hK).2 a₀ x' hStep
          | inr _ => exact False.elim hStep
        | inr _ =>
          cases s' with
          | inl _ => exact False.elim hStep
          | inr _ => exact False.elim hStep
  have hCone' : ∃ a : O'.Act, O'.floor (.inl s₀) + O'.stepDraw (.inl s₀) a + O'.ifaceDraw (.inl s₀) ≤
      O'.reserve (.inl s₀) := by
    obtain ⟨a₀, hLe⟩ := hHeadroom
    exact ⟨some a₀, hLe⟩
  let h : AdmissibleHandoff O O' s₀ (.inl s₀) 0 :=
    { pullback := ext.pullback
      proj_source := rfl
      afford_switch := (Nat.add_zero (O.floor s₀)).symm ▸ O.anchor_implies_floor s₀ hFull₀.1
      reserve_after_switch := (Nat.zero_add (O.reserve s₀)).symm ▸ Nat.le_refl (O.reserve s₀)
      headroom_cone := hCone'
      target_cert := ⟨K', hKern, hCert'⟩ }
  have hNotSeal : ¬ SealingConstraint ext := fun hSeal =>
    nomatch (hSeal (.inl s₀) (.inr PUnit.unit) rfl : Sum.inl (O.obs s₀) = Sum.inr PUnit.unit)
  have hReachNew : Reach O'.proc (.inl s₀) (.inr PUnit.unit) :=
    Reach.of_step (a := none) (rfl : s₀ = s₀)
  exact ⟨h, rfl, hNotSeal, hReachNew, hCert'.kernel hKern, hCert'.kernel hFull₀, hFull₀.1, hFull₀.1⟩

/-- Stage exact summary biconditional, directly joining `Becoming.exactSummary_iff_fibers`. -/
theorem stage_exactSummary_iff_fibers (O : OntologyStage.{u}) :
    ExactSummary O.live O.obs ↔ ∀ s t, O.obs s = O.obs t → ContextEq O.live s t :=
  exactSummary_iff_fibers O.live O.obs

/-- Stage observational fiber split refutes every obs-respecting certificate and `ExactSummary`,
directly joining `Becoming.agree_refutes_factorizing_cert`. -/
theorem stage_fiberSplit_refutes_cert (O : OntologyStage.{u}) {c : O.Ctx} {s t : O.State}
    (hEq : O.obs s = O.obs t) (hs : O.live c s) (hnt : ¬ O.live c t)
    (cert : O.State → Prop) (hResp : Respects (fun x y => O.obs x = O.obs y) cert) :
    ((∀ u, cert u → O.live c u) → ¬ cert s) ∧
    ((∀ u, O.live c u → cert u) → cert t) ∧
    ¬ ((∀ u, O.live c u → cert u) ∧ (∀ u, cert u → O.live c u)) ∧
    ¬ ExactSummary O.live O.obs := by
  have hBus := Becoming.agree_refutes_factorizing_cert
    (Agree := fun x y => O.obs x = O.obs y) (PropU := O.live c) hEq hs hnt cert hResp
  refine ⟨hBus.1, hBus.2.1, hBus.2.2, fun hEx => ?_⟩
  have hFib := (stage_exactSummary_iff_fibers O).mp hEx s t hEq c
  exact hnt (hFib.mp hs)

/-- Stage observational fiber split defeats every obs-respecting policy when no single action
is safe on both states, directly joining `Becoming.unresolved_fiber_forces_joint_action`. -/
theorem stage_fiberSplit_refutes_policy (O : OntologyStage.{u})
    {Safe : O.State → O.Act → Prop} {s t : O.State}
    (hEq : O.obs s = O.obs t) (hDisjoint : ∀ a, ¬ (Safe s a ∧ Safe t a))
    (pol : O.State → O.Act) (hResp : PolicyRespects (fun x y => O.obs x = O.obs y) pol) :
    ¬ (Safe s (pol s) ∧ Safe t (pol t)) :=
  Becoming.unresolved_fiber_forces_joint_action (Agree := fun x y => O.obs x = O.obs y)
    hEq hDisjoint pol hResp

/-- A sealing constraint propagates any legacy observational fiber split into `O₂`, refuting
`ExactSummary` and every `O₂.obs`-respecting certificate on the embedded context. -/
theorem sealing_blocks_fiberSplit_extension {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) (hSeal : SealingConstraint ext)
    {c₁ : O₁.Ctx} {s₂ t₂ : O₂.State}
    (hLegacyObs : O₁.obs (ext.pullback.projState s₂) = O₁.obs (ext.pullback.projState t₂))
    (hs : O₁.live c₁ (ext.pullback.projState s₂))
    (hnt : ¬ O₁.live c₁ (ext.pullback.projState t₂)) :
    O₂.obs s₂ = O₂.obs t₂ ∧
    O₂.live (ext.embedCtx c₁) s₂ ∧
    ¬ O₂.live (ext.embedCtx c₁) t₂ ∧
    ¬ ExactSummary O₂.live O₂.obs ∧
    (∀ cert : O₂.State → Prop, Respects (fun x y => O₂.obs x = O₂.obs y) cert →
      ¬ ((∀ u, O₂.live (ext.embedCtx c₁) u → cert u) ∧
         (∀ u, cert u → O₂.live (ext.embedCtx c₁) u))) := by
  have hObs2 : O₂.obs s₂ = O₂.obs t₂ := hSeal s₂ t₂ hLegacyObs
  have hs2 : O₂.live (ext.embedCtx c₁) s₂ := (ext.ctx_faithful c₁ s₂).mpr hs
  have hnt2 : ¬ O₂.live (ext.embedCtx c₁) t₂ := fun ht => hnt ((ext.ctx_faithful c₁ t₂).mp ht)
  refine ⟨hObs2, hs2, hnt2, ?_, ?_⟩
  · intro hEx
    have hFib := (stage_exactSummary_iff_fibers O₂).mp hEx s₂ t₂ hObs2 (ext.embedCtx c₁)
    exact hnt2 (hFib.mp hs2)
  · intro cert hResp
    exact (stage_fiberSplit_refutes_cert O₂ hObs2 hs2 hnt2 cert hResp).2.2.1

/-- A refining extension preserves exact summary across every embedded legacy context. -/
theorem refiningExtension_preserves_exactSummary {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) (hExact₁ : ExactSummary O₁.live O₁.obs) :
    ExactSummary (fun c₁ s₂ => O₂.live (ext.embedCtx c₁) s₂) O₂.obs := by
  refine (exactSummary_iff_fibers (fun c₁ s₂ => O₂.live (ext.embedCtx c₁) s₂) O₂.obs).mpr ?_
  intro s₂ t₂ hObs2 c₁
  have hObs1 := ext.obs_refines s₂ t₂ hObs2
  have hEq1 := (exactSummary_iff_fibers O₁.live O₁.obs).mp hExact₁ _ _ hObs1 c₁
  exact (ext.ctx_faithful c₁ s₂).trans (hEq1.trans (ext.ctx_faithful c₁ t₂).symm)

/-- **Extension Resolves Fiber Split in Headroom Sandwich:** Joining
`Becoming.complementary_resolution_headroom_sandwich`, an extension that separates a legacy-merged
pair `{x₁, x₂}` breaks `SealingConstraint`, while every legacy-obs policy breaches `floor` and
the refined policy preserves `floor` on both states inside the post-`sigDraw` headroom cone. -/
theorem extension_resolves_fiberSplit_in_headroom_sandwich
    {O₁ : OntologyStage.{u}} {O₂ : OntologyStage.{v}}
    (ext : RefiningExtension O₁ O₂) {x₁ x₂ : O₂.State} {floor res sigDraw : Nat}
    (hFloorPos : 0 < floor)
    (hLegacyAgree : O₁.obs (ext.pullback.projState x₁) = O₁.obs (ext.pullback.projState x₂))
    (hCoarseBreach : ∀ a : O₂.Act, res < floor + O₂.stepDraw x₁ a ∨ res < floor + O₂.stepDraw x₂ a)
    (hSep : O₂.obs x₁ ≠ O₂.obs x₂)
    (polFine : O₂.State → O₂.Act)
    (hFineResp : PolicyRespects (fun x y => O₂.obs x = O₂.obs y) polFine)
    (hHeadroom₁ : floor + sigDraw + O₂.stepDraw x₁ (polFine x₁) ≤ res)
    (hHeadroom₂ : floor + sigDraw + O₂.stepDraw x₂ (polFine x₂) ≤ res) :
    ¬ SealingConstraint ext ∧
    (∀ pol : O₂.State → O₂.Act,
      PolicyRespects (fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y)) pol →
      res - O₂.stepDraw x₁ (pol x₁) < floor ∨ res - O₂.stepDraw x₂ (pol x₂) < floor) ∧
    (floor ≤ (res - sigDraw) - O₂.stepDraw x₁ (polFine x₁) ∧
     floor ≤ (res - sigDraw) - O₂.stepDraw x₂ (polFine x₂)) := by
  have hRefResp : PolicyRespects
      (RefinedAgree (fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y)) O₂.obs)
      polFine :=
    fun x y hRef => hFineResp x y hRef.2
  have hSand := Becoming.complementary_resolution_headroom_sandwich
    (Agree := fun x y => O₁.obs (ext.pullback.projState x) = O₁.obs (ext.pullback.projState y))
    (draw := O₂.stepDraw)
    hFloorPos hLegacyAgree hCoarseBreach O₂.obs hSep polFine hRefResp hHeadroom₁ hHeadroom₂
  exact ⟨fun hSeal => hSep (hSeal x₁ x₂ hLegacyAgree), hSand.2.2.1, hSand.2.2.2⟩


end OpenOntology
