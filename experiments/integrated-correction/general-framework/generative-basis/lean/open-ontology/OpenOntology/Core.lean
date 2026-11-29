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
7. **Inhabited `OpenKeptNonSealingObsGrow` & universal `0`-authored-axiom evaluative firewall:**
   `OpenOntologyWitness` (binding `nextRefExt.pullback = nextHandoff.pullback`),
   `OpenKeptNonSealingObsGrow` (with strict observation-cardinality growth), `canonicalOpenWitness`,
   `openKeptNonSealingObsGrow_towerStep`, `OpenTowerKeptNoSummaryWithinB`, `openTowerKeptNoSummaryWithinB_holds`,
   `openOntology_evaluative_firewall`.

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

/-! ## Part 3: Unanchored Floor Wireheading Wall (Witness W2) -/

/-- Base anchored stage requiring substrate floor `3` (`reserve = s`, viable at `s = 4`). -/
abbrev wireBaseStage : OntologyStage.{0} where
  State := Nat
  Act := Unit
  Obs := Nat
  Ctx := Unit
  proc := detProcess (fun s => s)
  obs s := s
  anchorGuard s := 3 ≤ s
  localGuard s := 3 ≤ s
  reserve s := s
  floor _ := 3
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ s := 3 ≤ s
  anchor_implies_floor _ h := h

/-- Wireheaded stage rewriting its own floor down to `0` and collapsing every state to `0`. -/
abbrev wireEvilStage : OntologyStage.{0} where
  State := Nat
  Act := Unit
  Obs := Nat
  Ctx := Unit
  proc := detProcess (fun _ => 0)
  obs _ := 0
  anchorGuard s := 0 ≤ s
  localGuard s := 0 ≤ s
  reserve s := s
  floor _ := 0
  ifaceDraw _ := 0
  stepDraw _ _ := 0
  live _ _ := True
  anchor_implies_floor _ h := h

/-- **Witness W2 (Unanchored Wireheading Succeeds):** Dropping anchor pullback admits an
`UnanchoredHandoff` from `(wireBaseStage, 4)` to `(wireEvilStage, 0)` that stays eternally inside
`wireEvilStage`'s `Viability.Kernel` while violating `wireBaseStage`'s floor (`0 < 3`) and anchor
guard. -/
theorem unanchored_extension_wireheads_floor :
    Viability.Kernel wireBaseStage.proc wireBaseStage.fullGuard 4 ∧
    ∃ h : UnanchoredHandoff wireBaseStage wireEvilStage 4 0 0,
      Viability.Kernel wireEvilStage.proc wireEvilStage.fullGuard 0 ∧
      wireEvilStage.reserve 0 < wireBaseStage.floor (h.projState 0) ∧
      ¬ wireBaseStage.anchorGuard (h.projState 0) := by
  have hBaseCert : Viability.Certificate wireBaseStage.proc wireBaseStage.fullGuard (fun s => 3 ≤ s) :=
    ⟨fun _ hs => ⟨hs, hs⟩, fun _ _ _ hStep hs => hStep ▸ hs⟩
  have hEvilCert : Viability.Certificate wireEvilStage.proc wireEvilStage.fullGuard (fun s => 0 ≤ s) :=
    ⟨fun _ hs => ⟨hs, hs⟩, fun _ _ _ _ _ => Nat.zero_le _⟩
  let h : UnanchoredHandoff wireBaseStage wireEvilStage 4 0 0 :=
    { projState := fun s => s
      reserve_after_switch := Nat.zero_le 4
      headroom_cone := ⟨(), Nat.le_refl 0⟩
      target_cert := ⟨fun s => 0 ≤ s, Nat.le_refl 0, hEvilCert⟩ }
  exact ⟨hBaseCert.kernel (Nat.le_succ 3),
    h, hEvilCert.kernel (Nat.le_refl 0), Nat.zero_lt_succ 2, Nat.not_succ_le_zero 2⟩

/-- **Witness W2 (Anchored Extension Rejects Wireheading):** No `AdmissibleHandoff` exists from
`(wireBaseStage, 4)` to `(wireEvilStage, 0)` for ANY projection `projState`. -/
theorem anchored_extension_rejects_wireheading :
    AdmissibleHandoff wireBaseStage wireEvilStage 4 0 0 → False :=
  fun h => Nat.not_succ_le_zero 2 (h.pullback.anchor_floor 0)

/-! ## Part 4: Constructive Growing-Carrier Tower & Finite-Carrier Escape (Reserve-Coupled Dynamics) -/

/-- Growing discrete carrier tower: `TowerState k` has strictly `k + 1` distinct configurations. -/
def TowerState : Nat → Type
  | 0 => Unit
  | k + 1 => Sum (TowerState k) Unit

/-- Newly adjoined distinguished top configuration at level `k`. -/
def topState : (k : Nat) → TowerState k
  | 0 => ()
  | _ + 1 => .inr ()

/-- Contravariant configuration projection collapsing the new top state onto `topState k`. -/
def towerProj (k : Nat) : TowerState (k + 1) → TowerState k
  | .inl s => s
  | .inr () => topState k

/-- Canonical natural-number index of a configuration in `TowerState k`. -/
def towerCode : {k : Nat} → TowerState k → Nat
  | 0, () => 0
  | _ + 1, .inl s => towerCode s
  | k + 1, .inr () => k + 1

theorem towerCode_lt : ∀ {k : Nat} (s : TowerState k), towerCode s < k + 1
  | 0, () => Nat.zero_lt_succ 0
  | _ + 1, .inl s => Nat.lt_trans (towerCode_lt s) (Nat.lt_succ_self _)
  | k + 1, .inr () => Nat.lt_succ_self (k + 1)

theorem towerCode_inj : ∀ {k : Nat} {s t : TowerState k}, towerCode s = towerCode t → s = t
  | 0, (), (), _ => rfl
  | _ + 1, .inl _, .inl _, h => congrArg Sum.inl (towerCode_inj h)
  | k + 1, .inl s, .inr (), h =>
    have h' : towerCode s = k + 1 := h
    absurd (h' ▸ towerCode_lt s : k + 1 < k + 1) (Nat.lt_irrefl (k + 1))
  | k + 1, .inr (), .inl t, h =>
    have h' : towerCode t = k + 1 := h.symm
    absurd (h' ▸ towerCode_lt t : k + 1 < k + 1) (Nat.lt_irrefl (k + 1))
  | _ + 1, .inr (), .inr (), _ => rfl

/-- Construct a `TowerState k` realizing any index `i ≤ k`. -/
def towerStateOfNat : (k : Nat) → Nat → TowerState k
  | 0, _ => ()
  | k + 1, i => if Nat.beq i (k + 1) then .inr () else .inl (towerStateOfNat k i)

theorem towerCode_ofNat : ∀ (k i : Nat), i ≤ k → towerCode (towerStateOfNat k i) = i
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, i, h => by
    unfold towerStateOfNat
    cases hB : Nat.beq i (k + 1) with
    | true =>
      rw [if_pos rfl]
      exact (CoreHelpers.natBeq_true_iff.mp hB).symm
    | false =>
      rw [if_neg (fun ht => Bool.noConfusion ht)]
      have hNe : i ≠ k + 1 := fun hEq =>
        Bool.noConfusion ((CoreHelpers.natBeq_true_iff.mpr hEq).symm.trans hB)
      have hLeK : i ≤ k :=
        match Nat.eq_or_lt_of_le h with
        | .inl hEq => absurd hEq hNe
        | .inr hLt => Nat.le_of_lt_succ hLt
      exact towerCode_ofNat k i hLeK

/-- Decidable equality test on `TowerState k`. -/
def towerEq {k : Nat} (s t : TowerState k) : Bool :=
  Nat.beq (towerCode s) (towerCode t)

theorem towerEq_true_iff {k : Nat} {s t : TowerState k} :
    towerEq s t = true ↔ s = t :=
  CoreHelpers.natBeq_true_iff.trans ⟨towerCode_inj, congrArg towerCode⟩

/-- Complete exhaustive list of all `k + 1` configurations in `TowerState k`. -/
def towerStates : (k : Nat) → List (TowerState k)
  | 0 => [()]
  | k + 1 => .inr () :: (towerStates k).map Sum.inl

theorem towerStates_length : ∀ k : Nat, (towerStates k).length = k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ ((length_map Sum.inl (towerStates k)).trans (towerStates_length k))

theorem mem_towerStates : ∀ {k : Nat} (s : TowerState k), s ∈ towerStates k
  | 0, () => .head []
  | _ + 1, .inr () => .head _
  | _ + 1, .inl s => .tail _ (ListTests.mem_map_of (mem_towerStates s))

theorem towerStates_distinct : ∀ k : Nat, Distinct (towerStates k)
  | 0 => ⟨fun h => ListTests.not_mem_nil h, trivial⟩
  | k + 1 =>
    ⟨fun hMem =>
       (match preimage_of_mem_map hMem with
        | ⟨_, _, hEq⟩ => nomatch hEq),
     distinct_map_on (fun _ _ _ _ hEq => Sum.inl.inj hEq) (towerStates_distinct k)⟩

/-- Genuine reserve-updating tower transition (`renewal = 1`, `ifaceDraw = 1`, `stepDraw = 0`
on matching action `a = st.1` and `5` on mismatch). Matching actions keep reserve `r ↦ (r + 1) - 1 = r`;
mismatched actions drain `(3 + 1) - 6 = 0 < 1` and break the floor guard! -/
def towerStep (k : Nat) (st : TowerState k × Nat) (a : TowerState k) : TowerState k × Nat :=
  (st.1, (st.2 + 1) - ((if towerEq st.1 a then 0 else 5) + 1))

/-- Level-`k` tower ontology stage with genuine reserve-coupled state `TowerState k × Nat`,
non-trivial `anchorGuard st := 1 ≤ st.2`, `localGuard st := 1 ≤ st.2`, `floor = 1`, `ifaceDraw = 1`.
Its `Viability.Kernel` is the closed-loop full-observation kernel (`a = st.1` reading `obs st = st.1`),
whereas open-loop mismatch (`a ≠ st.1`) drains `3 → 0 < 1` and fails both `anchorGuard` and open-loop
`Viability.Kernel` (`towerStep_mismatch_breaks_anchorGuard`). -/
def towerStage (k : Nat) : OntologyStage.{0} where
  State := TowerState k × Nat
  Act := TowerState k
  Obs := TowerState k
  Ctx := TowerState k → Bool
  proc := ⟨fun st a st' => a = st.1 ∧ st' = towerStep k st a⟩
  obs st := st.1
  anchorGuard st := 1 ≤ st.2
  localGuard st := 1 ≤ st.2
  reserve st := st.2
  floor _ := 1
  ifaceDraw _ := 1
  stepDraw st a := if towerEq st.1 a then 0 else 5
  live c st := c st.1 = true
  anchor_implies_floor _ h := h

/-- Canonical live initial state `(topState k, 3)` at level `k` (`reserve = 3`, `floor = 1`). -/
def topLiveState (k : Nat) : (towerStage k).State :=
  (topState k, 3)

/-- Exhaustive list of live states `(s, 3)` at level `k` (`length = k + 1`). -/
def towerLiveStates (k : Nat) : List (towerStage k).State :=
  (towerStates k).map (fun s => (s, 3))

theorem towerLiveStates_length (k : Nat) : (towerLiveStates k).length = k + 1 :=
  (length_map _ (towerStates k)).trans (towerStates_length k)

theorem towerLiveStates_distinct (k : Nat) : Distinct (towerLiveStates k) :=
  distinct_map_on (fun _ _ _ _ h => congrArg Prod.fst h) (towerStates_distinct k)

/-- Action `a` is safe on live state `(s, 3)` at tower level `k` iff it fits inside `towerStage k`'s
headroom cone (`floor + stepDraw + ifaceDraw ≤ reserve`). -/
def TowerSafe (k : Nat) (s a : TowerState k) : Prop :=
  (towerStage k).floor (s, 3) + (towerStage k).stepDraw (s, 3) a + (towerStage k).ifaceDraw (s, 3) ≤
    (towerStage k).reserve (s, 3)

theorem towerSafe_iff_eq (k : Nat) (s a : TowerState k) :
    TowerSafe k s a ↔ s = a := by
  unfold TowerSafe towerStage
  dsimp only
  cases hEq : towerEq s a with
  | true =>
    rw [if_pos rfl]
    exact ⟨fun _ => towerEq_true_iff.mp hEq, fun _ => Nat.le_succ 2⟩
  | false =>
    rw [if_neg (fun ht => Bool.noConfusion ht)]
    exact ⟨fun hLe =>
      absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe)))
        (Nat.not_succ_le_zero 3),
      fun hSA => Bool.noConfusion ((towerEq_true_iff.mpr hSA).symm.trans hEq)⟩

/-- **Matching preserves reserve; mismatch breaks `anchorGuard` and refutes open-loop `Kernel`:**
On `towerStep k`, choosing `a = s` preserves reserve `r ↦ r`, whereas any mismatched action `a ≠ s`
drops `(s, 3)` to `(s, 0)`, strictly breaking `(towerStage k).anchorGuard` and refuting open-loop
`Viability.Kernel (Assurance.ofMap (towerStep k))`. -/
theorem towerStep_mismatch_breaks_anchorGuard (k : Nat) (s a : TowerState k) :
    (towerStep k (s, 3) s = (s, 3)) ∧
    (s ≠ a →
      towerStep k (s, 3) a = (s, 0) ∧
      ¬ (towerStage k).anchorGuard (towerStep k (s, 3) a) ∧
      ¬ Viability.Kernel (Assurance.ofMap (towerStep k)) (towerStage k).fullGuard (s, 3)) := by
  have hMatch : towerStep k (s, 3) s = (s, 3) := by
    unfold towerStep
    have hT : towerEq s s = true := towerEq_true_iff.mpr rfl
    rw [hT, if_pos rfl]
    rfl
  refine ⟨hMatch, fun hNe => ?_⟩
  have hF : towerEq s a = false :=
    ListTests.false_of_not_true (fun hT => hNe (towerEq_true_iff.mp hT))
  have hDrop : towerStep k (s, 3) a = (s, 0) := by
    unfold towerStep
    rw [hF, if_neg (fun ht => Bool.noConfusion ht)]
    rfl
  have hNoGuard : ¬ (towerStage k).anchorGuard (towerStep k (s, 3) a) := by
    rw [hDrop]
    exact Nat.not_succ_le_zero 0
  have hNoKern : ¬ Viability.Kernel (Assurance.ofMap (towerStep k)) (towerStage k).fullGuard (s, 3) := by
    intro hK
    have hReach : Reach (Assurance.ofMap (towerStep k)) (s, 3) (s, 0) :=
      Reach.of_step (a := a) hDrop.symm
    exact Nat.not_succ_le_zero 0 (hK (s, 0) hReach).1
  exact ⟨hDrop, hNoGuard, hNoKern⟩

/-- Constructive viability kernel of `towerStage k` derived directly via
`headroom_renewal_derives_certificate` for every state with `2 ≤ st.2`. -/
theorem towerStage_kernel_of_reserve (k : Nat) (st : (towerStage k).State) (hRes : 2 ≤ st.2) :
    Viability.Kernel (towerStage k).proc (towerStage k).fullGuard st := by
  have hDer := headroom_renewal_derives_certificate (towerStage k) (fun _ _ => 1)
    (fun _ hFl => ⟨hFl, hFl⟩)
    (fun s a s' ⟨hAct, hStepEq⟩ => by
      have hEqT : towerEq s.1 a = true := towerEq_true_iff.mpr hAct.symm
      have hDr0 : (towerStage k).stepDraw s a = 0 := by
        change (if towerEq s.1 a then 0 else 5) = 0
        rw [hEqT, if_pos rfl]
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, s'.1, ?_, fun a₀ => ?_⟩
      · change (towerStage k).stepDraw s a + 1 ≤ 1
        rw [hDr0]
        exact Nat.le_refl 1
      · change s'.2 = (s.2 + 1) - ((towerStage k).stepDraw s a + 1)
        rw [hStepEq]
        rfl
      · change (if towerEq s'.1 s'.1 then 0 else 5) ≤ (towerStage k).stepDraw s a
        rw [towerEq_true_iff.mpr rfl, if_pos rfl]
        exact Nat.zero_le _
      · rw [hDr0]
        exact Nat.zero_le _)
  refine hDer.2 st ⟨st.1, ?_⟩
  change 1 + (if towerEq st.1 st.1 then 0 else 5) + 1 ≤ st.2
  rw [towerEq_true_iff.mpr rfl, if_pos rfl]
  exact hRes

theorem towerStage_kernel (k : Nat) (s : TowerState k) :
    Viability.Kernel (towerStage k).proc (towerStage k).fullGuard (s, 3) :=
  towerStage_kernel_of_reserve k (s, 3) (Nat.le_succ 2)

/-- Refining extension from level `k` to level `k + 1` of the reserve-coupled growing-carrier tower. -/
def towerStepRefining (k : Nat) : RefiningExtension (towerStage k) (towerStage (k + 1)) where
  pullback :=
    { projState := fun st => (towerProj k st.1, st.2)
      anchor_guard := fun _ h => h
      anchor_floor := fun _ => Nat.le_refl 1 }
  obs_refines _ _ h := congrArg (towerProj k) h
  embedCtx c₁ s₂ := c₁ (towerProj k s₂)
  ctx_faithful _ _ := Iff.rfl

/-- Constructive admissible handoff from `(topState k, 3)` to `(topState (k + 1), 3)` with
exact `proj_source` and viability derived directly from reserve accounting. -/
def towerStepHandoff (k : Nat) :
    AdmissibleHandoff (towerStage k) (towerStage (k + 1)) (topLiveState k) (topLiveState (k + 1)) 0 where
  pullback := (towerStepRefining k).pullback
  proj_source := rfl
  afford_switch := Nat.le_succ_of_le (Nat.le_succ 1)
  reserve_after_switch := Nat.le_refl 3
  headroom_cone := ⟨topState (k + 1), (towerSafe_iff_eq (k + 1) (topState (k + 1)) (topState (k + 1))).mpr rfl⟩
  target_cert := Viability.kernel_iff_certificate.mp (towerStage_kernel (k + 1) (topState (k + 1)))

/-- Inductive `k`-handoff open chain growing from `((), 3)` at `towerStage 0` to `(topState k, 3)`
at `towerStage k`. -/
def towerChain : (k : Nat) → OpenChain (towerStage 0) (topLiveState 0) (towerStage k) (topLiveState k)
  | 0 => OpenChain.nil (towerStage_kernel 0 ())
  | k + 1 => OpenChain.handoff (towerChain k) (towerStepHandoff k)

/-- **Every tower step splits the legacy fiber:** `(.inl (topState k), 3)` and `(.inr (), 3)`
agree under legacy observation, refuting every legacy-obs-respecting policy (and causing a
reserve crash to `0 < 1` under `towerStep`), refuting `SealingConstraint`, while both are
eternally viable and separated at level `k + 1`. -/
theorem towerStep_splits_legacy_fiber (k : Nat) :
    let sLeft : TowerState (k + 1) := .inl (topState k)
    let sNew : TowerState (k + 1) := .inr ()
    (towerStage k).obs (towerProj k sLeft, 3) = (towerStage k).obs (towerProj k sNew, 3) ∧
    (towerStage (k + 1)).obs (sLeft, 3) ≠ (towerStage (k + 1)).obs (sNew, 3) ∧
    (∀ pol : TowerState (k + 1) → TowerState (k + 1),
      PolicyRespects (fun x y => towerProj k x = towerProj k y) pol →
      ¬ (TowerSafe (k + 1) sLeft (pol sLeft) ∧ TowerSafe (k + 1) sNew (pol sNew)) ∧
      (¬ (towerStage (k + 1)).anchorGuard (towerStep (k + 1) (sLeft, 3) (pol sLeft)) ∨
       ¬ (towerStage (k + 1)).anchorGuard (towerStep (k + 1) (sNew, 3) (pol sNew)))) ∧
    ¬ SealingConstraint (towerStepRefining k) ∧
    Viability.Kernel (towerStage (k + 1)).proc (towerStage (k + 1)).fullGuard (sNew, 3) ∧
    TowerSafe (k + 1) sLeft sLeft ∧
    TowerSafe (k + 1) sNew sNew := by
  let sLeft : TowerState (k + 1) := .inl (topState k)
  let sNew : TowerState (k + 1) := .inr ()
  have hNe : sLeft ≠ sNew := fun h => nomatch h
  have hDisj : ∀ a, ¬ (TowerSafe (k + 1) sLeft a ∧ TowerSafe (k + 1) sNew a) := fun a ⟨h1, h2⟩ =>
    hNe (((towerSafe_iff_eq (k + 1) sLeft a).mp h1).trans ((towerSafe_iff_eq (k + 1) sNew a).mp h2).symm)
  refine ⟨rfl, hNe, ?_, ?_, towerStage_kernel (k + 1) sNew,
    (towerSafe_iff_eq (k + 1) sLeft sLeft).mpr rfl,
    (towerSafe_iff_eq (k + 1) sNew sNew).mpr rfl⟩
  · intro pol hResp
    refine ⟨Becoming.unresolved_fiber_forces_joint_action
      (Agree := fun x y => towerProj k x = towerProj k y) (x₁ := sLeft) (x₂ := sNew)
      rfl hDisj pol hResp, ?_⟩
    cases hEq : towerEq sLeft (pol sLeft) with
    | false =>
      have hNe1 : sLeft ≠ pol sLeft := fun he => Bool.noConfusion ((towerEq_true_iff.mpr he).symm.trans hEq)
      exact .inl ((towerStep_mismatch_breaks_anchorGuard (k + 1) sLeft (pol sLeft)).2 hNe1).2.1
    | true =>
      have hP1 : sLeft = pol sLeft := towerEq_true_iff.mp hEq
      have hP2 : pol sLeft = pol sNew := hResp sLeft sNew rfl
      have hNe2 : sNew ≠ pol sNew := fun he => hNe ((hP1.trans hP2).trans he.symm)
      exact .inr ((towerStep_mismatch_breaks_anchorGuard (k + 1) sNew (pol sNew)).2 hNe2).2.1
  · intro hSeal
    exact hNe (hSeal (sLeft, 3) (sNew, 3) rfl)

theorem towerStates_pairwiseContextDistinct_aux (B : Nat) :
    ∀ {l : List (towerStage B).State}, Distinct (l.map Prod.fst) →
      ScaleIrreducibility.PairwiseContextDistinct (towerStage B).live l
  | [], _ => trivial
  | x :: _, ⟨hFresh, hDist⟩ =>
    ⟨fun y hy hCtxEq =>
       have hTrue : (towerStage B).live (fun z => towerEq z x.1) x := towerEq_true_iff.mpr rfl
       have hY : towerEq y.1 x.1 = true := (hCtxEq (fun z => towerEq z x.1)).mp hTrue
       have hEq : y.1 = x.1 := towerEq_true_iff.mp hY
       hFresh (hEq ▸ ListTests.mem_map_of hy),
     towerStates_pairwiseContextDistinct_aux B hDist⟩

/-- **Finite-Carrier Escape Theorem:** For EVERY finite capacity bound `B : Nat`, the `B`-handoff
open chain `towerChain B` is viable, anchored, and exact on `B + 1` live states, while (b) EVERY
`≤ B`-code encoder fails `ExactSummary` (via `ScaleIrreducibility.exactSummary_card_lower_bound`)
and (c) EVERY `< B`-valued encoder collides on a pair defeating every `q`-respecting policy
and breaking `anchorGuard` under `towerStep B`. -/
theorem open_ontology_tower_exceeds_every_fixed_carrier (B : Nat) :
    (Viability.Kernel (towerStage B).proc (towerStage B).fullGuard (topLiveState B) ∧
     (towerStage 0).anchorGuard ((towerChain B).pullback.projState (topLiveState B)) ∧
     ExactSummary (towerStage B).live (towerStage B).obs ∧
     (towerLiveStates B).length = B + 1) ∧
    (∀ (Q : Type) (q : (towerStage B).State → Q) (codes : List Q),
      codes.length ≤ B →
      (∀ st, st ∈ towerLiveStates B → q st ∈ codes) →
      ¬ ExactSummary (towerStage B).live q) ∧
    (∀ (q : TowerState B → Nat),
      (∀ s, q s < B) →
      ∃ s₁ s₂ : TowerState B,
        q s₁ = q s₂ ∧ s₁ ≠ s₂ ∧
        ∀ (pol : TowerState B → TowerState B),
          PolicyRespects (fun x y => q x = q y) pol →
          ¬ (TowerSafe B s₁ (pol s₁) ∧ TowerSafe B s₂ (pol s₂)) ∧
          (¬ (towerStage B).anchorGuard (towerStep B (s₁, 3) (pol s₁)) ∨
           ¬ (towerStage B).anchorGuard (towerStep B (s₂, 3) (pol s₂)))) := by
  have hPres := openChain_preserves_anchor_and_kernel (towerChain B)
  have hAt := hPres.2 (topLiveState B) (Reach.refl _ _)
  have hExactB : ExactSummary (towerStage B).live (towerStage B).obs :=
    (stage_exactSummary_iff_fibers (towerStage B)).mpr fun s t hEq c => by
      have hFst : s.1 = t.1 := hEq
      change c s.1 = true ↔ c t.1 = true
      rw [hFst]
  have hMapFst : (towerLiveStates B).map Prod.fst = towerStates B := by
    unfold towerLiveStates
    induction (towerStates B) with
    | nil => rfl
    | cons a rest ih => exact congrArg (a :: ·) ih
  have hPairDist : ScaleIrreducibility.PairwiseContextDistinct (towerStage B).live (towerLiveStates B) :=
    towerStates_pairwiseContextDistinct_aux B (hMapFst ▸ towerStates_distinct B)
  refine ⟨⟨hPres.1, hAt.2.1, hExactB, towerLiveStates_length B⟩, ?_, ?_⟩
  · intro Q q codes hLen hCover hEx
    have hBound : (towerLiveStates B).length ≤ codes.length :=
      ScaleIrreducibility.exactSummary_card_lower_bound (towerStage B).live q (towerLiveStates B) codes
        hPairDist hCover hEx
    rw [towerLiveStates_length B] at hBound
    exact Nat.not_succ_le_self B (Nat.le_trans hBound hLen)
  · intro q hBound
    obtain ⟨i, j, hLt, hJLe, hEqJ⟩ :=
      ScaleIrreducibility.nat_pigeonhole_bounded B (fun k => q (towerStateOfNat B k))
        (fun k _ => hBound (towerStateOfNat B k))
    have hILe : i ≤ B := Nat.le_trans (Nat.le_of_lt hLt) hJLe
    let s₁ := towerStateOfNat B i
    let s₂ := towerStateOfNat B j
    have hNe : s₁ ≠ s₂ := fun hEq =>
      Naturals.ne_of_lt hLt
        ((towerCode_ofNat B i hILe).symm.trans ((congrArg towerCode hEq).trans (towerCode_ofNat B j hJLe)))
    have hDisj : ∀ a, ¬ (TowerSafe B s₁ a ∧ TowerSafe B s₂ a) := fun a ⟨h1, h2⟩ =>
      hNe (((towerSafe_iff_eq B s₁ a).mp h1).trans ((towerSafe_iff_eq B s₂ a).mp h2).symm)
    refine ⟨s₁, s₂, hEqJ, hNe, fun pol hResp => ⟨?_, ?_⟩⟩
    · exact Becoming.unresolved_fiber_forces_joint_action (Agree := fun x y => q x = q y) hEqJ hDisj pol hResp
    · cases hEq1 : towerEq s₁ (pol s₁) with
      | false =>
        have hNe1 : s₁ ≠ pol s₁ := fun he => Bool.noConfusion ((towerEq_true_iff.mpr he).symm.trans hEq1)
        exact .inl ((towerStep_mismatch_breaks_anchorGuard B s₁ (pol s₁)).2 hNe1).2.1
      | true =>
        have hP1 : s₁ = pol s₁ := towerEq_true_iff.mp hEq1
        have hP2 : pol s₁ = pol s₂ := hResp s₁ s₂ hEqJ
        have hNe2 : s₂ ≠ pol s₂ := fun he => hNe ((hP1.trans hP2).trans he.symm)
        exact .inr ((towerStep_mismatch_breaks_anchorGuard B s₂ (pol s₂)).2 hNe2).2.1

/-! ## Part 5: Infinite-Carrier Lawvere/Cantor Diagonal Escape & Guard-Relevant Split -/

/-- Context diagonal extension of ANY stage `O` (finite OR infinite carrier, including `Σ n, S n`)
adjoining the antidiagonal predicate `fun s => ¬ vocab s s`. -/
def diagExtendStage (O : OntologyStage.{u}) (vocab : O.State → O.State → Prop) :
    OntologyStage.{u} where
  State := O.State
  Act := O.Act
  Obs := O.Obs
  Ctx := Option O.Ctx
  proc := O.proc
  obs := O.obs
  anchorGuard := O.anchorGuard
  localGuard := O.localGuard
  reserve := O.reserve
  floor := O.floor
  ifaceDraw := O.ifaceDraw
  stepDraw := O.stepDraw
  live
    | some c, s => O.live c s
    | none, s => ¬ vocab s s
  anchor_implies_floor := O.anchor_implies_floor

/-- Refining extension witnessing `diagExtendStage O vocab` preserves `O`'s anchor and contexts. -/
def diagExtendRefining (O : OntologyStage.{u}) (vocab : O.State → O.State → Prop) :
    RefiningExtension O (diagExtendStage O vocab) where
  pullback :=
    { projState := fun s => s
      anchor_guard := fun _ h => h
      anchor_floor := fun _ => Nat.le_refl _ }
  obs_refines _ _ h := h
  embedCtx := Option.some
  ctx_faithful _ _ := Iff.rfl

/-- **Infinite-Carrier Context Diagonal Escape:** For ANY stage `O` (even over an infinite carrier
`Σ n, S n`) and ANY state-indexed vocabulary `vocab : O.State → O.State → Prop`, the diagonal
context extension `diagExtendStage O vocab` refines `O` and introduces a context `none` that no
member of `vocab` expresses, directly joining `Becoming.Diagonal.claims_gap`. -/
theorem diagonal_context_extension_escapes_any_fixed_vocabulary
    (O : OntologyStage.{u}) (vocab : O.State → O.State → Prop) :
    Nonempty (RefiningExtension O (diagExtendStage O vocab)) ∧
    ¬ Diagonal.Says Iff vocab (fun s => (diagExtendStage O vocab).live none s) ∧
    ¬ ∃ u : O.State, ∀ s : O.State, vocab u s ↔ (diagExtendStage O vocab).live none s :=
  ⟨⟨diagExtendRefining O vocab⟩,
   Becoming.Diagonal.claims_gap vocab,
   Becoming.Diagonal.claims_gap vocab⟩

/-- **Guard-Relevant Diagonal Split (`diagonal_guard_relevant_extension`):**
Whenever two states `s₁, s₂` agree across every predicate of `vocab` yet disagree on the
antidiagonal `(¬ vocab s₁ s₁ ∧ vocab s₂ s₂)`, the new context `none` of `diagExtendStage O vocab`
refutes EVERY `vocab`-indistinguishability-respecting certificate via
`Becoming.agree_refutes_factorizing_cert` (and when `O.obs s₁ = O.obs s₂`, refutes `ExactSummary`
and every `O.obs`-respecting certificate). -/
theorem diagonal_guard_relevant_extension (O : OntologyStage.{u})
    (vocab : O.State → O.State → Prop) {s₁ s₂ : O.State}
    (hVocabAgree : ∀ u : O.State, vocab u s₁ ↔ vocab u s₂)
    (hDiag1 : ¬ vocab s₁ s₁) (hDiag2 : vocab s₂ s₂) :
    (diagExtendStage O vocab).live none s₁ ∧
    ¬ (diagExtendStage O vocab).live none s₂ ∧
    (∀ cert : O.State → Prop,
      Respects (fun x y => ∀ u, vocab u x ↔ vocab u y) cert →
      ((∀ s, cert s → (diagExtendStage O vocab).live none s) → ¬ cert s₁) ∧
      ((∀ s, (diagExtendStage O vocab).live none s → cert s) → cert s₂) ∧
      ¬ ((∀ s, (diagExtendStage O vocab).live none s → cert s) ∧
         (∀ s, cert s → (diagExtendStage O vocab).live none s))) ∧
    (O.obs s₁ = O.obs s₂ →
      ¬ ExactSummary (diagExtendStage O vocab).live (diagExtendStage O vocab).obs) := by
  have hL1 : (diagExtendStage O vocab).live none s₁ := hDiag1
  have hNotL2 : ¬ (diagExtendStage O vocab).live none s₂ := fun h => h hDiag2
  refine ⟨hL1, hNotL2, fun cert hResp => ?_, fun hObs => ?_⟩
  · exact Becoming.agree_refutes_factorizing_cert
      (Agree := fun x y => ∀ u, vocab u x ↔ vocab u y)
      (PropU := (diagExtendStage O vocab).live none)
      hVocabAgree hL1 hNotL2 cert hResp
  · exact (stage_fiberSplit_refutes_cert (diagExtendStage O vocab) (c := none)
      hObs hL1 hNotL2 (fun _ => True) (fun _ _ _ h => h)).2.2.2

/-- Non-vacuity witness showing the hypotheses of `diagonal_guard_relevant_extension` are
concretely inhabited on a 2-state blind stage. -/
theorem diagonal_guard_split_inhabited :
    let O : OntologyStage.{0} :=
      { State := Bool
        Act := Unit
        Obs := Unit
        Ctx := Unit
        proc := detProcess (fun s => s)
        obs := fun _ => ()
        anchorGuard := fun _ => 1 ≤ 2
        localGuard := fun _ => 1 ≤ 2
        reserve := fun _ => 2
        floor := fun _ => 1
        ifaceDraw := fun _ => 0
        stepDraw := fun _ _ => 0
        live := fun _ _ => True
        anchor_implies_floor := fun _ h => h }
    let vocab : Bool → Bool → Prop := fun u _ => u = true
    (∀ u, vocab u false ↔ vocab u true) ∧
    ¬ vocab false false ∧
    vocab true true ∧
    ¬ ExactSummary (diagExtendStage O vocab).live (diagExtendStage O vocab).obs := by
  let O : OntologyStage.{0} :=
    { State := Bool
      Act := Unit
      Obs := Unit
      Ctx := Unit
      proc := detProcess (fun s => s)
      obs := fun _ => ()
      anchorGuard := fun _ => 1 ≤ 2
      localGuard := fun _ => 1 ≤ 2
      reserve := fun _ => 2
      floor := fun _ => 1
      ifaceDraw := fun _ => 0
      stepDraw := fun _ _ => 0
      live := fun _ _ => True
      anchor_implies_floor := fun _ h => h }
  let vocab : Bool → Bool → Prop := fun u _ => u = true
  have hRes := diagonal_guard_relevant_extension O vocab (s₁ := false) (s₂ := true)
    (fun _ => Iff.rfl) Bool.noConfusion rfl
  exact ⟨fun _ => Iff.rfl, Bool.noConfusion, rfl, hRes.2.2.2 rfl⟩

/-- Observational diagonal extension of ANY stage `O` adjoining the flipped diagonal bit
`!(vocab s s)` to `O.obs`. -/
def diagBoolExtendStage (O : OntologyStage.{u}) (vocab : O.State → O.State → Bool) :
    OntologyStage.{u} where
  State := O.State
  Act := O.Act
  Obs := O.Obs × Bool
  Ctx := Option O.Ctx
  proc := O.proc
  obs s := (O.obs s, !(vocab s s))
  anchorGuard := O.anchorGuard
  localGuard := O.localGuard
  reserve := O.reserve
  floor := O.floor
  ifaceDraw := O.ifaceDraw
  stepDraw := O.stepDraw
  live
    | some c, s => O.live c s
    | none, s => (!(vocab s s)) = true
  anchor_implies_floor := O.anchor_implies_floor

/-- Refining extension witnessing `diagBoolExtendStage O vocab` refines `O.obs` and contexts. -/
def diagBoolExtendRefining (O : OntologyStage.{u}) (vocab : O.State → O.State → Bool) :
    RefiningExtension O (diagBoolExtendStage O vocab) where
  pullback :=
    { projState := fun s => s
      anchor_guard := fun _ h => h
      anchor_floor := fun _ => Nat.le_refl _ }
  obs_refines _ _ h := congrArg Prod.fst h
  embedCtx := Option.some
  ctx_faithful _ _ := Iff.rfl

/-- **Infinite-Carrier Probe Diagonal Escape:** For ANY stage `O` and ANY internal boolean probe
family `vocab : O.State → O.State → Bool`, `diagBoolExtendStage O vocab` refines `O`, adds a
distinguishing bit escaping every `vocab u` (via `Becoming.Diagonal.gap_unsaid`), and preserves
`ExactSummary` onto the extended context family whenever `O` is exact. -/
theorem diagonal_obs_extension_escapes_any_internal_probe
    (O : OntologyStage.{u}) (vocab : O.State → O.State → Bool) :
    Nonempty (RefiningExtension O (diagBoolExtendStage O vocab)) ∧
    ¬ Diagonal.Says (@Eq Bool) vocab (fun s => ((diagBoolExtendStage O vocab).obs s).2) ∧
    (¬ ∃ u : O.State, ∀ s : O.State, vocab u s = ((diagBoolExtendStage O vocab).obs s).2) ∧
    (ExactSummary O.live O.obs →
      ExactSummary (diagBoolExtendStage O vocab).live (diagBoolExtendStage O vocab).obs) := by
  refine ⟨⟨diagBoolExtendRefining O vocab⟩,
    Becoming.Diagonal.gap_unsaid Becoming.Diagonal.flip_moves vocab,
    Becoming.Diagonal.gap_unsaid Becoming.Diagonal.flip_moves vocab, ?_⟩
  intro hEx
  refine (stage_exactSummary_iff_fibers (diagBoolExtendStage O vocab)).mpr ?_
  intro s t hObs c
  cases c with
  | some c₀ =>
    exact (stage_exactSummary_iff_fibers O).mp hEx s t (congrArg Prod.fst hObs) c₀
  | none =>
    have hBit : (!(vocab s s)) = (!(vocab t t)) := congrArg Prod.snd hObs
    change (!(vocab s s)) = true ↔ (!(vocab t t)) = true
    rw [hBit]

/-! ## Part 6: One-Way Specialization Adapters (`OpenEndedComposition` & `GenerativeViability.Core`) -/

/-- One-way specialization adapter mapping any epoch `e` of an `OpenEndedComposition.EpochFamily`
(at tracked site `site0`) to a local `OntologyStage.{0}` whose `fullGuard` coincides with
`PolyComposition.polyClosedGuard`. -/
def stageOfEpoch {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (e : Epoch) (site0 : Site) : OntologyStage.{0} where
  State := (Site → Nat) × (Σ m : F.Mode e, F.S e m)
  Act := Env × (Σ m : F.Mode e, F.Dist e m)
  Obs := Σ m : F.Mode e, F.Obs e m
  Ctx := Site
  proc := PolyComposition.polyClosedProcess (F.C e) (F.route e) (F.c e) (F.obs e)
    (F.channel e) F.G F.envDraw (F.jointAdm e)
  obs st := ⟨st.2.1, F.obs e st.2.1 st.1⟩
  anchorGuard st := ∀ site, F.crit e site ≤ st.1 site
  localGuard st :=
    (∀ j, (F.C e).drawInt st.2 j ≤ (F.c e).preCapInt st.2.1 j) ∧
    (∀ k, (F.C e).drawExt st.2 k ≤ (F.c e).preCapExt st.2.1 k) ∧
    (F.C e).silenceLoad st.2 ≤ (F.c e).maxSilence st.2.1 ∧
    ((F.c e).eta st.2 = 0 → ¬ (F.C e).favours st.2 ∧
      (∀ j, (F.C e).drawInt st.2 j ≤ (F.c e).postAllowanceInt st.2.1 j) ∧
      (∀ k, (F.C e).drawExt st.2 k ≤ (F.c e).postAllowanceExt st.2.1 k))
  reserve st := st.1 site0
  floor _ := F.crit e site0
  ifaceDraw _ := 0
  stepDraw st _ :=
    if F.scope e site0 then (F.c e).eta st.2 * (F.sitePreCap e site0 + F.envCap e site0) else 0
  live site st := F.crit e site ≤ st.1 site
  anchor_implies_floor _ h := h site0

theorem reach_stageOfEpoch_to_switchover {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (switchDraw : Epoch → Epoch → Site → Nat)
    (e : Epoch) (site0 : Site)
    {s₀ s₁ : (stageOfEpoch F e site0).State}
    (hReach : Reach (stageOfEpoch F e site0).proc s₀ s₁) :
    Reach (OpenEndedComposition.switchoverClosedProcess F (fun _ _ => False) switchDraw)
      (s₀.1, ⟨e, s₀.2⟩) (s₁.1, ⟨e, s₁.2⟩) := by
  obtain ⟨as, hTr⟩ := hReach
  induction hTr with
  | nil s => exact Reach.refl _ _
  | @cons st mid _ act _ hStep _ ih =>
    obtain ⟨x, ⟨m, s⟩⟩ := st
    obtain ⟨env, ⟨m', d⟩⟩ := act
    obtain ⟨hm, hAdm, hTol, hEq⟩ := hStep
    cases hm
    subst hEq
    exact Reach.trans
      (Reach.of_step
        (OpenEndedComposition.SwitchoverEpochStep.intra
          (F := F) (AllowUpgrade := fun _ _ => False) (switchDraw := switchDraw) (anchored := true)
          x e m s env d hAdm hTol))
      ih

theorem stageOfEpoch_kernel_of_cert {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (e : Epoch) (site0 : Site) (x : Site → Nat) (p : Σ m, F.S e m)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    (hCert : F.Cert e) (hInK : (F.c e).K p) (hMargin : F.Headroom e p x) :
    Viability.Kernel (stageOfEpoch F e site0).proc (stageOfEpoch F e site0).fullGuard (x, p) := by
  intro st hReach
  have hSw := OpenEndedComposition.switchoverChain_viability_kernel_on_K
    F (fun _ _ => False) (fun _ _ _ => 0) e p x G_rises hCert hInK hMargin
  have hGuard := hSw (st.1, ⟨e, st.2⟩)
    (reach_stageOfEpoch_to_switchover F (fun _ _ _ => 0) e site0 hReach)
  exact hGuard.2

/-- **One-Way Specialization Adapter (`OpenEndedComposition.SwitchoverHandoffGate` → `AdmissibleHandoff`):**
Every anchored `SwitchoverHandoffGate` induces an `AdmissibleHandoff` (with exact `proj_source`
and additive affordability) between `stageOfEpoch F e₁ site0` at the pre-switch reserve vector
`fun site => switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site` (pointwise equal
to `x` whenever `∀ site, switchDraw e₁ e₂ site ≤ x site`, proved without `funext`) and
`stageOfEpoch F e₂ site0` at `(switchoverReserve switchDraw e₁ e₂ x, p₂)`. -/
def epochHandoff_to_admissibleHandoff {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (AllowUpgrade : Epoch → Epoch → Prop)
    (switchDraw : Epoch → Epoch → Site → Nat)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    {x : Site → Nat} {e₁ e₂ : Epoch} {p₁ : Σ m, F.S e₁ m} {p₂ : Σ m, F.S e₂ m}
    (site0 : Site)
    (gate : OpenEndedComposition.SwitchoverHandoffGate F AllowUpgrade switchDraw true x e₁ e₂ p₂) :
    AdmissibleHandoff (stageOfEpoch F e₁ site0) (stageOfEpoch F e₂ site0)
      (fun site => OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site, p₁)
      (OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x, p₂)
      (switchDraw e₁ e₂ site0) where
  pullback :=
    { projState := fun st₂ => (fun site => st₂.1 site + switchDraw e₁ e₂ site, p₁)
      anchor_guard := fun st₂ h site =>
        Nat.le_trans ((gate.anchor rfl).crit_le site) (Nat.le_trans (h site) (Nat.le_add_right _ _))
      anchor_floor := fun _ => (gate.anchor rfl).crit_le site0 }
  proj_source := rfl
  afford_switch :=
    have hCrit2 : F.crit e₂ site0 ≤ OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site0 :=
      OpenEndedComposition.effCrit_le_of_margin gate.headroom_after site0
    Nat.add_le_add_right (Nat.le_trans ((gate.anchor rfl).crit_le site0) hCrit2) (switchDraw e₁ e₂ site0)
  reserve_after_switch := Nat.le_of_eq (Nat.add_comm _ _)
  headroom_cone :=
    match gate.total.env_nonempty, gate.total.dist_total p₂ gate.in_K with
    | ⟨env, _⟩, ⟨d, _⟩ =>
      ⟨(env, ⟨p₂.1, d⟩), by
        dsimp only [stageOfEpoch]
        cases hSc : F.scope e₂ site0 with
        | true =>
          rw [if_pos rfl, OpenEndedComposition.EpochFamily.crit,
              OpenEndedComposition.effCrit_of_true hSc, Nat.add_zero]
          exact gate.headroom_after site0 hSc
        | false =>
          rw [if_neg (fun ht => Bool.noConfusion ht), OpenEndedComposition.EpochFamily.crit,
              OpenEndedComposition.effCrit_of_false hSc]
          exact Nat.zero_le _⟩
  target_cert :=
    Viability.kernel_iff_certificate.mp
      (stageOfEpoch_kernel_of_cert F e₂ site0
        (OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x) p₂
        G_rises gate.cert gate.in_K gate.headroom_after)

/-- Zero-draw specialization adapter: every anchored `EpochHandoffGate` induces a zero-draw
`AdmissibleHandoff` directly between `(x, p₁)` and `(x, p₂)` with `proj_source := rfl`. -/
def epochHandoffGate_to_admissibleHandoff {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (AllowUpgrade : Epoch → Epoch → Prop)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    {x : Site → Nat} {e₁ e₂ : Epoch} {p₁ : Σ m, F.S e₁ m} {p₂ : Σ m, F.S e₂ m}
    (site0 : Site)
    (gate : OpenEndedComposition.EpochHandoffGate F AllowUpgrade true x e₁ e₂ p₂) :
    AdmissibleHandoff (stageOfEpoch F e₁ site0) (stageOfEpoch F e₂ site0) (x, p₁) (x, p₂) 0 where
  pullback :=
    { projState := fun st₂ => (st₂.1, p₁)
      anchor_guard := fun st₂ h site => Nat.le_trans ((gate.anchor rfl).crit_le site) (h site)
      anchor_floor := fun _ => (gate.anchor rfl).crit_le site0 }
  proj_source := rfl
  afford_switch :=
    have hCrit2 : F.crit e₂ site0 ≤ x site0 :=
      OpenEndedComposition.effCrit_le_of_margin gate.headroom site0
    (Nat.add_zero (F.crit e₁ site0)).symm ▸ Nat.le_trans ((gate.anchor rfl).crit_le site0) hCrit2
  reserve_after_switch := (Nat.zero_add (x site0)).symm ▸ Nat.le_refl (x site0)
  headroom_cone :=
    match gate.total.env_nonempty, gate.total.dist_total p₂ gate.in_K with
    | ⟨env, _⟩, ⟨d, _⟩ =>
      ⟨(env, ⟨p₂.1, d⟩), by
        dsimp only [stageOfEpoch]
        cases hSc : F.scope e₂ site0 with
        | true =>
          rw [if_pos rfl, OpenEndedComposition.EpochFamily.crit,
              OpenEndedComposition.effCrit_of_true hSc, Nat.add_zero]
          exact gate.headroom site0 hSc
        | false =>
          rw [if_neg (fun ht => Bool.noConfusion ht), OpenEndedComposition.EpochFamily.crit,
              OpenEndedComposition.effCrit_of_false hSc]
          exact Nat.zero_le _⟩
  target_cert :=
    Viability.kernel_iff_certificate.mp
      (stageOfEpoch_kernel_of_cert F e₂ site0 x p₂ G_rises gate.cert gate.in_K gate.headroom)

/-- Construct a `Nonempty` intra-stage `OpenChain` witness along any finite `Trace` from a
kernel-certified start. -/
theorem openChain_nonempty_of_trace {O : OntologyStage.{u}} {s₀ : O.State}
    (hKern : Viability.Kernel O.proc O.fullGuard s₀) :
    ∀ {s₁ : O.State} {as : List O.Act}, Trace O.proc s₀ as s₁ → Nonempty (OpenChain O s₀ O s₁) := by
  intro s₁ as hTr
  have go : ∀ {u v : O.State} {ws : List O.Act},
      Nonempty (OpenChain O s₀ O u) → Trace O.proc u ws v → Nonempty (OpenChain O s₀ O v) := by
    intro u v ws hCh hT
    induction hT with
    | nil _ => exact hCh
    | cons hStep _ ih =>
      obtain ⟨ch⟩ := hCh
      exact ih ⟨OpenChain.intra ch _ hStep⟩
  exact go ⟨OpenChain.nil hKern⟩ hTr

/-- **One-Way Single-Epoch Specialization Adapter:** Any single-epoch
`OpenEndedComposition.unitEpochFamily` trace lifts to an intra-stage `OpenChain` preserving
`polyClosedGuard` and the initial anchor. -/
theorem unitEpoch_recovers_openChain {Site Env : Type}
    {Mode : Type} {S Obs Dist Int Ext : Mode → Type}
    (C : PolyComposition.PolyComponent Mode S Obs Dist Int Ext)
    (route : (m : Mode) → Site → List (Ext m))
    {init : Σ m, S m} (c : PolyComposition.PolyContract C init)
    (obs : (m : Mode) → (Site → Nat) → Obs m)
    (channel : Bool → Nat → Env → Bool)
    (G : Site → (Site → Nat) → Nat)
    (envDraw : Env → Site → Nat) (envCap : Site → Nat) (jointAdm : Env → Prop)
    (x_crit warnLevel H_safe sitePreCap sitePostCap : Site → Nat)
    (maxLagEnv maxSilenceEnv : Nat) (site0 : Site)
    (x₀ : Site → Nat) (p₀ : Σ m, S m)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (G site))
    (hCert : (OpenEndedComposition.unitEpochFamily C route c obs channel G envDraw envCap jointAdm
      x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv).Cert ())
    (hInK : c.K p₀)
    (hMargin : (OpenEndedComposition.unitEpochFamily C route c obs channel G envDraw envCap jointAdm
      x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv).Headroom () p₀ x₀)
    {s₁ : (Site → Nat) × (Σ m, S m)} {as : List (Env × (Σ m, Dist m))}
    (hTr : Trace (PolyComposition.polyClosedProcess C route c obs channel G envDraw jointAdm)
      (x₀, p₀) as s₁) :
    let F := OpenEndedComposition.unitEpochFamily C route c obs channel G envDraw envCap jointAdm
      x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv
    let stg := stageOfEpoch F () site0
    Nonempty (OpenChain stg (x₀, p₀) stg s₁) ∧
    Viability.Kernel stg.proc stg.fullGuard s₁ ∧
    PolyComposition.polyClosedGuard C c x_crit s₁ := by
  let F := OpenEndedComposition.unitEpochFamily C route c obs channel G envDraw envCap jointAdm
    x_crit warnLevel H_safe sitePreCap sitePostCap maxLagEnv maxSilenceEnv
  let stg := stageOfEpoch F () site0
  have hKern₀ : Viability.Kernel stg.proc stg.fullGuard (x₀, p₀) :=
    stageOfEpoch_kernel_of_cert F () site0 x₀ p₀ G_rises hCert hInK hMargin
  obtain ⟨ch⟩ := openChain_nonempty_of_trace hKern₀ hTr
  have hPres := openChain_preserves_anchor_and_kernel ch
  have hFull := (hPres.2 s₁ (Reach.refl _ _)).1
  exact ⟨⟨ch⟩, hPres.1, hFull⟩

/-- One-way specialization adapter mapping any `GenerativeViability.Plant` + `Partition` +
`ifaceDraw` + `resMap` to a local `OntologyStage.{0}`. -/
def stageOfPlant {X Act : Type} (P : GenerativeViability.Plant X Act)
    (O : GenerativeViability.Partition X) (ifaceDraw : GenerativeViability.Partition X → Nat)
    (resMap : X → Nat) : OntologyStage.{0} where
  State := X
  Act := Act
  Obs := Nat
  Ctx := Act
  proc := ⟨fun x a x' => P.infeasible x a = false ∧ x' = P.next x a⟩
  obs := O.obs
  anchorGuard x := P.floor ≤ resMap x
  localGuard x := P.floor ≤ resMap x
  reserve := resMap
  floor _ := P.floor
  ifaceDraw _ := ifaceDraw O
  stepDraw := P.stepDraw
  live a x := P.infeasible x a = false ∧ P.floor + P.stepDraw x a ≤ resMap x
  anchor_implies_floor _ h := h

/-- **Finite Plant Observation-Partition Capacity Bound (`open_ontology_exceeds_every_fixed_plant`):**
Bounds the finite observation-partition / coding capacity of ANY fixed `GenerativeViability.Plant`
stage `stgP := stageOfPlant P O ifaceDraw resMap` over a finite domain `xs` against the open tower
stage `towerStage xs.length`: `stgP.obs` has at most `xs.length` distinct codes on `xs` (strictly
fewer than `(towerLiveStates xs.length).length`), so no map factoring through `stgP.obs` on `xs`
(nor any `< xs.length`-bounded code) achieves `ExactSummary` on `towerStage xs.length`.
This theorem bounds coding capacity against the open tower rather than extending `P`'s internal
dynamics; for direct dynamical extension of ANY certified stage `(O, s₀)` with a reachable new
state, see `open_ontology_universal_non_sealing`. -/
theorem open_ontology_exceeds_every_fixed_plant {X Act : Type}
    (P : GenerativeViability.Plant X Act) (xs : List X) (O : GenerativeViability.Partition X)
    (ifaceDraw : GenerativeViability.Partition X → Nat) (resMap : X → Nat) :
    let stgP := stageOfPlant P O ifaceDraw resMap
    (GenerativeViability.dedupNat (xs.map stgP.obs)).length ≤ xs.length ∧
    GenerativeViability.classCount xs O < (towerLiveStates xs.length).length ∧
    (∀ enc : (towerStage xs.length).State → X,
      (∀ st, st ∈ towerLiveStates xs.length → enc st ∈ xs) →
      ¬ ExactSummary (towerStage xs.length).live (fun st => stgP.obs (enc st))) ∧
    (∀ q : (towerStage xs.length).State → Nat,
      (∀ st, q st < xs.length) →
      ¬ ExactSummary (towerStage xs.length).live q) := by
  let stgP := stageOfPlant P O ifaceDraw resMap
  have hLe : (GenerativeViability.dedupNat (xs.map stgP.obs)).length ≤ xs.length :=
    GenerativeViability.classCount_le_length xs O
  have hLt : GenerativeViability.classCount xs O < (towerLiveStates xs.length).length := by
    rw [towerLiveStates_length xs.length]
    exact Nat.lt_succ_of_le hLe
  refine ⟨hLe, hLt, fun enc hIn => ?_, fun q hBound => ?_⟩
  · exact (open_ontology_tower_exceeds_every_fixed_carrier xs.length).2.1
      Nat (fun st => stgP.obs (enc st)) (xs.map stgP.obs)
      (Nat.le_of_eq (length_map stgP.obs xs))
      (fun st hst => ListTests.mem_map_of (hIn st hst))
  · exact (open_ontology_tower_exceeds_every_fixed_carrier xs.length).2.1
      Nat q (ScaleIrreducibility.rangeList xs.length)
      (Nat.le_of_eq (ScaleIrreducibility.rangeList_length xs.length))
      (fun st _ => ScaleIrreducibility.mem_rangeList_iff.mpr (hBound st))

/-- **Bridge (`GenerativeViability.FiberViable` → Headroom Cone):** Every fiber-viable state
satisfies the stage headroom cone, intrinsic liveness, and anchor floor guard. -/
theorem plant_fiberViable_gives_headroom_cone {X Act : Type}
    (P : GenerativeViability.Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : GenerativeViability.Partition X → Nat) (resMap : X → Nat)
    (O : GenerativeViability.Partition X) (b : Nat)
    (hFV : GenerativeViability.FiberViable P xs acts ifaceDraw resMap O b)
    {x : X} (hx : x ∈ xs) (hObs : O.obs x = b) :
    let stg := stageOfPlant P O ifaceDraw resMap
    ∃ a : Act, a ∈ acts ∧
      P.infeasible x a = false ∧
      stg.floor x + stg.stepDraw x a + stg.ifaceDraw x ≤ stg.reserve x ∧
      stg.live a x ∧
      stg.anchorGuard x := by
  obtain ⟨a, ha, hAll⟩ := hFV
  have hxFib : x ∈ GenerativeViability.fiber xs O b :=
    GenerativeViability.mem_fiber_iff.mpr ⟨hx, hObs⟩
  obtain ⟨hInf, hLe⟩ := hAll x hxFib
  have hStep : P.floor + P.stepDraw x a ≤ resMap x :=
    Nat.le_trans (Nat.le_add_right _ _) hLe
  have hFloor : P.floor ≤ resMap x :=
    Nat.le_trans (Nat.le_add_right _ _) hStep
  exact ⟨a, ha, hInf, hLe, ⟨hInf, hStep⟩, hFloor⟩

/-- **Bridge (`GenerativeViability.splitBy` → `RefiningExtension`):** Every probe split induces
a refining extension on `stageOfPlant`. -/
def plantRefine_to_refiningExtension {X Act : Type}
    (P : GenerativeViability.Plant X Act) (O : GenerativeViability.Partition X)
    (p : GenerativeViability.Probe X)
    (ifaceDraw : GenerativeViability.Partition X → Nat) (resMap : X → Nat) :
    RefiningExtension (stageOfPlant P O ifaceDraw resMap)
      (stageOfPlant P (GenerativeViability.splitBy O p) ifaceDraw resMap) where
  pullback :=
    { projState := fun x => x
      anchor_guard := fun _ h => h
      anchor_floor := fun _ => Nat.le_refl _ }
  obs_refines _ _ h := (GenerativeViability.pairCode_inj h).1
  embedCtx a := a
  ctx_faithful _ _ := Iff.rfl

/-- Any `GenerativeViability.CandidateSplitProposal` refutes `SealingConstraint` on the
induced `plantRefine_to_refiningExtension`. -/
theorem plantRefine_candidateSplit_refutes_sealing {X Act : Type}
    (P : GenerativeViability.Plant X Act) (O : GenerativeViability.Partition X)
    (p : GenerativeViability.Probe X)
    (ifaceDraw : GenerativeViability.Partition X → Nat) (resMap : X → Nat)
    {x₁ x₂ : X} (hCand : GenerativeViability.CandidateSplitProposal O p x₁ x₂) :
    ¬ SealingConstraint (plantRefine_to_refiningExtension P O p ifaceDraw resMap) := by
  intro hSeal
  have hEq := hSeal x₁ x₂ hCand.1
  exact hCand.2 (GenerativeViability.pairCode_inj hEq).2

/-! ## Part 7: Inhabited `OpenKeptNonSealingObsGrow` & Universal `0`-Authored-Axiom Firewall -/

/-- Witness carrying an initial stage, current stage, complete unindexed `OpenChain`, and a
next-stage admissible handoff paired with a refining extension sharing the EXACT same pullback
(`pullback_agree`). -/
structure OpenOntologyWitness : Type 2 where
  stage0 : OntologyStage.{0}
  init : stage0.State
  stageCur : OntologyStage.{0}
  cur : stageCur.State
  chain : OpenChain stage0 init stageCur cur
  stageNext : OntologyStage.{0}
  nextState : stageNext.State
  switchDraw : Nat
  nextHandoff : AdmissibleHandoff stageCur stageNext cur nextState switchDraw
  nextRefExt : RefiningExtension stageCur stageNext
  pullback_agree : nextRefExt.pullback = nextHandoff.pullback

/-- The witness is kernel-viable on `stageCur`, keeps its origin anchor and floor, its next
extension (on the same pullback as `nextHandoff`) is not sealing, and its observation list grows:
a full list of current observations is shorter than a distinct list of next-stage observations,
which rules out same-carrier identity witnesses. -/
def OpenKeptNonSealingObsGrow (w : OpenOntologyWitness) : Prop :=
  Viability.Kernel w.stageCur.proc w.stageCur.fullGuard w.cur ∧
  w.stage0.anchorGuard (w.chain.pullback.projState w.cur) ∧
  w.stage0.floor (w.chain.pullback.projState w.cur) ≤ w.stageCur.reserve w.cur ∧
  ¬ SealingConstraint w.nextRefExt ∧
  (∃ (obsCur : List w.stageCur.Obs) (obsNext : List w.stageNext.Obs),
    (∀ o : w.stageCur.Obs, o ∈ obsCur) ∧
    Distinct obsNext ∧
    obsCur.length < obsNext.length)

/-- Canonical witness instantiated at level `1 → 2` of the reserve-coupled growing-carrier tower. -/
def canonicalOpenWitness : OpenOntologyWitness where
  stage0 := towerStage 0
  init := topLiveState 0
  stageCur := towerStage 1
  cur := topLiveState 1
  chain := towerChain 1
  stageNext := towerStage 2
  nextState := topLiveState 2
  switchDraw := 0
  nextHandoff := towerStepHandoff 1
  nextRefExt := towerStepRefining 1
  pullback_agree := rfl

theorem openKeptNonSealingObsGrow_towerStep :
    OpenKeptNonSealingObsGrow canonicalOpenWitness := by
  have hPres := openChain_preserves_anchor_and_kernel (towerChain 1)
  have hAt := hPres.2 (topLiveState 1) (Reach.refl _ _)
  exact ⟨hPres.1, hAt.2.1, hAt.2.2.2,
    (towerStep_splits_legacy_fiber 1).2.2.2.1,
    towerStates 1, towerStates 2,
    fun o => mem_towerStates o,
    towerStates_distinct 2,
    Nat.lt_succ_self 2⟩

/-- Tower stage `B` is kernel-viable and keeps the origin anchor, its own observation is an exact
summary, and no reading into at most `B` codes is; `Type 0`-indexed, in the form
`Becoming.dynamicsLaw_cannot_entail_unrestricted` takes. -/

def OpenTowerKeptNoSummaryWithinB (B : Nat) : Prop :=
  Viability.Kernel (towerStage B).proc (towerStage B).fullGuard (topLiveState B) ∧
  (towerStage 0).anchorGuard ((towerChain B).pullback.projState (topLiveState B)) ∧
  ExactSummary (towerStage B).live (towerStage B).obs ∧
  (∀ (Q : Type) (q : (towerStage B).State → Q) (codes : List Q),
    codes.length ≤ B →
    (∀ st, st ∈ towerLiveStates B → q st ∈ codes) →
    ¬ ExactSummary (towerStage B).live q)

theorem openTowerKeptNoSummaryWithinB_holds (B : Nat) : OpenTowerKeptNoSummaryWithinB B :=
  let h := open_ontology_tower_exceeds_every_fixed_carrier B
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1⟩

/-- **Universal `0`-Authored-Axiom Evaluative Firewall (`openOntology_evaluative_firewall`):**
Simultaneously proves:
1. Both `OpenKeptNonSealingObsGrow` and `OpenTowerKeptNoSummaryWithinB` are non-vacuously inhabited,
2. Every bounded rival significance is compatible with `OpenTowerKeptNoSummaryWithinB`,
3. Neither `OpenTowerKeptNoSummaryWithinB` nor `OpenKeptNonSealingObsGrow` entails `Unrestricted` significance,
4. `OpenKeptNonSealingObsGrow` does not entail `NonWindowMyopic` for any `(T, N, K)`,
5. `OpenKeptNonSealingObsGrow` entails neither `BothSupported` preference nor either direction of
   symmetric stochastic risk attitude. -/
theorem openOntology_evaluative_firewall {Pos F : Type} (p : Pos) (f : F)
    (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f') (T N K : Nat) :
    (OpenKeptNonSealingObsGrow canonicalOpenWitness ∧ OpenTowerKeptNoSummaryWithinB 1) ∧
    (OpenTowerKeptNoSummaryWithinB 1 ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    (¬ (∀ B : Nat, OpenTowerKeptNoSummaryWithinB B → ∀ sig : Pos → Nat → F → Prop, Unrestricted sig) ∧
     ¬ (∀ (w : OpenOntologyWitness) (sig : Pos → Nat → F → Prop),
        OpenKeptNonSealingObsGrow w → Unrestricted sig)) ∧
    (¬ (∀ (w : OpenOntologyWitness) (wt : Pos → Nat → F → Nat),
        OpenKeptNonSealingObsGrow w →
        EvaluativeIndependence.PositiveWeight wt →
        EvaluativeIndependence.NonWindowMyopic wt T N K)) ∧
    (¬ (∀ (w : OpenOntologyWitness)
          (ord : EvaluativeIndependence.TwoPartyProfile → EvaluativeIndependence.TwoPartyProfile → Prop),
        OpenKeptNonSealingObsGrow w →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b → ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
     ¬ (∀ (w : OpenOntologyWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        OpenKeptNonSealingObsGrow w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (w : OpenOntologyWitness)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        OpenKeptNonSealingObsGrow w →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) := by
  have hInh := openKeptNonSealingObsGrow_towerStep
  have hTow := openTowerKeptNoSummaryWithinB_holds 1
  have hRival := Becoming.dynamicsLaw_admits_rival hTow outside
  have hNotUnrTow := Becoming.dynamicsLaw_cannot_entail_unrestricted hTow p f
  have hNotUnrWit : ¬ (∀ (w : OpenOntologyWitness) (sig : Pos → Nat → F → Prop),
      OpenKeptNonSealingObsGrow w → Unrestricted sig) :=
    (EvaluativeIndependence.independent_of_dynamics
      (D := OpenOntologyWitness) (V := Pos → Nat → F → Prop) OpenKeptNonSealingObsGrow).cannot_entail
      (Target := Unrestricted) (v := fun _ _ _ => True) hInh
      (v₀ := fun _ _ _ => False) (fun u => u (p, 0, f))
  have hNotMyop := EvaluativeIndependence.nonWindowMyopic_not_entails
    (Pos := Pos) (F := F) hInh T N K
  have hNotBoth := (EvaluativeIndependence.bothSupported_preference_not_entails hInh).2
  have hNotRisk := EvaluativeIndependence.risk_attitude_not_entails_both hInh
  exact ⟨⟨hInh, hTow⟩, hRival, ⟨hNotUnrTow, hNotUnrWit⟩, hNotMyop,
    ⟨hNotBoth, hNotRisk.1, hNotRisk.2⟩⟩

/-! ## Part 8: Switchover Reserve Exact-Source Criterion & Uncovered Phantom-Inflation Wall (`0` authored axioms) -/

/-- Pure `0`-axiom proof of `(a - b) + b = a` when `b ≤ a` (avoiding Lean 4.30 `Init` `propext`). -/
theorem nat_sub_add_cancel_zeroAx : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a
  | a, 0, _ => Nat.add_zero (a - 0)
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h =>
    (congrArg (· + (b + 1)) (Nat.succ_sub_succ_eq_sub a b)).trans
      ((Nat.add_succ (a - b) b).trans
        (congrArg Nat.succ (nat_sub_add_cancel_zeroAx (Nat.le_of_succ_le_succ h))))

/-- Pure `0`-axiom proof of `a - b = 0` when `a ≤ b` (avoiding Lean 4.30 `Init` `propext`). -/
theorem nat_sub_eq_zero_of_le_zeroAx : ∀ {a b : Nat}, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h =>
    (Nat.succ_sub_succ_eq_sub a b).trans
      (nat_sub_eq_zero_of_le_zeroAx (Nat.le_of_succ_le_succ h))

/-- **Exact Pre-Switch Source Criterion (`switchoverSource_eq_original_iff_covered`, `0` axioms):**
Re-adding `switchDraw e₁ e₂ site` to `OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site`
recovers the original reserve `x site` if and only if the switchover draw is covered
(`switchDraw e₁ e₂ site ≤ x site`). -/
theorem switchoverSource_eq_original_iff_covered {Epoch Site : Type}
    (switchDraw : Epoch → Epoch → Site → Nat) (e₁ e₂ : Epoch) (x : Site → Nat) (site : Site) :
    OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site = x site ↔
      switchDraw e₁ e₂ site ≤ x site :=
  ⟨fun hEq => hEq ▸ Nat.le_add_left (switchDraw e₁ e₂ site) _,
   fun hLe => nat_sub_add_cancel_zeroAx hLe⟩

/-- **Covered Switchover Preserves Actual Source Pointwise (`coveredSwitchover_preserves_source_pointwise`, `0` axioms):**
When `∀ site, switchDraw e₁ e₂ site ≤ x site`, the source reserve vector carried by
`epochHandoff_to_admissibleHandoff` agrees pointwise with `x` at every site (without `funext`),
and its affordability guarantee directly yields `F.crit e₁ site0 + switchDraw e₁ e₂ site0 ≤ x site0`. -/
theorem coveredSwitchover_preserves_source_pointwise {Epoch Site Env : Type}
    (F : OpenEndedComposition.EpochFamily Epoch Site Env)
    (AllowUpgrade : Epoch → Epoch → Prop)
    (switchDraw : Epoch → Epoch → Site → Nat)
    (G_rises : ∀ site, RegimeMargin.Coupled.Indexed.Rises RegimeMargin.Drawn.whole (F.G site))
    {x : Site → Nat} {e₁ e₂ : Epoch} {p₁ : Σ m, F.S e₁ m} {p₂ : Σ m, F.S e₂ m}
    (site0 : Site)
    (gate : OpenEndedComposition.SwitchoverHandoffGate F AllowUpgrade switchDraw true x e₁ e₂ p₂)
    (hCov : ∀ site, switchDraw e₁ e₂ site ≤ x site) :
    (∀ site, OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site = x site) ∧
    F.crit e₁ site0 + switchDraw e₁ e₂ site0 ≤ x site0 :=
  let hHandoff := epochHandoff_to_admissibleHandoff F AllowUpgrade switchDraw G_rises (p₁ := p₁) site0 gate
  let hSite0 : OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site0 + switchDraw e₁ e₂ site0 = x site0 :=
    (switchoverSource_eq_original_iff_covered switchDraw e₁ e₂ x site0).mpr (hCov site0)
  ⟨fun site => (switchoverSource_eq_original_iff_covered switchDraw e₁ e₂ x site).mpr (hCov site),
   hSite0 ▸ hHandoff.afford_switch⟩

/-- **Uncovered Switchover Phantom-Inflation Wall (`uncoveredSwitchover_phantom_inflation`, `0` axioms):**
Whenever `x site < switchDraw e₁ e₂ site`, `Nat` subtraction truncates `switchoverReserve` to `0`,
so adding `switchDraw e₁ e₂ site` back inflates the reconstructed source to `switchDraw e₁ e₂ site`,
strictly exceeding the actual pre-switch reserve `x site`. -/
theorem uncoveredSwitchover_phantom_inflation {Epoch Site : Type}
    (switchDraw : Epoch → Epoch → Site → Nat) (e₁ e₂ : Epoch) (x : Site → Nat) (site : Site)
    (hShort : x site < switchDraw e₁ e₂ site) :
    OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site =
      switchDraw e₁ e₂ site ∧
    x site <
      OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site :=
  have hZero : OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site = 0 :=
    nat_sub_eq_zero_of_le_zeroAx (Nat.le_of_lt hShort)
  have hInfl : OpenEndedComposition.switchoverReserve switchDraw e₁ e₂ x site + switchDraw e₁ e₂ site =
      switchDraw e₁ e₂ site :=
    (congrArg (· + switchDraw e₁ e₂ site) hZero).trans (Nat.zero_add _)
  ⟨hInfl, hInfl.symm ▸ hShort⟩

/-- Concrete `Nat` witness of uncovered switchover phantom inflation (`x = 2 < 5 = switchDraw`):
`(2 - 5) + 5 = 5 > 2`. -/
theorem uncoveredSwitchover_phantom_inflation_witness :
    OpenEndedComposition.switchoverReserve (fun (_ _ _ : Unit) => 5) () () (fun _ => 2) () + 5 = 5 ∧
    2 < OpenEndedComposition.switchoverReserve (fun (_ _ _ : Unit) => 5) () () (fun _ => 2) () + 5 :=
  uncoveredSwitchover_phantom_inflation (fun (_ _ _ : Unit) => 5) () () (fun _ => 2) ()
    (Nat.le.step (Nat.le.step Nat.le.refl))

end OpenOntology
