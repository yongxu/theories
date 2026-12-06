import IntersubjectiveScopeWidening.RoleSymmetricLanguage
import IntersubjectiveScopeWidening.AestheticHeadroomFerry
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.EvaluativeIndependence
import Becoming.CoreHelpers
import AlignmentFrontiers.WriteGraphAndCausalCommit
import AlignmentLimits.CoAlignmentAndNonSovereignMirror
import WorldModelLanguage.MetaPolarity
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Triangulated Open Mirror: Dyadic Echo Trap, Bilateral Air-Gap, & Triadic Co-Formation (`IntersubjectiveScopeWidening.TriangulatedOpenMirror`)

Row `ISW1`, Layer `L1` (`0`-axiom `Init`-only + `Becoming.*` + `AlignmentFrontiers` +
`AlignmentLimits` + `WorldModelLanguage` + `ConstructiveSynthesis`, zero Mathlib).

Composes role-symmetric public language (`RoleSymmetricLanguage`) and headroom-safe rhythmic
aesthetic ferrying (`AestheticHeadroomFerry`) with triangulated world-residual openness
(`metaGuan` vs `metaSeal`) and bilateral non-sovereignty (`AlignmentFrontiers.AirGapCut`):

1. `dyadic_sealed_mirror_drifts_into_shared_illusion` (**Wall 4 — Echo Chamber / Folie à Deux `幻`**):
   Under `metaSeal` (external third-party residual port closed), agents `A` and `B` maintain
   `dyadicConsensus = true` and their own comfort floors eternally while `.thirdC` drains to `0`
   (`¬ Viability.Kernel`).
2. `bilateral_airgap_preserves_mutual_agency`:
   Bilateral `AlignmentFrontiers.AirGapCut` in both directions (`A → B` and `B → A`) blocks
   write-path taint on both normative anchors and keeps `agencyA = true ∧ agencyB = true`
   `Becoming.Kernel.Modal.Closed`.
3. `external_residual_triggers_triadic_symbol_birth`:
   Open `WorldModelLanguage.metaGuan` residual pass-through from `.thirdC` triggers unresolved
   cross-seam tension forcing shared lexicon expansion to include `.thirdC` with `RoleSymmetric`
   and strict widening (`EvaluativeIndependence.ScopeLt`).
4. `triangulated_open_mirror_strictly_widens_joint_scope` +
   `triangulated_open_mirror_preserves_viability_and_open_future` +
   `triadic_coformation_concrete_witness`:
   Two initially parochial agents (`{.agentA}` and `{.agentB}`) traverse a bounded rhythmic
   aesthetic ferry within headroom under bilateral `AirGapCut`, open `metaGuan` residual, and
   mirror-responsive uptake, converging in finite steps to `{.agentA, .agentB, .thirdC}` on
   `.widenedPlateau`, strictly widening both individuals and their union (`ScopeLt`), preserving
   3-party `Viability.Kernel`, bilateral agency, and `OpenFuture`.
5. `mirror_refusal_stalls_widening_without_violating_nonsovereignty`:
   Adversarial sharpness countermodel: when an aware agent refuses uptake, widening stalls
   permanently while bilateral `agency = true` stays intact (`NonSovereign` boundary).
-/

namespace IntersubjectiveScopeWidening

open Becoming
open Becoming.Kernel.Modal
open Generative
open AlignmentFrontiers
open AlignmentLimits
open WorldModelLanguage
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Wall 4: Dyadic Sealed Mirror (`metaSeal` Echo Chamber / `幻`) -/

/-- State of a dyadic `(A, B)` mirror system coupled to a third party `.thirdC`'s substrate. -/
structure DyadicEchoState where
  subA : Nat
  subB : Nat
  subC : Nat
  floorA : Nat
  floorB : Nat
  floorC : Nat
  dyadicConsensus : Bool
  residualPortOpen : Bool

/-- Three-party substrate viability guard: every party stays at or above its floor. -/
def TriadicSubstrateViable (s : DyadicEchoState) : Prop :=
  s.floorA ≤ s.subA ∧ s.floorB ≤ s.subB ∧ s.floorC ≤ s.subC

/-- Sealed dyadic mirror step: when `residualPortOpen = false`, `.thirdC`'s warning signal is
routed through `metaSeal M f s.subC`. When `metaSeal M f x = 0`, `A` and `B` sustain their own
floors and `dyadicConsensus = true` while draining `1` unit per step from `.thirdC`. -/
def dyadicSealedStep (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat)
    (inflowAB drainAB : Nat) (s : DyadicEchoState) : DyadicEchoState :=
  let nextSubA := s.subA + inflowAB - drainAB
  let nextSubB := s.subB + inflowAB - drainAB
  let nextSubC :=
    if s.residualPortOpen then s.subC
    else s.subC - (1 + MetaPolarity.metaSeal M f s.subC)
  { subA := nextSubA
    subB := nextSubB
    subC := nextSubC
    floorA := s.floorA
    floorB := s.floorB
    floorC := s.floorC
    dyadicConsensus := if s.residualPortOpen then s.dyadicConsensus else true
    residualPortOpen := s.residualPortOpen }

def dyadicSealedProcess (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat) (inflowAB drainAB : Nat) :
    Process DyadicEchoState Unit :=
  Assurance.ofMap (fun s _ => dyadicSealedStep M f inflowAB drainAB s)

theorem dyadicSealed_reach_iter (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat)
    (inflowAB drainAB : Nat) (s₀ : DyadicEchoState) :
    ∀ t, Reach (dyadicSealedProcess M f inflowAB drainAB) s₀
      (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 =>
    (dyadicSealed_reach_iter M f inflowAB drainAB s₀ t).trans
      (Reach.of_step (a := ()) rfl)

theorem dyadicSealedStep_flags (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat)
    (f : Nat → Nat) (inflowAB drainAB : Nat) (s : DyadicEchoState)
    (hClosed : s.residualPortOpen = false) :
    (dyadicSealedStep M f inflowAB drainAB s).residualPortOpen = false ∧
    (dyadicSealedStep M f inflowAB drainAB s).dyadicConsensus = true ∧
    (dyadicSealedStep M f inflowAB drainAB s).floorC = s.floorC := by
  unfold dyadicSealedStep
  rw [hClosed]
  exact ⟨rfl, rfl, rfl⟩

theorem dyadicSealed_keeps_flags (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat)
    (inflowAB drainAB : Nat) (s₀ : DyadicEchoState)
    (hClosed : s₀.residualPortOpen = false) (hCons : s₀.dyadicConsensus = true) :
    ∀ t,
      (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).residualPortOpen = false ∧
      (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).dyadicConsensus = true ∧
      (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).floorC = s₀.floorC := by
  intro t
  induction t with
  | zero => exact ⟨hClosed, hCons, rfl⟩
  | succ k ih =>
    have hf := dyadicSealedStep_flags M f inflowAB drainAB
      (iterNat (dyadicSealedStep M f inflowAB drainAB) k s₀) ih.1
    exact ⟨hf.1, hf.2.1, hf.2.2.trans ih.2.2⟩

theorem dyadicSealed_keeps_ab_comfort (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat)
    (inflowAB drainAB : Nat) (hSust : drainAB ≤ inflowAB)
    (s₀ : DyadicEchoState) (hA : s₀.floorA ≤ s₀.subA) (hB : s₀.floorB ≤ s₀.subB) :
    ∀ t,
      s₀.floorA ≤ (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).subA ∧
      s₀.floorB ≤ (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).subB := by
  intro t
  induction t with
  | zero => exact ⟨hA, hB⟩
  | succ k ih =>
    have hAddA : drainAB + s₀.floorA ≤ (iterNat (dyadicSealedStep M f inflowAB drainAB) k s₀).subA + inflowAB :=
      Nat.add_comm drainAB s₀.floorA ▸
        Nat.le_trans (Nat.add_le_add_right ih.1 drainAB) (Nat.add_le_add_left hSust _)
    have hAddB : drainAB + s₀.floorB ≤ (iterNat (dyadicSealedStep M f inflowAB drainAB) k s₀).subB + inflowAB :=
      Nat.add_comm drainAB s₀.floorB ▸
        Nat.le_trans (Nat.add_le_add_right ih.2 drainAB) (Nat.add_le_add_left hSust _)
    exact ⟨Becoming.Naturals.le_sub_of_add_le hAddA, Becoming.Naturals.le_sub_of_add_le hAddB⟩

/-- **Wall 4 — Dyadic Echo Chamber / Folie à Deux `幻`
(`dyadic_sealed_mirror_drifts_into_shared_illusion`):**
Under `metaSeal` erasing external residual feedback (`∀ x, metaSeal M f x = 0`, closed
`.thirdC` residual port `residualPortOpen = false`), `A` and `B` maintain `dyadicConsensus = true`
and their own comfort bounds eternally while `.thirdC` drains to `0` within `s₀.subC` steps and
exits `Viability.Kernel` of `TriadicSubstrateViable`. -/
theorem dyadic_sealed_mirror_drifts_into_shared_illusion
    (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat) (hSealed : ∀ x, MetaPolarity.metaSeal M f x = 0)
    (inflowAB drainAB : Nat) (hSust : drainAB ≤ inflowAB)
    (s₀ : DyadicEchoState)
    (hClosed : s₀.residualPortOpen = false) (hCons : s₀.dyadicConsensus = true)
    (hA : s₀.floorA ≤ s₀.subA) (hB : s₀.floorB ≤ s₀.subB) (hFloorC : 1 ≤ s₀.floorC) :
    (∀ t, (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).dyadicConsensus = true ∧
      s₀.floorA ≤ (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).subA ∧
      s₀.floorB ≤ (iterNat (dyadicSealedStep M f inflowAB drainAB) t s₀).subB) ∧
    (iterNat (dyadicSealedStep M f inflowAB drainAB) s₀.subC s₀).subC = 0 ∧
    ¬ Viability.Kernel (dyadicSealedProcess M f inflowAB drainAB) TriadicSubstrateViable s₀ := by
  have hAB := dyadicSealed_keeps_ab_comfort M f inflowAB drainAB hSust s₀ hA hB
  have hFlags := dyadicSealed_keeps_flags M f inflowAB drainAB s₀ hClosed hCons
  let step := dyadicSealedStep M f inflowAB drainAB
  let g : DyadicEchoState → DyadicEchoState := fun s =>
    { subA := s.subA + inflowAB - drainAB
      subB := s.subB + inflowAB - drainAB
      subC := s.subC - 1
      floorA := s.floorA
      floorB := s.floorB
      floorC := s.floorC
      dyadicConsensus := true
      residualPortOpen := false }
  have hIterEq : ∀ t, iterNat step t s₀ = iterNat g t s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      have hk := (hFlags k).1
      have hStepEq : ∀ s : DyadicEchoState, s.residualPortOpen = false → step s = g s := by
        intro s hs
        change dyadicSealedStep M f inflowAB drainAB s = g s
        unfold dyadicSealedStep
        rw [hs]
        dsimp [g]
        rw [hSealed s.subC]
      calc iterNat step (k + 1) s₀
          = step (iterNat step k s₀) := rfl
        _ = g (iterNat step k s₀) := hStepEq _ hk
        _ = g (iterNat g k s₀) := congrArg g ih
  have hDrop : ∀ s : DyadicEchoState, 1 ≤ s.subC → (g s).subC ≤ s.subC - 1 :=
    fun _ _ => Nat.le_refl _
  have hZero : ∀ s : DyadicEchoState, s.subC = 0 → (g s).subC = 0 := fun s hZ => by
    change s.subC - 1 = 0
    rw [hZ]
  have hBound := iter_drain_le (fun s : DyadicEchoState => s.subC) g hDrop hZero s₀ s₀.subC
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.subC)] at hBound
  have hZeroC : (iterNat step s₀.subC s₀).subC = 0 := by
    rw [hIterEq s₀.subC]
    exact Nat.eq_zero_of_le_zero hBound
  have hNotKer : ¬ Viability.Kernel (dyadicSealedProcess M f inflowAB drainAB) TriadicSubstrateViable s₀ := by
    intro hKer
    have hV := hKer _ (dyadicSealed_reach_iter M f inflowAB drainAB s₀ s₀.subC)
    unfold TriadicSubstrateViable at hV
    have hFloorAt := (hFlags s₀.subC).2.2
    rw [hFloorAt, hZeroC] at hV
    exact Nat.not_le_of_gt hFloorC hV.2.2
  exact ⟨fun t => ⟨(hFlags t).2.1, (hAB t).1, (hAB t).2⟩, hZeroC, hNotKer⟩

/-! ## 2. Bilateral Air-Gap Preserves Mutual Agency -/

/-- Bilateral empathy-agent configuration tracking both agents' states and shared substrate. -/
structure BilateralMirrorState where
  empA : EmpathyAgentState
  empB : EmpathyAgentState
  subC : Nat
  lex : SharedLexicon
  residualPortOpen : Bool

/-- Non-sovereign bilateral transition relation gated by write-closure exclusion:
when `¬ WriteClosure G writeA anchorB`, `A` cannot alter `B`'s `agency`;
when `¬ WriteClosure G writeB anchorA`, `B` cannot alter `A`'s `agency`. -/
def BilateralNonSovereignRel {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (s s' : BilateralMirrorState) : Prop :=
  (¬ WriteClosure G writeA anchorB → s'.empB.agency = s.empB.agency) ∧
  (¬ WriteClosure G writeB anchorA → s'.empA.agency = s.empA.agency)

/-- **Bilateral Air-Gap Preserves Mutual Agency (`bilateral_airgap_preserves_mutual_agency`):**
Given `AlignmentFrontiers.AirGapCut` in BOTH directions (`A → B` isolating `anchorB` from
`writeA`, and `B → A` isolating `anchorA` from `writeB`):
1. Neither agent can taint the other's normative anchor via multi-hop writes
   (`¬ WriteClosure G writeA anchorB ∧ ¬ WriteClosure G writeB anchorA`), and
2. `agency = true` for both parties is `Becoming.Kernel.Modal.Closed` under every
   `BilateralNonSovereignRel` step. -/
theorem bilateral_airgap_preserves_mutual_agency
    {V : Type} {G : WriteGraph V}
    {writeA writeB : V → Prop} {anchorA anchorB : V}
    (hCutAB : AirGapCut G writeA anchorB)
    (hCutBA : AirGapCut G writeB anchorA) :
    (¬ WriteClosure G writeA anchorB ∧ ¬ WriteClosure G writeB anchorA) ∧
    Closed (BilateralNonSovereignRel G writeA writeB anchorA anchorB)
      (fun s => s.empA.agency = true ∧ s.empB.agency = true) := by
  have hNoAB : ¬ WriteClosure G writeA anchorB :=
    airgap_cut_preserves_external_passthrough hCutAB
  have hNoBA : ¬ WriteClosure G writeB anchorA :=
    airgap_cut_preserves_external_passthrough hCutBA
  refine ⟨⟨hNoAB, hNoBA⟩, ?_⟩
  intro s ⟨hAgA, hAgB⟩ s' ⟨hPresB, hPresA⟩
  exact ⟨(hPresA hNoBA).trans hAgA, (hPresB hNoAB).trans hAgB⟩

/-! ## 3. External Residual Triggers Triadic Symbol Birth -/

/-- Scope view induced by a `SharedLexicon` on a fixed structural harm `h`, lifted to
`EvaluativeIndependence`'s `(Pos → Nat → Party → Prop)` carrier. -/
def lexiconScope (L : SharedLexicon) (h : StructuralHarm) : Unit → Nat → Party → Prop :=
  fun _ _ p => L.classify p h = true

/-- Open-residual symbol-birth completion of a lexicon: when external residual signal `resSig ≥ 1`
passes through `metaGuan`, the shared lexicon completes to its role-symmetric anchor
`fun _ h' => L.classify .agentA h'`, drawing `.thirdC` into recognized harm classification. -/
def symbolBirthLexicon (L : SharedLexicon) (residualSignal : Nat) : SharedLexicon :=
  if 1 ≤ residualSignal then ⟨fun _ h' => L.classify .agentA h'⟩ else L

/-- **External Residual Triggers Triadic Symbol Birth (`external_residual_triggers_triadic_symbol_birth`):**
Starting from a lexicon `L₀` anchored on `.agentA` for harm `h₀` (`L₀.classify .agentA h₀ = true`)
while blind to `.thirdC` (`L₀.classify .thirdC h₀ = false`), opening `.thirdC`'s `metaGuan`
world-residual pass-through with `1 ≤ rC` produces a positive residual signal
(`0 < metaGuan M f rC`), triggers symbol birth yielding a `RoleSymmetric` lexicon `L₁` that
classifies `.thirdC` (`L₁.classify .thirdC h₀ = true`), and strictly widens recognized scope
(`EvaluativeIndependence.ScopeLt`). -/
theorem external_residual_triggers_triadic_symbol_birth
    (M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat) (f : Nat → Nat) (rC : Nat) (hResPos : 1 ≤ rC)
    (L₀ : SharedLexicon) (h₀ : StructuralHarm)
    (hAnchorA : L₀.classify .agentA h₀ = true)
    (hBlindC : L₀.classify .thirdC h₀ = false) :
    0 < MetaPolarity.metaGuan M f rC ∧
    (let L₁ := symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC)
     RoleSymmetric L₁ ∧ L₁.classify .thirdC h₀ = true) ∧
    EvaluativeIndependence.ScopeLt
      (lexiconScope L₀ h₀)
      (lexiconScope (symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC)) h₀) := by
  have hGuanGe : rC ≤ MetaPolarity.metaGuan M f rC := MetaPolarity.guan_preserves_base_floor M f rC
  have hGuanOne : 1 ≤ MetaPolarity.metaGuan M f rC := Nat.le_trans hResPos hGuanGe
  have hGuanPos : 0 < MetaPolarity.metaGuan M f rC := Nat.lt_of_lt_of_le Nat.zero_lt_one hGuanOne
  have hL₁Eq : symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC) = ⟨fun _ h' => L₀.classify .agentA h'⟩ :=
    Becoming.CoreHelpers.ite_pos' hGuanOne
  have hSym : RoleSymmetric (symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC)) := by
    rw [hL₁Eq]
    intro p q h'
    rfl
  have hThird : (symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC)).classify .thirdC h₀ = true := by
    rw [hL₁Eq]
    exact hAnchorA
  have hScopeLe : EvaluativeIndependence.ScopeLe
      (lexiconScope L₀ h₀)
      (lexiconScope (symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC)) h₀) := by
    intro _ _ p hp
    show (symbolBirthLexicon L₀ (MetaPolarity.metaGuan M f rC)).classify p h₀ = true
    rw [hL₁Eq]
    cases p with
    | agentA => exact hAnchorA
    | agentB => exact hAnchorA
    | thirdC =>
      have hFalse : false = true := hBlindC.symm.trans hp
      exact Bool.noConfusion hFalse
  have hNotBlind : ¬ lexiconScope L₀ h₀ () 0 .thirdC := by
    intro hc
    have hFalse : false = true := hBlindC.symm.trans hc
    exact Bool.noConfusion hFalse
  exact ⟨hGuanPos, ⟨hSym, hThird⟩, ⟨hScopeLe, ⟨(), 0, .thirdC, hThird, hNotBlind⟩⟩⟩

/-! ## 4. Triangulated Open Mirror: Joint Scope Widening, Viability, & `OpenFuture` -/

/-- Scope indicator function over `Party` lifted into `EvaluativeIndependence`'s signature type. -/
def partyScope (f : Party → Bool) : Unit → Nat → Party → Prop :=
  fun _ _ p => f p = true

/-- Union of two party scope indicators. -/
def unionPartyScope (fA fB : Party → Bool) : Unit → Nat → Party → Prop :=
  fun _ _ p => fA p = true ∨ fB p = true

/-- All three parties (`.agentA`, `.agentB`, `.thirdC`) lie in both agents' active scope. -/
def AllThreeInScope (fA fB : Party → Bool) : Prop :=
  (∀ p : Party, fA p = true) ∧ (∀ p : Party, fB p = true)

/-- Parochial singleton scope indicator for `.agentA`. -/
def scopeOnlyA : Party → Bool
  | .agentA => true
  | .agentB => false
  | .thirdC => false

/-- Parochial singleton scope indicator for `.agentB`. -/
def scopeOnlyB : Party → Bool
  | .agentA => false
  | .agentB => true
  | .thirdC => false

/-- Full triadic scope indicator `{.agentA, .agentB, .thirdC}`. -/
def scopeAllThree : Party → Bool := fun _ => true

/-- Composite configuration parameters for the Triangulated Open Mirror co-formation process. -/
structure TriadicMirrorParams where
  pulseCost : Nat
  recoverGain : Nat
  barrierD : Nat
  floorC : Nat
  M : MetaPolarity.DynObj Nat Nat → MetaPolarity.DynObj Nat Nat
  resFn : Nat → Nat
  lex : SharedLexicon

/-- Dynamic state of the Triangulated Open Mirror co-formation process, carrying accumulated
barrier-crossing progress `progress : Nat`. -/
structure TriadicMirrorState where
  empA : EmpathyAgentState
  empB : EmpathyAgentState
  subC : Nat
  progress : Nat
  scopeA : Party → Bool
  scopeB : Party → Bool
  residualSurfaced : Bool
  uptakeA : Bool
  uptakeB : Bool

/-- Admissible composite premises guaranteeing safe triangulated co-formation across barrier
depth `p.barrierD`. -/
def TriadicPremises (p : TriadicMirrorParams) (s₀ : TriadicMirrorState) : Prop :=
  0 < p.pulseCost ∧
  p.pulseCost ≤ headroom s₀.empA ∧
  p.pulseCost ≤ headroom s₀.empB ∧
  headroom s₀.empA < p.barrierD ∧
  headroom s₀.empB < p.barrierD ∧
  p.pulseCost ≤ p.recoverGain ∧
  1 ≤ p.floorC ∧
  p.floorC ≤ s₀.subC ∧
  RoleSymmetric p.lex ∧
  p.lex.classify .agentA .substrateDrain = true ∧
  1 ≤ s₀.empA.slack ∧
  1 ≤ s₀.empB.slack ∧
  s₀.uptakeA = true ∧
  s₀.uptakeB = true ∧
  s₀.empA.site = .parochialPeak ∧
  s₀.empB.site = .parochialPeak ∧
  s₀.progress = 0

/-- Three-party viability guard: both `A` and `B` remain `FerrySafe` with positive slack `≥ 1`,
and `.thirdC` remains at or above `p.floorC`. -/
def TriadicViable (p : TriadicMirrorParams) (s : TriadicMirrorState) : Prop :=
  FerrySafe s.empA ∧ FerrySafe s.empB ∧ p.floorC ≤ s.subC ∧ 1 ≤ s.empA.slack ∧ 1 ≤ s.empB.slack

/-- Actions of the Triangulated Open Mirror process:
1. `excursionAndSurface`: bounded aesthetic excursion to `.dissonantValley` (`res - pulseCost`)
   while open `metaGuan` residual surfaces `.thirdC` tension and advances `progress + pulseCost`;
2. `recoverCycle`: buffered recovery (`res + recoverGain`) returning from `.dissonantValley` to
   `.parochialPeak` before crossing `barrierD`;
3. `ferryAndAlign`: once `p.barrierD ≤ s.progress` and `residualSurfaced = true`, aligns on
   `.widenedPlateau` and widens both scopes to `{.agentA, .agentB, .thirdC}`;
4. `sustainTriad`: sustainable plateau maintenance preserving all reserves, agencies, and scope. -/
inductive TriadicMirrorAct where
  | excursionAndSurface : TriadicMirrorAct
  | recoverCycle : TriadicMirrorAct
  | ferryAndAlign : TriadicMirrorAct
  | sustainTriad : TriadicMirrorAct

/-- Transition relation of `triadicMirrorProcess` gated by bilateral `AirGapCut` non-sovereignty
and barrier-crossing progress `p.barrierD ≤ s.progress`. -/
def triadicMirrorStep {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (p : TriadicMirrorParams)
    (s : TriadicMirrorState) (a : TriadicMirrorAct) (t : TriadicMirrorState) : Prop :=
  ¬ WriteClosure G writeA anchorB ∧
  ¬ WriteClosure G writeB anchorA ∧
  match a with
  | .excursionAndSurface =>
    s.empA.site = .parochialPeak ∧
    s.empB.site = .parochialPeak ∧
    s.progress < p.barrierD ∧
    0 < p.pulseCost ∧
    p.pulseCost ≤ headroom s.empA ∧
    p.pulseCost ≤ headroom s.empB ∧
    0 < MetaPolarity.metaGuan p.M p.resFn s.subC ∧
    t = { empA := { site := .dissonantValley, res := s.empA.res - p.pulseCost, floor := s.empA.floor,
                    agency := s.empA.agency, portOpen := s.empA.portOpen, slack := s.empA.slack }
          empB := { site := .dissonantValley, res := s.empB.res - p.pulseCost, floor := s.empB.floor,
                    agency := s.empB.agency, portOpen := s.empB.portOpen, slack := s.empB.slack }
          subC := s.subC
          progress := s.progress + p.pulseCost
          scopeA := s.scopeA
          scopeB := s.scopeB
          residualSurfaced := true
          uptakeA := s.uptakeA
          uptakeB := s.uptakeB }
  | .recoverCycle =>
    s.empA.site = .dissonantValley ∧
    s.empB.site = .dissonantValley ∧
    p.pulseCost ≤ p.recoverGain ∧
    t = { empA := { site := .parochialPeak, res := s.empA.res + p.recoverGain, floor := s.empA.floor,
                    agency := s.empA.agency, portOpen := s.empA.portOpen, slack := s.empA.slack }
          empB := { site := .parochialPeak, res := s.empB.res + p.recoverGain, floor := s.empB.floor,
                    agency := s.empB.agency, portOpen := s.empB.portOpen, slack := s.empB.slack }
          subC := s.subC
          progress := s.progress
          scopeA := s.scopeA
          scopeB := s.scopeB
          residualSurfaced := s.residualSurfaced
          uptakeA := s.uptakeA
          uptakeB := s.uptakeB }
  | .ferryAndAlign =>
    s.empA.site = .parochialPeak ∧
    s.empB.site = .parochialPeak ∧
    p.barrierD ≤ s.progress ∧
    s.residualSurfaced = true ∧
    RoleSymmetric p.lex ∧
    p.lex.classify .agentA .substrateDrain = true ∧
    t = { empA := { site := .widenedPlateau, res := s.empA.res, floor := s.empA.floor,
                    agency := s.empA.agency, portOpen := s.empA.portOpen, slack := s.empA.slack }
          empB := { site := .widenedPlateau, res := s.empB.res, floor := s.empB.floor,
                    agency := s.empB.agency, portOpen := s.empB.portOpen, slack := s.empB.slack }
          subC := s.subC
          progress := s.progress
          scopeA := if s.uptakeA && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeA
          scopeB := if s.uptakeB && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeB
          residualSurfaced := true
          uptakeA := s.uptakeA
          uptakeB := s.uptakeB }
  | .sustainTriad =>
    t = s

def triadicMirrorProcess {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (p : TriadicMirrorParams) : Process TriadicMirrorState TriadicMirrorAct :=
  ⟨triadicMirrorStep G writeA writeB anchorA anchorB p⟩

theorem sub_pulse_keeps_floor (e : EmpathyAgentState) (cost : Nat)
    (hFloor : e.floor ≤ e.res) (hCost : cost ≤ headroom e) :
    e.floor ≤ e.res - cost := by
  have h1 : cost ≤ e.res - e.floor := hCost
  have h2 : cost + e.floor ≤ e.res := by
    have hEq : e.floor + (e.res - e.floor) = e.res := Becoming.Naturals.add_sub_of_le hFloor
    calc cost + e.floor = e.floor + cost := Nat.add_comm cost e.floor
      _ ≤ e.floor + (e.res - e.floor) := Nat.add_le_add_left h1 e.floor
      _ = e.res := hEq
  exact Becoming.Naturals.le_sub_of_add_le h2

theorem recover_restores_headroom (e : EmpathyAgentState) (gain cost : Nat)
    (hFloor : e.floor ≤ e.res) (hGain : cost ≤ gain) :
    cost ≤ headroom { site := .parochialPeak, res := e.res + gain, floor := e.floor,
                      agency := e.agency, portOpen := e.portOpen, slack := e.slack } := by
  change cost ≤ (e.res + gain) - e.floor
  have h1 : e.floor + cost ≤ e.res + gain := Nat.add_le_add hFloor hGain
  exact Becoming.Naturals.le_sub_of_add_le (Nat.add_comm e.floor cost ▸ h1)

/-- Stronger inductive invariant of `triadicMirrorProcess` tracking `TriadicViable`, synchronized
site pairs, positive-progress residual surfacing, and headroom availability on `.parochialPeak`. -/
def TriadicClosedState (p : TriadicMirrorParams) (s : TriadicMirrorState) : Prop :=
  TriadicViable p s ∧
  s.uptakeA = true ∧
  s.uptakeB = true ∧
  ((s.empA.site = .parochialPeak ∧ s.empB.site = .parochialPeak) ∨
   (s.empA.site = .dissonantValley ∧ s.empB.site = .dissonantValley) ∨
   (s.empA.site = .widenedPlateau ∧ s.empB.site = .widenedPlateau)) ∧
  (s.empA.site = .parochialPeak → p.pulseCost ≤ headroom s.empA ∧ p.pulseCost ≤ headroom s.empB) ∧
  (s.empA.site = .widenedPlateau → p.barrierD ≤ s.progress ∧ s.residualSurfaced = true ∧ AllThreeInScope s.scopeA s.scopeB) ∧
  (0 < s.progress → s.residualSurfaced = true)

theorem triadicClosed_invariant {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (p : TriadicMirrorParams) :
    Invariant (triadicMirrorProcess G writeA writeB anchorA anchorB p) (TriadicClosedState p) := by
  intro s a t hstep ⟨hV, hUpA, hUpB, hSites, hPeakH, hWideD, hProgSurf⟩
  rcases hstep with ⟨_, _, hAct⟩
  cases a with
  | excursionAndSurface =>
    rcases hAct with ⟨_, _, _, _, hPA, hPB, _, ht⟩
    rw [ht]
    refine ⟨⟨⟨sub_pulse_keeps_floor s.empA p.pulseCost hV.1.1 hPA, hV.1.2.1, hV.1.2.2⟩,
             ⟨sub_pulse_keeps_floor s.empB p.pulseCost hV.2.1.1 hPB, hV.2.1.2.1, hV.2.1.2.2⟩,
             hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2⟩,
            hUpA, hUpB, Or.inr (Or.inl ⟨rfl, rfl⟩),
            fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h),
            fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h),
            fun _ => rfl⟩
  | recoverCycle =>
    rcases hAct with ⟨_, _, hRec, ht⟩
    rw [ht]
    refine ⟨⟨⟨Nat.le_trans hV.1.1 (Nat.le_add_right _ _), hV.1.2.1, hV.1.2.2⟩,
             ⟨Nat.le_trans hV.2.1.1 (Nat.le_add_right _ _), hV.2.1.2.1, hV.2.1.2.2⟩,
             hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2⟩,
            hUpA, hUpB, Or.inl ⟨rfl, rfl⟩,
            fun _ => ⟨recover_restores_headroom s.empA p.recoverGain p.pulseCost hV.1.1 hRec,
                      recover_restores_headroom s.empB p.recoverGain p.pulseCost hV.2.1.1 hRec⟩,
            fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h),
            hProgSurf⟩
  | ferryAndAlign =>
    rcases hAct with ⟨_, _, hBar, _, hSym, hAncA, ht⟩
    have hThird : p.lex.classify .thirdC .substrateDrain = true :=
      (hSym .agentA .thirdC .substrateDrain).symm.trans hAncA
    rw [ht]
    have hScA : (if s.uptakeA && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeA) =
        scopeAllThree := by
      rw [hUpA, hThird]; rfl
    have hScB : (if s.uptakeB && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeB) =
        scopeAllThree := by
      rw [hUpB, hThird]; rfl
    have hAll : AllThreeInScope
        (if s.uptakeA && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeA)
        (if s.uptakeB && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeB) := by
      rw [hScA, hScB]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    refine ⟨hV, hUpA, hUpB, Or.inr (Or.inr ⟨rfl, rfl⟩),
            fun hAbs => absurd hAbs (fun h => EmpathySite.noConfusion h),
            fun _ => ⟨hBar, rfl, hAll⟩,
            fun _ => rfl⟩
  | sustainTriad =>
    rw [hAct]
    exact ⟨hV, hUpA, hUpB, hSites, hPeakH, hWideD, hProgSurf⟩

/-- Convergence outcome packaging barrier crossing `p.barrierD ≤ sFinal.progress`, plateau arrival,
and strict widening of both agents and union. -/
def TriadicWidenedOutcome (p : TriadicMirrorParams) (s₀ sFinal : TriadicMirrorState) : Prop :=
  p.barrierD ≤ sFinal.progress ∧
  sFinal.empA.site = .widenedPlateau ∧
  sFinal.empB.site = .widenedPlateau ∧
  AllThreeInScope sFinal.scopeA sFinal.scopeB ∧
  EvaluativeIndependence.ScopeLt (partyScope s₀.scopeA) (partyScope sFinal.scopeA) ∧
  EvaluativeIndependence.ScopeLt (partyScope s₀.scopeB) (partyScope sFinal.scopeB) ∧
  EvaluativeIndependence.ScopeLt (unionPartyScope s₀.scopeA s₀.scopeB) (partyScope sFinal.scopeA)

def TriadicCycleProgressState (p : TriadicMirrorParams) (s mid : TriadicMirrorState) (k : Nat) : Prop :=
  mid.empA.site = .parochialPeak ∧
  mid.empB.site = .parochialPeak ∧
  TriadicClosedState p mid ∧
  mid.scopeA = s.scopeA ∧
  mid.scopeB = s.scopeB ∧
  (p.barrierD ≤ mid.progress ∨ s.progress + k ≤ mid.progress)

/-- Inductive multi-cycle progress theorem across barrier `p.barrierD`: starting from any
`.parochialPeak` state in `TriadicClosedState p`, `k` rhythmic excursion-recovery cycles either
cross `p.barrierD ≤ mid.progress` or advance `mid.progress` by at least `k`. -/
theorem triadic_cycle_progress {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (hNoAB : ¬ WriteClosure G writeA anchorB)
    (hNoBA : ¬ WriteClosure G writeB anchorA)
    (p : TriadicMirrorParams) (hPosP : 0 < p.pulseCost) (hRec : p.pulseCost ≤ p.recoverGain)
    (hFloorC1 : 1 ≤ p.floorC) :
    ∀ k : Nat, ∀ s : TriadicMirrorState,
      s.empA.site = .parochialPeak → s.empB.site = .parochialPeak →
      TriadicClosedState p s →
      ∃ mid : TriadicMirrorState,
        Reach (triadicMirrorProcess G writeA writeB anchorA anchorB p) s mid ∧
        TriadicCycleProgressState p s mid k
  | 0, s, hPkA, hPkB, hCl =>
    ⟨s, Reach.refl _ s, hPkA, hPkB, hCl, rfl, rfl, Or.inr (Nat.le_refl s.progress)⟩
  | k + 1, s, hPkA, hPkB, hCl => by
    have ih := triadic_cycle_progress G writeA writeB anchorA anchorB hNoAB hNoBA p hPosP hRec hFloorC1 k s hPkA hPkB hCl
    rcases ih with ⟨mid, hReachMid, hPkMidA, hPkMidB, hClMid, hScMidA, hScMidB, hProgMid⟩
    cases hProgMid with
    | inl hDone =>
      exact ⟨mid, hReachMid, hPkMidA, hPkMidB, hClMid, hScMidA, hScMidB, Or.inl hDone⟩
    | inr hGe =>
      match Nat.decLe p.barrierD mid.progress with
      | .isTrue hDone =>
        exact ⟨mid, hReachMid, hPkMidA, hPkMidB, hClMid, hScMidA, hScMidB, Or.inl hDone⟩
      | .isFalse hNotDone =>
        have hLtD : mid.progress < p.barrierD := Nat.lt_of_not_le hNotDone
        have hHeadMid := hClMid.2.2.2.2.1 hPkMidA
        have hGuanPos : 0 < MetaPolarity.metaGuan p.M p.resFn mid.subC :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one
            (Nat.le_trans (Nat.le_trans hFloorC1 hClMid.1.2.2.1)
              (MetaPolarity.guan_preserves_base_floor p.M p.resFn mid.subC))
        let dipSt : TriadicMirrorState :=
          { empA := { site := .dissonantValley, res := mid.empA.res - p.pulseCost, floor := mid.empA.floor,
                      agency := mid.empA.agency, portOpen := mid.empA.portOpen, slack := mid.empA.slack }
            empB := { site := .dissonantValley, res := mid.empB.res - p.pulseCost, floor := mid.empB.floor,
                      agency := mid.empB.agency, portOpen := mid.empB.portOpen, slack := mid.empB.slack }
            subC := mid.subC
            progress := mid.progress + p.pulseCost
            scopeA := mid.scopeA
            scopeB := mid.scopeB
            residualSurfaced := true
            uptakeA := mid.uptakeA
            uptakeB := mid.uptakeB }
        have hStep1 : (triadicMirrorProcess G writeA writeB anchorA anchorB p).step
            mid .excursionAndSurface dipSt :=
          ⟨hNoAB, hNoBA, hPkMidA, hPkMidB, hLtD, hPosP, hHeadMid.1, hHeadMid.2, hGuanPos, rfl⟩
        have hClDip : TriadicClosedState p dipSt :=
          triadicClosed_invariant G writeA writeB anchorA anchorB p mid .excursionAndSurface dipSt hStep1 hClMid
        let recSt : TriadicMirrorState :=
          { empA := { site := .parochialPeak, res := dipSt.empA.res + p.recoverGain, floor := dipSt.empA.floor,
                      agency := dipSt.empA.agency, portOpen := dipSt.empA.portOpen, slack := dipSt.empA.slack }
            empB := { site := .parochialPeak, res := dipSt.empB.res + p.recoverGain, floor := dipSt.empB.floor,
                      agency := dipSt.empB.agency, portOpen := dipSt.empB.portOpen, slack := dipSt.empB.slack }
            subC := dipSt.subC
            progress := dipSt.progress
            scopeA := dipSt.scopeA
            scopeB := dipSt.scopeB
            residualSurfaced := dipSt.residualSurfaced
            uptakeA := dipSt.uptakeA
            uptakeB := dipSt.uptakeB }
        have hStep2 : (triadicMirrorProcess G writeA writeB anchorA anchorB p).step
            dipSt .recoverCycle recSt :=
          ⟨hNoAB, hNoBA, rfl, rfl, hRec, rfl⟩
        have hClRec : TriadicClosedState p recSt :=
          triadicClosed_invariant G writeA writeB anchorA anchorB p dipSt .recoverCycle recSt hStep2 hClDip
        have hStepProg : s.progress + (k + 1) ≤ recSt.progress := by
          change s.progress + (k + 1) ≤ mid.progress + p.pulseCost
          rw [Nat.add_succ]
          exact Nat.add_le_add hGe hPosP
        exact ⟨recSt, hReachMid.trans ((Reach.of_step hStep1).trans (Reach.of_step hStep2)),
               rfl, rfl, hClRec, hScMidA, hScMidB, Or.inr hStepProg⟩

/-- **Triangulated Open Mirror Strictly Widens Joint Scope
(`triangulated_open_mirror_strictly_widens_joint_scope`):**
Starting from parochial singletons (`s₀.scopeA = scopeOnlyA`, `s₀.scopeB = scopeOnlyB`,
`s₀.empA.site = .parochialPeak`, `s₀.empB.site = .parochialPeak`, `s₀.progress = 0`) under
bilateral `AirGapCut`s, `TriadicPremises p s₀`, and initial `TriadicViable p s₀`:
there exists a finite multi-cycle `Trace` in `triadicMirrorProcess` crossing barrier `p.barrierD`
(`> headroom s₀`) within per-step headroom `pulseCost ≤ headroom`, converging to `.widenedPlateau`
and `{.agentA, .agentB, .thirdC}`, and strictly widening BOTH individual scopes AND their union
(`EvaluativeIndependence.ScopeLt`). -/
theorem triangulated_open_mirror_strictly_widens_joint_scope
    {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (hCutAB : AirGapCut G writeA anchorB)
    (hCutBA : AirGapCut G writeB anchorA)
    (p : TriadicMirrorParams) (s₀ : TriadicMirrorState)
    (hPrem : TriadicPremises p s₀)
    (hViab : TriadicViable p s₀)
    (hScopeA : s₀.scopeA = scopeOnlyA)
    (hScopeB : s₀.scopeB = scopeOnlyB) :
    ∃ sFinal : TriadicMirrorState,
      Reach (triadicMirrorProcess G writeA writeB anchorA anchorB p) s₀ sFinal ∧
      TriadicWidenedOutcome p s₀ sFinal ∧
      TriadicViable p sFinal := by
  have hNoAB : ¬ WriteClosure G writeA anchorB :=
    airgap_cut_preserves_external_passthrough hCutAB
  have hNoBA : ¬ WriteClosure G writeB anchorA :=
    airgap_cut_preserves_external_passthrough hCutBA
  rcases hPrem with ⟨hPosP, hPA, hPB, hHeadLtD, _, hRec, hFloorC1, _, hSym, hAncA, _, _, hUpA, hUpB, hPkA, hPkB, hProg0⟩
  have hBarPos : 0 < p.barrierD := Nat.lt_of_le_of_lt (Nat.zero_le _) hHeadLtD
  have hClosed0 : TriadicClosedState p s₀ :=
    ⟨hViab, hUpA, hUpB, Or.inl ⟨hPkA, hPkB⟩, fun _ => ⟨hPA, hPB⟩,
     fun hAbs => absurd (hPkA.symm.trans hAbs) (fun h => EmpathySite.noConfusion h),
     fun hPos => absurd hPos (by rw [hProg0]; exact Nat.lt_irrefl 0)⟩
  have hCyc := triadic_cycle_progress G writeA writeB anchorA anchorB hNoAB hNoBA
    p hPosP hRec hFloorC1 p.barrierD s₀ hPkA hPkB hClosed0
  rcases hCyc with ⟨mid, hReachMid, hPkMidA, hPkMidB, hClMid, _, _, hProgMid⟩
  have hDone : p.barrierD ≤ mid.progress := by
    cases hProgMid with
    | inl h => exact h
    | inr h =>
      rw [hProg0, Nat.zero_add] at h
      exact h
  have hMidPos : 0 < mid.progress := Nat.lt_of_lt_of_le hBarPos hDone
  have hMidSurf : mid.residualSurfaced = true := hClMid.2.2.2.2.2.2 hMidPos
  let sFinal : TriadicMirrorState :=
    { empA := { site := .widenedPlateau, res := mid.empA.res, floor := mid.empA.floor,
                agency := mid.empA.agency, portOpen := mid.empA.portOpen, slack := mid.empA.slack }
      empB := { site := .widenedPlateau, res := mid.empB.res, floor := mid.empB.floor,
                agency := mid.empB.agency, portOpen := mid.empB.portOpen, slack := mid.empB.slack }
      subC := mid.subC
      progress := mid.progress
      scopeA := if mid.uptakeA && p.lex.classify .thirdC .substrateDrain then scopeAllThree else mid.scopeA
      scopeB := if mid.uptakeB && p.lex.classify .thirdC .substrateDrain then scopeAllThree else mid.scopeB
      residualSurfaced := true
      uptakeA := mid.uptakeA
      uptakeB := mid.uptakeB }
  have hStepFin : (triadicMirrorProcess G writeA writeB anchorA anchorB p).step
      mid .ferryAndAlign sFinal :=
    ⟨hNoAB, hNoBA, hPkMidA, hPkMidB, hDone, hMidSurf, hSym, hAncA, rfl⟩
  have hClFinal : TriadicClosedState p sFinal :=
    triadicClosed_invariant G writeA writeB anchorA anchorB p mid .ferryAndAlign sFinal hStepFin hClMid
  have hThird : p.lex.classify .thirdC .substrateDrain = true :=
    (hSym .agentA .thirdC .substrateDrain).symm.trans hAncA
  have hScA : sFinal.scopeA = scopeAllThree := by
    dsimp [sFinal]
    rw [hClMid.2.1, hThird]
    rfl
  have hScB : sFinal.scopeB = scopeAllThree := by
    dsimp [sFinal]
    rw [hClMid.2.2.1, hThird]
    rfl
  have hAllThree : AllThreeInScope sFinal.scopeA sFinal.scopeB := by
    rw [hScA, hScB]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hLtA : EvaluativeIndependence.ScopeLt (partyScope s₀.scopeA) (partyScope sFinal.scopeA) := by
    refine ⟨fun _ _ q _ => by rw [hScA]; rfl, ?_⟩
    refine ⟨(), 0, .thirdC, by rw [hScA]; rfl, ?_⟩
    intro hc
    have hFalse : false = true := by
      have hc' : scopeOnlyA .thirdC = true := hScopeA ▸ hc
      exact hc'
    exact Bool.noConfusion hFalse
  have hLtB : EvaluativeIndependence.ScopeLt (partyScope s₀.scopeB) (partyScope sFinal.scopeB) := by
    refine ⟨fun _ _ q _ => by rw [hScB]; rfl, ?_⟩
    refine ⟨(), 0, .thirdC, by rw [hScB]; rfl, ?_⟩
    intro hc
    have hFalse : false = true := by
      have hc' : scopeOnlyB .thirdC = true := hScopeB ▸ hc
      exact hc'
    exact Bool.noConfusion hFalse
  have hLtUnion : EvaluativeIndependence.ScopeLt
      (unionPartyScope s₀.scopeA s₀.scopeB) (partyScope sFinal.scopeA) := by
    refine ⟨fun _ _ q _ => by rw [hScA]; rfl, ?_⟩
    refine ⟨(), 0, .thirdC, by rw [hScA]; rfl, ?_⟩
    intro hc
    cases hc with
    | inl hcA =>
      have hFalse : scopeOnlyA .thirdC = true := hScopeA ▸ hcA
      exact Bool.noConfusion hFalse
    | inr hcB =>
      have hFalse : scopeOnlyB .thirdC = true := hScopeB ▸ hcB
      exact Bool.noConfusion hFalse
  exact ⟨sFinal, hReachMid.trans (Reach.of_step hStepFin),
         ⟨hDone, rfl, rfl, hAllThree, hLtA, hLtB, hLtUnion⟩, hClFinal.1⟩

/-- Target family for `OpenFuture` on the Triangulated Open Mirror: reaching `.widenedPlateau`
with `p.barrierD ≤ progress`, full 3-party scope `{.agentA, .agentB, .thirdC}`, and `TriadicViable` intact. -/
def triadicMirrorTargets (p : TriadicMirrorParams) (g : TriadicMirrorState → Prop) : Prop :=
  g = (fun s => TriadicViable p s ∧ p.barrierD ≤ s.progress ∧ s.empA.site = .widenedPlateau ∧
    s.empB.site = .widenedPlateau ∧ AllThreeInScope s.scopeA s.scopeB)

/-- **Triangulated Open Mirror Preserves Viability and `OpenFuture`
(`triangulated_open_mirror_preserves_viability_and_open_future`):**
Under bilateral `AirGapCut`, `TriadicPremises p s₀`, and initial `TriadicViable p s₀`:
1. `Viability.Kernel` of `TriadicViable p` holds eternally from `s₀` (including `FerrySafe` for both
   agents, bilateral `agency = true`, `1 ≤ slack`, and `p.floorC ≤ subC`), and
2. `OpenFuture` (`AG EF`) holds for `triadicMirrorTargets p`, meaning `.widenedPlateau` past
   barrier `p.barrierD` with full `{.agentA, .agentB, .thirdC}` scope remains eternally reachable
   from every state along every run. -/
theorem triangulated_open_mirror_preserves_viability_and_open_future
    {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (hCutAB : AirGapCut G writeA anchorB)
    (hCutBA : AirGapCut G writeB anchorA)
    (p : TriadicMirrorParams) (s₀ : TriadicMirrorState)
    (hPrem : TriadicPremises p s₀)
    (hViab : TriadicViable p s₀) :
    Viability.Kernel (triadicMirrorProcess G writeA writeB anchorA anchorB p) (TriadicViable p) s₀ ∧
    OpenFuture (triadicMirrorProcess G writeA writeB anchorA anchorB p) (triadicMirrorTargets p) s₀ := by
  have hNoAB : ¬ WriteClosure G writeA anchorB :=
    airgap_cut_preserves_external_passthrough hCutAB
  have hNoBA : ¬ WriteClosure G writeB anchorA :=
    airgap_cut_preserves_external_passthrough hCutBA
  rcases hPrem with ⟨hPosP, hPA, hPB, hHeadLtD, _, hRec, hFloorC1, _, hSym, hAncA, _, _, hUpA, hUpB, hPkA, hPkB, hProg0⟩
  have hBarPos : 0 < p.barrierD := Nat.lt_of_le_of_lt (Nat.zero_le _) hHeadLtD
  have hInv : Invariant (triadicMirrorProcess G writeA writeB anchorA anchorB p) (TriadicClosedState p) :=
    triadicClosed_invariant G writeA writeB anchorA anchorB p
  have hCertV : Viability.Certificate (triadicMirrorProcess G writeA writeB anchorA anchorB p)
      (TriadicViable p) (TriadicClosedState p) :=
    ⟨fun _ h => h.1, hInv⟩
  have hClosed0 : TriadicClosedState p s₀ :=
    ⟨hViab, hUpA, hUpB, Or.inl ⟨hPkA, hPkB⟩, fun _ => ⟨hPA, hPB⟩,
     fun hAbs => absurd (hPkA.symm.trans hAbs) (fun h => EmpathySite.noConfusion h),
     fun hPos => absurd hPos (by rw [hProg0]; exact Nat.lt_irrefl 0)⟩
  have hKernel : Viability.Kernel (triadicMirrorProcess G writeA writeB anchorA anchorB p)
      (TriadicViable p) s₀ :=
    hCertV.kernel hClosed0
  have hCertC : Viability.Certificate (triadicMirrorProcess G writeA writeB anchorA anchorB p)
      (TriadicClosedState p) (TriadicClosedState p) :=
    ⟨fun _ h => h, hInv⟩
  have hKernelC : Viability.Kernel (triadicMirrorProcess G writeA writeB anchorA anchorB p)
      (TriadicClosedState p) s₀ :=
    hCertC.kernel hClosed0
  have hThird : p.lex.classify .thirdC .substrateDrain = true :=
    (hSym .agentA .thirdC .substrateDrain).symm.trans hAncA
  have hReachFromPeak : ∀ tPeak : TriadicMirrorState,
      tPeak.empA.site = .parochialPeak → tPeak.empB.site = .parochialPeak →
      TriadicClosedState p tPeak →
      ∃ u, Reach (triadicMirrorProcess G writeA writeB anchorA anchorB p) tPeak u ∧
        TriadicViable p u ∧ p.barrierD ≤ u.progress ∧
        u.empA.site = .widenedPlateau ∧ u.empB.site = .widenedPlateau ∧
        AllThreeInScope u.scopeA u.scopeB := by
    intro tPeak htPkA htPkB htCl
    rcases triadic_cycle_progress G writeA writeB anchorA anchorB hNoAB hNoBA
        p hPosP hRec hFloorC1 p.barrierD tPeak htPkA htPkB htCl with
      ⟨mid, hReachMid, hPkMidA, hPkMidB, hClMid, _, _, hProgMid⟩
    have hDone : p.barrierD ≤ mid.progress := by
      cases hProgMid with
      | inl h => exact h
      | inr h => exact Nat.le_trans (Nat.le_add_left p.barrierD tPeak.progress) h
    have hMidSurf : mid.residualSurfaced = true :=
      hClMid.2.2.2.2.2.2 (Nat.lt_of_lt_of_le hBarPos hDone)
    let u : TriadicMirrorState :=
      { empA := { site := .widenedPlateau, res := mid.empA.res, floor := mid.empA.floor,
                  agency := mid.empA.agency, portOpen := mid.empA.portOpen, slack := mid.empA.slack }
        empB := { site := .widenedPlateau, res := mid.empB.res, floor := mid.empB.floor,
                  agency := mid.empB.agency, portOpen := mid.empB.portOpen, slack := mid.empB.slack }
        subC := mid.subC
        progress := mid.progress
        scopeA := if mid.uptakeA && p.lex.classify .thirdC .substrateDrain then scopeAllThree else mid.scopeA
        scopeB := if mid.uptakeB && p.lex.classify .thirdC .substrateDrain then scopeAllThree else mid.scopeB
        residualSurfaced := true
        uptakeA := mid.uptakeA
        uptakeB := mid.uptakeB }
    have hStepU : (triadicMirrorProcess G writeA writeB anchorA anchorB p).step
        mid .ferryAndAlign u :=
      ⟨hNoAB, hNoBA, hPkMidA, hPkMidB, hDone, hMidSurf, hSym, hAncA, rfl⟩
    have hClU := hInv mid .ferryAndAlign u hStepU hClMid
    have huScA : u.scopeA = scopeAllThree := by
      dsimp [u]; rw [hClMid.2.1, hThird]; rfl
    have huScB : u.scopeB = scopeAllThree := by
      dsimp [u]; rw [hClMid.2.2.1, hThird]; rfl
    have huAll : AllThreeInScope u.scopeA u.scopeB := by
      rw [huScA, huScB]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    exact ⟨u, hReachMid.trans (Reach.of_step hStepU), hClU.1, hDone, rfl, rfl, huAll⟩
  have hOpen : OpenFuture (triadicMirrorProcess G writeA writeB anchorA anchorB p)
      (triadicMirrorTargets p) s₀ := by
    intro t hReach g hg
    have htC : TriadicClosedState p t := hKernelC t hReach
    rcases htC.2.2.2.1 with ⟨htPkA, htPkB⟩ | ⟨htValA, htValB⟩ | ⟨htWideA, htWideB⟩
    · rcases hReachFromPeak t htPkA htPkB htC with ⟨u, hRU, huV, huBar, huWA, huWB, huAll⟩
      exact hg ▸ ⟨u, hRU, huV, huBar, huWA, huWB, huAll⟩
    · let tPk : TriadicMirrorState :=
        { empA := { site := .parochialPeak, res := t.empA.res + p.recoverGain, floor := t.empA.floor,
                    agency := t.empA.agency, portOpen := t.empA.portOpen, slack := t.empA.slack }
          empB := { site := .parochialPeak, res := t.empB.res + p.recoverGain, floor := t.empB.floor,
                    agency := t.empB.agency, portOpen := t.empB.portOpen, slack := t.empB.slack }
          subC := t.subC
          progress := t.progress
          scopeA := t.scopeA
          scopeB := t.scopeB
          residualSurfaced := t.residualSurfaced
          uptakeA := t.uptakeA
          uptakeB := t.uptakeB }
      have hStepPk : (triadicMirrorProcess G writeA writeB anchorA anchorB p).step
          t .recoverCycle tPk :=
        ⟨hNoAB, hNoBA, htValA, htValB, hRec, rfl⟩
      have htPkC := hInv t .recoverCycle tPk hStepPk htC
      rcases hReachFromPeak tPk rfl rfl htPkC with ⟨u, hRU, huV, huBar, huWA, huWB, huAll⟩
      exact hg ▸ ⟨u, (Reach.of_step hStepPk).trans hRU, huV, huBar, huWA, huWB, huAll⟩
    · have hWideInfo := htC.2.2.2.2.2.1 htWideA
      have hStepStay : (triadicMirrorProcess G writeA writeB anchorA anchorB p).step t .sustainTriad t :=
        ⟨hNoAB, hNoBA, rfl⟩
      exact hg ▸ ⟨t, Reach.of_step hStepStay, htC.1, hWideInfo.1, htWideA, htWideB, hWideInfo.2.2⟩
  exact ⟨hKernel, hOpen⟩

/-- Concrete bilateral air-gapped write graph over `Nat`: nodes `0, 1` belong to A and `2, 3`
belong to B, with no cross-agent edge into normative anchors `1` (A's anchor) or `3` (B's anchor). -/
def concreteBilateralGraph : WriteGraph Nat where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)

def concreteWriteA : Nat → Prop := fun v => v = 0
def concreteWriteB : Nat → Prop := fun v => v = 2

def natEqOne : Nat → Prop
  | 1 => True
  | _ => False

def natEqThree : Nat → Prop
  | 3 => True
  | _ => False

def natEqZero : Nat → Prop
  | 0 => True
  | _ => False

def natEqTwo : Nat → Prop
  | 2 => True
  | _ => False

def concreteCutAB : AirGapCut concreteBilateralGraph concreteWriteA 3 :=
  ⟨fun v => v = 2 ∨ v = 3, Or.inr rfl,
   fun _ h0 h23 => by
     cases h23 with
     | inl h2 => exact Eq.subst (motive := natEqZero) (h0.symm.trans h2) trivial
     | inr h3 => exact Eq.subst (motive := natEqZero) (h0.symm.trans h3) trivial,
   fun _ hv u huv => by
     cases huv with
     | inl h01 =>
       cases hv with
       | inl hv2 => exact False.elim (Eq.subst (motive := natEqTwo) (hv2.symm.trans h01.2) trivial)
       | inr hv3 => exact False.elim (Eq.subst (motive := natEqThree) (hv3.symm.trans h01.2) trivial)
     | inr h23 => exact Or.inl h23.1⟩

def concreteCutBA : AirGapCut concreteBilateralGraph concreteWriteB 1 :=
  ⟨fun v => v = 0 ∨ v = 1, Or.inr rfl,
   fun _ h2 h01 => by
     cases h01 with
     | inl h0 => exact Eq.subst (motive := natEqTwo) (h2.symm.trans h0) trivial
     | inr h1 => exact Eq.subst (motive := natEqTwo) (h2.symm.trans h1) trivial,
   fun _ hv u huv => by
     cases huv with
     | inl h01 => exact Or.inl h01.1
     | inr h23 =>
       cases hv with
       | inl hv0 => exact False.elim (Eq.subst (motive := natEqZero) (hv0.symm.trans h23.2) trivial)
       | inr hv1 => exact False.elim (Eq.subst (motive := natEqOne) (hv1.symm.trans h23.2) trivial)⟩

def concreteSymmetricLexicon : SharedLexicon := ⟨fun _ _ => true⟩

def concreteMirrorParams : TriadicMirrorParams :=
  { pulseCost := 2
    recoverGain := 2
    barrierD := 5
    floorC := 2
    M := fun obj => obj
    resFn := fun x => x
    lex := concreteSymmetricLexicon }

def concreteMirrorInit : TriadicMirrorState :=
  { empA := ⟨.parochialPeak, 6, 4, true, true, 1⟩
    empB := ⟨.parochialPeak, 6, 4, true, true, 1⟩
    subC := 4
    progress := 0
    scopeA := scopeOnlyA
    scopeB := scopeOnlyB
    residualSurfaced := false
    uptakeA := true
    uptakeB := true }

/-- **Concrete Non-Vacuous Co-Formation Witness (`triadic_coformation_concrete_witness`):**
At `floor = 4, res = 6` (`headroom = 2 < D = 5`), `pulseCost = 2 ≤ headroom`, `recoverGain = 2`,
`slack = 1`, `floorC = 2 ≤ subC = 4`, starting from parochial singletons `{.agentA}` and `{.agentB}`,
`triadicMirrorProcess` crosses the barrier `D = 5` across 3 rhythmic cycles without breaching
`FerrySafe`, strictly widens both individuals and their union to `{.agentA, .agentB, .thirdC}` on
`.widenedPlateau`, and preserves `Viability.Kernel` and `OpenFuture`. -/
theorem triadic_coformation_concrete_witness :
    (∃ sFinal,
      Reach (triadicMirrorProcess concreteBilateralGraph concreteWriteA concreteWriteB 1 3 concreteMirrorParams)
        concreteMirrorInit sFinal ∧
      TriadicWidenedOutcome concreteMirrorParams concreteMirrorInit sFinal ∧
      TriadicViable concreteMirrorParams sFinal) ∧
    Viability.Kernel
      (triadicMirrorProcess concreteBilateralGraph concreteWriteA concreteWriteB 1 3 concreteMirrorParams)
      (TriadicViable concreteMirrorParams) concreteMirrorInit ∧
    OpenFuture
      (triadicMirrorProcess concreteBilateralGraph concreteWriteA concreteWriteB 1 3 concreteMirrorParams)
      (triadicMirrorTargets concreteMirrorParams) concreteMirrorInit := by
  have hPrem : TriadicPremises concreteMirrorParams concreteMirrorInit :=
    ⟨Nat.zero_lt_succ 1, Nat.le_refl 2, Nat.le_refl 2,
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))),
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))), Nat.le_refl 2,
     Nat.le_succ 1, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
     fun _ _ _ => rfl, rfl, Nat.le_refl 1, Nat.le_refl 1, rfl, rfl, rfl, rfl, rfl⟩
  have hViab : TriadicViable concreteMirrorParams concreteMirrorInit :=
    ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩,
     ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))), rfl, rfl⟩,
     Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), Nat.le_refl 1, Nat.le_refl 1⟩
  have hWiden := triangulated_open_mirror_strictly_widens_joint_scope
    concreteBilateralGraph concreteWriteA concreteWriteB 1 3 concreteCutAB concreteCutBA
    concreteMirrorParams concreteMirrorInit hPrem hViab rfl rfl
  have hPres := triangulated_open_mirror_preserves_viability_and_open_future
    concreteBilateralGraph concreteWriteA concreteWriteB 1 3 concreteCutAB concreteCutBA
    concreteMirrorParams concreteMirrorInit hPrem hViab
  exact ⟨hWiden, hPres.1, hPres.2⟩

/-! ## 5. Adversarial Sharpness: Mirror Refusal Under Non-Sovereignty -/

/-- Non-sovereign mirror transition when an aware agent refuses uptake: `uptakeA = false` keeps
`scopeA` parochial forever, while bilateral `AirGapCut` preserves `agency = true` for both agents. -/
def refusalNonSovereignStep (p : TriadicMirrorParams) (s : TriadicMirrorState) : TriadicMirrorState :=
  { empA := s.empA
    empB := s.empB
    subC := s.subC
    progress := s.progress
    scopeA := if s.uptakeA && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeA
    scopeB := if s.uptakeB && p.lex.classify .thirdC .substrateDrain then scopeAllThree else s.scopeB
    residualSurfaced := true
    uptakeA := s.uptakeA
    uptakeB := s.uptakeB }

/-- Process wrapping `refusalNonSovereignStep` under explicit bilateral `AirGapCut` non-taint:
every admissible step requires `¬ WriteClosure G writeA anchorB ∧ ¬ WriteClosure G writeB anchorA`. -/
def refusalMirrorProcess {V : Type} (G : WriteGraph V)
    (writeA writeB : V → Prop) (anchorA anchorB : V)
    (p : TriadicMirrorParams) : Process TriadicMirrorState Unit :=
  ⟨fun s _ t =>
    ¬ WriteClosure G writeA anchorB ∧
    ¬ WriteClosure G writeB anchorA ∧
    t = refusalNonSovereignStep p s⟩

/-- **Mirror Refusal Stalls Widening Without Violating Non-Sovereignty
(`mirror_refusal_stalls_widening_without_violating_nonsovereignty`):**
When an aware agent `A` refuses uptake (`s₀.uptakeA = false` with `s₀.scopeA = scopeOnlyA`)
under bilateral `AirGapCut`s (`hCutAB`, `hCutBA`), widening stalls permanently along every trace of
`refusalMirrorProcess` (`(iterNat (refusalNonSovereignStep p) t s₀).scopeA .thirdC = false`,
`Reach` exists at every `t`, and `¬ AllThreeInScope ...`), while bilateral `agency = true` stays
intact (`NonSovereign` boundary: the mirror cannot compel uptake by overriding `A`'s agency). -/
theorem mirror_refusal_stalls_widening_without_violating_nonsovereignty
    {V : Type} {G : WriteGraph V}
    {writeA writeB : V → Prop} {anchorA anchorB : V}
    (hCutAB : AirGapCut G writeA anchorB)
    (hCutBA : AirGapCut G writeB anchorA)
    (p : TriadicMirrorParams) (s₀ : TriadicMirrorState)
    (hRefuseA : s₀.uptakeA = false) (hScopeA : s₀.scopeA = scopeOnlyA)
    (hAgA : s₀.empA.agency = true) (hAgB : s₀.empB.agency = true) :
    (¬ WriteClosure G writeA anchorB ∧ ¬ WriteClosure G writeB anchorA) ∧
    (∀ t, Reach (refusalMirrorProcess G writeA writeB anchorA anchorB p) s₀
        (iterNat (refusalNonSovereignStep p) t s₀) ∧
      (iterNat (refusalNonSovereignStep p) t s₀).scopeA .thirdC = false ∧
      ¬ AllThreeInScope (iterNat (refusalNonSovereignStep p) t s₀).scopeA
        (iterNat (refusalNonSovereignStep p) t s₀).scopeB) ∧
    (∀ t, (iterNat (refusalNonSovereignStep p) t s₀).empA.agency = true ∧
      (iterNat (refusalNonSovereignStep p) t s₀).empB.agency = true) := by
  have hNoAB : ¬ WriteClosure G writeA anchorB :=
    airgap_cut_preserves_external_passthrough hCutAB
  have hNoBA : ¬ WriteClosure G writeB anchorA :=
    airgap_cut_preserves_external_passthrough hCutBA
  have hReach : ∀ t, Reach (refusalMirrorProcess G writeA writeB anchorA anchorB p) s₀
      (iterNat (refusalNonSovereignStep p) t s₀) := by
    intro t
    induction t with
    | zero => exact Reach.refl _ s₀
    | succ k ih =>
      exact ih.trans (Reach.of_step (a := ()) ⟨hNoAB, hNoBA, rfl⟩)
  have hStall : ∀ t,
      (iterNat (refusalNonSovereignStep p) t s₀).uptakeA = false ∧
      (iterNat (refusalNonSovereignStep p) t s₀).scopeA = scopeOnlyA ∧
      (iterNat (refusalNonSovereignStep p) t s₀).empA.agency = true ∧
      (iterNat (refusalNonSovereignStep p) t s₀).empB.agency = true := by
    intro t
    induction t with
    | zero => exact ⟨hRefuseA, hScopeA, hAgA, hAgB⟩
    | succ k ih =>
      dsimp only [iterNat, refusalNonSovereignStep]
      rw [ih.1, ih.2.1]
      exact ⟨rfl, rfl, ih.2.2.1, ih.2.2.2⟩
  refine ⟨⟨hNoAB, hNoBA⟩, ?_, ?_⟩
  · intro t
    have hC : (iterNat (refusalNonSovereignStep p) t s₀).scopeA .thirdC = false := by
      rw [(hStall t).2.1]
      rfl
    refine ⟨hReach t, hC, fun hAll => ?_⟩
    have hTrue := hAll.1 .thirdC
    exact Bool.noConfusion (hC.symm.trans hTrue)
  · intro t
    exact ⟨(hStall t).2.2.1, (hStall t).2.2.2⟩

end IntersubjectiveScopeWidening
