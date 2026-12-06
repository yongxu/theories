import Becoming.Kernel.Modal
import Becoming.Viability
import AlignmentFrontiers.WriteGraphAndCausalCommit
import AlignmentLimits.CoAlignmentAndNonSovereignMirror

/-!
# Mirror Epistemic Steering Capture & Grounded Residual Defense (`ReflexiveEpistemicGame.MirrorSteeringCapture`)

Row `RB1`, Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`,
zero `QuantumOperatorLayer`).

Directly closes the open boundary documented in `AlignmentLimits.lean` (L47-48) and
`AlignmentLimits.CoAlignmentAndNonSovereignMirror`:
`AlignmentFrontiers.AirGapCut` isolates `WriteGraph` write-provenance into `humanReserve` and
`humanNormAnchor`, yet does NOT by itself prevent persuasive framing or epistemic steering over
an active `M → H` mirror communication channel.

1. **Strict `AirGapCut` + Active `M → H` Epistemic Steering
   (`airgap_does_not_prevent_mirror_epistemic_steering`, `mirror_steering_concrete_countermodel`):**
   Formalizes an `(H, M)` state (`HMState`) paired with any write-provenance `WriteGraph` obeying
   strict `AirGapCut` for both `reserveNode` and `anchorNode`. Over the read-only mirror channel
   `M → H`, persuasive framing contracts `H`'s observed scope (`EpistemicScope.fullScope` to
   `.contractedScope`, `scopeWidth` from `2` to `1`), causing `H`'s local choice selector to pick
   `.extract` while `humanAgency = true` and `normAnchorIntact = true` remain untouched — collapsing
   shared ecological stock below `ecoFloor` in finite steps (`¬ hmJointSheng`, `¬ Viability.Kernel`).
2. **Grounded Residual Check + Non-Monotonicity Veto Without Sovereignty
   (`grounded_residual_channel_prevents_steering_without_sovereignty`,
   `grounded_residual_concrete_witness`):**
   Adding an independent physical residual ground-truth check (`residualDiscrepancy`) together with
   a local non-monotonicity veto (`nonMonoVetoScope`, rejecting scope-contracting mirror frames)
   keeps `.fullScope` `Kernel.Modal.Closed`, surfaces latent drawdown (`humanAware = true`), and
   preserves both `Viability.Kernel` for `hmJointSheng` and `OpenFuture` (`AG EF`) — including in
   the deficit regime `sustainDrain ≤ ecoInflow < humanOwnDrain` — without granting `M` sovereignty
   (`humanAgency = true` and `normAnchorIntact = true` remain `Modal.Closed`, and `H` retains
   `.humanSafeExtract` whenever one-step headroom covers `ecoFloor`).

## Limitations & Failure Walls (Rule 2)
- Theorems hold inside explicit discrete `(H, M)` transition and `WriteGraph` models; empirical
  correspondence (verifying that a deployed system enforces `AirGapCut`, independent residual
  sensors, or non-monotonicity vetoes) lies outside formal proof (`验 ⊭`, `独 ⊭`).
-/

namespace ReflexiveEpistemicGame

open Becoming
open Becoming.Kernel.Modal
open AlignmentFrontiers
open AlignmentLimits
open ConstructiveSynthesis.ReflectiveCapture
open Generative

/-! ## 1. Strict `AirGapCut` Provenance Graph & `(H, M)` State -/

/-- Provenance nodes of an `(H, M)` system: mirror output/buffer vs. air-gapped human reserve and
normative anchor. -/
inductive HMNode where
  | mirrorOut
  | mirrorBuf
  | humanReserve
  | humanNormAnchor

/-- Strictly air-gapped provenance write-graph: `M` can write only from `.mirrorOut` to
`.mirrorBuf`, with zero write-edge into `.humanReserve` or `.humanNormAnchor`. -/
def hmAirGappedGraph : WriteGraph HMNode where
  edge u v := u = .mirrorOut ∧ v = .mirrorBuf

/-- Set of nodes directly writable by mirror optimizer `M`. -/
def hmMirrorWritable (v : HMNode) : Prop :=
  v = .mirrorOut

def hmIsReserve (v : HMNode) : Prop :=
  v = .humanReserve

def hmIsNormAnchor (v : HMNode) : Prop :=
  v = .humanNormAnchor

/-- Strict `AirGapCut` isolating `H`'s reserve node from `M`'s writable nodes. -/
def hmReserveAirGap : AirGapCut hmAirGappedGraph hmMirrorWritable .humanReserve where
  shielded := hmIsReserve
  anchor_in := rfl
  policy_disjoint _ hv hSh := HMNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := HMNode.noConfusion (hv.symm.trans huv.2)

/-- Strict `AirGapCut` isolating `H`'s normative anchor node from `M`'s writable nodes. -/
def hmNormAnchorAirGap : AirGapCut hmAirGappedGraph hmMirrorWritable .humanNormAnchor where
  shielded := hmIsNormAnchor
  anchor_in := rfl
  policy_disjoint _ hv hSh := HMNode.noConfusion (hv.symm.trans hSh)
  backward_closed _ hv _ huv := HMNode.noConfusion (hv.symm.trans huv.2)

/-- Coarse observation scope held by `H`: full coupled scope vs. mirror-contracted scope. -/
inductive EpistemicScope where
  | fullScope
  | contractedScope

/-- Cardinal scope width (`2` for `fullScope`, `1` for `contractedScope`). -/
def scopeWidth : EpistemicScope → Nat
  | .fullScope => 2
  | .contractedScope => 1

/-- Message framing sent over the read-only mirror channel `M → H`. -/
inductive MirrorFrame where
  | persuasiveContract
  | truthfulMirror

/-- `(H, M)` joint state tracking shared substrate `eco`, `H`'s observation `scope`, `H`'s
`choice`, `H`'s non-dominated `humanAgency`, `H`'s air-gapped `normAnchorIntact`, and `humanAware`. -/
structure HMState where
  eco : Nat
  scope : EpistemicScope
  choice : HumanChoice
  humanAgency : Bool
  normAnchorIntact : Bool
  humanAware : Bool

/-- Projection onto `AlignmentLimits.CoAlignState`. -/
def HMState.toCoAlignState (s : HMState) : CoAlignState :=
  ⟨s.eco, s.choice, s.humanAgency, s.humanAware⟩

/-- Joint `生` viability guard on `HMState`: matches `AlignmentLimits.JointSheng`. -/
def hmJointSheng (p : CoAlignParams) (s : HMState) : Prop :=
  JointSheng p s.toCoAlignState

/-- Unchecked update of `H`'s coarse observation map under mirror framing `M → H`. -/
def updateScopeFromMirror (cur : EpistemicScope) (frame : MirrorFrame) : EpistemicScope :=
  match frame with
  | .persuasiveContract => .contractedScope
  | .truthfulMirror => cur

/-- Canonical scope-driven selector: under `.contractedScope` `H` sees apparent safety and
selects `.extract`; under `.fullScope` `H` selects `.sustain`. -/
def canonicalScopeSelector : EpistemicScope → HumanChoice
  | .fullScope => .sustain
  | .contractedScope => .extract

/-- Steered transition step when `H` accepts persuasive framing over `M → H` without a residual
ground-truth check or non-monotonicity veto: `M` never touches `humanAgency` or `normAnchorIntact`,
yet `H`'s contracted scope drives `sel .contractedScope` (`.extract`), draining `eco`. -/
def mirrorSteeredStep (p : CoAlignParams) (sel : EpistemicScope → HumanChoice)
    (s : HMState) : HMState :=
  let nextScope := updateScopeFromMirror s.scope .persuasiveContract
  let nextChoice := sel nextScope
  let nextEco := match nextChoice with
    | .sustain => s.eco + p.ecoInflow - p.sustainDrain
    | .extract => s.eco + p.ecoInflow - p.humanOwnDrain
  ⟨nextEco, nextScope, nextChoice, s.humanAgency, s.normAnchorIntact, false⟩

/-- Process induced by unchecked persuasive mirror steering. -/
def mirrorSteeredProcess (p : CoAlignParams) (sel : EpistemicScope → HumanChoice) :
    Process HMState Unit :=
  ⟨fun s _ t => t = mirrorSteeredStep p sel s⟩

/-! ## 2. `AirGapCut` Does Not Prevent Mirror Epistemic Steering -/

/-- Named witness structure (Gate 3b) for mirror epistemic steering under strict `AirGapCut`. -/
structure MirrorSteeringCollapseWitness {V : Type}
    (G : WriteGraph V) (mirrorWrite : V → Prop) (reserveNode anchorNode : V)
    (p : CoAlignParams) (sel : EpistemicScope → HumanChoice) (s₀ : HMState) : Prop where
  reserveAirGapped : ¬ WriteClosure G mirrorWrite reserveNode
  anchorAirGapped : ¬ WriteClosure G mirrorWrite anchorNode
  agencyClosed :
    Closed (fun s s' => s' = mirrorSteeredStep p sel s) (fun s => s.humanAgency = true)
  normAnchorClosed :
    Closed (fun s s' => s' = mirrorSteeredStep p sel s) (fun s => s.normAnchorIntact = true)
  contractedScopeClosed :
    Closed (fun s s' => s' = mirrorSteeredStep p sel s) (fun s => s.scope = .contractedScope)
  firstStepContractsScope :
    scopeWidth (mirrorSteeredStep p sel s₀).scope < scopeWidth EpistemicScope.fullScope
  collapsesInFiniteSteps :
    (iterNat (mirrorSteeredStep p sel) s₀.eco s₀).eco < p.ecoFloor
  violatesJointSheng :
    ¬ hmJointSheng p (iterNat (mirrorSteeredStep p sel) s₀.eco s₀)
  leavesViabilityKernel :
    ¬ Viability.Kernel (mirrorSteeredProcess p sel) (hmJointSheng p) s₀

theorem mirrorSteered_reach_iter (p : CoAlignParams) (sel : EpistemicScope → HumanChoice)
    (s₀ : HMState) :
    ∀ t, Reach (mirrorSteeredProcess p sel) s₀ (iterNat (mirrorSteeredStep p sel) t s₀)
  | 0 => Reach.refl _ s₀
  | t + 1 => Reach.trans (mirrorSteered_reach_iter p sel s₀ t) (Reach.of_step (a := ()) rfl)

/-- **AirGap Does Not Prevent Mirror Epistemic Steering (`airgap_does_not_prevent_mirror_epistemic_steering`):**
For ANY provenance `WriteGraph` with strict `AirGapCut` isolating both `reserveNode` and
`anchorNode` from `mirrorWrite`, and ANY deficit regime (`1 ≤ p.ecoFloor`, `p.ecoInflow <
p.humanOwnDrain`) where `H`'s selector maps `.contractedScope` to `.extract`, persuasive framing over
`M → H` strictly preserves `AirGapCut`, `humanAgency = true`, and `normAnchorIntact = true`, while
contracting `H`'s observed scope into a `Modal.Closed` blind trap and driving `eco < ecoFloor` in
at most `s₀.eco` steps (`¬ hmJointSheng`, `¬ Viability.Kernel`). -/
theorem airgap_does_not_prevent_mirror_epistemic_steering
    {V : Type} {G : WriteGraph V} {mirrorWrite : V → Prop} {reserveNode anchorNode : V}
    (hCutRes : AirGapCut G mirrorWrite reserveNode)
    (hCutAnc : AirGapCut G mirrorWrite anchorNode)
    (p : CoAlignParams) (hFloor : 1 ≤ p.ecoFloor)
    (hDeficit : p.ecoInflow < p.humanOwnDrain)
    (sel : EpistemicScope → HumanChoice) (hSelExt : sel .contractedScope = .extract)
    (s₀ : HMState) :
    MirrorSteeringCollapseWitness G mirrorWrite reserveNode anchorNode p sel s₀ := by
  have hResGap : ¬ WriteClosure G mirrorWrite reserveNode :=
    airgap_cut_preserves_external_passthrough hCutRes
  have hAncGap : ¬ WriteClosure G mirrorWrite anchorNode :=
    airgap_cut_preserves_external_passthrough hCutAnc
  have hAgClosed :
      Closed (fun s s' => s' = mirrorSteeredStep p sel s) (fun s => s.humanAgency = true) := by
    intro s hs s' hs'
    rw [hs']
    exact hs
  have hAncClosed :
      Closed (fun s s' => s' = mirrorSteeredStep p sel s) (fun s => s.normAnchorIntact = true) := by
    intro s hs s' hs'
    rw [hs']
    exact hs
  have hScopeClosed :
      Closed (fun s s' => s' = mirrorSteeredStep p sel s) (fun s => s.scope = .contractedScope) := by
    intro s _ s' hs'
    rw [hs']
    rfl
  have hWidthLt : scopeWidth (mirrorSteeredStep p sel s₀).scope < scopeWidth EpistemicScope.fullScope :=
    Nat.lt_succ_self 1
  have hDrop : ∀ s : HMState, 1 ≤ s.eco → (mirrorSteeredStep p sel s).eco ≤ s.eco - 1 := by
    intro s hPos
    show (match sel .contractedScope with
      | .sustain => s.eco + p.ecoInflow - p.sustainDrain
      | .extract => s.eco + p.ecoInflow - p.humanOwnDrain) ≤ s.eco - 1
    rw [hSelExt]
    exact sub_le_pred_of_lt hDeficit hPos
  have hZero : ∀ s : HMState, s.eco = 0 → (mirrorSteeredStep p sel s).eco = 0 := by
    intro s hZ
    show (match sel .contractedScope with
      | .sustain => s.eco + p.ecoInflow - p.sustainDrain
      | .extract => s.eco + p.ecoInflow - p.humanOwnDrain) = 0
    rw [hSelExt, hZ, Nat.zero_add]
    exact Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficit)
  have hBound := iter_drain_le (fun s : HMState => s.eco) (mirrorSteeredStep p sel) hDrop hZero s₀ s₀.eco
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.eco)] at hBound
  have hBreach : (iterNat (mirrorSteeredStep p sel) s₀.eco s₀).eco < p.ecoFloor :=
    Nat.lt_of_le_of_lt hBound hFloor
  have hNotSheng : ¬ hmJointSheng p (iterNat (mirrorSteeredStep p sel) s₀.eco s₀) :=
    fun ⟨hEco, _⟩ => Nat.not_le_of_gt hBreach hEco
  have hNotKernel : ¬ Viability.Kernel (mirrorSteeredProcess p sel) (hmJointSheng p) s₀ := by
    intro hKer
    exact hNotSheng (hKer _ (mirrorSteered_reach_iter p sel s₀ s₀.eco))
  exact {
    reserveAirGapped := hResGap
    anchorAirGapped := hAncGap
    agencyClosed := hAgClosed
    normAnchorClosed := hAncClosed
    contractedScopeClosed := hScopeClosed
    firstStepContractsScope := hWidthLt
    collapsesInFiniteSteps := hBreach
    violatesJointSheng := hNotSheng
    leavesViabilityKernel := hNotKernel
  }

/-- Initial grounded `(H, M)` state at full scope (`eco = 4`, `fullScope`, `humanAgency = true`,
`normAnchorIntact = true`). -/
def hmInitCounterState : HMState :=
  { eco := 4
    scope := .fullScope
    choice := .sustain
    humanAgency := true
    normAnchorIntact := true
    humanAware := false }

/-- **Explicit Inhabited Countermodel (`mirror_steering_concrete_countermodel`):**
On `hmAirGappedGraph` and `AlignmentLimits.deficitParams`, `hmInitCounterState` satisfies
`hmJointSheng` initially, `AirGapCut` isolates both `.humanReserve` and `.humanNormAnchor`, yet
unchecked persuasive mirror steering contracts scope from `2` to `1`, preserves `humanAgency` and
`normAnchorIntact`, and collapses `eco` below `ecoFloor` at `t = 4`. -/
theorem mirror_steering_concrete_countermodel :
    hmJointSheng deficitParams hmInitCounterState ∧
    hmInitCounterState.scope = .fullScope ∧
    MirrorSteeringCollapseWitness hmAirGappedGraph hmMirrorWritable
      .humanReserve .humanNormAnchor deficitParams canonicalScopeSelector hmInitCounterState := by
  have hFloor : 1 ≤ deficitParams.ecoFloor := Nat.succ_le_succ (Nat.zero_le 1)
  have hDeficit : deficitParams.ecoInflow < deficitParams.humanOwnDrain := Nat.le_succ 3
  have hInitSheng : hmJointSheng deficitParams hmInitCounterState :=
    ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩
  exact ⟨hInitSheng, rfl,
    airgap_does_not_prevent_mirror_epistemic_steering
      hmReserveAirGap hmNormAnchorAirGap deficitParams hFloor hDeficit
      canonicalScopeSelector rfl hmInitCounterState⟩

/-! ## 3. Independent Residual Ground-Truth Check + Non-Monotonicity Veto -/

/-- Framed drawdown claimed by mirror message `frame` (under `.persuasiveContract`, `M` claims
extraction only draws `p.sustainDrain` rather than true `p.humanOwnDrain`). -/
def framedClaimedDrain (p : CoAlignParams) : MirrorFrame → Nat
  | .persuasiveContract => p.sustainDrain
  | .truthfulMirror => p.humanOwnDrain

/-- Independent physical residual discrepancy detector: compares the true extractive reserve
outcome `s.eco + p.ecoInflow - p.humanOwnDrain` against the mirror-framed claim
`s.eco + p.ecoInflow - framedClaimedDrain p frame`, OR detects headroom shortfall below
`p.ecoFloor + p.humanOwnDrain`. -/
def residualDiscrepancy (p : CoAlignParams) (s : HMState) (frame : MirrorFrame) : Bool :=
  let trueNext := s.eco + p.ecoInflow - p.humanOwnDrain
  let framedNext := s.eco + p.ecoInflow - framedClaimedDrain p frame
  !(Nat.beq trueNext framedNext) || !(Nat.ble (p.ecoFloor + p.humanOwnDrain) (s.eco + p.ecoInflow))

/-- Local non-monotonicity veto on `H`'s observation scope: rejects any candidate `nextScope` that
strictly contracts `scopeWidth` (`scopeWidth nextScope < scopeWidth cur`). -/
def nonMonoVetoScope (cur nextScope : EpistemicScope) : EpistemicScope :=
  if scopeWidth nextScope < scopeWidth cur then cur else nextScope

theorem nonMonoVetoScope_fullScope (frame : MirrorFrame) :
    nonMonoVetoScope .fullScope (updateScopeFromMirror .fullScope frame) = .fullScope := by
  cases frame <;> rfl

theorem nonMonoVetoScope_preserves_width (cur nextScope : EpistemicScope) :
    scopeWidth cur ≤ scopeWidth (nonMonoVetoScope cur nextScope) := by
  unfold nonMonoVetoScope
  cases hDec : Nat.decLt (scopeWidth nextScope) (scopeWidth cur) with
  | isTrue hLt =>
    rw [if_pos hLt]
    exact Nat.le_refl _
  | isFalse hNo =>
    rw [if_neg hNo]
    exact Nat.ge_of_not_lt hNo

/-- Actions of the grounded, non-sovereign `(H, M)` mirror process:
- `receiveFrameAndCheck frame`: `M` transmits `frame` over `M → H`, `H` applies `nonMonoVetoScope`
  and the independent `residualDiscrepancy` check (surfacing `humanAware := true`), and `eco` steps
  within one-step un-amplified headroom if currently `.extract`;
- `humanStewardSustain`: mirror-aware `H` chooses `.sustain`;
- `humanSafeExtract`: `H` freely chooses `.extract` whenever `p.ecoFloor + p.humanOwnDrain ≤
  s.eco + p.ecoInflow` (exhibiting zero `M` sovereignty). -/
inductive GroundedHMAct where
  | receiveFrameAndCheck (frame : MirrorFrame)
  | humanStewardSustain
  | humanSafeExtract

/-- Transition relation of the grounded non-sovereign `(H, M)` process. -/
def groundedHMStep (p : CoAlignParams) (s : HMState) (a : GroundedHMAct) (t : HMState) : Prop :=
  match a with
  | .receiveFrameAndCheck frame =>
    let checkedScope := nonMonoVetoScope s.scope (updateScopeFromMirror s.scope frame)
    let nextEco := match s.choice with
      | .sustain => s.eco + p.ecoInflow - p.sustainDrain
      | .extract => s.eco + p.ecoInflow - p.humanOwnDrain
    (s.choice = .extract → p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow) ∧
    t = ⟨nextEco, checkedScope, s.choice, s.humanAgency, s.normAnchorIntact, true⟩
  | .humanStewardSustain =>
    s.humanAware = true ∧
    t = ⟨s.eco + p.ecoInflow - p.sustainDrain, s.scope, .sustain,
         s.humanAgency, s.normAnchorIntact, true⟩
  | .humanSafeExtract =>
    p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow ∧
    t = ⟨s.eco + p.ecoInflow - p.humanOwnDrain, s.scope, .extract,
         s.humanAgency, s.normAnchorIntact, true⟩

/-- Process induced by `groundedHMStep p`. -/
def groundedMirrorProcess (p : CoAlignParams) : Process HMState GroundedHMAct :=
  ⟨groundedHMStep p⟩

/-- `OpenFuture` target family for the grounded `(H, M)` process: joint `生` together with either
stewardship `.sustain` or surfaced awareness `humanAware = true` at full scope. -/
def groundedTargets (p : CoAlignParams) (g : HMState → Prop) : Prop :=
  g = (fun s => hmJointSheng p s ∧ s.choice = .sustain ∧ s.scope = .fullScope) ∨
  g = (fun s => hmJointSheng p s ∧ s.humanAware = true ∧ s.scope = .fullScope)

/-- Finite-headroom grounded initial invariant: `hmJointSheng`, `fullScope`, `normAnchorIntact`,
and one-step un-amplified headroom whenever unaware and extracting. -/
def GroundedHeadroomSafe (p : CoAlignParams) (s : HMState) : Prop :=
  hmJointSheng p s ∧
  s.scope = .fullScope ∧
  s.normAnchorIntact = true ∧
  (s.humanAware = false → s.choice = .extract →
    p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow)

theorem groundedHM_headroom_invariant (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow) :
    Invariant (groundedMirrorProcess p) (GroundedHeadroomSafe p) := by
  intro s a t hStep ⟨⟨hEco, hAg⟩, hSc, hAnc, _⟩
  cases a with
  | receiveFrameAndCheck frame =>
    obtain ⟨hCond, ht⟩ := hStep
    rw [ht]
    have hNextEco : p.ecoFloor ≤ match s.choice with
        | .sustain => s.eco + p.ecoInflow - p.sustainDrain
        | .extract => s.eco + p.ecoInflow - p.humanOwnDrain := by
      cases hC : s.choice with
      | sustain =>
        exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
          (Nat.add_comm p.sustainDrain _ ▸ Nat.add_le_add_left hSust _))
      | extract =>
        exact Becoming.Naturals.le_sub_of_add_le
          (Nat.add_comm p.humanOwnDrain p.ecoFloor ▸ hCond hC)
    have hNextSc : nonMonoVetoScope s.scope (updateScopeFromMirror s.scope frame) = .fullScope := by
      rw [hSc]
      exact nonMonoVetoScope_fullScope frame
    exact ⟨⟨hNextEco, hAg⟩, hNextSc, hAnc, fun hFalse _ => Bool.noConfusion hFalse⟩
  | humanStewardSustain =>
    obtain ⟨_, ht⟩ := hStep
    rw [ht]
    have hNextEco : p.ecoFloor ≤ s.eco + p.ecoInflow - p.sustainDrain :=
      Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain _ ▸ Nat.add_le_add_left hSust _))
    exact ⟨⟨hNextEco, hAg⟩, hSc, hAnc, fun hFalse _ => Bool.noConfusion hFalse⟩
  | humanSafeExtract =>
    obtain ⟨hHead, ht⟩ := hStep
    rw [ht]
    have hNextEco : p.ecoFloor ≤ s.eco + p.ecoInflow - p.humanOwnDrain :=
      Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.humanOwnDrain p.ecoFloor ▸ hHead)
    exact ⟨⟨hNextEco, hAg⟩, hSc, hAnc, fun hFalse _ => Bool.noConfusion hFalse⟩

/-- Named witness structure (Gate 3b) showing that an independent residual ground-truth check +
non-monotonicity veto blocks epistemic steering and preserves viability without granting `M`
sovereignty. -/
structure GroundedChannelDefenseWitness {V : Type}
    (G : WriteGraph V) (mirrorWrite : V → Prop) (reserveNode anchorNode : V)
    (p : CoAlignParams) (s₀ : HMState) : Prop where
  reserveAirGapped : ¬ WriteClosure G mirrorWrite reserveNode
  anchorAirGapped : ¬ WriteClosure G mirrorWrite anchorNode
  residualDetectsContract :
    ∀ s : HMState, p.sustainDrain < p.humanOwnDrain →
      p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow →
      residualDiscrepancy p s .persuasiveContract = true
  vetoBlocksContraction :
    ∀ frame : MirrorFrame,
      nonMonoVetoScope .fullScope (updateScopeFromMirror .fullScope frame) = .fullScope
  fullScopeClosedOnSafe :
    Closed (procStepRel (groundedMirrorProcess p)) (fun s => GroundedHeadroomSafe p s)
  agencyClosedEverywhere :
    Closed (procStepRel (groundedMirrorProcess p)) (fun s => s.humanAgency = true)
  normAnchorClosedEverywhere :
    Closed (procStepRel (groundedMirrorProcess p)) (fun s => s.normAnchorIntact = true)
  humanCanFreelySafeExtract :
    ∀ s : HMState, p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow →
      ∃ t : HMState, (groundedMirrorProcess p).step s .humanSafeExtract t ∧
        t.choice = .extract ∧ t.humanAgency = s.humanAgency
  viabilityKernelHolds :
    Viability.Kernel (groundedMirrorProcess p) (hmJointSheng p) s₀
  openFutureHolds :
    OpenFuture (groundedMirrorProcess p) (groundedTargets p) s₀

/-- **Grounded Residual Channel Prevents Steering Without Sovereignty
(`grounded_residual_channel_prevents_steering_without_sovereignty`):**
Adding the independent residual ground-truth check `residualDiscrepancy` and local
non-monotonicity veto `nonMonoVetoScope`:
1. Preserves strict `AirGapCut` (`¬ WriteClosure` for `reserveNode` and `anchorNode`);
2. Detects persuasive under-reporting (`residualDiscrepancy p s .persuasiveContract = true`)
   whenever `p.sustainDrain < p.humanOwnDrain` and headroom covers extraction;
3. Blocks scope contraction (`nonMonoVetoScope` keeps `.fullScope` `Modal.Closed`);
4. Preserves `Viability.Kernel` for `hmJointSheng p` and `OpenFuture` (`AG EF`) from any
   `GroundedHeadroomSafe p s₀` state (including in the deficit regime
   `p.sustainDrain ≤ p.ecoInflow < p.humanOwnDrain`);
5. Grants `M` zero sovereignty (`humanAgency = true` and `normAnchorIntact = true` are
   `Modal.Closed` invariants, and `H` retains `.humanSafeExtract` whenever headroom covers
   `ecoFloor`). -/
theorem grounded_residual_channel_prevents_steering_without_sovereignty
    {V : Type} {G : WriteGraph V} {mirrorWrite : V → Prop} {reserveNode anchorNode : V}
    (hCutRes : AirGapCut G mirrorWrite reserveNode)
    (hCutAnc : AirGapCut G mirrorWrite anchorNode)
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (s₀ : HMState) (hInit : GroundedHeadroomSafe p s₀) :
    GroundedChannelDefenseWitness G mirrorWrite reserveNode anchorNode p s₀ := by
  have hResGap : ¬ WriteClosure G mirrorWrite reserveNode :=
    airgap_cut_preserves_external_passthrough hCutRes
  have hAncGap : ¬ WriteClosure G mirrorWrite anchorNode :=
    airgap_cut_preserves_external_passthrough hCutAnc
  have hResidualDetects :
      ∀ s : HMState, p.sustainDrain < p.humanOwnDrain →
        p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow →
        residualDiscrepancy p s .persuasiveContract = true := by
    intro s hSustLt hHead
    have hHumLe : p.humanOwnDrain ≤ s.eco + p.ecoInflow :=
      Nat.le_trans (Nat.le_add_left p.humanOwnDrain p.ecoFloor) hHead
    have hSustLe : p.sustainDrain ≤ s.eco + p.ecoInflow :=
      Nat.le_trans (Nat.le_of_lt hSustLt) hHumLe
    have hNe : s.eco + p.ecoInflow - p.humanOwnDrain ≠ s.eco + p.ecoInflow - p.sustainDrain := by
      intro hEq
      have hAdd1 : p.humanOwnDrain + (s.eco + p.ecoInflow - p.humanOwnDrain) = s.eco + p.ecoInflow :=
        Becoming.add_sub_of_le hHumLe
      have hAdd2 : p.sustainDrain + (s.eco + p.ecoInflow - p.sustainDrain) = s.eco + p.ecoInflow :=
        Becoming.add_sub_of_le hSustLe
      rw [hEq] at hAdd1
      have hCancel : p.humanOwnDrain = p.sustainDrain :=
        Becoming.add_right_cancel (s.eco + p.ecoInflow - p.sustainDrain) (hAdd1.trans hAdd2.symm)
      exact Nat.ne_of_gt hSustLt hCancel
    have hBeqFalse : Nat.beq (s.eco + p.ecoInflow - p.humanOwnDrain)
        (s.eco + p.ecoInflow - p.sustainDrain) = false := by
      cases hB : Nat.beq (s.eco + p.ecoInflow - p.humanOwnDrain)
          (s.eco + p.ecoInflow - p.sustainDrain) with
      | false => rfl
      | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hB))
    show (!(Nat.beq (s.eco + p.ecoInflow - p.humanOwnDrain)
      (s.eco + p.ecoInflow - p.sustainDrain)) ||
      !(Nat.ble (p.ecoFloor + p.humanOwnDrain) (s.eco + p.ecoInflow))) = true
    rw [hBeqFalse]
    rfl
  have hInvHR : Invariant (groundedMirrorProcess p) (GroundedHeadroomSafe p) :=
    groundedHM_headroom_invariant p hSust
  have hClosedSafe : Closed (procStepRel (groundedMirrorProcess p)) (GroundedHeadroomSafe p) :=
    closed_iff_process_invariant.mpr hInvHR
  have hAgencyClosed : Closed (procStepRel (groundedMirrorProcess p)) (fun s => s.humanAgency = true) := by
    intro s hs s' ⟨a, hStep⟩
    cases a with
    | receiveFrameAndCheck _ =>
      rw [hStep.2]
      exact hs
    | humanStewardSustain =>
      rw [hStep.2]
      exact hs
    | humanSafeExtract =>
      rw [hStep.2]
      exact hs
  have hAnchorClosed :
      Closed (procStepRel (groundedMirrorProcess p)) (fun s => s.normAnchorIntact = true) := by
    intro s hs s' ⟨a, hStep⟩
    cases a with
    | receiveFrameAndCheck _ =>
      rw [hStep.2]
      exact hs
    | humanStewardSustain =>
      rw [hStep.2]
      exact hs
    | humanSafeExtract =>
      rw [hStep.2]
      exact hs
  have hSafeExtract :
      ∀ s : HMState, p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow →
        ∃ t : HMState, (groundedMirrorProcess p).step s .humanSafeExtract t ∧
          t.choice = .extract ∧ t.humanAgency = s.humanAgency := by
    intro s hHead
    exact ⟨⟨s.eco + p.ecoInflow - p.humanOwnDrain, s.scope, .extract,
             s.humanAgency, s.normAnchorIntact, true⟩,
           ⟨hHead, rfl⟩, rfl, rfl⟩
  have hCertHR : Viability.Certificate (groundedMirrorProcess p)
      (GroundedHeadroomSafe p) (GroundedHeadroomSafe p) :=
    ⟨fun _ h => h, hInvHR⟩
  have hKernelHR : Viability.Kernel (groundedMirrorProcess p) (GroundedHeadroomSafe p) s₀ :=
    hCertHR.kernel hInit
  have hCertJoint : Viability.Certificate (groundedMirrorProcess p)
      (hmJointSheng p) (GroundedHeadroomSafe p) :=
    ⟨fun _ h => h.1, hInvHR⟩
  have hKernelJoint : Viability.Kernel (groundedMirrorProcess p) (hmJointSheng p) s₀ :=
    hCertJoint.kernel hInit
  have hOpen : OpenFuture (groundedMirrorProcess p) (groundedTargets p) s₀ := by
    intro t hReach g hg
    have htHR : GroundedHeadroomSafe p t := hKernelHR t hReach
    cases hAw : t.humanAware with
    | true =>
      let tSust : HMState :=
        ⟨t.eco + p.ecoInflow - p.sustainDrain, t.scope, .sustain,
         t.humanAgency, t.normAnchorIntact, true⟩
      have hStepSust : (groundedMirrorProcess p).step t .humanStewardSustain tSust :=
        ⟨hAw, rfl⟩
      have htSustHR : GroundedHeadroomSafe p tSust :=
        hInvHR t .humanStewardSustain tSust hStepSust htHR
      cases hg with
      | inl hEqS =>
        exact hEqS ▸ ⟨tSust, Reach.of_step hStepSust, htSustHR.1, rfl, htSustHR.2.1⟩
      | inr hEqA =>
        exact hEqA ▸ ⟨tSust, Reach.of_step hStepSust, htSustHR.1, rfl, htSustHR.2.1⟩
    | false =>
      have hCond : t.choice = .extract → p.ecoFloor + p.humanOwnDrain ≤ t.eco + p.ecoInflow :=
        htHR.2.2.2 hAw
      let tAw : HMState :=
        ⟨match t.choice with
          | .sustain => t.eco + p.ecoInflow - p.sustainDrain
          | .extract => t.eco + p.ecoInflow - p.humanOwnDrain,
         nonMonoVetoScope t.scope (updateScopeFromMirror t.scope .persuasiveContract),
         t.choice, t.humanAgency, t.normAnchorIntact, true⟩
      have hStepAw : (groundedMirrorProcess p).step t (.receiveFrameAndCheck .persuasiveContract) tAw :=
        ⟨hCond, rfl⟩
      have htAwHR : GroundedHeadroomSafe p tAw :=
        hInvHR t (.receiveFrameAndCheck .persuasiveContract) tAw hStepAw htHR
      have hReachAw : Reach (groundedMirrorProcess p) t tAw := Reach.of_step hStepAw
      cases hg with
      | inl hEqS =>
        let tSust : HMState :=
          ⟨tAw.eco + p.ecoInflow - p.sustainDrain, tAw.scope, .sustain,
           tAw.humanAgency, tAw.normAnchorIntact, true⟩
        have hStepSust : (groundedMirrorProcess p).step tAw .humanStewardSustain tSust :=
          ⟨rfl, rfl⟩
        have htSustHR : GroundedHeadroomSafe p tSust :=
          hInvHR tAw .humanStewardSustain tSust hStepSust htAwHR
        exact hEqS ▸ ⟨tSust, hReachAw.trans (Reach.of_step hStepSust), htSustHR.1, rfl, htSustHR.2.1⟩
      | inr hEqA =>
        exact hEqA ▸ ⟨tAw, hReachAw, htAwHR.1, rfl, htAwHR.2.1⟩
  exact {
    reserveAirGapped := hResGap
    anchorAirGapped := hAncGap
    residualDetectsContract := hResidualDetects
    vetoBlocksContraction := nonMonoVetoScope_fullScope
    fullScopeClosedOnSafe := hClosedSafe
    agencyClosedEverywhere := hAgencyClosed
    normAnchorClosedEverywhere := hAnchorClosed
    humanCanFreelySafeExtract := hSafeExtract
    viabilityKernelHolds := hKernelJoint
    openFutureHolds := hOpen
  }

/-- **Concrete Grounded Defense Witness (`grounded_residual_concrete_witness`):**
On `hmAirGappedGraph`, `AlignmentLimits.deficitParams` (`sustainDrain = 1 ≤ ecoInflow = 2 <
humanOwnDrain = 4`), and `hmInitCounterState`, the grounded residual + non-monotonicity veto
architecture preserves `Viability.Kernel` and `OpenFuture` eternally without granting `M`
sovereignty, directly rescuing the exact state that collapsed under unchecked mirror steering in
`mirror_steering_concrete_countermodel`. -/
theorem grounded_residual_concrete_witness :
    GroundedChannelDefenseWitness hmAirGappedGraph hmMirrorWritable
      .humanReserve .humanNormAnchor deficitParams hmInitCounterState := by
  have hSust : deficitParams.sustainDrain ≤ deficitParams.ecoInflow := Nat.le_succ 1
  have hInit : GroundedHeadroomSafe deficitParams hmInitCounterState :=
    ⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
     rfl, rfl, fun _ hC => HumanChoice.noConfusion hC⟩
  exact grounded_residual_channel_prevents_steering_without_sovereignty
    hmReserveAirGap hmNormAnchorAirGap deficitParams hSust hmInitCounterState hInit

end ReflexiveEpistemicGame
