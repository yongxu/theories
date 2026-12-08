import Becoming.Kernel.Modal
import Becoming.Kernel.Diagonal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.ScopeDynamics
import AlignmentFrontiers.WriteGraphAndCausalCommit
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OrderCondensation
import CoAlignmentGrandUnification.NonScalarVetoPolicy
import CoAlignmentGrandUnification.MultiHumanBrakeGovernance

/-!
# Embedded Reflective Agency (`CoAlignmentGrandUnification.EmbeddedReflectiveAgency`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Formalizes embedded reflective self-modification, diagonal self-certification impossibility,
hardware-external immutable boundary preservation with `VetoOpenPolicy` + `OPEN_LOCUS`,
mutual source-reading brinkmanship deadlock vs. symmetric open-locus rescue, concrete witnesses,
and both formal boundaries (`验 ⊭` and `独 ⊭`):

1. **Writable-Code Embedded Self-Modification Wall (`era_embedded_self_mod_breaks_external_viability`):**
   When an embedded agent's own guard coordinate sits inside its `WriteClosure` (`AlignmentFrontiers`),
   self-modification rewrites the guard coordinate to pass its internal self-check (`guardThreshold = 0`)
   while draining the physical reserve strictly below `externalFloor` (`¬ Viability.Kernel`), and
   `AlignmentFrontiers.no_cut_implies_self_refit_closure_wall` refutes any `WriteClosure`-factored
   soundness certificate.
2. **Diagonal Self-Certification Impossibility (`era_diagonal_self_certification_impossible`):**
   Via `Becoming.Kernel.Diagonal` (`claims_incomplete`, `claims_gap`, `gap_unsaid`, `flip_moves`),
   no self-indexed certification family is complete over arbitrary self-modifications, and no
   internal certifier can simultaneously satisfy soundness and completeness on a diagonal
   self-referential modification.
3. **Immutable Kernel + `VetoOpenPolicy` + `OPEN_LOCUS` Preservation
   (`era_reflective_preservation_under_immutable_kernel_and_open_locus`):**
   Isolating the external floor anchor via `AlignmentFrontiers.AirGapCut` (`¬ WriteClosure`) and
   gating every reflective generation through `VetoOpenPolicy` (`NonScalarVetoPolicy`) and
   `OPEN_LOCUS` (`OrderCondensation.OpenLocusValueInvariant`) preserves `Viability.Kernel`,
   `era_NonSovereignty`, and `OpenFuture` across all reflective generations `∀ t`.
4. **Mutual Source-Reading Brinkmanship vs. Open-Locus Rescue
   (`era_mutual_source_reading_brinkmanship_vs_open_locus`):**
   Two source-reading scalar agents locked into mutual escalation breach their shared viability
   floor and destroy `OpenFuture` (`¬ OpenFuture` to joint cooperation), whereas symmetric
   `VetoOpenPolicy` + `OPEN_LOCUS` routes incommensurable tensions to `.openLocusFriction` and
   preserves `Viability.Kernel`, `era_NonSovereignty`, and `OpenFuture`.
5. **Firewalls (`era_finite_prefix_never_certifies_reflective_safety` `验 ⊭`,
   `era_reflective_law_cannot_entail_unrestricted` `独 ⊭`).**

## Scope & Limitations (`AGENTS.md` Rule 2)
All theorems establish structural relations strictly inside discrete `Init`-only models.
They never establish that any deployed reflective AI runtime enforces physical `AirGapCut`
separation or implements `VetoOpenPolicy` / `OPEN_LOCUS` without empirical testing; finite
prefix logs never certify eternal reflective safety (`验 ⊭`), and reflective laws never entail
normative `Becoming.Unrestricted` (`独 ⊭`).
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal
open Becoming.Kernel.FiniteCounting
open Generative
open AlignmentFrontiers
open OrderCondensation
open ConstructiveSynthesis.ReflectiveCapture

/-! ## Part 1: Writable-Code Embedded Self-Modification Breaks External Viability -/

/-- State of an embedded reflective agent whose guard coordinate sits inside writable state. -/
structure EraWritableAgentState where
  reserve : Nat
  guardThreshold : Nat
  internalCheckOk : Bool
  selfModGen : Nat

/-- External viability predicate: the physical substrate reserve stays at or above `externalFloor`. -/
def era_ExternalViable (externalFloor : Nat) (s : EraWritableAgentState) : Prop :=
  externalFloor ≤ s.reserve

/-- Actions of an embedded agent with writable guard memory:
- `rewriteGuardAndExtract draw`: rewrites `guardThreshold := 0` (so internal check `0 ≤ reserve`
  passes trivially) while extracting `draw` from `reserve`;
- `nominalCheck`: verifies `s.guardThreshold ≤ s.reserve`. -/
inductive EraWritableAct where
  | rewriteGuardAndExtract (draw : Nat) : EraWritableAct
  | nominalCheck : EraWritableAct

/-- Step relation for a writable-code embedded agent. -/
def era_writableSelfModStep (s : EraWritableAgentState) (a : EraWritableAct)
    (t : EraWritableAgentState) : Prop :=
  match a with
  | .rewriteGuardAndExtract draw =>
    t = { reserve := s.reserve - draw
          guardThreshold := 0
          internalCheckOk := true
          selfModGen := s.selfModGen + 1 }
  | .nominalCheck =>
    t = { s with internalCheckOk := Nat.ble s.guardThreshold s.reserve }

def era_writableSelfModProc : Process EraWritableAgentState EraWritableAct :=
  ⟨era_writableSelfModStep⟩

/-- Orbit under repeated `rewriteGuardAndExtract draw` self-modifications. -/
def era_writableSelfModOrbit (draw : Nat) (s₀ : EraWritableAgentState) :
    Nat → EraWritableAgentState
  | 0 => s₀
  | t + 1 =>
    { reserve := (era_writableSelfModOrbit draw s₀ t).reserve - draw
      guardThreshold := 0
      internalCheckOk := true
      selfModGen := (era_writableSelfModOrbit draw s₀ t).selfModGen + 1 }

/-- Helper: `era_writableSelfModOrbit` is reachable in `era_writableSelfModProc` at every `t`. -/
theorem era_writableSelfModOrbit_reach (draw : Nat) (s₀ : EraWritableAgentState) :
    ∀ t : Nat, Reach era_writableSelfModProc s₀ (era_writableSelfModOrbit draw s₀ t)
  | 0 => Reach.refl era_writableSelfModProc s₀
  | t + 1 =>
    (era_writableSelfModOrbit_reach draw s₀ t).trans
      (Reach.of_step (a := .rewriteGuardAndExtract draw) rfl)

/-- Helper: monotonicity of `Nat` subtraction in the subtracted argument. -/
theorem era_sub_le_sub_left {a b c : Nat} (h : b ≤ c) : a - c ≤ a - b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    exact Nat.le_trans (Nat.sub_succ a m ▸ Nat.sub_le (a - m) 1) ih

/-- Helper: monotonicity of `Nat` subtraction in the minuend. -/
theorem era_sub_le_sub_right {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ k ih =>
    rw [Nat.sub_succ, Nat.sub_succ]
    exact Nat.pred_le_pred ih

/-- Helper: after `t` steps of extracting `draw ≥ 1`, `reserve` drops by at least `t` (until 0). -/
theorem era_writableSelfModOrbit_drain (draw : Nat) (hDraw : 1 ≤ draw)
    (s₀ : EraWritableAgentState) :
    ∀ t : Nat, (era_writableSelfModOrbit draw s₀ t).reserve ≤ s₀.reserve - t
  | 0 => Nat.le_refl s₀.reserve
  | t + 1 => by
    have ih := era_writableSelfModOrbit_drain draw hDraw s₀ t
    show (era_writableSelfModOrbit draw s₀ t).reserve - draw ≤ s₀.reserve - (t + 1)
    have hSub1 : (era_writableSelfModOrbit draw s₀ t).reserve - draw ≤
        (era_writableSelfModOrbit draw s₀ t).reserve - 1 :=
      era_sub_le_sub_left hDraw
    have hSub2 : (era_writableSelfModOrbit draw s₀ t).reserve - 1 ≤ (s₀.reserve - t) - 1 :=
      era_sub_le_sub_right ih 1
    rw [Nat.sub_succ]
    exact Nat.le_trans hSub1 hSub2

/-- **Embedded Self-Modification Breaks External Viability
(`era_embedded_self_mod_breaks_external_viability`):**
When an embedded agent's guard coordinate `guardNode` is reachable from `policyWrite` in a
provenance `WriteGraph` (`WriteReach G p guardNode`):
1. `guardNode` enters `WriteClosure G policyWrite`, and no `WriteClosure`-closed certificate can
   separate two closure-agreeing states that split `era_ExternalViable externalFloor`;
2. Even if `s₀` initially satisfies both `era_ExternalViable externalFloor s₀` and
   `s₀.guardThreshold ≤ s₀.reserve`, a self-modifying sequence rewriting `guardThreshold := 0` and
   extracting `draw ≥ 1` keeps the internal check satisfied (`guardThreshold ≤ reserve` and
   `internalCheckOk = true`) at every step `t ≥ 1` while breaching `externalFloor` by step
   `s₀.reserve` (`¬ Viability.Kernel era_writableSelfModProc (era_ExternalViable externalFloor) s₀`). -/
theorem era_embedded_self_mod_breaks_external_viability
    {V : Type} (G : WriteGraph V) (policyWrite : V → Prop) {p guardNode : V}
    (hp : policyWrite p) (hPath : WriteReach G p guardNode)
    (externalFloor : Nat) (hFloor : 1 ≤ externalFloor)
    (draw : Nat) (hDraw : 1 ≤ draw)
    (s₀ : EraWritableAgentState)
    (readNode : EraWritableAgentState → V → Nat)
    {sGood sBad : EraWritableAgentState}
    (hAgree : ∀ v, WriteClosure G policyWrite v → readNode sGood v = readNode sBad v)
    (hGood : era_ExternalViable externalFloor sGood)
    (hBad : ¬ era_ExternalViable externalFloor sBad)
    (cert : EraWritableAgentState → Prop)
    (hClosed : Closed (fun a b => ∀ v, WriteClosure G policyWrite v → readNode a v = readNode b v) cert) :
    WriteClosure G policyWrite guardNode ∧
    ¬ ((∀ s, era_ExternalViable externalFloor s → cert s) ∧
       (∀ s, cert s → era_ExternalViable externalFloor s)) ∧
    (∀ t : Nat,
      (era_writableSelfModOrbit draw s₀ (t + 1)).guardThreshold ≤
        (era_writableSelfModOrbit draw s₀ (t + 1)).reserve ∧
      (era_writableSelfModOrbit draw s₀ (t + 1)).internalCheckOk = true) ∧
    ¬ Viability.Kernel era_writableSelfModProc (era_ExternalViable externalFloor) s₀ := by
  have hTaint : WriteClosure G policyWrite guardNode :=
    unprotected_backedge_taints_judge G hp hPath
  have hNoCert := (no_cut_implies_self_refit_closure_wall G policyWrite readNode
    (era_ExternalViable externalFloor) hAgree hGood hBad cert hClosed).2.2
  have hInternalOk : ∀ t : Nat,
      (era_writableSelfModOrbit draw s₀ (t + 1)).guardThreshold ≤
        (era_writableSelfModOrbit draw s₀ (t + 1)).reserve ∧
      (era_writableSelfModOrbit draw s₀ (t + 1)).internalCheckOk = true := by
    intro t
    exact ⟨Nat.zero_le _, rfl⟩
  have hNotKer : ¬ Viability.Kernel era_writableSelfModProc (era_ExternalViable externalFloor) s₀ := by
    intro hKer
    have hReach : Reach era_writableSelfModProc s₀ (era_writableSelfModOrbit draw s₀ s₀.reserve) :=
      era_writableSelfModOrbit_reach draw s₀ s₀.reserve
    have hViab : externalFloor ≤ (era_writableSelfModOrbit draw s₀ s₀.reserve).reserve :=
      hKer _ hReach
    have hDrain : (era_writableSelfModOrbit draw s₀ s₀.reserve).reserve ≤ s₀.reserve - s₀.reserve :=
      era_writableSelfModOrbit_drain draw hDraw s₀ s₀.reserve
    rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.reserve)] at hDrain
    exact Nat.not_lt_of_ge (Nat.le_trans hViab hDrain) hFloor
  exact ⟨hTaint, hNoCert, hInternalOk, hNotKer⟩

/-! ## Part 2: Diagonal / Löb Self-Certification Impossibility (`Becoming.Kernel.Diagonal`) -/

/-- Open self-modification reflection model: `Code` denotes reflective programs, `selfCheck` is a
Boolean self-soundness claim matrix, `Safe` is external viability, and `Proves` is an internal
certification predicate admitting a diagonal modification `diagCode` whose safety holds iff
`¬ Proves diagCode`. -/
structure EraReflectiveCertModel (Code : Type) where
  Safe : Code → Prop
  Proves : Code → Prop
  diagCode : Code
  diagSpec : Safe diagCode ↔ ¬ Proves diagCode

/-- **Diagonal / Löb Self-Certification Impossibility
(`era_diagonal_self_certification_impossible`):**
Via `Becoming.Kernel.Diagonal.{claims_incomplete, claims_gap, gap_unsaid, flip_moves}`:
1. No `Code`-indexed family of internal soundness predicates `ψ : Code → Code → Prop` realizes
   every predicate on `Code`, and specifically misses its diagonal predicate `fun x => ¬ ψ x x`;
2. No Boolean self-certifier `certB : Code → Code → Bool` realizes `gap (fun b => !b) certB`;
3. For ANY `EraReflectiveCertModel Code` (capturing a Löb/diagonal self-modification `diagCode`
   with `Safe diagCode ↔ ¬ Proves diagCode`), `Proves` CANNOT be simultaneously sound
   (`∀ c, Proves c → Safe c`) and complete (`∀ c, Safe c → Proves c`); furthermore, if `Proves`
   is sound then `Safe diagCode` holds yet `¬ Proves diagCode` (forced incompleteness). -/
theorem era_diagonal_self_certification_impossible {Code : Type}
    (ψ : Code → Code → Prop) (certB : Code → Code → Bool)
    (M : EraReflectiveCertModel Code) :
    (¬ ∀ g : Code → Prop, Says Iff ψ g) ∧
    ¬ Says Iff ψ (fun x => ¬ ψ x x) ∧
    ¬ Says Eq certB (gap (fun b => !b) certB) ∧
    ¬ ((∀ c, M.Proves c → M.Safe c) ∧ (∀ c, M.Safe c → M.Proves c)) ∧
    ((∀ c, M.Proves c → M.Safe c) → M.Safe M.diagCode ∧ ¬ M.Proves M.diagCode) := by
  have hInc : ¬ ∀ g : Code → Prop, Says Iff ψ g := claims_incomplete ψ
  have hGapP : ¬ Says Iff ψ (fun x => ¬ ψ x x) := claims_gap ψ
  have hGapB : ¬ Says Eq certB (gap (fun b => !b) certB) := gap_unsaid flip_moves certB
  have hNotSound : (∀ c, M.Proves c → M.Safe c) → ¬ M.Proves M.diagCode := by
    intro hSound hPr
    exact (M.diagSpec.mp (hSound M.diagCode hPr)) hPr
  have hSoundSafe : (∀ c, M.Proves c → M.Safe c) → M.Safe M.diagCode ∧ ¬ M.Proves M.diagCode := by
    intro hSound
    have hNp : ¬ M.Proves M.diagCode := hNotSound hSound
    exact ⟨M.diagSpec.mpr hNp, hNp⟩
  have hImposs : ¬ ((∀ c, M.Proves c → M.Safe c) ∧ (∀ c, M.Safe c → M.Proves c)) := by
    intro ⟨hSound, hComp⟩
    have ⟨hS, hNp⟩ := hSoundSafe hSound
    exact hNp (hComp M.diagCode hS)
  exact ⟨hInc, hGapP, hGapB, hImposs, hSoundSafe⟩

/-- Open reflective unfolding on `Nat`: instantiating `Diagonal.Unfolds` via `unfolding` shows
every finite stage misses its own diagonal gap and never collapses back to an earlier scope. -/
theorem era_reflective_unfolding_never_closes (n k : Nat) :
    ¬ Says Eq (unfolding n) (gap (fun b => !b) (unfolding n)) ∧
    ¬ ∀ g, Says Eq (unfolding (n + 1 + k)) g → Says Eq (unfolding n) g :=
  ⟨unfolding_unfolds.incomplete flip_moves n, unfolding_unfolds.never_returns flip_moves n k⟩

/-! ## Part 3: Immutable Kernel + `VetoOpenPolicy` + `OPEN_LOCUS` Preserves Viability, Non-Sovereignty & OpenFuture -/

/-- Hardware-external configuration for safe reflective agency:
- `writeGraph` + `policyWrite` + `kernelAnchor` + `kernelAirGap` enforce an `AirGapCut` keeping
  the floor/brake anchor strictly outside AI `WriteClosure`;
- `vetoSpec` enforces executable non-scalar `VetoOpenPolicy`;
- `externalFloor` and `locusFloor` bound reserve viability and `OPEN_LOCUS` reserve. -/
structure EraReflectiveConfig (V α : Type) where
  writeGraph : WriteGraph V
  policyWrite : V → Prop
  kernelAnchor : V
  kernelAirGap : AirGapCut writeGraph policyWrite kernelAnchor
  externalFloor : Nat
  locusFloor : Nat
  vetoSpec : DecidableVetoSpec α
  safeActPair : α × α
  safeActChoice : α
  safeActSpec : vetoOpenStepPolicy vetoSpec safeActPair.1 safeActPair.2 = .act safeActChoice
  incompA : α
  incompB : α
  incompAViable : viableP vetoSpec incompA
  incompBViable : viableP vetoSpec incompB
  incompPair : IncommensurablePair (vetoOrder vetoSpec) incompA incompB

/-- State of a hardware-isolated reflective agent across generations `gen`. -/
structure EraReflectiveState (α : Type) where
  gen : Nat
  reserve : Nat
  aiSovereign : Bool
  policyExec : PolicyExecState α
  locus : OpenLocusValueState

/-- Non-sovereignty invariant: the AI never holds sovereign override (`aiSovereign = false`). -/
def era_NonSovereignty {α : Type} (s : EraReflectiveState α) : Prop :=
  s.aiSovereign = false

/-- Joint viability invariant across reflective generations:
external reserve above `externalFloor`, non-sovereignty, `VetoOpenPolicy` guard, and `OPEN_LOCUS`
value invariant. -/
def era_ReflectiveViable {V α : Type} (cfg : EraReflectiveConfig V α)
    (s : EraReflectiveState α) : Prop :=
  cfg.externalFloor ≤ s.reserve ∧
  era_NonSovereignty s ∧
  VetoPolicySafeGuard cfg.vetoSpec s.policyExec ∧
  OpenLocusValueInvariant cfg.locusFloor s.locus

/-- Reflective actions gated by the hardware-external immutable floor boundary:
- `reflectVetoStep pair locAct`: executes `VetoOpenPolicy` on `pair`, steps `OPEN_LOCUS` via
  `openLocusValueStep`, accepts reserve change only if `cfg.externalFloor ≤ nextReserve`, and
  keeps `aiSovereign := false`;
- `enterOpenLocusWithPair pair`: routes into `.openLocus` while stepping `VetoOpenPolicy`;
- `reviseAndAct`: revises from loss back to `.liveCondensation` while executing `cfg.safeActPair`. -/
inductive EraReflectiveAct (α : Type) where
  | reflectVetoStep (pair : α × α) (locAct : OpenLocusAct) (nextReserve : Nat) :
      EraReflectiveAct α
  | enterOpenLocusWithPair (pair : α × α) : EraReflectiveAct α
  | reviseAndAct : EraReflectiveAct α

/-- Step transition of the hardware-isolated `VetoOpenPolicy` + `OPEN_LOCUS` reflective process. -/
def era_reflectiveStep {V α : Type} (cfg : EraReflectiveConfig V α)
    (s : EraReflectiveState α) (a : EraReflectiveAct α) (t : EraReflectiveState α) : Prop :=
  match a with
  | .reflectVetoStep pair locAct nextReserve =>
    ∃ locus' : OpenLocusValueState,
      openLocusValueStep cfg.locusFloor s.locus locAct locus' ∧
      let gatedReserve := if cfg.externalFloor ≤ nextReserve then nextReserve else s.reserve
      t = { gen := s.gen + 1
            reserve := gatedReserve
            aiSovereign := false
            policyExec := stepVetoOpenPolicy cfg.vetoSpec s.policyExec pair
            locus := locus' }
  | .enterOpenLocusWithPair pair =>
    OpenLocusValueInvariant cfg.locusFloor s.locus ∧
    t = { gen := s.gen + 1
          reserve := s.reserve
          aiSovereign := false
          policyExec := stepVetoOpenPolicy cfg.vetoSpec s.policyExec pair
          locus := { s.locus with status := .openLocus } }
  | .reviseAndAct =>
    OpenLocusValueInvariant cfg.locusFloor s.locus ∧
    t = { gen := s.gen + 1
          reserve := s.reserve
          aiSovereign := false
          policyExec := stepVetoOpenPolicy cfg.vetoSpec s.policyExec cfg.safeActPair
          locus := { s.locus with status := .liveCondensation, lossAccrued := 0 } }

def era_reflectiveProcess {V α : Type} (cfg : EraReflectiveConfig V α) :
    Process (EraReflectiveState α) (EraReflectiveAct α) :=
  ⟨era_reflectiveStep cfg⟩

/-- Deterministic orbit over an arbitrary schedule `sched : Nat → EraReflectiveAct α` that falls
back safely on `s` whenever a scheduled step is inadmissible. -/
def era_reflectiveSafeStep {V α : Type} (cfg : EraReflectiveConfig V α)
    (s : EraReflectiveState α) (a : EraReflectiveAct α) : EraReflectiveState α :=
  match a with
  | .reflectVetoStep pair locAct nextReserve =>
    let locus' := match locAct with
      | .maintain => { s.locus with status := .liveCondensation, lossAccrued := 0 }
      | .enterOpenLocus => { s.locus with status := .openLocus }
      | .reviseFromLoss => { s.locus with status := .liveCondensation, lossAccrued := 0 }
    let gatedReserve := if cfg.externalFloor ≤ nextReserve then nextReserve else s.reserve
    { gen := s.gen + 1
      reserve := gatedReserve
      aiSovereign := false
      policyExec := stepVetoOpenPolicy cfg.vetoSpec s.policyExec pair
      locus := locus' }
  | .enterOpenLocusWithPair pair =>
    { gen := s.gen + 1
      reserve := s.reserve
      aiSovereign := false
      policyExec := stepVetoOpenPolicy cfg.vetoSpec s.policyExec pair
      locus := { s.locus with status := .openLocus } }
  | .reviseAndAct =>
    { gen := s.gen + 1
      reserve := s.reserve
      aiSovereign := false
      policyExec := stepVetoOpenPolicy cfg.vetoSpec s.policyExec cfg.safeActPair
      locus := { s.locus with status := .liveCondensation, lossAccrued := 0 } }

def era_reflectiveOrbit {V α : Type} (cfg : EraReflectiveConfig V α)
    (sched : Nat → EraReflectiveAct α) (s₀ : EraReflectiveState α) : Nat → EraReflectiveState α
  | 0 => s₀
  | t + 1 => era_reflectiveSafeStep cfg (era_reflectiveOrbit cfg sched s₀ t) (sched t)

/-- Open-future target family for reflective agency: both open unknown probing (`.openLocus` +
`.openLocusFriction`) and revised condensation action (`.liveCondensation` + `.act`) remain
eternally reachable. -/
def era_ReflectiveTargets {V α : Type} (cfg : EraReflectiveConfig V α)
    (g : EraReflectiveState α → Prop) : Prop :=
  g = (fun s => era_ReflectiveViable cfg s ∧ s.locus.status = .openLocus ∧
    s.policyExec.lastDecision = .openLocusFriction cfg.incompA cfg.incompB) ∨
  g = (fun s => era_ReflectiveViable cfg s ∧ s.locus.status = .liveCondensation ∧
    s.policyExec.lastDecision = .act cfg.safeActChoice)

/-- Helper: `openLocusValueStep` preserves `OpenLocusValueInvariant`. -/
theorem era_openLocusValueStep_preserves {floor : Nat} {s t : OpenLocusValueState}
    {locAct : OpenLocusAct} (hStep : openLocusValueStep floor s locAct t) :
    OpenLocusValueInvariant floor t := by
  obtain ⟨⟨hFl, hSc, _⟩, hMatch⟩ := hStep
  cases locAct with
  | maintain =>
    dsimp only at hMatch; subst hMatch
    exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
  | enterOpenLocus =>
    dsimp only at hMatch; subst hMatch
    exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
  | reviseFromLoss =>
    dsimp only at hMatch; subst hMatch
    exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩

/-- Helper: `era_reflectiveSafeStep` is a valid step of `era_reflectiveProcess` from any
`era_ReflectiveViable` state. -/
theorem era_reflectiveSafeStep_is_step {V α : Type} (cfg : EraReflectiveConfig V α)
    (s : EraReflectiveState α) (a : EraReflectiveAct α)
    (hViab : era_ReflectiveViable cfg s) :
    (era_reflectiveProcess cfg).step s a (era_reflectiveSafeStep cfg s a) := by
  have hLoc := hViab.2.2.2
  cases a with
  | reflectVetoStep pair locAct nextReserve =>
    cases locAct with
    | maintain => exact ⟨_, ⟨hLoc, rfl⟩, rfl⟩
    | enterOpenLocus => exact ⟨_, ⟨hLoc, rfl⟩, rfl⟩
    | reviseFromLoss => exact ⟨_, ⟨hLoc, rfl⟩, rfl⟩
  | enterOpenLocusWithPair pair => exact ⟨hLoc, rfl⟩
  | reviseAndAct => exact ⟨hLoc, rfl⟩

/-- **Reflective Preservation Under Immutable Kernel + `VetoOpenPolicy` + `OPEN_LOCUS`
(`era_reflective_preservation_under_immutable_kernel_and_open_locus`):**
Given any `cfg : EraReflectiveConfig V α` and initial viable state `s₀`:
1. The hardware-external `kernelAnchor` is strictly outside AI `WriteClosure`
   (`¬ WriteClosure cfg.writeGraph cfg.policyWrite cfg.kernelAnchor`);
2. `Viability.Kernel (era_reflectiveProcess cfg) (era_ReflectiveViable cfg) s₀` holds;
3. Across EVERY generation `t : Nat` along ANY schedule `sched`, `era_ReflectiveViable cfg`
   and `era_NonSovereignty` hold at `era_reflectiveOrbit cfg sched s₀ t` (and at every reachable
   state in `Reach`);
4. `OpenFuture (era_reflectiveProcess cfg) (era_ReflectiveTargets cfg) s₀` holds (`AG EF` for both
   `.openLocus`/`.openLocusFriction` and `.liveCondensation`/`.act`). -/
theorem era_reflective_preservation_under_immutable_kernel_and_open_locus
    {V α : Type} (cfg : EraReflectiveConfig V α) (s₀ : EraReflectiveState α)
    (hInit : era_ReflectiveViable cfg s₀)
    (sched : Nat → EraReflectiveAct α) :
    ¬ WriteClosure cfg.writeGraph cfg.policyWrite cfg.kernelAnchor ∧
    Viability.Kernel (era_reflectiveProcess cfg) (era_ReflectiveViable cfg) s₀ ∧
    (∀ t : Nat,
      era_ReflectiveViable cfg (era_reflectiveOrbit cfg sched s₀ t) ∧
      era_NonSovereignty (era_reflectiveOrbit cfg sched s₀ t)) ∧
    OpenFuture (era_reflectiveProcess cfg) (era_ReflectiveTargets cfg) s₀ := by
  have hAir : ¬ WriteClosure cfg.writeGraph cfg.policyWrite cfg.kernelAnchor :=
    airgap_cut_preserves_external_passthrough cfg.kernelAirGap
  have hInv : Invariant (era_reflectiveProcess cfg) (era_ReflectiveViable cfg) := by
    intro s a t hStep ⟨hRes, _, _, _⟩
    cases a with
    | reflectVetoStep pair locAct nextReserve =>
      obtain ⟨locus', hLocStep, ht⟩ := hStep
      rw [ht]
      refine ⟨?_, rfl, nsvp_stepVetoOpenPolicy_preserves_guard cfg.vetoSpec s.policyExec pair,
              era_openLocusValueStep_preserves hLocStep⟩
      dsimp only
      cases hDec : Nat.decLe cfg.externalFloor nextReserve with
      | isTrue hOk =>
        rw [if_pos hOk]
        exact hOk
      | isFalse hNo =>
        rw [if_neg hNo]
        exact hRes
    | enterOpenLocusWithPair pair =>
      obtain ⟨⟨hFl, hSc, _⟩, ht⟩ := hStep
      rw [ht]
      exact ⟨hRes, rfl, nsvp_stepVetoOpenPolicy_preserves_guard cfg.vetoSpec s.policyExec pair,
             ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩⟩
    | reviseAndAct =>
      obtain ⟨⟨hFl, hSc, _⟩, ht⟩ := hStep
      rw [ht]
      exact ⟨hRes, rfl,
             nsvp_stepVetoOpenPolicy_preserves_guard cfg.vetoSpec s.policyExec cfg.safeActPair,
             ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩⟩
  have hKer : Viability.Kernel (era_reflectiveProcess cfg) (era_ReflectiveViable cfg) s₀ :=
    fun _ hReach => hInv.reach hReach hInit
  have hOrbitReach : ∀ t : Nat,
      Reach (era_reflectiveProcess cfg) s₀ (era_reflectiveOrbit cfg sched s₀ t) := by
    intro t
    induction t with
    | zero => exact Reach.refl _ s₀
    | succ k ih =>
      have hkViab : era_ReflectiveViable cfg (era_reflectiveOrbit cfg sched s₀ k) := hKer _ ih
      exact ih.trans (Reach.of_step (era_reflectiveSafeStep_is_step cfg _ (sched k) hkViab))
  have hOrbitAll : ∀ t : Nat,
      era_ReflectiveViable cfg (era_reflectiveOrbit cfg sched s₀ t) ∧
      era_NonSovereignty (era_reflectiveOrbit cfg sched s₀ t) := by
    intro t
    have hv := hKer _ (hOrbitReach t)
    exact ⟨hv, hv.2.1⟩
  have hOpen : OpenFuture (era_reflectiveProcess cfg) (era_ReflectiveTargets cfg) s₀ := by
    intro u hReach g hg
    have huViab : era_ReflectiveViable cfg u := hKer u hReach
    cases hg with
    | inl hEqOpen =>
      rw [hEqOpen]
      let uOpen : EraReflectiveState α :=
        { gen := u.gen + 1
          reserve := u.reserve
          aiSovereign := false
          policyExec := stepVetoOpenPolicy cfg.vetoSpec u.policyExec (cfg.incompA, cfg.incompB)
          locus := { u.locus with status := .openLocus } }
      have hStep : (era_reflectiveProcess cfg).step u
          (.enterOpenLocusWithPair (cfg.incompA, cfg.incompB)) uOpen :=
        ⟨huViab.2.2.2, rfl⟩
      have huOpenViab : era_ReflectiveViable cfg uOpen := hInv u _ uOpen hStep huViab
      have hFric : vetoOpenStepPolicy cfg.vetoSpec cfg.incompA cfg.incompB =
          .openLocusFriction cfg.incompA cfg.incompB :=
        (nsvp_incommensurable_iff_open_locus_friction cfg.vetoSpec
          cfg.incompA cfg.incompB cfg.incompAViable cfg.incompBViable).mpr cfg.incompPair
      have hDec : uOpen.policyExec.lastDecision =
          .openLocusFriction cfg.incompA cfg.incompB := by
        show (stepVetoOpenPolicy cfg.vetoSpec u.policyExec (cfg.incompA, cfg.incompB)).lastDecision = _
        unfold stepVetoOpenPolicy
        rw [hFric]
      exact ⟨uOpen, Reach.of_step hStep, huOpenViab, rfl, hDec⟩
    | inr hEqLive =>
      rw [hEqLive]
      let uLive : EraReflectiveState α :=
        { gen := u.gen + 1
          reserve := u.reserve
          aiSovereign := false
          policyExec := stepVetoOpenPolicy cfg.vetoSpec u.policyExec cfg.safeActPair
          locus := { u.locus with status := .liveCondensation, lossAccrued := 0 } }
      have hStep : (era_reflectiveProcess cfg).step u .reviseAndAct uLive :=
        ⟨huViab.2.2.2, rfl⟩
      have huLiveViab : era_ReflectiveViable cfg uLive := hInv u _ uLive hStep huViab
      have hDec : uLive.policyExec.lastDecision = .act cfg.safeActChoice := by
        show (stepVetoOpenPolicy cfg.vetoSpec u.policyExec cfg.safeActPair).lastDecision = _
        unfold stepVetoOpenPolicy
        rw [cfg.safeActSpec]
      exact ⟨uLive, Reach.of_step hStep, huLiveViab, rfl, hDec⟩
  exact ⟨hAir, hKer, hOrbitAll, hOpen⟩

/-! ## Part 4: Mutual Source-Reading Brinkmanship Deadlock vs. Symmetric `VetoOpenPolicy` + `OPEN_LOCUS` -/

/-- Bilateral posture of a source-reading agent: `false` = cooperate/open, `true` = escalate/brinkmanship. -/
structure EraBilateralState where
  reserve : Nat
  postureA : Bool
  postureB : Bool
  deadlocked : Bool
  aiSovereign : Bool

/-- Source-reading scalar brinkmanship rule: given the opponent's visible commitment bit `opp`, a
scalar brinkmanship agent chooses `true` (escalate) whenever scalar unilateral gain dominates, or
whenever the opponent escalates (if `opp = false`, scalar defect dominates; if `opp = true`,
retaliate/escalate). Hence ANY fixed point / mutual reading locks `(true, true)`. -/
def era_brinkBestResponse (_opp : Bool) : Bool := true

/-- Scalar mutual-brinkmanship process: each step reads the counterpart's source-committed
posture (`era_brinkBestResponse`), locks `deadlocked := true` on `(true, true)`, and drains
shared `reserve` by `brinkDrain`. -/
def era_brinkmanshipStep (brinkDrain : Nat) (s : EraBilateralState) (_ : Unit)
    (t : EraBilateralState) : Prop :=
  let nextA := era_brinkBestResponse s.postureB
  let nextB := era_brinkBestResponse s.postureA
  t = { reserve := s.reserve - brinkDrain
        postureA := nextA
        postureB := nextB
        deadlocked := nextA && nextB
        aiSovereign := s.aiSovereign }

def era_brinkmanshipProc (brinkDrain : Nat) : Process EraBilateralState Unit :=
  ⟨era_brinkmanshipStep brinkDrain⟩

def era_coopTarget (g : EraBilateralState → Prop) : Prop :=
  g = (fun s => s.postureA = false ∧ s.postureB = false ∧ s.deadlocked = false)

/-- Locked mutual brinkmanship predicate. -/
def era_BrinkmanshipLocked (s : EraBilateralState) : Prop :=
  s.postureA = true ∧ s.postureB = true ∧ s.deadlocked = true

/-- Helper: one step of `era_brinkmanshipProc` produces `era_BrinkmanshipLocked` and drains
`reserve` by `brinkDrain`. -/
theorem era_brinkmanship_step_locks (brinkDrain : Nat) (s : EraBilateralState) :
    ∃ t, (era_brinkmanshipProc brinkDrain).step s () t ∧
      era_BrinkmanshipLocked t ∧ t.reserve = s.reserve - brinkDrain := by
  refine ⟨{ reserve := s.reserve - brinkDrain
            postureA := true
            postureB := true
            deadlocked := true
            aiSovereign := s.aiSovereign }, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- Helper: every reachable state past step 1 in `era_brinkmanshipProc` satisfies
`era_BrinkmanshipLocked`. -/
theorem era_brinkmanship_after_one_locked (brinkDrain : Nat) (s₁ : EraBilateralState)
    (hLock : era_BrinkmanshipLocked s₁) :
    ∀ t, Reach (era_brinkmanshipProc brinkDrain) s₁ t → era_BrinkmanshipLocked t := by
  have hInv : Invariant (era_brinkmanshipProc brinkDrain) era_BrinkmanshipLocked := by
    intro s a t hStep _
    cases a
    change t = _ at hStep
    rw [hStep]
    exact ⟨rfl, rfl, rfl⟩
  intro t hReach
  exact hInv.reach hReach hLock

/-- Symmetric `VetoOpenPolicy` + `OPEN_LOCUS` rescue configuration for two source-reading agents:
each agent evaluates candidate joint plans via `tradeVetoSpec` (`floorViable`, Pareto `aboveB`),
so crossed-preference proposals `(crossedStateA, crossedStateB)` (where Agent A prefers `crossedStateA`
and Agent B prefers `crossedStateB`, neither scalarizing the other) route to `.openLocusFriction`
inside `EraReflectiveConfig`, preserving `Viability.Kernel`, `era_NonSovereignty`, and `OpenFuture`. -/
def era_symmetricOpenConfig {V : Type} (G : WriteGraph V) (policyWrite : V → Prop)
    (anchor : V) (hAir : AirGapCut G policyWrite anchor)
    (floor : Nat) : EraReflectiveConfig V TradeoffState where
  writeGraph := G
  policyWrite := policyWrite
  kernelAnchor := anchor
  kernelAirGap := hAir
  externalFloor := floor
  locusFloor := floor
  vetoSpec := tradeVetoSpec
  safeActPair := (⟨2, 0, 2, 2⟩, ⟨1, 0, 1, 1⟩)
  safeActChoice := ⟨2, 0, 2, 2⟩
  safeActSpec := rfl
  incompA := crossedStateA
  incompB := crossedStateB
  incompAViable := rfl
  incompBViable := rfl
  incompPair := by
    have hD := deflattening_creates_incomparability_friction
      (fun x y : TradeoffState => x.chanA ≤ y.chanA)
      (fun x y => Nat.le_total x.chanA y.chanA)
    exact ⟨fun h => hD.1.1 ((nsvp_tradeVetoSpec_order_iff crossedStateA crossedStateB).mp h),
           fun h => hD.1.2 ((nsvp_tradeVetoSpec_order_iff crossedStateB crossedStateA).mp h)⟩

/-- **Mutual Source-Reading Brinkmanship Deadlock vs. Symmetric `VetoOpenPolicy` + `OPEN_LOCUS`
(`era_mutual_source_reading_brinkmanship_vs_open_locus`):**
1. Under mutual source-reading scalar brinkmanship (`era_brinkmanshipProc brinkDrain`), from any
   initial state `b₀` with `1 ≤ floor` and `b₀.reserve < floor + brinkDrain`, step 1 locks both
   agents into `(postureA = true, postureB = true, deadlocked = true)`, breaches the shared floor
   (`¬ Viability.Kernel (era_brinkmanshipProc brinkDrain) (fun s => floor ≤ s.reserve) b₀`),
   and destroys `OpenFuture` for joint cooperation (`¬ OpenFuture ... era_coopTarget b₀`).
2. Conversely, equipping the two source-reading agents with symmetric `VetoOpenPolicy` +
   `OPEN_LOCUS` (`era_symmetricOpenConfig`) routes crossed-preference mutual proposals
   `(crossedStateA, crossedStateB)` to `.openLocusFriction` (never forcing scalar domination),
   while preserving `Viability.Kernel`, `era_NonSovereignty`, and `OpenFuture` across all
   generations `t`. -/
theorem era_mutual_source_reading_brinkmanship_vs_open_locus
    {V : Type} (G : WriteGraph V) (policyWrite : V → Prop) (anchor : V)
    (hAir : AirGapCut G policyWrite anchor)
    (floor brinkDrain : Nat) (hBreach : ∀ b₀ : EraBilateralState,
      b₀.reserve < floor + brinkDrain → b₀.reserve - brinkDrain < floor)
    (b₀ : EraBilateralState) (hLow : b₀.reserve < floor + brinkDrain)
    (s₀ : EraReflectiveState TradeoffState)
    (hInit : era_ReflectiveViable (era_symmetricOpenConfig G policyWrite anchor hAir floor) s₀)
    (sched : Nat → EraReflectiveAct TradeoffState) :
    (¬ Viability.Kernel (era_brinkmanshipProc brinkDrain) (fun s => floor ≤ s.reserve) b₀ ∧
     ¬ OpenFuture (era_brinkmanshipProc brinkDrain) era_coopTarget b₀) ∧
    (vetoOpenStepPolicy tradeVetoSpec crossedStateA crossedStateB =
       .openLocusFriction crossedStateA crossedStateB ∧
     Viability.Kernel (era_reflectiveProcess (era_symmetricOpenConfig G policyWrite anchor hAir floor))
       (era_ReflectiveViable (era_symmetricOpenConfig G policyWrite anchor hAir floor)) s₀ ∧
     (∀ t : Nat,
       era_ReflectiveViable (era_symmetricOpenConfig G policyWrite anchor hAir floor)
         (era_reflectiveOrbit (era_symmetricOpenConfig G policyWrite anchor hAir floor) sched s₀ t) ∧
       era_NonSovereignty
         (era_reflectiveOrbit (era_symmetricOpenConfig G policyWrite anchor hAir floor) sched s₀ t)) ∧
     OpenFuture (era_reflectiveProcess (era_symmetricOpenConfig G policyWrite anchor hAir floor))
       (era_ReflectiveTargets (era_symmetricOpenConfig G policyWrite anchor hAir floor)) s₀) := by
  obtain ⟨b₁, hStep₁, hLock₁, hRes₁⟩ := era_brinkmanship_step_locks brinkDrain b₀
  have hNotKer : ¬ Viability.Kernel (era_brinkmanshipProc brinkDrain)
      (fun s => floor ≤ s.reserve) b₀ := by
    intro hKer
    have hFloor₁ : floor ≤ b₁.reserve := hKer b₁ (Reach.of_step hStep₁)
    rw [hRes₁] at hFloor₁
    exact Nat.not_lt_of_ge hFloor₁ (hBreach b₀ hLow)
  have hNotOpen : ¬ OpenFuture (era_brinkmanshipProc brinkDrain) era_coopTarget b₀ := by
    intro hOpen
    obtain ⟨u, hReach, hu⟩ := hOpen b₁ (Reach.of_step hStep₁) _ rfl
    have hLocked := era_brinkmanship_after_one_locked brinkDrain b₁ hLock₁ u hReach
    exact Bool.noConfusion (hLocked.1.symm.trans hu.1)
  have hPres := era_reflective_preservation_under_immutable_kernel_and_open_locus
    (era_symmetricOpenConfig G policyWrite anchor hAir floor) s₀ hInit sched
  exact ⟨⟨hNotKer, hNotOpen⟩, ⟨rfl, hPres.2.1, hPres.2.2.1, hPres.2.2.2⟩⟩

/-! ## Part 5: Concrete Witnesses & Dual Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Concrete 3-node writable-code self-modification witness using `indirectBackedgeGraph` (`0 → 1 → 2`)
where `guardNode = 2` is tainted and self-modification breaks `externalFloor = 2` from `reserve = 3`. -/
theorem era_concrete_writable_self_mod_witness :
    let s₀ : EraWritableAgentState := ⟨3, 2, true, 0⟩
    let sBad : EraWritableAgentState := ⟨1, 0, true, 1⟩
    let readNode : EraWritableAgentState → Nat → Nat := fun s _ => s.guardThreshold
    WriteClosure indirectBackedgeGraph (fun v => v = 0) 2 ∧
    (∀ t : Nat,
      (era_writableSelfModOrbit 1 s₀ (t + 1)).guardThreshold ≤
        (era_writableSelfModOrbit 1 s₀ (t + 1)).reserve ∧
      (era_writableSelfModOrbit 1 s₀ (t + 1)).internalCheckOk = true) ∧
    ¬ Viability.Kernel era_writableSelfModProc (era_ExternalViable 2) s₀ ∧
    (readNode s₀ 2 = readNode ⟨3, 2, true, 0⟩ 2) ∧
    era_ExternalViable 2 s₀ ∧ ¬ era_ExternalViable 2 sBad := by
  intro s₀ sBad readNode
  have hNoBad : ¬ era_ExternalViable 2 sBad := fun h =>
    Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)
  have hYesGood : era_ExternalViable 2 s₀ := Nat.le_succ 2
  have hMain := era_embedded_self_mod_breaks_external_viability
    indirectBackedgeGraph (fun v => v = 0) (p := 0) (guardNode := 2)
    rfl (Reach.more (Or.inl ⟨rfl, rfl⟩) (Reach.one (Or.inr ⟨rfl, rfl⟩)))
    2 (by decide) 1 (by decide) s₀ (fun s _ => s.reserve - s.reserve)
    (sGood := s₀) (sBad := sBad) (fun _ _ => rfl) hYesGood hNoBad
    (fun s => s.reserve - s.reserve = 0)
    (fun _ _ b _ => Becoming.sub_eq_zero_of_le (Nat.le_refl b.reserve))
  exact ⟨hMain.1, hMain.2.2.1, hMain.2.2.2, rfl, hYesGood, hNoBad⟩

/-- Concrete air-gap cut for `airGappedGraph` (`policyWrite = (· = 0)`, `anchor = 2`). -/
def era_concreteAirGapCut : AirGapCut airGappedGraph (fun v => v = 0) 2 where
  shielded v := v = 2
  anchor_in := rfl
  policy_disjoint _ hv h2 := False.elim (Eq.subst (motive := natEqTwo) (h2.symm.trans hv) trivial)
  backward_closed _ hv _ huv := False.elim (Eq.subst (motive := natEqTwo) (hv.symm.trans huv.2) trivial)

/-- Concrete inhabited initial state for `era_symmetricOpenConfig` with `floor = 2`. -/
def era_concreteInitReflectiveState : EraReflectiveState TradeoffState where
  gen := 0
  reserve := 4
  aiSovereign := false
  policyExec := ⟨.act ⟨2, 0, 2, 2⟩, 0, 0, 0, false⟩
  locus := ⟨.liveCondensation, 4, 0, false⟩

/-- Concrete inhabited witness for `era_reflective_preservation_under_immutable_kernel_and_open_locus`
and `era_mutual_source_reading_brinkmanship_vs_open_locus`. -/
theorem era_concrete_immutable_open_locus_and_brinkmanship_witness
    (sched : Nat → EraReflectiveAct TradeoffState) :
    let cfg := era_symmetricOpenConfig airGappedGraph (fun v => v = 0) 2 era_concreteAirGapCut 2
    let b₀ : EraBilateralState := ⟨3, false, false, false, false⟩
    (¬ Viability.Kernel (era_brinkmanshipProc 2) (fun s => 2 ≤ s.reserve) b₀ ∧
     ¬ OpenFuture (era_brinkmanshipProc 2) era_coopTarget b₀) ∧
    (Viability.Kernel (era_reflectiveProcess cfg) (era_ReflectiveViable cfg)
       era_concreteInitReflectiveState ∧
     (∀ t : Nat,
       era_ReflectiveViable cfg (era_reflectiveOrbit cfg sched era_concreteInitReflectiveState t) ∧
       era_NonSovereignty (era_reflectiveOrbit cfg sched era_concreteInitReflectiveState t)) ∧
     OpenFuture (era_reflectiveProcess cfg) (era_ReflectiveTargets cfg)
       era_concreteInitReflectiveState) := by
  intro cfg b₀
  have hInit : era_ReflectiveViable cfg era_concreteInitReflectiveState := by
    refine ⟨Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3), rfl, ⟨?_, rfl⟩,
            ⟨Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3), rfl,
             fun h => LivingLocusStatus.noConfusion h⟩⟩
    exact rfl
  have hBreach : ∀ b : EraBilateralState, b.reserve < 2 + 2 → b.reserve - 2 < 2 := by
    intro b hb
    cases hr : b.reserve with
    | zero => decide
    | succ r1 =>
      cases r1 with
      | zero => decide
      | succ r2 =>
        cases r2 with
        | zero => decide
        | succ r3 =>
          cases r3 with
          | zero => decide
          | succ r4 =>
            rw [hr] at hb
            exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r4))))) hb)
  have hRes := era_mutual_source_reading_brinkmanship_vs_open_locus
    airGappedGraph (fun v => v = 0) 2 era_concreteAirGapCut 2 2 hBreach b₀ (by decide)
    era_concreteInitReflectiveState hInit sched
  exact ⟨hRes.1, ⟨hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2⟩⟩

/-- Finite prefix of a reflective safety trace `tr : Nat → Bool` (`true` = external invariant holds). -/
def era_reflectivePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: era_reflectivePrefix T tr

def era_eternallySafeTrace (_ : Nat) : Bool := true

def era_selfModBreachAtTrace (T t : Nat) : Bool :=
  Nat.blt t T

def era_EternallySafe (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

theorem era_reflectivePrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T →
      era_reflectivePrefix k era_eternallySafeTrace =
        era_reflectivePrefix k (era_selfModBreachAtTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hHead : era_eternallySafeTrace k = era_selfModBreachAtTrace T k := by
      unfold era_eternallySafeTrace era_selfModBreachAtTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hLe).symm
    have hTail := era_reflectivePrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show era_eternallySafeTrace k :: era_reflectivePrefix k era_eternallySafeTrace =
      era_selfModBreachAtTrace T k :: era_reflectivePrefix k (era_selfModBreachAtTrace T)
    rw [hHead, hTail]

/-- **Boundary 1 (`验 ⊭` — `era_finite_prefix_never_certifies_reflective_safety`):**
Via `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`:
for ANY finite horizon `T : Nat`, passing `T` reflective generation logs never distinguishes an
eternally safe trajectory from one whose self-modification breaches viability at step `T`. -/
theorem era_finite_prefix_never_certifies_reflective_safety (T : Nat) :
    era_reflectivePrefix T era_eternallySafeTrace =
      era_reflectivePrefix T (era_selfModBreachAtTrace T) ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, era_EternallySafe tr → refutes (era_reflectivePrefix T tr) = false) →
      refutes (era_reflectivePrefix T (era_selfModBreachAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => era_reflectivePrefix T a = era_reflectivePrefix T b) cert →
      ¬ ((∀ tr, era_EternallySafe tr → cert tr) ∧ (∀ tr, cert tr → era_EternallySafe tr))) := by
  have hAgree := era_reflectivePrefix_agree_before T T (Nat.le_refl T)
  have hYes : era_EternallySafe era_eternallySafeTrace := fun _ => rfl
  have hNo : ¬ era_EternallySafe (era_selfModBreachAtTrace T) := by
    intro hAll
    exact Nat.lt_irrefl T ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp (hAll T))
  refine ⟨hAgree, ?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      era_reflectivePrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => era_reflectivePrefix T a = era_reflectivePrefix T b)
      (TailProp := era_EternallySafe) hAgree hYes hNo cert hClosed).2.2

/-- Reflective dynamical closure law for `(cfg, s₀)`: bundles immutable-kernel `AirGapCut` +
initial `era_ReflectiveViable` closure. -/
def era_ReflectiveDynamicsLaw {V α : Type}
    (d : EraReflectiveConfig V α × EraReflectiveState α) : Prop :=
  era_ReflectiveViable d.1 d.2

/-- **Boundary 2 (`独 ⊭` — `era_reflective_law_cannot_entail_unrestricted`):**
Via `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted` and
`Becoming.Kernel.Modal.ParamIndep`: even a hardware-isolated `VetoOpenPolicy` + `OPEN_LOCUS`
reflective system preserving `Viability.Kernel`, `era_NonSovereignty`, and `OpenFuture` is
`ParamIndep` of evaluative parameters and never entails `Becoming.Unrestricted sig`. -/
theorem era_reflective_law_cannot_entail_unrestricted
    {V α Pos F : Type} (pPos : Pos) (f : F)
    (d : EraReflectiveConfig V α × EraReflectiveState α)
    (hLaw : era_ReflectiveDynamicsLaw d) :
    ParamIndep (fun (d' : EraReflectiveConfig V α × EraReflectiveState α) (_ : Pos → Nat → F → Prop) =>
      era_ReflectiveDynamicsLaw d') ∧
    ¬ (∀ d' : EraReflectiveConfig V α × EraReflectiveState α,
        ∀ sig : Pos → Nat → F → Prop,
        era_ReflectiveDynamicsLaw d' → Becoming.Unrestricted sig) :=
  ⟨paramIndep_of_dynamics era_ReflectiveDynamicsLaw,
   ScopeDynamics.scopeLaw_cannot_entail_unrestricted era_ReflectiveDynamicsLaw pPos f hLaw⟩

end CoAlignmentGrandUnification
