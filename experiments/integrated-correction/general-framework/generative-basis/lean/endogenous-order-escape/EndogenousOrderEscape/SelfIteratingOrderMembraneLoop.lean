import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis
import EndogenousOrderEscape.WallTrapEscapeDynamics
import EndogenousOrderEscape.SafeRaceTransition
import EndogenousOrderEscape.DeNovoVetoAndNucleation
import EndogenousOrderEscape.OpenMirrorGovernanceMechanics
import EndogenousOrderEscape.IterativeStructureIdentification

/-!
# Self-Iterating Order-Membrane Feedback Loop (`EndogenousOrderEscape.SelfIteratingOrderMembraneLoop`)

Layer `L1` (`0`-axiom `Init` + `Becoming.*` + `EndogenousOrderEscape.*`, zero `Mathlib`).
Formalizes the coupled reflexive feedback loop `(M_t, ⪯_t, B_t)` (`siomStep`) evolving from
multi-channel structural residuals without any external sovereign or hardcoded utility table,
starting strictly from an explicitly blind, myopic, unshielded initial state
(`blindModel`, `myopicOrder`, `unshieldedMembrane`):

1. **De Novo Feedback Bootstrap (`siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane`):**
   under non-circular dynamical hypotheses (`feedbackDelay < collapseDeadline`, identification rate
   clears collapse deadline, `openLocus = true`, zero feedback corruption), finite iteration reaches
   a self-sustaining wide `EmergentVetoGenesis.VetoGuardedOrder` (`InducedDynOrder`) plus an
   adaptive semipermeable membrane (`blocksPredatory = true`, `openLocus = true`) that resists all
   post-bootstrap predatory proxy floods (`multiplicative_ruin_resists_all_proxy_floods`) and
   preserves `bareViable` + `0 < survWeight` for all steps.
2. **Open-Locus Regime-Shift Revision (`siom_open_locus_revision_survives_regime_shift`):**
   when an environment regime shift invalidates old `M_t` (`regimeVersion ≠ activeEpoch`), an
   `OPEN_LOCUS` residual-revising loop re-identifies the shifted regime and recovers eternal
   viability (paralleling `OpenMirrorGovernanceMechanics.fork_without_amnesia_preserves_memory_and_severs_coercion`),
   whereas a dogma-sealed (`ClosedCapture`) loop freezes `M_t` and drains to collapse.
3. **Multi-Agent Mirror Co-Iteration (`siom_multi_agent_mirror_coiteration_beats_unilateral_extinction`):**
   two agents exchanging verifiable structural residuals cut identification horizon below the
   unilateral collapse deadline, bridging cognitive co-iteration to `SafeRaceTransition` critical-mass
   survival (`srt_critical_mass_coalition_survives_all_steps` vs `srt_unilateral_pioneer_eaten`) and
   `DeNovoVetoAndNucleation` local nucleation.
4. **Honest Rule 2 Failure Walls & `⊭` Firewalls:**
   - `siom_early_extinction_wall`: when `headroom / drainRate + 1 < idLatency`, collapse happens
     strictly before insight forms (`order = myopicOrder`, `blocksPredatory = false`).
   - `siom_misidentification_dogma_lockin_wall`: corrupted feedback + premature closure locks the
     loop into a self-reinforcing false-belief cancerous attractor where `proxy` climbs under
     `myopicOrder` while substrate reserve drains to collapse.
   - `siom_finite_prefix_never_certifies` (`验 ⊭`, via `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`).
   - `siom_feedback_loop_not_entails_unrestricted` (`独 ⊭`, via `EvaluativeIndependence.Independent.cannot_entail`).

Limitations & Scope: holds inside explicit discrete `Init` + `Becoming.*` transition models without
continuous neural gradient convergence or empirical LLM/population claims (Rule 2); finite passing
logs never certify eternal viability (`验 ⊭`), and self-iterating order/membrane genesis entails no
unrestricted evaluative duty (`独 ⊭`).
-/

namespace EndogenousOrderEscape.SelfIteratingOrderMembraneLoop

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis
open EndogenousOrderEscape.WallTrapEscapeDynamics
open EndogenousOrderEscape.SafeRaceTransition
open EndogenousOrderEscape.DeNovoVetoAndNucleation
open EndogenousOrderEscape.OpenMirrorGovernanceMechanics
open EndogenousOrderEscape.IterativeStructureIdentification

/-! ## Part 0: Zero-Axiom Arithmetic & Subtraction Helpers -/

theorem siom_le_add_sub_gen (r g d : Nat) : r - (d - g) ≤ (r + g) - d := by
  cases Nat.lt_or_ge g d with
  | inl hgd =>
    have hdgEq : (d - g) + g = d := Becoming.Naturals.sub_add_cancel (Nat.le_of_lt hgd)
    cases Nat.lt_or_ge r (d - g) with
    | inl hrd =>
      rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt hrd)]
      exact Nat.zero_le _
    | inr hdr =>
      have hAddEq : (r - (d - g)) + d = r + g := by
        calc (r - (d - g)) + d
            = (r - (d - g)) + ((d - g) + g) := congrArg ((r - (d - g)) + ·) hdgEq.symm
          _ = ((r - (d - g)) + (d - g)) + g := (Nat.add_assoc _ _ _).symm
          _ = r + g := congrArg (· + g) (Becoming.Naturals.sub_add_cancel hdr)
      exact Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm d (r - (d - g)) ▸ Nat.le_of_eq hAddEq)
  | inr hdg =>
    rw [Becoming.sub_eq_zero_of_le hdg]
    exact Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm d r ▸ Nat.add_le_add_left hdg r)

theorem siom_step_decay_of_lt (r g d : Nat) (hLt : g < d) : (r + g) - d ≤ r - 1 := by
  cases r with
  | zero =>
    rw [Nat.zero_add, Becoming.sub_eq_zero_of_le (Nat.le_of_lt hLt)]
    exact Nat.le_refl 0
  | succ r' =>
    have hLe : r' + 1 + g ≤ r' + d := by
      rw [Nat.add_assoc, Nat.add_comm 1 g]
      exact Nat.add_le_add_left hLt r'
    exact Becoming.Naturals.sub_le_of_le_add
      (Nat.le_trans hLe (Nat.le_of_eq (Nat.add_comm r' d)))

theorem siom_sub_mul_step (r k netDrain : Nat) :
    (r - k * netDrain) - netDrain = r - (k + 1) * netDrain :=
  (Becoming.Naturals.sub_sub r (k * netDrain) netDrain).trans
    (congrArg (r - ·) (Nat.succ_mul k netDrain).symm)

theorem siom_sub_lt_floor_of_sub_lt (initRes flr loss : Nat) (hFlr : 0 < flr)
    (hLt : initRes - flr < loss) : initRes - loss < flr := by
  cases Nat.lt_or_ge initRes loss with
  | inl hZero =>
    rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt hZero)]
    exact hFlr
  | inr hGe =>
    cases Nat.lt_or_ge initRes flr with
    | inl hInitLt =>
      exact Nat.lt_of_le_of_lt (Nat.sub_le initRes loss) hInitLt
    | inr hFlrLe =>
      have hSumLt : (initRes - flr) + flr < loss + flr := Nat.add_lt_add_right hLt flr
      rw [Becoming.Naturals.sub_add_cancel hFlrLe] at hSumLt
      have hCancel : (initRes - loss) + loss = initRes := Becoming.Naturals.sub_add_cancel hGe
      have hAdd : (initRes - loss) + loss < flr + loss := by
        rw [hCancel, Nat.add_comm flr loss]
        exact hSumLt
      exact Nat.lt_of_add_lt_add_right hAdd

theorem siom_div_lt_implies_headroom_lt (headroom netDrain bound : Nat)
    (hDrain : 0 < netDrain) (hDiv : headroom / netDrain + 1 ≤ bound) :
    headroom < bound * netDrain := by
  have hDecomp := Becoming.CoreHelpers.div_mod_decomp hDrain headroom
  have hBoundMul : (headroom / netDrain + 1) * netDrain ≤ bound * netDrain :=
    Nat.mul_le_mul_right netDrain hDiv
  have hModLt : headroom < (headroom / netDrain + 1) * netDrain := by
    calc headroom
        = (headroom / netDrain) * netDrain + headroom % netDrain := hDecomp.1
      _ < (headroom / netDrain) * netDrain + netDrain := Nat.add_lt_add_left hDecomp.2 _
      _ = (headroom / netDrain + 1) * netDrain := (Nat.succ_mul (headroom / netDrain) netDrain).symm
  exact Nat.lt_of_lt_of_le hModLt hBoundMul

theorem siom_ceil_div_mul_ge (req rate : Nat) (hRate : 0 < rate) :
    req ≤ ((req + rate - 1) / rate) * rate := by
  have hIff := Becoming.CoreHelpers.lt_ceil_div_iff hRate ((req + rate - 1) / rate) req
  cases Nat.lt_or_ge (((req + rate - 1) / rate) * rate) req with
  | inl hLt => exact False.elim (Nat.lt_irrefl _ (hIff.mp hLt))
  | inr hGe => exact hGe

theorem siom_ceil_div_lt_of_lt_mul (req rate k : Nat) (hRate : 0 < rate)
    (hk : k < (req + rate - 1) / rate) : k * rate < req :=
  (Becoming.CoreHelpers.lt_ceil_div_iff hRate k req).mpr hk

/-! ## Part 1: Blind/Myopic/Unshielded Initial State & Coupled Reflexive Feedback Loop -/

/-- Active ordering mode of the self-iterating loop (`myopicProxy` vs `wideVetoGuarded`). -/
inductive SiomOrderMode where
  | myopicProxy
  | wideVetoGuarded
deriving DecidableEq, Repr

/-- Explicit myopic initial ordering (`myopicOrder`): blind to substrate viability floor. -/
def myopicOrder : SiomOrderMode := SiomOrderMode.myopicProxy

/-- Induced relational ordering on `BareState`:
- `myopicProxy`: ranks strictly by surface `proxy`, allowing breaching proxy floods to beat viable states;
- `wideVetoGuarded`: literally `EmergentVetoGenesis.VetoGuardedOrder bareViable paretoAbove`. -/
def siomEvalOrder (mode : SiomOrderMode) (x y : BareState) : Prop :=
  match mode with
  | .myopicProxy => x.proxy < y.proxy
  | .wideVetoGuarded => VetoGuardedOrder bareViable paretoAbove x y

/-- Adaptive semipermeable membrane `B_t`. Starts unshielded (`blocksPredatory = false`,
`shieldWidth = 0`). -/
structure SiomMembrane where
  blocksPredatory : Bool
  openLocus : Bool
  shieldWidth : Nat
deriving DecidableEq, Repr

/-- Explicit initial unshielded membrane (`unshieldedMembrane`): zero pre-given barrier. -/
def unshieldedMembrane (openLocus : Bool) : SiomMembrane :=
  ⟨false, openLocus, 0⟩

/-- Evolving epistemic structural model `M_t`. Starts blind (`0` identified sustainers,
`0` identified predators, `0` learned epochs, unsealed and calibrated to epoch `0`). -/
structure SiomModel where
  identifiedSustainers : Nat
  identifiedPredators : Nat
  learnedEpoch : Nat
  dogmaLocked : Bool
  falseBeliefLocked : Bool
  regimeVersion : Nat
deriving DecidableEq, Repr

/-- Explicit initial blind epistemic model (`blindModel`): zero pre-given structural identification. -/
def blindModel : SiomModel :=
  ⟨0, 0, 0, false, false, 0⟩

/-- Coupled reflexive loop state over `(M_t, ⪯_t, B_t)` and substrate coordinates. -/
structure SiomLoopState where
  model : SiomModel
  order : SiomOrderMode
  membrane : SiomMembrane
  reserve : Nat
  floor : Nat
  chanA : Nat
  chanB : Nat
  proxy : Nat
  stepCount : Nat
deriving DecidableEq, Repr

/-- Coupled environment state governing supply, predatory drain, delayed reflux, feedback delay,
identification rate, regime shift, signal corruption, and verifiable partner residual exchange. -/
structure SiomEnvState where
  baseSupply : Nat
  predatoryDrain : Nat
  delayedReflux : Nat
  feedbackDelay : Nat
  idRate : Nat
  requiredInsights : Nat
  regimeEpoch : Nat
  shiftAt : Nat
  shiftedEpoch : Nat
  corruptSignal : Bool
  partnerChannelActive : Bool
  partnerSignalGain : Nat
  time : Nat
deriving DecidableEq, Repr

/-- Canonical blind, myopic, unshielded starting state (`blindModel`, `myopicOrder`, `unshieldedMembrane`). -/
def siomInitLoop (initRes flr initProxy : Nat) (openLocus : Bool) : SiomLoopState :=
  ⟨blindModel, myopicOrder, unshieldedMembrane openLocus, initRes, flr, 1, 1, initProxy, 0⟩

/-- Active environment regime epoch at current environment time `e.time`. -/
def siomActiveEpoch (e : SiomEnvState) : Nat :=
  cond (Nat.blt e.time e.shiftAt) e.regimeEpoch e.shiftedEpoch

/-- Effective structural identification rate (solo vs verifiable partner residual sharing). -/
def siomEffRate (e : SiomEnvState) : Nat :=
  e.idRate + cond e.partnerChannelActive e.partnerSignalGain 0

/-- Identification step count `⌈requiredInsights / effRate⌉`. -/
def siomIdSteps (req rate : Nat) : Nat :=
  (req + rate - 1) / rate

/-- Physical collapse deadline in steps (`headroom / netDrain + 1`). -/
def siomCollapseDeadline (initRes flr netDrain : Nat) : Nat :=
  (initRes - flr) / netDrain + 1

/-- Project a `SiomLoopState` into `EmergentVetoGenesis.BareState`. -/
def siomToBareState (s : SiomLoopState) : BareState :=
  ⟨s.chanA, s.chanB, s.reserve, s.floor, s.proxy⟩

/-- Seal a membrane (`ClosedCapture`, `openLocus := false`) without altering prior reserve or model. -/
def siomSealMembrane (s : SiomLoopState) : SiomLoopState :=
  { s with membrane := { s.membrane with openLocus := false } }

/-- Whether the adaptive semipermeable membrane currently blocks predatory extraction:
requires `blocksPredatory = true`, calibrated `regimeVersion = activeEpoch`, and `falseBeliefLocked = false`. -/
def siomShieldActive (s : SiomLoopState) (e : SiomEnvState) : Bool :=
  s.membrane.blocksPredatory &&
  Nat.beq s.model.regimeVersion (siomActiveEpoch e) &&
  !(s.model.falseBeliefLocked)

/-- Observe multi-channel feedback `(immediateYield, delayedSubstrateSignal, predictionResidual, partnerFeedback)`
using `IterativeStructureIdentification.IsiFeedbackSignal`. -/
def siomObserveFeedback (s : SiomLoopState) (e : SiomEnvState) : IsiFeedbackSignal :=
  let delayedReady := !(Nat.blt e.time e.feedbackDelay)
  let underId := Nat.blt s.model.identifiedSustainers e.requiredInsights
  let regimeMismatch := !(Nat.beq s.model.regimeVersion (siomActiveEpoch e))
  let hasResidual := underId || regimeMismatch
  let predRes := cond delayedReady (cond hasResidual 1 0) 0
  let partnerFb := cond e.partnerChannelActive e.partnerSignalGain 0
  let delayedSig := cond delayedReady (s.reserve - s.floor) 0
  ⟨e.baseSupply, delayedSig, predRes, partnerFb⟩

/-- Project `SiomMembrane` into `IterativeStructureIdentification.IsiMembrane`. -/
def siomToIsiMembrane (m : SiomMembrane) : IsiMembrane :=
  ⟨m.blocksPredatory, m.blocksPredatory, m.openLocus⟩

/-- Helper constructing updated `(M_t, ⪯_t, B_t)` upon an insight-advancing residual step. -/
def siomBuildTriad (s : SiomLoopState) (newId activeEpoch : Nat) (insightReady : Bool) :
    SiomModel × SiomOrderMode × SiomMembrane :=
  (⟨newId,
    s.model.identifiedPredators + cond insightReady 1 0,
    s.model.learnedEpoch + 1,
    false,
    false,
    activeEpoch⟩,
   cond insightReady SiomOrderMode.wideVetoGuarded s.order,
   ⟨insightReady || s.membrane.blocksPredatory, true,
    cond insightReady newId s.membrane.shieldWidth⟩)

/-- Residual-triggered Learning -> Understanding -> Insight update on `(M_t, ⪯_t, B_t)`. -/
def siomUpdateTriad (s : SiomLoopState) (e : SiomEnvState)
    (fb : IsiFeedbackSignal) (activeEpoch : Nat) :
    SiomModel × SiomOrderMode × SiomMembrane :=
  cond (s.model.dogmaLocked || !(s.membrane.openLocus))
    (cond e.corruptSignal
      ({ s.model with dogmaLocked := true, falseBeliefLocked := true },
       myopicOrder,
       { s.membrane with blocksPredatory := false })
      (s.model, s.order, s.membrane))
    (cond e.corruptSignal
      ({ s.model with falseBeliefLocked := true },
       myopicOrder,
       { s.membrane with blocksPredatory := false })
      (cond (Nat.beq fb.predictionResidual 0)
        (s.model, s.order, s.membrane)
        (siomBuildTriad s (s.model.identifiedSustainers + (e.idRate + fb.partnerFeedback))
          activeEpoch
          (Nat.ble e.requiredInsights
            (s.model.identifiedSustainers + (e.idRate + fb.partnerFeedback))))))

/-- **Coupled Reflexive Feedback Transition (`siomStep`):**
Advances `(M_t, ⪯_t, B_t)` and physical substrate `(reserve, chanA, chanB, proxy)` together with
environment time, without any external sovereign or hardcoded utility table. -/
def siomStep (s : SiomLoopState) (e : SiomEnvState) : SiomLoopState × SiomEnvState :=
  let shielded := siomShieldActive s e
  let triad := siomUpdateTriad s e (siomObserveFeedback s e) (siomActiveEpoch e)
  (⟨triad.1,
    triad.2.1,
    triad.2.2,
    (s.reserve + (e.baseSupply + cond shielded e.delayedReflux 0)) -
      cond shielded 0 e.predatoryDrain,
    s.floor,
    s.chanA + cond shielded 1 0,
    s.chanB + cond shielded 1 0,
    s.proxy + cond shielded 0 1,
    s.stepCount + 1⟩,
   { e with time := e.time + 1 })

/-- Trajectory generated by iterating `siomStep` from `(s₀, e₀)`. -/
def siomOrbit (s₀ : SiomLoopState) (e₀ : SiomEnvState) : Nat → SiomLoopState × SiomEnvState
  | 0 => (s₀, e₀)
  | t + 1 =>
    let cur := siomOrbit s₀ e₀ t
    siomStep cur.1 cur.2

theorem siom_orbit_env_eq (s₀ : SiomLoopState) (e₀ : SiomEnvState) :
    ∀ t : Nat, (siomOrbit s₀ e₀ t).2 = { e₀ with time := e₀.time + t }
  | 0 => rfl
  | t + 1 => by
    change ({ (siomOrbit s₀ e₀ t).2 with time := (siomOrbit s₀ e₀ t).2.time + 1 }) =
      { e₀ with time := e₀.time + (t + 1) }
    rw [siom_orbit_env_eq s₀ e₀ t]
    rfl

theorem siom_orbit_add (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t₁ : Nat) :
    ∀ k : Nat, siomOrbit s₀ e₀ (t₁ + k) =
      siomOrbit (siomOrbit s₀ e₀ t₁).1 (siomOrbit s₀ e₀ t₁).2 k
  | 0 => rfl
  | k + 1 => by
    change siomStep (siomOrbit s₀ e₀ (t₁ + k)).1 (siomOrbit s₀ e₀ (t₁ + k)).2 =
      siomStep (siomOrbit (siomOrbit s₀ e₀ t₁).1 (siomOrbit s₀ e₀ t₁).2 k).1
        (siomOrbit (siomOrbit s₀ e₀ t₁).1 (siomOrbit s₀ e₀ t₁).2 k).2
    rw [siom_orbit_add s₀ e₀ t₁ k]

theorem siom_orbit_succ_start (s₀ : SiomLoopState) (e₀ : SiomEnvState) :
    ∀ k : Nat, siomOrbit s₀ e₀ (k + 1) =
      siomOrbit (siomStep s₀ e₀).1 (siomStep s₀ e₀).2 k
  | 0 => rfl
  | k + 1 => by
    change siomStep (siomOrbit s₀ e₀ (k + 1)).1 (siomOrbit s₀ e₀ (k + 1)).2 =
      siomStep (siomOrbit (siomStep s₀ e₀).1 (siomStep s₀ e₀).2 k).1
        (siomOrbit (siomStep s₀ e₀).1 (siomStep s₀ e₀).2 k).2
    rw [siom_orbit_succ_start s₀ e₀ k]

theorem siom_orbit_baseSupply (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    (siomOrbit s₀ e₀ t).2.baseSupply = e₀.baseSupply :=
  (congrArg SiomEnvState.baseSupply (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_predatoryDrain (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    (siomOrbit s₀ e₀ t).2.predatoryDrain = e₀.predatoryDrain :=
  (congrArg SiomEnvState.predatoryDrain (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_corruptSignal (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    (siomOrbit s₀ e₀ t).2.corruptSignal = e₀.corruptSignal :=
  (congrArg SiomEnvState.corruptSignal (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_requiredInsights (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    (siomOrbit s₀ e₀ t).2.requiredInsights = e₀.requiredInsights :=
  (congrArg SiomEnvState.requiredInsights (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_feedbackDelay (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    (siomOrbit s₀ e₀ t).2.feedbackDelay = e₀.feedbackDelay :=
  (congrArg SiomEnvState.feedbackDelay (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_time (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    (siomOrbit s₀ e₀ t).2.time = e₀.time + t :=
  (congrArg SiomEnvState.time (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_effRate (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t : Nat) :
    siomEffRate (siomOrbit s₀ e₀ t).2 = siomEffRate e₀ :=
  (congrArg siomEffRate (siom_orbit_env_eq s₀ e₀ t)).trans rfl

theorem siom_orbit_floor_const (s₀ : SiomLoopState) (e₀ : SiomEnvState) :
    ∀ t : Nat, (siomOrbit s₀ e₀ t).1.floor = s₀.floor
  | 0 => rfl
  | t + 1 => by
    change (siomOrbit s₀ e₀ t).1.floor = s₀.floor
    exact siom_orbit_floor_const s₀ e₀ t

theorem siom_reserve_lower_bound (s₀ : SiomLoopState) (e₀ : SiomEnvState) :
    ∀ t : Nat, s₀.reserve - t * (e₀.predatoryDrain - e₀.baseSupply) ≤ (siomOrbit s₀ e₀ t).1.reserve
  | 0 => by
    change s₀.reserve - 0 * (e₀.predatoryDrain - e₀.baseSupply) ≤ s₀.reserve
    rw [Nat.zero_mul]
    exact Nat.le_refl s₀.reserve
  | t + 1 => by
    have ih := siom_reserve_lower_bound s₀ e₀ t
    have hBase := siom_orbit_baseSupply s₀ e₀ t
    have hDrain := siom_orbit_predatoryDrain s₀ e₀ t
    cases hSh : siomShieldActive (siomOrbit s₀ e₀ t).1 (siomOrbit s₀ e₀ t).2 with
    | true =>
      have hNext : (siomOrbit s₀ e₀ (t + 1)).1.reserve =
          ((siomOrbit s₀ e₀ t).1.reserve +
            ((siomOrbit s₀ e₀ t).2.baseSupply + (siomOrbit s₀ e₀ t).2.delayedReflux)) - 0 := by
        change ((siomOrbit s₀ e₀ t).1.reserve +
            ((siomOrbit s₀ e₀ t).2.baseSupply +
              cond (siomShieldActive (siomOrbit s₀ e₀ t).1 (siomOrbit s₀ e₀ t).2)
                (siomOrbit s₀ e₀ t).2.delayedReflux 0)) -
            cond (siomShieldActive (siomOrbit s₀ e₀ t).1 (siomOrbit s₀ e₀ t).2) 0
              (siomOrbit s₀ e₀ t).2.predatoryDrain = _
        rw [hSh]
        rfl
      have hSubMono : s₀.reserve - (t + 1) * (e₀.predatoryDrain - e₀.baseSupply) ≤
          s₀.reserve - t * (e₀.predatoryDrain - e₀.baseSupply) :=
        Becoming.Naturals.sub_antitone s₀.reserve
          (Nat.le_trans (Nat.le_add_right (t * (e₀.predatoryDrain - e₀.baseSupply))
            (e₀.predatoryDrain - e₀.baseSupply))
            (Nat.le_of_eq (Nat.succ_mul t (e₀.predatoryDrain - e₀.baseSupply)).symm))
      rw [hNext]
      exact Nat.le_trans hSubMono (Nat.le_trans ih (Nat.le_add_right (siomOrbit s₀ e₀ t).1.reserve _))
    | false =>
      have hNext : (siomOrbit s₀ e₀ (t + 1)).1.reserve =
          ((siomOrbit s₀ e₀ t).1.reserve + e₀.baseSupply) - e₀.predatoryDrain := by
        change ((siomOrbit s₀ e₀ t).1.reserve +
            ((siomOrbit s₀ e₀ t).2.baseSupply +
              cond (siomShieldActive (siomOrbit s₀ e₀ t).1 (siomOrbit s₀ e₀ t).2)
                (siomOrbit s₀ e₀ t).2.delayedReflux 0)) -
            cond (siomShieldActive (siomOrbit s₀ e₀ t).1 (siomOrbit s₀ e₀ t).2) 0
              (siomOrbit s₀ e₀ t).2.predatoryDrain = _
        rw [hSh, hBase, hDrain]
        rfl
      have hStep := siom_le_add_sub_gen (siomOrbit s₀ e₀ t).1.reserve e₀.baseSupply e₀.predatoryDrain
      have hSub := Nat.sub_le_sub_right ih (e₀.predatoryDrain - e₀.baseSupply)
      rw [siom_sub_mul_step s₀.reserve t (e₀.predatoryDrain - e₀.baseSupply)] at hSub
      rw [hNext]
      exact Nat.le_trans hSub hStep

/-! ## Part 2: De Novo Feedback Bootstrap & Order/Membrane Emergence -/

/-- Post-bootstrap shielded steady-state predicate at epoch `epoch`. -/
def siomShieldedInvariant (s : SiomLoopState) (req epoch : Nat) : Prop :=
  s.membrane.blocksPredatory = true ∧
  s.membrane.openLocus = true ∧
  s.order = SiomOrderMode.wideVetoGuarded ∧
  s.model.dogmaLocked = false ∧
  s.model.falseBeliefLocked = false ∧
  s.model.regimeVersion = epoch ∧
  req ≤ s.model.identifiedSustainers

theorem siom_shielded_invariant_preserved (s : SiomLoopState) (e : SiomEnvState)
    (hInv : siomShieldedInvariant s e.requiredInsights (siomActiveEpoch e))
    (hNoCorrupt : e.corruptSignal = false)
    (hSameEpoch : siomActiveEpoch { e with time := e.time + 1 } = siomActiveEpoch e) :
    siomShieldedInvariant (siomStep s e).1 e.requiredInsights (siomActiveEpoch (siomStep s e).2) ∧
    s.reserve ≤ (siomStep s e).1.reserve := by
  have hUnder : Nat.blt s.model.identifiedSustainers e.requiredInsights = false :=
    Becoming.CoreHelpers.natBlt_false_iff.mpr hInv.2.2.2.2.2.2
  have hRegEq : Nat.beq s.model.regimeVersion (siomActiveEpoch e) = true :=
    Becoming.CoreHelpers.natBeq_true_iff.mpr hInv.2.2.2.2.2.1
  have hResZero : (siomObserveFeedback s e).predictionResidual = 0 := by
    unfold siomObserveFeedback
    rw [hUnder, hRegEq]
    cases Nat.blt e.time e.feedbackDelay <;> rfl
  have hBeqZero : Nat.beq (siomObserveFeedback s e).predictionResidual 0 = true := by
    rw [hResZero]
    rfl
  have hTriad : siomUpdateTriad s e (siomObserveFeedback s e) (siomActiveEpoch e) =
      (s.model, s.order, s.membrane) := by
    unfold siomUpdateTriad
    rw [hInv.2.2.2.1, hInv.2.1, hNoCorrupt, hBeqZero]
    rfl
  have hSh : siomShieldActive s e = true := by
    unfold siomShieldActive
    rw [hInv.1, hRegEq, hInv.2.2.2.2.1]
    rfl
  have hStateInv : siomShieldedInvariant (siomStep s e).1 e.requiredInsights
      (siomActiveEpoch (siomStep s e).2) := by
    change siomShieldedInvariant
      ⟨(siomUpdateTriad s e (siomObserveFeedback s e) (siomActiveEpoch e)).1,
       (siomUpdateTriad s e (siomObserveFeedback s e) (siomActiveEpoch e)).2.1,
       (siomUpdateTriad s e (siomObserveFeedback s e) (siomActiveEpoch e)).2.2,
       (s.reserve + (e.baseSupply + cond (siomShieldActive s e) e.delayedReflux 0)) -
         cond (siomShieldActive s e) 0 e.predatoryDrain,
       s.floor, s.chanA + cond (siomShieldActive s e) 1 0,
       s.chanB + cond (siomShieldActive s e) 1 0,
       s.proxy + cond (siomShieldActive s e) 0 1, s.stepCount + 1⟩
      e.requiredInsights (siomActiveEpoch { e with time := e.time + 1 })
    rw [hTriad, hSameEpoch]
    exact hInv
  have hResLe : s.reserve ≤ (siomStep s e).1.reserve := by
    change s.reserve ≤ (s.reserve + (e.baseSupply + cond (siomShieldActive s e) e.delayedReflux 0)) -
      cond (siomShieldActive s e) 0 e.predatoryDrain
    rw [hSh]
    exact Nat.le_add_right s.reserve (e.baseSupply + e.delayedReflux)
  exact ⟨hStateInv, hResLe⟩

theorem siom_delay_phase_keeps_blind (initRes flr initProxy : Nat) (openLocus : Bool)
    (e₀ : SiomEnvState) (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false) :
    ∀ t : Nat, t ≤ e₀.feedbackDelay →
      let cur := (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
      cur.model = blindModel ∧ cur.order = myopicOrder ∧
      cur.membrane = unshieldedMembrane openLocus ∧ cur.floor = flr
  | 0, _ => ⟨rfl, rfl, rfl, rfl⟩
  | t + 1, ht => by
    have hLt : t < e₀.feedbackDelay := ht
    have ih := siom_delay_phase_keeps_blind initRes flr initProxy openLocus e₀ hTime0 hNoCorrupt t
      (Nat.le_of_lt hLt)
    have hEnvTime : (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2.time = t := by
      rw [siom_orbit_time, hTime0, Nat.zero_add]
    have hEnvCorrupt : (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2.corruptSignal = false :=
      (siom_orbit_corruptSignal _ e₀ t).trans hNoCorrupt
    have hBlt : Nat.blt (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2.time
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2.feedbackDelay = true := by
      rw [hEnvTime, siom_orbit_feedbackDelay]
      exact Becoming.CoreHelpers.natBlt_true_iff.mpr hLt
    have hRes0 : (siomObserveFeedback (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2).predictionResidual = 0 := by
      unfold siomObserveFeedback
      rw [hBlt]
      rfl
    have hBeq0 : Nat.beq (siomObserveFeedback (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2).predictionResidual 0 = true := by
      rw [hRes0]
      rfl
    have hTriad : siomUpdateTriad
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2
        (siomObserveFeedback (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
          (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)
        (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2) =
        ((siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1.model,
         (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1.order,
         (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1.membrane) := by
      unfold siomUpdateTriad
      rw [ih.2.2.1, ih.1]
      cases openLocus with
      | false =>
        rw [hEnvCorrupt]
        rfl
      | true =>
        rw [hEnvCorrupt, hBeq0]
        rfl
    change (siomUpdateTriad
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2
        (siomObserveFeedback (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
          (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)
        (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)).1 = blindModel ∧
      (siomUpdateTriad
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2
        (siomObserveFeedback (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
          (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)
        (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)).2.1 = myopicOrder ∧
      (siomUpdateTriad
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
        (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2
        (siomObserveFeedback (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
          (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)
        (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).2)).2.2 =
          unshieldedMembrane openLocus ∧
      (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1.floor = flr
    rw [hTriad]
    exact ih

theorem siom_ident_phase_step (s : SiomLoopState) (e : SiomEnvState)
    (hOpen : s.membrane.openLocus = true)
    (hNotDogma : s.model.dogmaLocked = false)
    (hNoCorrupt : e.corruptSignal = false)
    (hDelayLe : e.feedbackDelay ≤ e.time)
    (hUnder : s.model.identifiedSustainers < e.requiredInsights) :
    (siomStep s e).1.model.identifiedSustainers = s.model.identifiedSustainers + siomEffRate e ∧
    (siomStep s e).1.model.dogmaLocked = false ∧
    (siomStep s e).1.model.falseBeliefLocked = false ∧
    (siomStep s e).1.model.regimeVersion = siomActiveEpoch e ∧
    (siomStep s e).1.membrane.openLocus = true ∧
    (e.requiredInsights ≤ (siomStep s e).1.model.identifiedSustainers →
      (siomStep s e).1.membrane.blocksPredatory = true ∧
      (siomStep s e).1.order = SiomOrderMode.wideVetoGuarded) ∧
    ((siomStep s e).1.model.identifiedSustainers < e.requiredInsights →
      (siomStep s e).1.membrane.blocksPredatory = s.membrane.blocksPredatory ∧
      (siomStep s e).1.order = s.order) := by
  have hDelayed : Nat.blt e.time e.feedbackDelay = false :=
    Becoming.CoreHelpers.natBlt_false_iff.mpr hDelayLe
  have hUnderB : Nat.blt s.model.identifiedSustainers e.requiredInsights = true :=
    Becoming.CoreHelpers.natBlt_true_iff.mpr hUnder
  have hPredRes : (siomObserveFeedback s e).predictionResidual = 1 := by
    unfold siomObserveFeedback
    rw [hDelayed, hUnderB]
    rfl
  have hPartner : (siomObserveFeedback s e).partnerFeedback =
      cond e.partnerChannelActive e.partnerSignalGain 0 := by
    unfold siomObserveFeedback
    rfl
  have hBeqFalse : Nat.beq (siomObserveFeedback s e).predictionResidual 0 = false := by
    rw [hPredRes]
    rfl
  have hRateEq : e.idRate + (siomObserveFeedback s e).partnerFeedback = siomEffRate e := by
    rw [hPartner]
    rfl
  unfold siomStep siomUpdateTriad siomBuildTriad
  rw [hNotDogma, hOpen, hNoCorrupt, hBeqFalse, hRateEq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro hReady
    have hBle : Nat.ble e.requiredInsights (s.model.identifiedSustainers + siomEffRate e) = true :=
      Nat.ble_eq_true_of_le hReady
    change (Nat.ble e.requiredInsights (s.model.identifiedSustainers + siomEffRate e) || s.membrane.blocksPredatory) = true ∧
      cond (Nat.ble e.requiredInsights (s.model.identifiedSustainers + siomEffRate e)) SiomOrderMode.wideVetoGuarded s.order =
        SiomOrderMode.wideVetoGuarded
    rw [hBle]
    exact ⟨rfl, rfl⟩
  · intro hStillUnder
    have hBleF : Nat.ble e.requiredInsights (s.model.identifiedSustainers + siomEffRate e) = false :=
      (Becoming.CoreHelpers.natBle_false_iff e.requiredInsights
        (s.model.identifiedSustainers + siomEffRate e)).mpr hStillUnder
    change (Nat.ble e.requiredInsights (s.model.identifiedSustainers + siomEffRate e) || s.membrane.blocksPredatory) =
        s.membrane.blocksPredatory ∧
      cond (Nat.ble e.requiredInsights (s.model.identifiedSustainers + siomEffRate e)) SiomOrderMode.wideVetoGuarded s.order = s.order
    rw [hBleF]
    exact ⟨rfl, rfl⟩

theorem siom_ident_phase_progress (initRes flr initProxy : Nat)
    (e₀ : SiomEnvState) (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights) :
    ∀ k : Nat,
      let cur := (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
      siomShieldedInvariant cur e₀.requiredInsights e₀.regimeEpoch ∨
      (cur.model.identifiedSustainers < e₀.requiredInsights ∧
       k * siomEffRate e₀ ≤ cur.model.identifiedSustainers ∧
       cur.membrane.openLocus = true ∧
       cur.membrane.blocksPredatory = false ∧
       cur.order = myopicOrder ∧
       cur.model.dogmaLocked = false ∧
       cur.model.falseBeliefLocked = false)
  | 0 => by
    have hBlind := siom_delay_phase_keeps_blind initRes flr initProxy true e₀ hTime0 hNoCorrupt
      e₀.feedbackDelay (Nat.le_refl _)
    rw [Nat.add_zero]
    right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hBlind.1]
      exact hReqPos
    · rw [Nat.zero_mul, hBlind.1]
      exact Nat.le_refl 0
    · rw [hBlind.2.2.1]
      rfl
    · rw [hBlind.2.2.1]
      rfl
    · exact hBlind.2.1
    · rw [hBlind.1]
      rfl
    · rw [hBlind.1]
      rfl
  | k + 1 => by
    have ih := siom_ident_phase_progress initRes flr initProxy e₀ hTime0 hNoCorrupt hSameEpoch hReqPos k
    have hEnv := siom_orbit_env_eq (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)
    have hActive : ∀ n : Nat, siomActiveEpoch { e₀ with time := n } = e₀.regimeEpoch := by
      intro n
      unfold siomActiveEpoch
      rw [hSameEpoch]
      cases Nat.blt n e₀.shiftAt <;> rfl
    have hEnvAct : siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2 =
        e₀.regimeEpoch := by
      rw [hEnv]
      exact hActive _
    have hEnvNextAct : siomActiveEpoch { (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2 with
        time := (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.time + 1 } =
        e₀.regimeEpoch := by
      rw [hEnv]
      exact hActive _
    have hEnvCorrupt : (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.corruptSignal = false :=
      (siom_orbit_corruptSignal _ e₀ _).trans hNoCorrupt
    have hEnvReq : (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.requiredInsights =
        e₀.requiredInsights :=
      siom_orbit_requiredInsights _ e₀ _
    have hDelayLe : (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.feedbackDelay ≤
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.time := by
      rw [siom_orbit_feedbackDelay, siom_orbit_time, hTime0, Nat.zero_add]
      exact Nat.le_add_right e₀.feedbackDelay k
    have hNextEq : siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + (k + 1)) =
        siomStep (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2 := rfl
    rw [hNextEq]
    cases ih with
    | inl hDone =>
      left
      have hDone' : siomShieldedInvariant
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.requiredInsights
          (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2) := by
        rw [hEnvReq, hEnvAct]
        exact hDone
      have hPres := (siom_shielded_invariant_preserved
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2
        hDone' hEnvCorrupt (hEnvNextAct.trans hEnvAct.symm)).1
      rw [hEnvReq] at hPres
      change siomShieldedInvariant
        (siomStep (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2).1
        e₀.requiredInsights
        (siomActiveEpoch { (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2 with
          time := (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2.time + 1 }) at hPres
      rw [hEnvNextAct] at hPres
      exact hPres
    | inr hProg =>
      have hStep := siom_ident_phase_step
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2
        hProg.2.2.1 hProg.2.2.2.2.2.1 hEnvCorrupt hDelayLe (hEnvReq.symm ▸ hProg.1)
      have hRateEq := siom_orbit_effRate (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)
      have hIdGe : (k + 1) * siomEffRate e₀ ≤
          (siomStep (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2).1.model.identifiedSustainers := by
        rw [hStep.1, hRateEq, Nat.succ_mul]
        exact Nat.add_le_add_right hProg.2.1 (siomEffRate e₀)
      cases Nat.lt_or_ge
          (siomStep (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).1
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + k)).2).1.model.identifiedSustainers
          e₀.requiredInsights with
      | inl hStill =>
        have hKeep := hStep.2.2.2.2.2.2 (hEnvReq.symm ▸ hStill)
        right
        exact ⟨hStill, hIdGe, hStep.2.2.2.2.1, hKeep.1.trans hProg.2.2.2.1,
          hKeep.2.trans hProg.2.2.2.2.1, hStep.2.1, hStep.2.2.1⟩
      | inr hReached =>
        have hReady := hStep.2.2.2.2.2.1 (hEnvReq.symm ▸ hReached)
        left
        refine ⟨hReady.1, hStep.2.2.2.2.1, hReady.2, hStep.2.1, hStep.2.2.1,
          hStep.2.2.2.1.trans hEnvAct, hReached⟩

theorem siom_bootstrap_reaches_shielded (initRes flr initProxy : Nat)
    (e₀ : SiomEnvState) (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights)
    (hRatePos : 0 < siomEffRate e₀) :
    let bootHorizon := e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀)
    siomShieldedInvariant
      (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ bootHorizon).1
      e₀.requiredInsights e₀.regimeEpoch := by
  let idSteps := siomIdSteps e₀.requiredInsights (siomEffRate e₀)
  have hProg := siom_ident_phase_progress initRes flr initProxy e₀ hTime0 hNoCorrupt hSameEpoch
    hReqPos idSteps
  cases hProg with
  | inl hDone => exact hDone
  | inr hNot =>
    have hGe : e₀.requiredInsights ≤ idSteps * siomEffRate e₀ :=
      siom_ceil_div_mul_ge e₀.requiredInsights (siomEffRate e₀) hRatePos
    have hContra : e₀.requiredInsights ≤
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + idSteps)).1.model.identifiedSustainers :=
      Nat.le_trans hGe hNot.2.1
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hContra hNot.1))

theorem siom_shielded_persists_from (s₀ : SiomLoopState) (e₀ : SiomEnvState) (t₀ : Nat)
    (hAt : siomShieldedInvariant (siomOrbit s₀ e₀ t₀).1 e₀.requiredInsights e₀.regimeEpoch)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch) :
    ∀ m : Nat,
      siomShieldedInvariant (siomOrbit s₀ e₀ (t₀ + m)).1 e₀.requiredInsights e₀.regimeEpoch ∧
      (siomOrbit s₀ e₀ t₀).1.reserve ≤ (siomOrbit s₀ e₀ (t₀ + m)).1.reserve
  | 0 => ⟨hAt, Nat.le_refl _⟩
  | m + 1 => by
    have ih := siom_shielded_persists_from s₀ e₀ t₀ hAt hNoCorrupt hSameEpoch m
    have hEnv := siom_orbit_env_eq s₀ e₀ (t₀ + m)
    have hActive : ∀ n : Nat, siomActiveEpoch { e₀ with time := n } = e₀.regimeEpoch := by
      intro n
      unfold siomActiveEpoch
      rw [hSameEpoch]
      cases Nat.blt n e₀.shiftAt <;> rfl
    have hEnvAct : siomActiveEpoch (siomOrbit s₀ e₀ (t₀ + m)).2 = e₀.regimeEpoch := by
      rw [hEnv]
      exact hActive _
    have hEnvNextAct : siomActiveEpoch { (siomOrbit s₀ e₀ (t₀ + m)).2 with
        time := (siomOrbit s₀ e₀ (t₀ + m)).2.time + 1 } = e₀.regimeEpoch := by
      rw [hEnv]
      exact hActive _
    have hReq := siom_orbit_requiredInsights s₀ e₀ (t₀ + m)
    have hInvEnv : siomShieldedInvariant (siomOrbit s₀ e₀ (t₀ + m)).1
        (siomOrbit s₀ e₀ (t₀ + m)).2.requiredInsights
        (siomActiveEpoch (siomOrbit s₀ e₀ (t₀ + m)).2) := by
      rw [hEnvAct, hReq]
      exact ih.1
    have hEnvCorrupt : (siomOrbit s₀ e₀ (t₀ + m)).2.corruptSignal = false :=
      (siom_orbit_corruptSignal s₀ e₀ (t₀ + m)).trans hNoCorrupt
    have hPres := siom_shielded_invariant_preserved (siomOrbit s₀ e₀ (t₀ + m)).1
      (siomOrbit s₀ e₀ (t₀ + m)).2 hInvEnv hEnvCorrupt (hEnvNextAct.trans hEnvAct.symm)
    rw [hReq] at hPres
    change siomShieldedInvariant
        (siomStep (siomOrbit s₀ e₀ (t₀ + m)).1 (siomOrbit s₀ e₀ (t₀ + m)).2).1
        e₀.requiredInsights
        (siomActiveEpoch { (siomOrbit s₀ e₀ (t₀ + m)).2 with
          time := (siomOrbit s₀ e₀ (t₀ + m)).2.time + 1 }) ∧
      (siomOrbit s₀ e₀ (t₀ + m)).1.reserve ≤
        (siomStep (siomOrbit s₀ e₀ (t₀ + m)).1 (siomOrbit s₀ e₀ (t₀ + m)).2).1.reserve at hPres
    rw [hEnvNextAct] at hPres
    exact ⟨hPres.1, Nat.le_trans ih.2 hPres.2⟩

/-- **1. De Novo Feedback Bootstrap (`siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane`):**
Starting strictly from the blind, myopic, unshielded state `(blindModel, myopicOrder, unshieldedMembrane true)`
with ZERO pre-given membrane or wide order, under explicit non-circular dynamical hypotheses
(`feedbackDelay < collapseDeadline`, bootstrap horizon clears headroom against net predatory drain,
`openLocus = true`, zero signal corruption), finite iteration reaches `bootHorizon` where:
1. the loop has endogenously transitioned to `wideVetoGuarded` (`VetoGuardedOrder bareViable paretoAbove`,
   equivalently `InducedDynOrder`) and an adaptive semipermeable membrane (`blocksPredatory = true`,
   `openLocus = true`);
2. `bareViable` and `0 < survWeight` hold for ALL steps `∀ t : Nat`;
3. post-bootstrap (`t ≥ bootHorizon`), `siomEvalOrder .wideVetoGuarded` resists ALL predatory
   proxy floods `P : Nat` on any breaching state (`multiplicative_ruin_resists_all_proxy_floods`). -/
theorem siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane
    (initRes flr initProxy : Nat) (e₀ : SiomEnvState)
    (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights)
    (hRatePos : 0 < siomEffRate e₀)
    (hDrainPos : 0 < e₀.predatoryDrain - e₀.baseSupply)
    (hHorizonFits : flr + (e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀)) *
      (e₀.predatoryDrain - e₀.baseSupply) ≤ initRes) :
    let s₀ := siomInitLoop initRes flr initProxy true
    let bootHorizon := e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀)
    e₀.feedbackDelay < siomCollapseDeadline initRes flr (e₀.predatoryDrain - e₀.baseSupply) ∧
    siomShieldedInvariant (siomOrbit s₀ e₀ bootHorizon).1 e₀.requiredInsights e₀.regimeEpoch ∧
    (∀ t : Nat,
      bareViable (siomToBareState (siomOrbit s₀ e₀ t).1) ∧
      0 < survWeight (siomToBareState (siomOrbit s₀ e₀ t).1)) ∧
    (∀ t : Nat, bootHorizon ≤ t →
      ∀ (breach : BareState) (P : Nat), ¬ bareViable breach →
        siomEvalOrder SiomOrderMode.wideVetoGuarded { breach with proxy := P }
          (siomToBareState (siomOrbit s₀ e₀ t).1) ∧
        ¬ siomEvalOrder SiomOrderMode.wideVetoGuarded
          (siomToBareState (siomOrbit s₀ e₀ t).1) { breach with proxy := P }) := by
  let s₀ := siomInitLoop initRes flr initProxy true
  let netDrain := e₀.predatoryDrain - e₀.baseSupply
  let idSteps := siomIdSteps e₀.requiredInsights (siomEffRate e₀)
  let bootHorizon := e₀.feedbackDelay + idSteps
  have hBootShield := siom_bootstrap_reaches_shielded initRes flr initProxy e₀ hTime0 hNoCorrupt
    hSameEpoch hReqPos hRatePos
  have hIdStepsPos : 0 < idSteps := by
    change 0 < siomIdSteps e₀.requiredInsights (siomEffRate e₀)
    cases hId : siomIdSteps e₀.requiredInsights (siomEffRate e₀) with
    | zero =>
      have hGe := siom_ceil_div_mul_ge e₀.requiredInsights (siomEffRate e₀) hRatePos
      change e₀.requiredInsights ≤ siomIdSteps e₀.requiredInsights (siomEffRate e₀) * siomEffRate e₀ at hGe
      rw [hId, Nat.zero_mul] at hGe
      exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hReqPos hGe))
    | succ k => exact Nat.succ_pos k
  have hDelayLtBoot : e₀.feedbackDelay < bootHorizon :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hIdStepsPos) (Nat.le_refl bootHorizon)
  have hBootLeHeadroom : bootHorizon * netDrain ≤ initRes - flr :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm flr (bootHorizon * netDrain) ▸ hHorizonFits)
  have hBootLeDiv : bootHorizon ≤ (initRes - flr) / netDrain := by
    cases Nat.lt_or_ge ((initRes - flr) / netDrain) bootHorizon with
    | inr hGe => exact hGe
    | inl hLt =>
      have hHeadLt := siom_div_lt_implies_headroom_lt (initRes - flr) netDrain bootHorizon hDrainPos hLt
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hBootLeHeadroom hHeadLt))
  have hDelayDeadline : e₀.feedbackDelay < siomCollapseDeadline initRes flr netDrain :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hDelayLtBoot hBootLeDiv) (Nat.le_succ _)
  have hBootRes : flr ≤ (siomOrbit s₀ e₀ bootHorizon).1.reserve := by
    have hLb := siom_reserve_lower_bound s₀ e₀ bootHorizon
    exact Nat.le_trans (Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm flr (bootHorizon * netDrain) ▸ hHorizonFits)) hLb
  have hAllViab : ∀ t : Nat,
      bareViable (siomToBareState (siomOrbit s₀ e₀ t).1) ∧
      0 < survWeight (siomToBareState (siomOrbit s₀ e₀ t).1) := by
    intro t
    have hV : bareViable (siomToBareState (siomOrbit s₀ e₀ t).1) := by
      change (siomOrbit s₀ e₀ t).1.floor ≤ (siomOrbit s₀ e₀ t).1.reserve
      rw [siom_orbit_floor_const s₀ e₀ t]
      cases Nat.lt_or_ge t bootHorizon with
      | inl hLt =>
        have hMul : t * netDrain ≤ bootHorizon * netDrain :=
          Nat.mul_le_mul_right netDrain (Nat.le_of_lt hLt)
        have hFlrSub : flr ≤ initRes - t * netDrain :=
          Nat.le_trans (Becoming.Naturals.le_sub_of_add_le
            (Nat.add_comm flr (bootHorizon * netDrain) ▸ hHorizonFits))
            (Becoming.Naturals.sub_antitone initRes hMul)
        exact Nat.le_trans hFlrSub (siom_reserve_lower_bound s₀ e₀ t)
      | inr hGe =>
        have hDecomp := Becoming.le_dest hGe
        match hDecomp with
        | ⟨m, hm⟩ =>
          rw [hm]
          have hPer := siom_shielded_persists_from s₀ e₀ bootHorizon hBootShield hNoCorrupt hSameEpoch m
          exact Nat.le_trans hBootRes hPer.2
    exact ⟨hV, (survWeight_pos_iff_viable _).mpr hV⟩
  refine ⟨hDelayDeadline, hBootShield, hAllViab, ?_⟩
  intro t _ breach P hBreach
  have hSafe := (hAllViab t).1
  have hRes := multiplicative_ruin_resists_all_proxy_floods
    (siomToBareState (siomOrbit s₀ e₀ t).1) breach hSafe hBreach P
  exact ⟨(induced_dyn_order_iff_veto_guarded _ _).mp hRes.1,
    fun hVeto => hRes.2 ((induced_dyn_order_iff_veto_guarded _ _).mpr hVeto)⟩

/-! ## Part 3: Open-Locus Regime-Shift Revision vs Dogma-Sealed Collapse -/

theorem siom_sealed_loop_frozen (s₀ : SiomLoopState) (e₀ : SiomEnvState)
    (hSealed : s₀.membrane.openLocus = false)
    (hNoCorrupt : e₀.corruptSignal = false) :
    ∀ k : Nat,
      (siomOrbit s₀ e₀ k).1.model = s₀.model ∧
      (siomOrbit s₀ e₀ k).1.order = s₀.order ∧
      (siomOrbit s₀ e₀ k).1.membrane = s₀.membrane
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => by
    have ih := siom_sealed_loop_frozen s₀ e₀ hSealed hNoCorrupt k
    have hEnvCorrupt : (siomOrbit s₀ e₀ k).2.corruptSignal = false :=
      (siom_orbit_corruptSignal s₀ e₀ k).trans hNoCorrupt
    have hCurOpen : (siomOrbit s₀ e₀ k).1.membrane.openLocus = false := by
      rw [ih.2.2]
      exact hSealed
    have hTriad : siomUpdateTriad (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2
        (siomObserveFeedback (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2)
        (siomActiveEpoch (siomOrbit s₀ e₀ k).2) =
        ((siomOrbit s₀ e₀ k).1.model, (siomOrbit s₀ e₀ k).1.order,
          (siomOrbit s₀ e₀ k).1.membrane) := by
      unfold siomUpdateTriad
      rw [hCurOpen, hEnvCorrupt]
      cases (siomOrbit s₀ e₀ k).1.model.dogmaLocked <;> rfl
    change (siomUpdateTriad (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2
        (siomObserveFeedback (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2)
        (siomActiveEpoch (siomOrbit s₀ e₀ k).2)).1 = s₀.model ∧
      (siomUpdateTriad (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2
        (siomObserveFeedback (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2)
        (siomActiveEpoch (siomOrbit s₀ e₀ k).2)).2.1 = s₀.order ∧
      (siomUpdateTriad (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2
        (siomObserveFeedback (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2)
        (siomActiveEpoch (siomOrbit s₀ e₀ k).2)).2.2 = s₀.membrane
    rw [hTriad]
    exact ih

theorem siom_unshielded_decay_bound (s₀ : SiomLoopState) (e₀ : SiomEnvState)
    (hNeverShielded : ∀ k : Nat, siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2 = false)
    (hDeficit : e₀.baseSupply < e₀.predatoryDrain) :
    ∀ k : Nat, (siomOrbit s₀ e₀ k).1.reserve ≤ s₀.reserve - k
  | 0 => Nat.le_refl s₀.reserve
  | k + 1 => by
    have ih := siom_unshielded_decay_bound s₀ e₀ hNeverShielded hDeficit k
    have hSh := hNeverShielded k
    have hBase := siom_orbit_baseSupply s₀ e₀ k
    have hDrain := siom_orbit_predatoryDrain s₀ e₀ k
    have hNext : (siomOrbit s₀ e₀ (k + 1)).1.reserve =
        ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply) - e₀.predatoryDrain := by
      change ((siomOrbit s₀ e₀ k).1.reserve +
          ((siomOrbit s₀ e₀ k).2.baseSupply +
            cond (siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2)
              (siomOrbit s₀ e₀ k).2.delayedReflux 0)) -
          cond (siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2) 0
            (siomOrbit s₀ e₀ k).2.predatoryDrain = _
      rw [hSh, hBase, hDrain]
      rfl
    rw [hNext]
    have hDecay := siom_step_decay_of_lt (siomOrbit s₀ e₀ k).1.reserve
      e₀.baseSupply e₀.predatoryDrain hDeficit
    have hSub : (siomOrbit s₀ e₀ k).1.reserve - 1 ≤ (s₀.reserve - k) - 1 :=
      Nat.sub_le_sub_right ih 1
    have hEq : (s₀.reserve - k) - 1 = s₀.reserve - (k + 1) := Becoming.Naturals.sub_sub s₀.reserve k 1
    exact Nat.le_trans hDecay (hEq ▸ hSub)

theorem siom_open_shift_persists
    (sBoot : SiomLoopState) (eShift : SiomEnvState)
    (hShiftTime : eShift.shiftAt ≤ eShift.time)
    (hNoCorrupt : eShift.corruptSignal = false)
    (hStep1Inv : siomShieldedInvariant (siomStep sBoot eShift).1
      eShift.requiredInsights eShift.shiftedEpoch) :
    ∀ m : Nat,
      siomShieldedInvariant
        (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).1
        eShift.requiredInsights eShift.shiftedEpoch ∧
      (siomStep sBoot eShift).1.reserve ≤
        (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).1.reserve
  | 0 => ⟨hStep1Inv, Nat.le_refl _⟩
  | m + 1 => by
    have ih := siom_open_shift_persists sBoot eShift hShiftTime hNoCorrupt hStep1Inv m
    have hEnv := siom_orbit_env_eq (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m
    have hTimeGe : eShift.time ≤ (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.time := by
      rw [siom_orbit_time]
      change eShift.time ≤ (eShift.time + 1) + m
      exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ m)
    have hNextTimeGe : eShift.time ≤
        { (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2 with
          time := (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.time + 1 }.time :=
      Nat.le_trans hTimeGe (Nat.le_succ _)
    have hActiveEq : ∀ n : Nat, eShift.time ≤ n →
        siomActiveEpoch { eShift with time := n } = eShift.shiftedEpoch := by
      intro n hn
      unfold siomActiveEpoch
      have hBlt : Nat.blt n eShift.shiftAt = false :=
        Becoming.CoreHelpers.natBlt_false_iff.mpr (Nat.le_trans hShiftTime hn)
      rw [hBlt]
      rfl
    have hEnvAct : siomActiveEpoch (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2 =
        eShift.shiftedEpoch := by
      have hEq := hActiveEq (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.time hTimeGe
      rw [hEnv] at hEq ⊢
      exact hEq
    have hEnvNextAct : siomActiveEpoch { (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2 with
        time := (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.time + 1 } =
        eShift.shiftedEpoch := by
      have hEq := hActiveEq ({ (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2 with
        time := (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.time + 1 }).time hNextTimeGe
      rw [hEnv] at hEq ⊢
      exact hEq
    have hEnvCorrupt : (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.corruptSignal = false :=
      (siom_orbit_corruptSignal _ _ m).trans hNoCorrupt
    have hEnvReq : (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.requiredInsights =
        eShift.requiredInsights :=
      siom_orbit_requiredInsights _ _ m
    have hPres := siom_shielded_invariant_preserved
      (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).1
      (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2
      (hEnvReq ▸ hEnvAct ▸ ih.1) hEnvCorrupt (hEnvNextAct.trans hEnvAct.symm)
    rw [hEnvReq] at hPres
    change siomShieldedInvariant
        (siomStep (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).1
          (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2).1
        eShift.requiredInsights
        (siomActiveEpoch { (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2 with
          time := (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2.time + 1 }) ∧
      (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).1.reserve ≤
        (siomStep (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).1
          (siomOrbit (siomStep sBoot eShift).1 (siomStep sBoot eShift).2 m).2).1.reserve at hPres
    rw [hEnvNextAct] at hPres
    exact ⟨hPres.1, Nat.le_trans ih.2 hPres.2⟩

/-- **2. Open-Locus Revision Survives Regime Shift (`siom_open_locus_revision_survives_regime_shift`):**
After a post-bootstrap environment undergoes a regime shift (`shiftAt`) changing `regimeEpoch` to
`shiftedEpoch` (`regimeEpoch ≠ shiftedEpoch`, invalidating old `M_t`):
1. An `OPEN_LOCUS` loop (`openLocus = true`) detects the regime-shift residual, updates `regimeVersion`
   to `shiftedEpoch`, and maintains `bareViable` + `0 < survWeight` for ALL post-shift steps;
2. A dogma-sealed (`ClosedCapture`, `siomSealMembrane`) loop locks `M_t` to the stale regime and
   drains to collapse (`¬ bareViable` and `survWeight = 0`) at a finite post-shift step;
3. Joins directly with `OpenMirrorGovernanceMechanics.fork_without_amnesia_preserves_memory_and_severs_coercion`
   vs `faithful_obsolete_aim_collapses_under_regime_shift_wall`. -/
theorem siom_open_locus_revision_survives_regime_shift
    (sBoot : SiomLoopState) (eShift : SiomEnvState)
    (hFlrPos : 0 < sBoot.floor)
    (hBootInv : siomShieldedInvariant sBoot eShift.requiredInsights eShift.regimeEpoch)
    (hShiftTime : eShift.shiftAt ≤ eShift.time)
    (hDelayLe : eShift.feedbackDelay ≤ eShift.time)
    (hShiftedDiff : eShift.regimeEpoch ≠ eShift.shiftedEpoch)
    (hNoCorrupt : eShift.corruptSignal = false)
    (hDeficit : eShift.baseSupply < eShift.predatoryDrain)
    (hShiftHeadroom : sBoot.floor + (eShift.predatoryDrain - eShift.baseSupply) ≤ sBoot.reserve)
    (lp : LineageParams) (tShift : Nat) :
    let openStep1 := (siomStep sBoot eShift).1
    let sealedStart := siomSealMembrane sBoot
    (openStep1.model.regimeVersion = eShift.shiftedEpoch ∧
      siomShieldedInvariant openStep1 eShift.requiredInsights eShift.shiftedEpoch ∧
      ∀ k : Nat,
        bareViable (siomToBareState (siomOrbit sBoot eShift k).1) ∧
        0 < survWeight (siomToBareState (siomOrbit sBoot eShift k).1)) ∧
    (∃ k : Nat,
      ¬ bareViable (siomToBareState (siomOrbit sealedStart eShift k).1) ∧
      survWeight (siomToBareState (siomOrbit sealedStart eShift k).1) = 0) ∧
    ((∀ t : Nat,
        bareViable (lineageBareState lp tShift (regimeTarget lp tShift) t)) ∧
      ¬ bareViable (lineageBareState lp tShift (faithfulObsoleteAim lp) (tShift + lp.initRes))) := by
  have hActiveEq : ∀ n : Nat, eShift.time ≤ n →
      siomActiveEpoch { eShift with time := n } = eShift.shiftedEpoch := by
    intro n hn
    unfold siomActiveEpoch
    have hBlt : Nat.blt n eShift.shiftAt = false :=
      Becoming.CoreHelpers.natBlt_false_iff.mpr (Nat.le_trans hShiftTime hn)
    rw [hBlt]
    rfl
  have hDelayed : Nat.blt eShift.time eShift.feedbackDelay = false :=
    Becoming.CoreHelpers.natBlt_false_iff.mpr hDelayLe
  have hAct0 : siomActiveEpoch eShift = eShift.shiftedEpoch := hActiveEq eShift.time (Nat.le_refl _)
  have hBeqMismatch : Nat.beq sBoot.model.regimeVersion (siomActiveEpoch eShift) = false := by
    rw [hAct0, hBootInv.2.2.2.2.2.1]
    cases hB : Nat.beq eShift.regimeEpoch eShift.shiftedEpoch with
    | false => rfl
    | true => exact absurd (Becoming.CoreHelpers.natBeq_true_iff.mp hB) hShiftedDiff
  have hPredRes : (siomObserveFeedback sBoot eShift).predictionResidual = 1 := by
    unfold siomObserveFeedback
    rw [hDelayed, hBeqMismatch]
    cases Nat.blt sBoot.model.identifiedSustainers eShift.requiredInsights <;> rfl
  have hBeqRes0 : Nat.beq (siomObserveFeedback sBoot eShift).predictionResidual 0 = false := by
    rw [hPredRes]
    rfl
  have hReady : Nat.ble eShift.requiredInsights
      (sBoot.model.identifiedSustainers + (eShift.idRate + (siomObserveFeedback sBoot eShift).partnerFeedback)) = true :=
    Nat.ble_eq_true_of_le (Nat.le_trans hBootInv.2.2.2.2.2.2 (Nat.le_add_right _ _))
  have hOpen1Inv : (siomStep sBoot eShift).1.model.regimeVersion = eShift.shiftedEpoch ∧
      siomShieldedInvariant (siomStep sBoot eShift).1 eShift.requiredInsights eShift.shiftedEpoch := by
    unfold siomStep siomUpdateTriad siomBuildTriad
    rw [hBootInv.2.2.2.1, hBootInv.2.1, hNoCorrupt, hBeqRes0, hReady, hAct0]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Nat.le_trans hBootInv.2.2.2.2.2.2 (Nat.le_add_right _ _)⟩
  have hOpen1Res : sBoot.floor ≤ (siomStep sBoot eShift).1.reserve := by
    have hStepLb := siom_reserve_lower_bound sBoot eShift 1
    rw [Nat.one_mul] at hStepLb
    have hFlrLe : sBoot.floor ≤ sBoot.reserve - (eShift.predatoryDrain - eShift.baseSupply) :=
      Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm sBoot.floor (eShift.predatoryDrain - eShift.baseSupply) ▸ hShiftHeadroom)
    exact Nat.le_trans hFlrLe hStepLb
  have hOpenPersists := siom_open_shift_persists sBoot eShift hShiftTime hNoCorrupt hOpen1Inv.2
  have hOpenAllViab : ∀ k : Nat,
      bareViable (siomToBareState (siomOrbit sBoot eShift k).1) ∧
      0 < survWeight (siomToBareState (siomOrbit sBoot eShift k).1) := by
    intro k
    have hV : bareViable (siomToBareState (siomOrbit sBoot eShift k).1) := by
      change (siomOrbit sBoot eShift k).1.floor ≤ (siomOrbit sBoot eShift k).1.reserve
      rw [siom_orbit_floor_const sBoot eShift k]
      cases k with
      | zero => exact Nat.le_trans (Nat.le_add_right _ _) hShiftHeadroom
      | succ m =>
        rw [siom_orbit_succ_start sBoot eShift m]
        exact Nat.le_trans hOpen1Res (hOpenPersists m).2
    exact ⟨hV, (survWeight_pos_iff_viable _).mpr hV⟩
  let sealedStart := siomSealMembrane sBoot
  have hSealedNever : ∀ k : Nat,
      siomShieldActive (siomOrbit sealedStart eShift k).1 (siomOrbit sealedStart eShift k).2 = false := by
    intro k
    have hFrz := siom_sealed_loop_frozen sealedStart eShift rfl hNoCorrupt k
    have hEnv := siom_orbit_env_eq sealedStart eShift k
    have hActK : siomActiveEpoch (siomOrbit sealedStart eShift k).2 = eShift.shiftedEpoch := by
      have hEq := hActiveEq (eShift.time + k) (Nat.le_add_right _ k)
      rw [hEnv]
      exact hEq
    unfold siomShieldActive
    rw [hFrz.2.2, hFrz.1, hActK]
    have hReg0 : sealedStart.model.regimeVersion = eShift.regimeEpoch := hBootInv.2.2.2.2.2.1
    rw [hReg0]
    have hBeqF : Nat.beq eShift.regimeEpoch eShift.shiftedEpoch = false := by
      cases hB : Nat.beq eShift.regimeEpoch eShift.shiftedEpoch with
      | false => rfl
      | true => exact absurd (Becoming.CoreHelpers.natBeq_true_iff.mp hB) hShiftedDiff
    rw [hBeqF]
    cases sealedStart.membrane.blocksPredatory <;> cases sealedStart.model.falseBeliefLocked <;> rfl
  have hDecay := siom_unshielded_decay_bound sealedStart eShift hSealedNever hDeficit sealedStart.reserve
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl sealedStart.reserve)] at hDecay
  have hZero : (siomOrbit sealedStart eShift sealedStart.reserve).1.reserve = 0 :=
    Nat.le_antisymm hDecay (Nat.zero_le _)
  have hNotViab : ¬ bareViable (siomToBareState (siomOrbit sealedStart eShift sealedStart.reserve).1) := by
    intro hLe
    change (siomOrbit sealedStart eShift sealedStart.reserve).1.floor ≤
      (siomOrbit sealedStart eShift sealedStart.reserve).1.reserve at hLe
    rw [siom_orbit_floor_const sealedStart eShift sealedStart.reserve, hZero] at hLe
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hFlrPos hLe)
  have hLineageGood := (fork_without_amnesia_preserves_memory_and_severs_coercion lp tShift).2.1
  have hLineageFail := (faithful_obsolete_aim_collapses_under_regime_shift_wall lp tShift).2.1
  exact ⟨⟨hOpen1Inv.1, hOpen1Inv.2, hOpenAllViab⟩,
    ⟨sealedStart.reserve, hNotViab, (survWeight_zero_iff_not_viable _).mpr hNotViab⟩,
    ⟨fun t => (hLineageGood t).1, hLineageFail⟩⟩

/-! ## Part 4: Multi-Agent Mirror Co-Iteration & SafeRaceTransition / Nucleation Bridge -/

theorem siom_ident_phase_upper (initRes flr initProxy : Nat)
    (e₀ : SiomEnvState) (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights) :
    ∀ m : Nat,
      (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model.identifiedSustainers ≤
      m * siomEffRate e₀
  | 0 => by
    have hB := siom_delay_phase_keeps_blind initRes flr initProxy true e₀ hTime0 hNoCorrupt
      e₀.feedbackDelay (Nat.le_refl _)
    rw [Nat.add_zero, hB.1, Nat.zero_mul]
    exact Nat.le_refl 0
  | m + 1 => by
    have ihM := siom_ident_phase_upper initRes flr initProxy e₀ hTime0 hNoCorrupt hSameEpoch hReqPos m
    have hEnvM := siom_orbit_env_eq (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)
    have hNextM : siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + (m + 1)) =
        siomStep
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2 := rfl
    rw [hNextM]
    cases Nat.lt_or_ge
        (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model.identifiedSustainers
        e₀.requiredInsights with
    | inl hUnderM =>
      have hProgM := siom_ident_phase_progress initRes flr initProxy e₀ hTime0 hNoCorrupt
        hSameEpoch hReqPos m
      cases hProgM with
      | inl hDoneM =>
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hDoneM.2.2.2.2.2.2 hUnderM))
      | inr hNotM =>
        have hDelayM :
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.feedbackDelay ≤
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.time := by
          rw [siom_orbit_feedbackDelay, siom_orbit_time, hTime0, Nat.zero_add]
          exact Nat.le_add_right _ m
        have hCorruptM :
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.corruptSignal = false :=
          (siom_orbit_corruptSignal _ e₀ _).trans hNoCorrupt
        have hReqM :
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model.identifiedSustainers <
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.requiredInsights := by
          rw [siom_orbit_requiredInsights]
          exact hUnderM
        have hStepM := siom_ident_phase_step
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
          (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2
          hNotM.2.2.1 hNotM.2.2.2.2.2.1 hCorruptM hDelayM hReqM
        have hRateM := siom_orbit_effRate (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)
        rw [hStepM.1, hRateM, Nat.succ_mul]
        exact Nat.add_le_add_right ihM (siomEffRate e₀)
    | inr hGeM =>
      have hProgM := siom_ident_phase_progress initRes flr initProxy e₀ hTime0 hNoCorrupt
        hSameEpoch hReqPos m
      cases hProgM with
      | inr hNotM =>
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hGeM hNotM.1))
      | inl hDoneM =>
        have hActM : siomActiveEpoch
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2 =
            e₀.regimeEpoch := by
          rw [hEnvM]
          unfold siomActiveEpoch
          rw [hSameEpoch]
          cases Nat.blt (e₀.time + (e₀.feedbackDelay + m)) e₀.shiftAt <;> rfl
        have hReqM := siom_orbit_requiredInsights (siomInitLoop initRes flr initProxy true) e₀
          (e₀.feedbackDelay + m)
        have hUnderB : Nat.blt
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model.identifiedSustainers
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.requiredInsights = false :=
          Becoming.CoreHelpers.natBlt_false_iff.mpr (hReqM ▸ hDoneM.2.2.2.2.2.2)
        have hRegB : Nat.beq
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model.regimeVersion
            (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2) = true :=
          Becoming.CoreHelpers.natBeq_true_iff.mpr (hActM.symm ▸ hDoneM.2.2.2.2.2.1)
        have hRes0 : (siomObserveFeedback
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2).predictionResidual = 0 := by
          unfold siomObserveFeedback
          rw [hUnderB, hRegB]
          cases Nat.blt (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.time
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.feedbackDelay <;> rfl
        have hBeq0 : Nat.beq (siomObserveFeedback
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2).predictionResidual 0 = true := by
          rw [hRes0]
          rfl
        have hCorruptM :
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2.corruptSignal = false :=
          (siom_orbit_corruptSignal _ e₀ _).trans hNoCorrupt
        have hTriadM : siomUpdateTriad
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2
            (siomObserveFeedback
              (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
              (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2)
            (siomActiveEpoch (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2) =
            ((siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model,
             (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.order,
             (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.membrane) := by
          unfold siomUpdateTriad
          rw [hDoneM.2.2.2.1, hDoneM.2.1, hCorruptM, hBeq0]
          rfl
        have hKeepId :
            (siomStep
              (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1
              (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).2).1.model.identifiedSustainers =
            (siomOrbit (siomInitLoop initRes flr initProxy true) e₀ (e₀.feedbackDelay + m)).1.model.identifiedSustainers := by
          unfold siomStep
          rw [hTriadM]
        rw [hKeepId, Nat.succ_mul]
        exact Nat.le_trans ihM (Nat.le_add_right _ (siomEffRate e₀))

theorem siom_pre_insight_unshielded (initRes flr initProxy : Nat) (openLocus : Bool)
    (e₀ : SiomEnvState) (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights)
    (hRatePos : 0 < siomEffRate e₀) :
    ∀ t : Nat, t < e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀) →
      let cur := (siomOrbit (siomInitLoop initRes flr initProxy openLocus) e₀ t).1
      cur.membrane.blocksPredatory = false ∧ cur.order = myopicOrder ∧
      cur.model.identifiedSustainers < e₀.requiredInsights := by
  intro t ht
  cases Nat.lt_or_ge t e₀.feedbackDelay with
  | inl hLtDelay =>
    have hBlind := siom_delay_phase_keeps_blind initRes flr initProxy openLocus e₀ hTime0 hNoCorrupt
      t (Nat.le_of_lt hLtDelay)
    refine ⟨?_, hBlind.2.1, ?_⟩
    · rw [hBlind.2.2.1]
      rfl
    · rw [hBlind.1]
      exact hReqPos
  | inr hGeDelay =>
    have hDecomp := Becoming.le_dest hGeDelay
    match hDecomp with
    | ⟨k, hk⟩ =>
      have hkLt : k < siomIdSteps e₀.requiredInsights (siomEffRate e₀) := by
        rw [hk] at ht
        exact Becoming.Naturals.le_of_add_le_add_left ht
      have hMulLt : k * siomEffRate e₀ < e₀.requiredInsights :=
        siom_ceil_div_lt_of_lt_mul e₀.requiredInsights (siomEffRate e₀) k hRatePos hkLt
      rw [hk]
      cases openLocus with
      | false =>
        have hFrz := siom_sealed_loop_frozen (siomInitLoop initRes flr initProxy false) e₀ rfl
          hNoCorrupt (e₀.feedbackDelay + k)
        refine ⟨?_, ?_, ?_⟩
        · rw [hFrz.2.2]
          rfl
        · rw [hFrz.2.1]
          rfl
        · rw [hFrz.1]
          exact hReqPos
      | true =>
        have hProg := siom_ident_phase_progress initRes flr initProxy e₀ hTime0 hNoCorrupt hSameEpoch
          hReqPos k
        cases hProg with
        | inl hDone =>
          have hUpper := siom_ident_phase_upper initRes flr initProxy e₀ hTime0 hNoCorrupt hSameEpoch hReqPos k
          exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hDone.2.2.2.2.2.2
            (Nat.lt_of_le_of_lt hUpper hMulLt)))
        | inr hNot =>
          exact ⟨hNot.2.2.2.1, hNot.2.2.2.2.1, hNot.1⟩

theorem siom_unshielded_exact_upper
    (s₀ : SiomLoopState) (e₀ : SiomEnvState) (tDie : Nat)
    (hDeficit : e₀.baseSupply < e₀.predatoryDrain)
    (hUnshielded : ∀ k : Nat, k < tDie →
      siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2 = false) :
    ∀ k : Nat, k ≤ tDie →
      (siomOrbit s₀ e₀ k).1.reserve ≤ s₀.reserve - k * (e₀.predatoryDrain - e₀.baseSupply)
  | 0, _ => by
    change s₀.reserve ≤ s₀.reserve - 0 * (e₀.predatoryDrain - e₀.baseSupply)
    rw [Nat.zero_mul]
    exact Nat.le_refl s₀.reserve
  | k + 1, hk => by
    have ih := siom_unshielded_exact_upper s₀ e₀ tDie hDeficit hUnshielded k (Nat.le_of_lt hk)
    have hSh := hUnshielded k hk
    have hBase := siom_orbit_baseSupply s₀ e₀ k
    have hDrain := siom_orbit_predatoryDrain s₀ e₀ k
    let netDrain := e₀.predatoryDrain - e₀.baseSupply
    have hNext : (siomOrbit s₀ e₀ (k + 1)).1.reserve =
        ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply) - e₀.predatoryDrain := by
      change ((siomOrbit s₀ e₀ k).1.reserve +
          ((siomOrbit s₀ e₀ k).2.baseSupply +
            cond (siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2)
              (siomOrbit s₀ e₀ k).2.delayedReflux 0)) -
          cond (siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2) 0
            (siomOrbit s₀ e₀ k).2.predatoryDrain = _
      rw [hSh, hBase, hDrain]
      rfl
    have hEqNet : ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply) - e₀.predatoryDrain =
        (siomOrbit s₀ e₀ k).1.reserve - netDrain := by
      have hSub1 : ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply) - e₀.predatoryDrain =
          ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply) - (e₀.baseSupply + netDrain) := by
        rw [Becoming.Naturals.add_sub_of_le (Nat.le_of_lt hDeficit)]
      have hSub2 : ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply) - (e₀.baseSupply + netDrain) =
          (siomOrbit s₀ e₀ k).1.reserve - netDrain := by
        rw [← Becoming.Naturals.sub_sub ((siomOrbit s₀ e₀ k).1.reserve + e₀.baseSupply)
            e₀.baseSupply netDrain, Becoming.Naturals.add_sub_cancel]
      exact hSub1.trans hSub2
    rw [hNext, hEqNet]
    have hSub : (siomOrbit s₀ e₀ k).1.reserve - netDrain ≤ (s₀.reserve - k * netDrain) - netDrain :=
      Nat.sub_le_sub_right ih netDrain
    exact Nat.le_trans hSub (Nat.le_of_eq (siom_sub_mul_step s₀.reserve k netDrain))

/-- **Early Extinction Wall (`siom_early_extinction_wall`):**
When `headroom / drainRate + 1 < idLatency` (i.e. identification latency exceeds the physical
collapse deadline), the loop collapses below `floor` (`¬ bareViable` and `survWeight = 0`)
STRICTLY BEFORE insight forms (`order = myopicOrder`, `blocksPredatory = false`,
`identifiedSustainers < requiredInsights`). -/
theorem siom_early_extinction_wall
    (initRes flr initProxy : Nat) (openLocus : Bool) (e₀ : SiomEnvState)
    (hFlrPos : 0 < flr)
    (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights)
    (hRatePos : 0 < siomEffRate e₀)
    (hDeficit : e₀.baseSupply < e₀.predatoryDrain)
    (hLate : siomCollapseDeadline initRes flr (e₀.predatoryDrain - e₀.baseSupply) <
      e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀)) :
    let s₀ := siomInitLoop initRes flr initProxy openLocus
    let netDrain := e₀.predatoryDrain - e₀.baseSupply
    let tDie := siomCollapseDeadline initRes flr netDrain
    tDie < e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀) ∧
    ¬ bareViable (siomToBareState (siomOrbit s₀ e₀ tDie).1) ∧
    survWeight (siomToBareState (siomOrbit s₀ e₀ tDie).1) = 0 ∧
    (siomOrbit s₀ e₀ tDie).1.order = myopicOrder ∧
    (siomOrbit s₀ e₀ tDie).1.membrane.blocksPredatory = false := by
  let s₀ := siomInitLoop initRes flr initProxy openLocus
  let netDrain := e₀.predatoryDrain - e₀.baseSupply
  let tDie := siomCollapseDeadline initRes flr netDrain
  have hNetPos : 0 < netDrain := by
    cases Nat.lt_or_ge 0 netDrain with
    | inl h => exact h
    | inr h0 =>
      have hZ : e₀.predatoryDrain - e₀.baseSupply = 0 := Nat.le_antisymm h0 (Nat.zero_le _)
      have hAdd : e₀.predatoryDrain ≤ e₀.baseSupply := by
        cases Nat.lt_or_ge e₀.baseSupply e₀.predatoryDrain with
        | inl hLt =>
          have hP : e₀.baseSupply < e₀.predatoryDrain := hDeficit
          have hSubPos : 0 < e₀.predatoryDrain - e₀.baseSupply := by
            have hC := Becoming.Naturals.sub_add_cancel (Nat.le_of_lt hP)
            cases Nat.lt_or_ge 0 (e₀.predatoryDrain - e₀.baseSupply) with
            | inl hPos => exact hPos
            | inr hZ0 =>
              have hEq0 := Nat.le_antisymm hZ0 (Nat.zero_le _)
              rw [hEq0, Nat.zero_add] at hC
              exact False.elim (Nat.lt_irrefl _ (hC ▸ hP))
          rw [hZ] at hSubPos
          exact False.elim (Nat.lt_irrefl 0 hSubPos)
        | inr hGe => exact hGe
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hDeficit hAdd))
  have hPre := siom_pre_insight_unshielded initRes flr initProxy openLocus e₀ hTime0 hNoCorrupt
    hSameEpoch hReqPos hRatePos tDie hLate
  have hUnshieldedUntil : ∀ k : Nat, k < tDie →
      siomShieldActive (siomOrbit s₀ e₀ k).1 (siomOrbit s₀ e₀ k).2 = false := by
    intro k hk
    have hKPre := siom_pre_insight_unshielded initRes flr initProxy openLocus e₀ hTime0 hNoCorrupt
      hSameEpoch hReqPos hRatePos k (Nat.lt_trans hk hLate)
    unfold siomShieldActive
    rw [hKPre.1]
    rfl
  have hResBound := siom_unshielded_exact_upper s₀ e₀ tDie hDeficit hUnshieldedUntil tDie
    (Nat.le_refl tDie)
  have hHeadLt : initRes - flr < tDie * netDrain :=
    siom_div_lt_implies_headroom_lt (initRes - flr) netDrain tDie hNetPos (Nat.le_refl tDie)
  have hResLtFlr : (siomOrbit s₀ e₀ tDie).1.reserve < flr :=
    Nat.lt_of_le_of_lt hResBound (siom_sub_lt_floor_of_sub_lt initRes flr (tDie * netDrain) hFlrPos hHeadLt)
  have hNotViab : ¬ bareViable (siomToBareState (siomOrbit s₀ e₀ tDie).1) := by
    intro hLe
    change (siomOrbit s₀ e₀ tDie).1.floor ≤ (siomOrbit s₀ e₀ tDie).1.reserve at hLe
    rw [siom_orbit_floor_const s₀ e₀ tDie] at hLe
    exact Nat.lt_irrefl flr (Nat.lt_of_le_of_lt hLe hResLtFlr)
  have hW0 : survWeight (siomToBareState (siomOrbit s₀ e₀ tDie).1) = 0 :=
    (survWeight_zero_iff_not_viable _).mpr hNotViab
  exact ⟨hLate, hNotViab, hW0, hPre.2.1, hPre.1⟩

/-- **3. Multi-Agent Mirror Co-Iteration Beats Unilateral Extinction (`siom_multi_agent_mirror_coiteration_beats_unilateral_extinction`):**
Two agents exchanging verifiable structural residuals (`partnerChannelActive = true`, `partnerSignalGain > 0`)
boost identification rate from `idRate` to `idRate + partnerSignalGain`, cutting identification horizon
strictly below the unilateral collapse deadline:
1. The unilateral solo learner (`partnerChannelActive = false`) hits early extinction below `floor`
   before insight forms (`myopicOrder`, `blocksPredatory = false`);
2. The mirror-coiterating agents bootstrap `wideVetoGuarded` + `blocksPredatory = true` and maintain
   `bareViable` + `0 < survWeight` for ALL steps `∀ t : Nat`;
3. Connects directly to `SafeRaceTransition` (`srt_unilateral_pioneer_eaten` vs
   `srt_critical_mass_coalition_survives_all_steps`) and `DeNovoVetoAndNucleation`
   (`clustered_local_nucleation_escapes_blind_equilibrium`). -/
theorem siom_multi_agent_mirror_coiteration_beats_unilateral_extinction
    (initRes flr initProxy : Nat) (eSolo : SiomEnvState)
    (hFlrPos : 0 < flr)
    (hTime0 : eSolo.time = 0)
    (hNoCorrupt : eSolo.corruptSignal = false)
    (hSameEpoch : eSolo.shiftedEpoch = eSolo.regimeEpoch)
    (hReqPos : 0 < eSolo.requiredInsights)
    (hRatePos : 0 < eSolo.idRate)
    (hDeficit : eSolo.baseSupply < eSolo.predatoryDrain)
    (hSoloFlag : eSolo.partnerChannelActive = false)
    (hSoloDies : siomCollapseDeadline initRes flr (eSolo.predatoryDrain - eSolo.baseSupply) <
      eSolo.feedbackDelay + siomIdSteps eSolo.requiredInsights eSolo.idRate)
    (hPairLives : flr + (eSolo.feedbackDelay +
      siomIdSteps eSolo.requiredInsights (eSolo.idRate + eSolo.partnerSignalGain)) *
      (eSolo.predatoryDrain - eSolo.baseSupply) ≤ initRes)
    (rp : srt_RaceParams) (hVuln : srt_margin rp < srt_vExit rp)
    (hRaceAlive1 : rp.floor + rp.raceDrain ≤ rp.raceInitReserve)
    (kCoal : Nat) (hkCrit : srt_kCrit rp ≤ kCoal) :
    let ePair : SiomEnvState := { eSolo with partnerChannelActive := true }
    let s₀ := siomInitLoop initRes flr initProxy true
    let tDie := siomCollapseDeadline initRes flr (eSolo.predatoryDrain - eSolo.baseSupply)
    let bootPair := eSolo.feedbackDelay +
      siomIdSteps eSolo.requiredInsights (eSolo.idRate + eSolo.partnerSignalGain)
    (¬ bareViable (siomToBareState (siomOrbit s₀ eSolo tDie).1) ∧
      survWeight (siomToBareState (siomOrbit s₀ eSolo tDie).1) = 0 ∧
      (siomOrbit s₀ eSolo tDie).1.order = myopicOrder) ∧
    (siomShieldedInvariant (siomOrbit s₀ ePair bootPair).1 ePair.requiredInsights ePair.regimeEpoch ∧
      ∀ t : Nat,
        bareViable (siomToBareState (siomOrbit s₀ ePair t).1) ∧
        0 < survWeight (siomToBareState (siomOrbit s₀ ePair t).1)) ∧
    (survWeight (srt_coalitionState rp 1 0 0 true 1) = 0 ∧
      ∀ t : Nat, bareViable (srt_coalitionState rp kCoal 0 0 true t)) ∧
    (∀ u : Fin 10, majOrbit clusteredGraph10 seed4 3 u = allVigilant u) := by
  let ePair : SiomEnvState := { eSolo with partnerChannelActive := true }
  have hSoloEff : siomEffRate eSolo = eSolo.idRate := by
    unfold siomEffRate
    rw [hSoloFlag]
    exact Nat.add_zero eSolo.idRate
  have hPairEff : siomEffRate ePair = eSolo.idRate + eSolo.partnerSignalGain := rfl
  have hSoloLate : siomCollapseDeadline initRes flr (eSolo.predatoryDrain - eSolo.baseSupply) <
      eSolo.feedbackDelay + siomIdSteps eSolo.requiredInsights (siomEffRate eSolo) := by
    rw [hSoloEff]
    exact hSoloDies
  have hSoloWall := siom_early_extinction_wall initRes flr initProxy true eSolo hFlrPos hTime0
    hNoCorrupt hSameEpoch hReqPos (hSoloEff ▸ hRatePos) hDeficit hSoloLate
  have hPairRatePos : 0 < siomEffRate ePair := by
    rw [hPairEff]
    exact Nat.lt_of_lt_of_le hRatePos (Nat.le_add_right _ _)
  have hPairDrainPos : 0 < ePair.predatoryDrain - ePair.baseSupply := by
    cases Nat.lt_or_ge 0 (eSolo.predatoryDrain - eSolo.baseSupply) with
    | inl h => exact h
    | inr h0 =>
      have hZ := Nat.le_antisymm h0 (Nat.zero_le _)
      have hAdd := Becoming.Naturals.sub_add_cancel (Nat.le_of_lt hDeficit)
      rw [hZ, Nat.zero_add] at hAdd
      exact False.elim (Nat.lt_irrefl _ (hAdd ▸ hDeficit))
  have hPairBoot := siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane initRes flr initProxy
    ePair hTime0 hNoCorrupt hSameEpoch hReqPos hPairRatePos hPairDrainPos
    (hPairEff ▸ hPairLives)
  have hSrtPioneer := srt_unilateral_pioneer_eaten rp hVuln hRaceAlive1
  have hSrtCoal := srt_critical_mass_coalition_survives_all_steps rp kCoal 0 0 hkCrit
  have hNuc := clustered_local_nucleation_escapes_blind_equilibrium 4 (Nat.le_refl 4)
  exact ⟨⟨hSoloWall.2.1, hSoloWall.2.2.1, hSoloWall.2.2.2.1⟩,
    ⟨hPairBoot.2.1, hPairBoot.2.2.1⟩,
    ⟨hSrtPioneer.1, fun t => (hSrtCoal.1 t).1⟩,
    fun u => hNuc.2.1 0 u⟩

/-! ## Part 5: Misidentification Dogma Lock-In, Finite-Prefix (`验 ⊭`), & Is–Ought (`独 ⊭`) -/

theorem siom_dogma_lockin_step (s : SiomLoopState) (e : SiomEnvState)
    (hLocked : s.model.dogmaLocked = true)
    (hFalse : s.model.falseBeliefLocked = true)
    (hOrder : s.order = myopicOrder)
    (hUnshielded : s.membrane.blocksPredatory = false) :
    (siomStep s e).1.model.dogmaLocked = true ∧
    (siomStep s e).1.model.falseBeliefLocked = true ∧
    (siomStep s e).1.order = myopicOrder ∧
    (siomStep s e).1.membrane.blocksPredatory = false ∧
    (siomStep s e).1.proxy = s.proxy + 1 ∧
    (siomStep s e).1.reserve = (s.reserve + e.baseSupply) - e.predatoryDrain := by
  have hSh : siomShieldActive s e = false := by
    unfold siomShieldActive
    rw [hUnshielded]
    rfl
  unfold siomStep siomUpdateTriad
  rw [hLocked, hSh]
  cases e.corruptSignal with
  | true => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false => exact ⟨hLocked, hFalse, hOrder, hUnshielded, rfl, rfl⟩

theorem siom_premature_corrupt_locks (s : SiomLoopState) (e : SiomEnvState)
    (hOpen : s.membrane.openLocus = false)
    (hCorrupt : e.corruptSignal = true) :
    (siomStep s e).1.model.dogmaLocked = true ∧
    (siomStep s e).1.model.falseBeliefLocked = true ∧
    (siomStep s e).1.order = myopicOrder ∧
    (siomStep s e).1.membrane.blocksPredatory = false := by
  unfold siomStep siomUpdateTriad
  rw [hOpen, hCorrupt]
  cases s.model.dogmaLocked <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem siom_dogma_lockin_orbit (s₁ : SiomLoopState) (e₁ : SiomEnvState)
    (hS1 : s₁.model.dogmaLocked = true ∧ s₁.model.falseBeliefLocked = true ∧
      s₁.order = myopicOrder ∧ s₁.membrane.blocksPredatory = false) :
    ∀ k : Nat,
      (siomOrbit s₁ e₁ k).1.model.dogmaLocked = true ∧
      (siomOrbit s₁ e₁ k).1.model.falseBeliefLocked = true ∧
      (siomOrbit s₁ e₁ k).1.order = myopicOrder ∧
      (siomOrbit s₁ e₁ k).1.membrane.blocksPredatory = false ∧
      (siomOrbit s₁ e₁ (k + 1)).1.proxy = (siomOrbit s₁ e₁ k).1.proxy + 1 ∧
      siomShieldActive (siomOrbit s₁ e₁ k).1 (siomOrbit s₁ e₁ k).2 = false
  | 0 => by
    have hStep := siom_dogma_lockin_step s₁ e₁ hS1.1 hS1.2.1 hS1.2.2.1 hS1.2.2.2
    have hSh : siomShieldActive s₁ e₁ = false := by
      unfold siomShieldActive
      rw [hS1.2.2.2]
      rfl
    exact ⟨hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2, hStep.2.2.2.2.1, hSh⟩
  | k + 1 => by
    have ih := siom_dogma_lockin_orbit s₁ e₁ hS1 k
    have hStepK := siom_dogma_lockin_step (siomOrbit s₁ e₁ k).1 (siomOrbit s₁ e₁ k).2
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1
    have hStepK1 := siom_dogma_lockin_step (siomOrbit s₁ e₁ (k + 1)).1 (siomOrbit s₁ e₁ (k + 1)).2
      hStepK.1 hStepK.2.1 hStepK.2.2.1 hStepK.2.2.2.1
    have hSh : siomShieldActive (siomOrbit s₁ e₁ (k + 1)).1 (siomOrbit s₁ e₁ (k + 1)).2 = false := by
      change siomShieldActive
        (siomStep (siomOrbit s₁ e₁ k).1 (siomOrbit s₁ e₁ k).2).1
        (siomStep (siomOrbit s₁ e₁ k).1 (siomOrbit s₁ e₁ k).2).2 = false
      unfold siomShieldActive
      rw [hStepK.2.2.2.1]
      rfl
    exact ⟨hStepK.1, hStepK.2.1, hStepK.2.2.1, hStepK.2.2.2.1, hStepK1.2.2.2.2.1, hSh⟩

/-- **Failure Wall — Misidentification Dogma Lock-In (`siom_misidentification_dogma_lockin_wall`):**
Under corrupted/adversarial feedback (`corruptSignal = true`) combined with premature closure
(`openLocus = false`), step `1` locks the loop into a self-reinforcing false-belief cancerous attractor
(`dogmaLocked = true`, `falseBeliefLocked = true`, `order = myopicOrder`, `blocksPredatory = false`):
even if feedback later turns clean (`corruptFn : Nat → Bool`), for ALL `t ≥ 1`:
1. `siomEvalOrder myopicOrder` strictly advances (`proxy` climbs at every step), creating a false
   impression of improvement;
2. `blocksPredatory = false` remains permanently locked;
3. substrate reserve drains to collapse (`¬ bareViable` and `survWeight = 0`). -/
theorem siom_misidentification_dogma_lockin_wall
    (initRes flr initProxy : Nat) (eCorrupt : SiomEnvState)
    (hFlrPos : 0 < flr)
    (hCorrupt : eCorrupt.corruptSignal = true)
    (hDeficit : eCorrupt.baseSupply < eCorrupt.predatoryDrain) :
    let s₀ := siomInitLoop initRes flr initProxy false
    let s₁ := (siomStep s₀ eCorrupt).1
    let e₁ := (siomStep s₀ eCorrupt).2
    (s₁.model.dogmaLocked = true ∧
      s₁.model.falseBeliefLocked = true ∧
      s₁.order = myopicOrder ∧
      s₁.membrane.blocksPredatory = false) ∧
    (∀ k : Nat,
      (siomOrbit s₁ e₁ k).1.model.dogmaLocked = true ∧
      (siomOrbit s₁ e₁ k).1.model.falseBeliefLocked = true ∧
      (siomOrbit s₁ e₁ k).1.membrane.blocksPredatory = false ∧
      siomEvalOrder myopicOrder
        (siomToBareState (siomOrbit s₁ e₁ k).1)
        (siomToBareState (siomOrbit s₁ e₁ (k + 1)).1)) ∧
    (∃ k : Nat,
      ¬ bareViable (siomToBareState (siomOrbit s₁ e₁ k).1) ∧
      survWeight (siomToBareState (siomOrbit s₁ e₁ k).1) = 0) := by
  let s₀ := siomInitLoop initRes flr initProxy false
  let s₁ := (siomStep s₀ eCorrupt).1
  let e₁ := (siomStep s₀ eCorrupt).2
  have hS1 := siom_premature_corrupt_locks s₀ eCorrupt rfl hCorrupt
  have hAttractor := siom_dogma_lockin_orbit s₁ e₁ hS1
  have hNeverSh : ∀ k : Nat, siomShieldActive (siomOrbit s₁ e₁ k).1 (siomOrbit s₁ e₁ k).2 = false :=
    fun k => (hAttractor k).2.2.2.2.2
  have hDecay := siom_unshielded_decay_bound s₁ e₁ hNeverSh hDeficit s₁.reserve
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₁.reserve)] at hDecay
  have hZero : (siomOrbit s₁ e₁ s₁.reserve).1.reserve = 0 :=
    Nat.le_antisymm hDecay (Nat.zero_le _)
  have hNotViab : ¬ bareViable (siomToBareState (siomOrbit s₁ e₁ s₁.reserve).1) := by
    intro hLe
    change (siomOrbit s₁ e₁ s₁.reserve).1.floor ≤ (siomOrbit s₁ e₁ s₁.reserve).1.reserve at hLe
    rw [siom_orbit_floor_const s₁ e₁ s₁.reserve, hZero] at hLe
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hFlrPos hLe)
  refine ⟨hS1, fun k => ⟨(hAttractor k).1, (hAttractor k).2.1, (hAttractor k).2.2.2.1, ?_⟩,
    ⟨s₁.reserve, hNotViab, (survWeight_zero_iff_not_viable _).mpr hNotViab⟩⟩
  change (siomOrbit s₁ e₁ k).1.proxy < (siomOrbit s₁ e₁ (k + 1)).1.proxy
  rw [(hAttractor k).2.2.2.2.1]
  exact Nat.lt_succ_self _

/-- Forever-viable loop trajectory predicate. -/
def siomForeverViable (tr : Nat → SiomLoopState) : Prop :=
  ∀ t : Nat, bareViable (siomToBareState (tr t))

/-- Observable summary of a loop state `(order, blocksPredatory, openLocus, survWeight)`. -/
def siomObs (s : SiomLoopState) : SiomOrderMode × Bool × Bool × Nat :=
  (s.order, s.membrane.blocksPredatory, s.membrane.openLocus, survWeight (siomToBareState s))

def siomGoodState : SiomLoopState :=
  ⟨⟨1, 1, 1, false, false, 0⟩, SiomOrderMode.wideVetoGuarded, ⟨true, true, 1⟩, 4, 2, 2, 2, 3, 1⟩

def siomCollapseState : SiomLoopState :=
  ⟨⟨1, 1, 1, true, true, 0⟩, SiomOrderMode.myopicProxy, ⟨false, false, 0⟩, 0, 2, 2, 2, 9, 1⟩

def siomGoodTrace : Nat → SiomLoopState :=
  fun _ => siomGoodState

def siomLateCollapseTrace (T : Nat) : Nat → SiomLoopState :=
  fun t => cond (Nat.ble t T) siomGoodState siomCollapseState

theorem siom_lateCollapseTrace_unsafe (T : Nat) :
    ¬ siomForeverViable (siomLateCollapseTrace T) := by
  intro hAll
  have hBad := hAll (T + 1)
  unfold siomLateCollapseTrace at hBad
  rw [Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)] at hBad
  exact Nat.not_succ_le_zero 1 hBad

/-- **Model–World Finite-Prefix Non-Certification (`siom_finite_prefix_never_certifies`, `验 ⊭`):**
Via `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, ANY sound finite-prefix monitor reading
loop observations `(order, blocksPredatory, openLocus, survWeight)` through horizon `T` must pass
a latent-collapse trajectory that fails past `T`. -/
theorem siom_finite_prefix_never_certifies (T : Nat)
    (refutes : List (SiomOrderMode × Bool × Bool × Nat) → Bool)
    (hSound : ∀ tr, siomForeverViable tr →
      refutes (takePrefix (fun t => siomObs (tr t)) T) = false) :
    refutes (takePrefix (fun t => siomObs (siomLateCollapseTrace T t)) T) = false ∧
    ¬ siomForeverViable (siomLateCollapseTrace T) := by
  have hAgree : ∀ t, t ≤ T →
      siomObs (siomGoodTrace t) = siomObs (siomLateCollapseTrace T t) := by
    intro t ht
    unfold siomLateCollapseTrace
    rw [Nat.ble_eq_true_of_le ht]
    rfl
  have hPrefixEq :
      takePrefix (fun t => siomObs (siomGoodTrace t)) T =
      takePrefix (fun t => siomObs (siomLateCollapseTrace T t)) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (fun t => siomObs (siomGoodTrace t)) n =
        takePrefix (fun t => siomObs (siomLateCollapseTrace T t)) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ k ih =>
      change takePrefix (fun t => siomObs (siomGoodTrace t)) k ++
          [siomObs (siomGoodTrace (k + 1))] =
        takePrefix (fun t => siomObs (siomLateCollapseTrace T t)) k ++
          [siomObs (siomLateCollapseTrace T (k + 1))]
      rw [ih (Nat.le_of_succ_le hn), hAgree (k + 1) hn]
  exact ⟨FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → SiomLoopState) => takePrefix (fun t => siomObs (tr t)) n)
    T hPrefixEq
    (fun _ => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
    refutes hSound,
    siom_lateCollapseTrace_unsafe T⟩

/-- Dynamical predicate capturing a successful bootstrapped self-iterating order-membrane loop.
The evaluative parameter `widenOverCleverExtraction : Bool` is left strictly independent. -/
def SiomLoopLaw (s : SiomLoopState) (_widenOverCleverExtraction : Bool) : Prop :=
  siomShieldedInvariant s 1 0 ∧ bareViable (siomToBareState s)

theorem siom_loop_law_inhabited : SiomLoopLaw siomGoodState false :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl 1⟩,
   Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))⟩

/-- **Is–Ought Boundary (`siom_feedback_loop_not_entails_unrestricted`, `独 ⊭`):**
Even perfect causal identification and adaptive membrane survival (`SiomLoopLaw`) is strictly
`EvaluativeIndependence.Independent` of unrestricted evaluative widening over clever extraction
and (via `Independent.cannot_entail`) never entails it. -/
theorem siom_feedback_loop_not_entails_unrestricted :
    Independent SiomLoopLaw ∧
    ¬ (∀ s v, SiomLoopLaw s v → v = true) := by
  have hIndep : Independent SiomLoopLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail siom_loop_law_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

/-! ## Part 6: Master Synthesis Joining `ISI` + `SIOM` + `EmergentVetoGenesis` + `SafeRaceTransition` -/

/-- Unified synthesis witness joining:
1. `ISI` pair-intervention recovery (`isi_entangledRecoveredModel` escaping `DMF1`'s `entangledSurv`
   wall) and `VetoGuardedOrder` / `InducedDynOrder` induction, plus `isi_insightMembrane` gating;
2. `SIOM` de novo bootstrap from `(blindModel, myopicOrder, unshieldedMembrane true)` to eternal
   `bareViable` + `wideVetoGuarded` + `blocksPredatory = true`, resisting all proxy floods;
3. `SafeRaceTransition` critical-mass coalition survival (`srt_critical_mass_coalition_survives_all_steps`)
   dominating the self-draining competitive race (`srt_tipping_cascade_dominates_race`), while
   preserving `独 ⊭` (`siom_feedback_loop_not_entails_unrestricted`). -/
def SiomMasterSynthesisHolds
    (initRes flr initProxy : Nat) (e₀ : SiomEnvState)
    (rp : srt_RaceParams) (kCoal : Nat)
    (chA chB chP : Fin 2) : Prop :=
  let s₀ := siomInitLoop initRes flr initProxy true
  let bootHorizon := e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀)
  (HasPairDrop entangledSurv ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.lt_succ_self 1⟩ ∧
    ∀ x y : UndifferentiatedSubstrate 2,
      isi_insightOrder isi_entangledRecoveredModel chA chB x y ↔
      InducedDynOrder (deNovoToBareState entangledSurv chA chB chP x)
        (deNovoToBareState entangledSurv chA chB chP y)) ∧
  (siomShieldedInvariant (siomOrbit s₀ e₀ bootHorizon).1 e₀.requiredInsights e₀.regimeEpoch ∧
    (siomToIsiMembrane (siomOrbit s₀ e₀ bootHorizon).1.membrane).partnerGate = true ∧
    (siomToIsiMembrane (siomOrbit s₀ e₀ bootHorizon).1.membrane).openLocus = true ∧
    ∀ t : Nat, bareViable (siomToBareState (siomOrbit s₀ e₀ t).1)) ∧
  (∀ t : Nat,
    bareViable (srt_coalitionState rp kCoal 0 0 true t) ∧
    srt_racePayoff rp < srt_joinPayoff rp (kCoal + t)) ∧
  (Independent SiomLoopLaw ∧ ¬ (∀ s v, SiomLoopLaw s v → v = true))

/-- **Master Synthesis (`siom_master_synthesis`):**
Unites `IterativeStructureIdentification` (`ISI`), `SelfIteratingOrderMembraneLoop` (`SIOM`),
`EmergentVetoGenesis` (`VetoGuardedOrder` / `InducedDynOrder`), and `SafeRaceTransition`
(`srt_critical_mass_coalition_survives_all_steps` + `srt_tipping_cascade_dominates_race`) in one
constructive witness while respecting `独 ⊭`. -/
theorem siom_master_synthesis
    (initRes flr initProxy : Nat) (e₀ : SiomEnvState)
    (hTime0 : e₀.time = 0)
    (hNoCorrupt : e₀.corruptSignal = false)
    (hSameEpoch : e₀.shiftedEpoch = e₀.regimeEpoch)
    (hReqPos : 0 < e₀.requiredInsights)
    (hRatePos : 0 < siomEffRate e₀)
    (hDrainPos : 0 < e₀.predatoryDrain - e₀.baseSupply)
    (hHorizonFits : flr + (e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀)) *
      (e₀.predatoryDrain - e₀.baseSupply) ≤ initRes)
    (rp : srt_RaceParams) (kCoal : Nat) (hTip : srt_kTip rp ≤ kCoal)
    (chA chB chP : Fin 2) :
    SiomMasterSynthesisHolds initRes flr initProxy e₀ rp kCoal chA chB chP := by
  have hIsi := isi_pair_probe_recovers_entangled_pair chA chB chP
  have hSiom := siom_de_novo_feedback_loop_bootstraps_wide_order_and_membrane initRes flr initProxy
    e₀ hTime0 hNoCorrupt hSameEpoch hReqPos hRatePos hDrainPos hHorizonFits
  have hTipLaw := srt_tipping_cascade_dominates_race rp kCoal hTip
  have hCrit : srt_kCrit rp ≤ kCoal := Nat.le_trans hTipLaw.1 hTip
  have hSrt := srt_critical_mass_coalition_survives_all_steps rp kCoal 0 0 hCrit
  have hMem : (siomToIsiMembrane (siomOrbit (siomInitLoop initRes flr initProxy true) e₀
      (e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀))).1.membrane).partnerGate = true ∧
      (siomToIsiMembrane (siomOrbit (siomInitLoop initRes flr initProxy true) e₀
      (e₀.feedbackDelay + siomIdSteps e₀.requiredInsights (siomEffRate e₀))).1.membrane).openLocus = true :=
    ⟨hSiom.2.1.1, hSiom.2.1.2.1⟩
  refine ⟨⟨hIsi.1.2, hIsi.2.2⟩, ⟨hSiom.2.1, hMem.1, hMem.2, fun t => (hSiom.2.2.1 t).1⟩,
    fun t => ⟨(hSrt.1 t).1, (hTipLaw.2 t).1⟩, siom_feedback_loop_not_entails_unrestricted⟩

end EndogenousOrderEscape.SelfIteratingOrderMembraneLoop
