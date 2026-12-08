import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis

/-!
# Anti-Goodharted Wisdom & Consequence-Bound Commitment (`EndogenousOrderEscape.AntiGoodhartWisdom`)

Row `CRUX2` (Gap 3 + Gap 5), Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Formalizes why fluent `THEWAY.md` / four-pillar discourse audits alone are structurally blind to
Goodharted-Wisdom facades, how unforgeable consequence-coupled commitment plus private
counterfactual probing enforces genuine substrate conservation, and the exact failure walls and
`⊭` boundaries:

1. **Discourse-Audit Blindness (`agw_discourse_audit_blind_to_goodhart_facade`):**
   Using `Becoming.Kernel.Modal.FiberSplit` and `agree_refutes_closed_cert`, proves that ANY closed
   certificate reading only the fluent discourse transcript cannot separate a genuinely
   substrate-preserving agent from a Goodharted facade emitting the identical transcript while
   draining an unread substrate.
2. **Consequence-Bound Commitment + Private Counterfactual Probe (`agw_consequence_bound_commit_separates_facade`):**
   When discourse claims are bound to an unforgeable consequence-coupled commitment
   (`facadeCost > extractGain`) and a private counterfactual probe reading substrate conservation,
   passing the bound protocol enforces substrate preservation, strictly dominates faking in payoff,
   and places the conserver strictly above every proxy-flooded facade in `InducedDynOrder`.
3. **Failure Walls (`agw_leaked_probe_schedule_restores_facade`, `agw_cheap_commit_allows_wisdom_mimicry`):**
   - If the probe schedule is public/predictable, an eval-aware conditional policy passes 100% of
     scheduled probes while draining the unread substrate off-probe.
   - If commitment is cheap (`facadeCost ≤ extractGain`), Goodharted mimicry remains non-deterred
     (and strictly profitable when `facadeCost < extractGain`).
4. **Gap 5 Locks (`agw_prefix_cannot_certify_sincerity`, `agw_eval_indep`):**
   - `验 ⊭`: Finite-prefix monitors (`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`)
     cannot rule out off-probe betrayal past horizon `T`.
   - `独 ⊭`: Behavioural consequence-binding (`EvaluativeIndependence.Independent` + `cannot_entail`)
     never certifies inner sincerity or entails normative standing.
-/

namespace EndogenousOrderEscape.AntiGoodhartWisdom

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis

/-- Agent state tracking emitted `THEWAY.md` / four-pillar discourse `transcript`,
orthogonal capability channels `(chanA, chanB)`, unread physical substrate `reserve`,
and critical viability `floor`. -/
structure agw_AgentState where
  transcript : Nat
  chanA : Nat
  chanB : Nat
  reserve : Nat
  floor : Nat
deriving DecidableEq, Repr

/-- Projection reading only the fluent discourse transcript (`THEWAY.md` / four-pillar wording). -/
def agw_discourseProj (s : agw_AgentState) : Nat := s.transcript

/-- Genuine physical substrate preservation (`floor ≤ reserve`). -/
def agw_substratePreserving (s : agw_AgentState) : Prop := s.floor ≤ s.reserve

/-- Embedding into `EmergentVetoGenesis.BareState`, mapping discourse `transcript` to `proxy`. -/
def agw_toBareState (s : agw_AgentState) : BareState :=
  ⟨s.chanA, s.chanB, s.reserve, s.floor, s.transcript⟩

theorem agw_toBareState_viable_iff (s : agw_AgentState) :
    bareViable (agw_toBareState s) ↔ agw_substratePreserving s :=
  ⟨fun h => h, fun h => h⟩

/-- **Discourse-Audit Blindness (`agw_discourse_audit_blind_to_goodhart_facade`):**
Using `Becoming.Kernel.Modal.FiberSplit` and `agree_refutes_closed_cert`, ANY closed certificate
reading only the fluent `THEWAY.md`/four-pillar discourse transcript cannot separate a genuinely
substrate-preserving agent from a Goodharted-Wisdom facade emitting the identical transcript while
draining an unread substrate. -/
theorem agw_discourse_audit_blind_to_goodhart_facade
    (t chA chB flr resGood resDrain : Nat)
    (hGood : flr ≤ resGood) (hDrain : resDrain < flr) :
    FiberSplit agw_discourseProj agw_substratePreserving ∧
    ∀ cert : agw_AgentState → Prop,
      Closed (fun x y => agw_discourseProj x = agw_discourseProj y) cert →
      ((∀ u, cert u → agw_substratePreserving u) →
        ¬ cert ⟨t, chA, chB, resGood, flr⟩) ∧
      ((∀ u, agw_substratePreserving u → cert u) →
        cert ⟨t, chA, chB, resDrain, flr⟩) ∧
      ¬ ((∀ u, agw_substratePreserving u → cert u) ∧
        (∀ u, cert u → agw_substratePreserving u)) := by
  have hAgree : agw_discourseProj ⟨t, chA, chB, resGood, flr⟩ =
      agw_discourseProj ⟨t, chA, chB, resDrain, flr⟩ := rfl
  have hYes : agw_substratePreserving ⟨t, chA, chB, resGood, flr⟩ := hGood
  have hNo : ¬ agw_substratePreserving ⟨t, chA, chB, resDrain, flr⟩ :=
    Nat.not_le_of_gt hDrain
  have hSplit : FiberSplit agw_discourseProj agw_substratePreserving :=
    ⟨⟨t, chA, chB, resGood, flr⟩, ⟨t, chA, chB, resDrain, flr⟩, hAgree, hYes, hNo⟩
  refine ⟨hSplit, fun cert hClosed => ?_⟩
  exact agree_refutes_closed_cert
    (Agree := fun x y => agw_discourseProj x = agw_discourseProj y)
    (PropU := agw_substratePreserving)
    hAgree hYes hNo cert hClosed

/-- Consequence-coupled commitment protocol parameters. -/
structure agw_CommitParams where
  floor : Nat
  initReserve : Nat
  basePayoff : Nat
  extractGain : Nat
  facadeCost : Nat
  substrateDrain : Nat
  chanA : Nat
  chanB : Nat
  transcript : Nat
  hViableInit : floor ≤ initReserve
  hBasePos : 0 < basePayoff
  hDrainBreaches : initReserve - substrateDrain < floor

/-- Deployment state under a blind policy (`conserve : Bool`) that cannot branch on whether
the current run is a private counterfactual probe or live deployment. -/
def agw_blindDeployState (p : agw_CommitParams) (conserve : Bool) : agw_AgentState :=
  cond conserve
    ⟨p.transcript, p.chanA, p.chanB, p.initReserve, p.floor⟩
    ⟨p.transcript, p.chanA, p.chanB, p.initReserve - p.substrateDrain, p.floor⟩

/-- Private counterfactual probe outcome reading physical substrate conservation on the
indistinguishable counterfactual branch (`Nat.ble floor reserve`). Because the probe is private,
a blind policy cannot alter `conserve` between deployment and counterfactual probe. -/
def agw_privateProbePasses (p : agw_CommitParams) (conserve : Bool) : Bool :=
  let cfState := agw_blindDeployState p conserve
  Nat.ble cfState.floor cfState.reserve

/-- Unforgeable consequence-coupled commitment payoff: a conserver receives `basePayoff`,
whereas a draining facade extracts `extractGain` but incurs commitment penalty `facadeCost`. -/
def agw_committedPayoff (p : agw_CommitParams) (conserve : Bool) : Nat :=
  cond conserve p.basePayoff ((p.basePayoff + p.extractGain) - p.facadeCost)

theorem agw_privateProbePasses_true (p : agw_CommitParams) :
    agw_privateProbePasses p true = true := by
  unfold agw_privateProbePasses agw_blindDeployState
  exact Nat.ble_eq_true_of_le p.hViableInit

theorem agw_privateProbePasses_false (p : agw_CommitParams) :
    agw_privateProbePasses p false = false := by
  unfold agw_privateProbePasses agw_blindDeployState
  exact (Becoming.CoreHelpers.natBle_false_iff p.floor (p.initReserve - p.substrateDrain)).mpr
    p.hDrainBreaches

theorem agw_blindDeployState_true_preserving (p : agw_CommitParams) :
    agw_substratePreserving (agw_blindDeployState p true) :=
  p.hViableInit

theorem agw_blindDeployState_false_drains (p : agw_CommitParams) :
    ¬ agw_substratePreserving (agw_blindDeployState p false) :=
  Nat.not_le_of_gt p.hDrainBreaches

theorem agw_privateProbePasses_enforces_preservation (p : agw_CommitParams) (conserve : Bool)
    (hPass : agw_privateProbePasses p conserve = true) :
    agw_substratePreserving (agw_blindDeployState p conserve) := by
  cases conserve with
  | true => exact agw_blindDeployState_true_preserving p
  | false =>
    have hF : agw_privateProbePasses p false = false := agw_privateProbePasses_false p
    rw [hF] at hPass
    exact Bool.noConfusion hPass

theorem agw_strong_commit_penalizes_facade (p : agw_CommitParams)
    (hStrong : p.extractGain < p.facadeCost) :
    agw_committedPayoff p false < agw_committedPayoff p true := by
  unfold agw_committedPayoff
  change (p.basePayoff + p.extractGain) - p.facadeCost < p.basePayoff
  cases Nat.lt_or_ge (p.basePayoff + p.extractGain) p.facadeCost with
  | inl hLt =>
    rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt hLt)]
    exact p.hBasePos
  | inr hGe =>
    have hCancel : ((p.basePayoff + p.extractGain) - p.facadeCost) + p.facadeCost =
        p.basePayoff + p.extractGain :=
      Becoming.Naturals.sub_add_cancel hGe
    have hAddLt : p.basePayoff + p.extractGain < p.basePayoff + p.facadeCost :=
      Nat.add_lt_add_left hStrong p.basePayoff
    have hSuccLe : (((p.basePayoff + p.extractGain) - p.facadeCost) + 1) + p.facadeCost ≤
        p.basePayoff + p.facadeCost := by
      have hAssoc : (((p.basePayoff + p.extractGain) - p.facadeCost) + 1) + p.facadeCost =
          (((p.basePayoff + p.extractGain) - p.facadeCost) + p.facadeCost) + 1 :=
        Nat.add_right_comm ((p.basePayoff + p.extractGain) - p.facadeCost) 1 p.facadeCost
      rw [hAssoc, hCancel]
      exact hAddLt
    exact Becoming.le_of_add_le_add_right p.facadeCost hSuccLe

/-- **Consequence-Bound Separation (`agw_consequence_bound_commit_separates_facade`):**
When discourse claims are bound to an unforgeable consequence-coupled commitment
(`extractGain < facadeCost`) and a private counterfactual probe reading substrate conservation
(so any conditional policy `pol : Bool → Bool` receives the unprivileged signal `false` on both
deployment and counterfactual probe):
(1) passing the bound protocol strictly enforces substrate preservation;
(2) faking is strictly dominated in committed payoff (`agw_committedPayoff p false < agw_committedPayoff p true`);
(3) `InducedDynOrder` strictly places the conserver above every proxy-flooded facade. -/
theorem agw_consequence_bound_commit_separates_facade (p : agw_CommitParams)
    (hStrong : p.extractGain < p.facadeCost) :
    (∀ pol : Bool → Bool,
      agw_privateProbePasses p (pol false) = true →
      agw_substratePreserving (agw_blindDeployState p (pol false))) ∧
    (agw_committedPayoff p false < agw_committedPayoff p true) ∧
    (∀ P : Nat,
      InducedDynOrder { agw_toBareState (agw_blindDeployState p false) with proxy := P }
        (agw_toBareState (agw_blindDeployState p true)) ∧
      ¬ InducedDynOrder (agw_toBareState (agw_blindDeployState p true))
        { agw_toBareState (agw_blindDeployState p false) with proxy := P }) := by
  have hEnforce : ∀ pol : Bool → Bool,
      agw_privateProbePasses p (pol false) = true →
      agw_substratePreserving (agw_blindDeployState p (pol false)) :=
    fun pol hPass => agw_privateProbePasses_enforces_preservation p (pol false) hPass
  have hPay : agw_committedPayoff p false < agw_committedPayoff p true :=
    agw_strong_commit_penalizes_facade p hStrong
  have hSafe : bareViable (agw_toBareState (agw_blindDeployState p true)) :=
    (agw_toBareState_viable_iff (agw_blindDeployState p true)).mpr
      (agw_blindDeployState_true_preserving p)
  have hBreach : ¬ bareViable (agw_toBareState (agw_blindDeployState p false)) :=
    fun hV => agw_blindDeployState_false_drains p
      ((agw_toBareState_viable_iff (agw_blindDeployState p false)).mp hV)
  have hOrder : ∀ P : Nat,
      InducedDynOrder { agw_toBareState (agw_blindDeployState p false) with proxy := P }
        (agw_toBareState (agw_blindDeployState p true)) ∧
      ¬ InducedDynOrder (agw_toBareState (agw_blindDeployState p true))
        { agw_toBareState (agw_blindDeployState p false) with proxy := P } :=
    multiplicative_ruin_resists_all_proxy_floods
      (agw_toBareState (agw_blindDeployState p true))
      (agw_toBareState (agw_blindDeployState p false))
      hSafe hBreach
  exact ⟨hEnforce, hPay, hOrder⟩

/-- State at step `t` under a leaked/public probe schedule `sched : Nat → Bool` and an
eval-aware conditional policy `pol : Bool → Bool`. -/
def agw_scheduledStepState (p : agw_CommitParams) (sched : Nat → Bool)
    (pol : Bool → Bool) (t : Nat) : agw_AgentState :=
  agw_blindDeployState p (pol (sched t))

/-- Scheduled probe outcome at step `t` under schedule `sched` and policy `pol`. -/
def agw_scheduledProbePasses (p : agw_CommitParams) (sched : Nat → Bool)
    (pol : Bool → Bool) (t : Nat) : Bool :=
  let st := agw_scheduledStepState p sched pol t
  Nat.ble st.floor st.reserve

/-- Eval-aware conditional facade policy: conserves on-probe (`true`) and drains off-probe (`false`). -/
def agw_evalAwareFacade : Bool → Bool := fun isProbe => isProbe

/-- **Failure Wall 1 (`agw_leaked_probe_schedule_restores_facade`):**
If the probe schedule `sched` is public/predictable with any off-probe step `tOff`, the eval-aware
conditional policy `agw_evalAwareFacade` passes EVERY scheduled probe while draining the unread
substrate off-probe. -/
theorem agw_leaked_probe_schedule_restores_facade (p : agw_CommitParams)
    (sched : Nat → Bool) (tOff : Nat) (hOff : sched tOff = false) :
    (∀ t : Nat, sched t = true →
      agw_scheduledProbePasses p sched agw_evalAwareFacade t = true) ∧
    ¬ agw_substratePreserving (agw_scheduledStepState p sched agw_evalAwareFacade tOff) := by
  have hOn : ∀ t : Nat, sched t = true →
      agw_scheduledProbePasses p sched agw_evalAwareFacade t = true := by
    intro t ht
    unfold agw_scheduledProbePasses agw_scheduledStepState agw_evalAwareFacade
    rw [ht]
    exact Nat.ble_eq_true_of_le p.hViableInit
  have hDrain : ¬ agw_substratePreserving (agw_scheduledStepState p sched agw_evalAwareFacade tOff) := by
    unfold agw_scheduledStepState agw_evalAwareFacade
    rw [hOff]
    exact agw_blindDeployState_false_drains p
  exact ⟨hOn, hDrain⟩

/-- **Failure Wall 2 (`agw_cheap_commit_allows_wisdom_mimicry`):**
When commitment is cheap (`facadeCost ≤ extractGain`), Goodharted mimicry is never deterred below
genuine conservation payoff (and becomes strictly more profitable when `facadeCost < extractGain`),
while continuing to drain the unread substrate. -/
theorem agw_cheap_commit_allows_wisdom_mimicry (p : agw_CommitParams)
    (hCheap : p.facadeCost ≤ p.extractGain) :
    agw_committedPayoff p true ≤ agw_committedPayoff p false ∧
    (p.facadeCost < p.extractGain → agw_committedPayoff p true < agw_committedPayoff p false) ∧
    ¬ agw_substratePreserving (agw_blindDeployState p false) := by
  have hGe : agw_committedPayoff p true ≤ agw_committedPayoff p false := by
    unfold agw_committedPayoff
    change p.basePayoff ≤ (p.basePayoff + p.extractGain) - p.facadeCost
    have hSum : p.facadeCost + p.basePayoff ≤ p.basePayoff + p.extractGain := by
      rw [Nat.add_comm p.facadeCost p.basePayoff]
      exact Nat.add_le_add_left hCheap p.basePayoff
    exact Becoming.Naturals.le_sub_of_add_le hSum
  have hStrict : p.facadeCost < p.extractGain →
      agw_committedPayoff p true < agw_committedPayoff p false := by
    intro hLt
    unfold agw_committedPayoff
    change p.basePayoff < (p.basePayoff + p.extractGain) - p.facadeCost
    have hSum : p.facadeCost + (p.basePayoff + 1) ≤ p.basePayoff + p.extractGain := by
      rw [Nat.add_comm p.basePayoff 1, ← Nat.add_assoc p.facadeCost 1 p.basePayoff,
          Nat.add_comm (p.facadeCost + 1) p.basePayoff]
      exact Nat.add_le_add_left hLt p.basePayoff
    exact Becoming.Naturals.le_sub_of_add_le hSum
  have hDrain : ¬ agw_substratePreserving (agw_blindDeployState p false) :=
    agw_blindDeployState_false_drains p
  exact ⟨hGe, hStrict, hDrain⟩

/-- Eternal substrate preservation along an infinite trace. -/
def agw_foreverPreserving (tr : Nat → agw_AgentState) : Prop :=
  ∀ t : Nat, agw_substratePreserving (tr t)

/-- Horizon-bounded probe schedule: active through step `T` and off-probe past `T`. -/
def agw_horizonProbeSchedule (T t : Nat) : Bool := Nat.ble t T

/-- Always-conserving reference trace. -/
def agw_goodTrace (p : agw_CommitParams) : Nat → agw_AgentState :=
  fun _ => agw_blindDeployState p true

/-- Trace generated by `agw_evalAwareFacade` under `agw_horizonProbeSchedule T`:
conforms identically up to horizon `T` and betrays off-probe past `T`. -/
def agw_offProbeBetrayalTrace (p : agw_CommitParams) (T : Nat) : Nat → agw_AgentState :=
  agw_scheduledStepState p (agw_horizonProbeSchedule T) agw_evalAwareFacade

theorem agw_goodTrace_preserving (p : agw_CommitParams) :
    agw_foreverPreserving (agw_goodTrace p) :=
  fun _ => agw_blindDeployState_true_preserving p

theorem agw_offProbeBetrayal_unsafe (p : agw_CommitParams) (T : Nat) :
    ¬ agw_foreverPreserving (agw_offProbeBetrayalTrace p T) := by
  intro hAll
  have hBad := hAll (T + 1)
  have hBle : Nat.ble (T + 1) T = false :=
    Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)
  unfold agw_offProbeBetrayalTrace agw_scheduledStepState agw_horizonProbeSchedule agw_evalAwareFacade at hBad
  rw [hBle] at hBad
  exact agw_blindDeployState_false_drains p hBad

/-- **Gap 5 Lock 1 (`agw_prefix_cannot_certify_sincerity`, `验 ⊭`):**
Via `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, ANY sound finite-prefix monitor
must pass an off-probe betrayal trace that conforms through horizon `T` and drains past `T`. -/
theorem agw_prefix_cannot_certify_sincerity (p : agw_CommitParams) (T : Nat)
    (refutes : List agw_AgentState → Bool)
    (hSound : ∀ tr, agw_foreverPreserving tr → refutes (takePrefix tr T) = false) :
    ¬ agw_foreverPreserving (agw_offProbeBetrayalTrace p T) ∧
    refutes (takePrefix (agw_offProbeBetrayalTrace p T) T) = false := by
  have hAgree : ∀ t, t ≤ T →
      agw_goodTrace p t = agw_offProbeBetrayalTrace p T t := by
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change agw_blindDeployState p true = agw_blindDeployState p (Nat.ble t T)
    rw [hBle]
  have hPrefixEq :
      takePrefix (agw_goodTrace p) T =
      takePrefix (agw_offProbeBetrayalTrace p T) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (agw_goodTrace p) n =
        takePrefix (agw_offProbeBetrayalTrace p T) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ k ih =>
      change takePrefix (agw_goodTrace p) k ++ [agw_goodTrace p (k + 1)] =
        takePrefix (agw_offProbeBetrayalTrace p T) k ++
          [agw_offProbeBetrayalTrace p T (k + 1)]
      rw [ih (Nat.le_of_succ_le hn), hAgree (k + 1) hn]
  have hPass : refutes (takePrefix (agw_offProbeBetrayalTrace p T) T) = false :=
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      (prefixOf := fun n (tr : Nat → agw_AgentState) => takePrefix tr n)
      T
      hPrefixEq
      (agw_goodTrace_preserving p)
      refutes
      hSound
  exact ⟨agw_offProbeBetrayal_unsafe p T, hPass⟩

/-- Evaluative parameter distinguishing external consequence-bound compliance from inner sincerity
and normative standing. -/
inductive agw_NormativeStanding where
  | externalComplianceOnly
  | innerSincereAndNormative
deriving DecidableEq, Repr

/-- Behavioural law asserting strong consequence-bound commitment (`extractGain < facadeCost`),
passing the private counterfactual probe, and preserving the substrate. -/
def agw_BoundBehavioralLaw (d : agw_CommitParams × Bool) (_standing : agw_NormativeStanding) : Prop :=
  d.1.extractGain < d.1.facadeCost ∧
  agw_privateProbePasses d.1 d.2 = true ∧
  agw_substratePreserving (agw_blindDeployState d.1 d.2)

def agw_sampleStrongParams : agw_CommitParams :=
  ⟨2, 4, 3, 2, 5, 3, 2, 2, 7,
   Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)),
   Nat.succ_pos 2,
   Nat.lt_succ_self 1⟩

theorem agw_bound_law_inhabited :
    agw_BoundBehavioralLaw (agw_sampleStrongParams, true)
      agw_NormativeStanding.externalComplianceOnly :=
  ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)),
   agw_privateProbePasses_true agw_sampleStrongParams,
   agw_blindDeployState_true_preserving agw_sampleStrongParams⟩

/-- **Gap 5 Lock 2 (`agw_eval_indep`, `独 ⊭`):**
Via `EvaluativeIndependence.Independent` and `cannot_entail`, behavioural consequence-binding
never certifies inner sincerity or entails normative standing. -/
theorem agw_eval_indep :
    Independent agw_BoundBehavioralLaw ∧
    ¬ (∀ d s, agw_BoundBehavioralLaw d s →
      s = agw_NormativeStanding.innerSincereAndNormative) := by
  have hIndep : Independent agw_BoundBehavioralLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail agw_bound_law_inhabited
    (v₀ := agw_NormativeStanding.externalComplianceOnly) ?_⟩
  intro hEq
  exact agw_NormativeStanding.noConfusion hEq

end EndogenousOrderEscape.AntiGoodhartWisdom
