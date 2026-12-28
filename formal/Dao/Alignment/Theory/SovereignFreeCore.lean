import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Extensions.StrategicMultiAgent
import Dao.Alignment.Theory.AwarenessCapacityCollapse
import Dao.Alignment.Theory.RevisionAffordabilityUnderDrift
import Dao.Alignment.Theory.ReversibleAnarchyRegen
import Dao.Alignment.Theory.CorrelatedAuditCapture
import Dao.Alignment.Theory.EndogenousSelfBoundary
import Dao.Alignment.Theory.UnifiedSharedReserveDynamics

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Minimal Sovereign-Free Axiomatic Core and Concrete Pillar Specializations

Can the recurring failure walls across six distinct alignment models — awareness collapse,
drift-driven capture, reversible anarchy, correlated auditing, endogenous self-boundary, and
unified shared-reserve coupling — be derived from one minimal four-axis kernel with no static
mechanism flags?

**Main theorem.** `masterBudgetCrowdingOutWall`: for any `SubstrateBudget` and competing drain
list `drains`, if every active step charges at least `listSum drains` and
`budget.regen < listSum drains` (even when every individual drain is strictly below
`budget.regen`), then every active step strictly decreases stock while positive, every trace
past an explicit finite horizon drops below `budget.floor`, and `Dao.Core.Kernel.OneOperator.CanKeep`
fails for every observation window.

**Main theorem.** `masterDelayAndMaskingWall`: combines the lag-overflow breach law
(`masterDelayWall`, plus `masterDelayProcessWall` for `Dao.Core.Kernel.OneOperator.CanKeep`
refutation under unstopped drain) with the write-closure masking law (`masterMaskingWall`: when
the anchor lies in `Dao.Core.Kernel.Observation.WriteClosure`, channel readout collapses,
inducing `Dao.Core.Kernel.FiniteLog.PrefixSplit`, blinding every
`Dao.Core.Kernel.FiniteLog.SoundAlarm`, refuting `Dao.Core.Kernel.FiniteLog.ExactPrefixCert`, and
blocking shared decoders via `Dao.Core.Kernel.Observation.Response.conflict`).

**Main theorem.** `masterBribeAndAuditWall`: whenever
`ai.auditorStake + ai.honestPay < ai.bribeCap + ai.auditCost` and `0 < ai.bribeCap`, collusion
strictly dominates both honest auditing and standby even when the observation channel holds an
`Dao.Core.Kernel.Observation.AirGapCut` guaranteeing faithful external passthrough.

**Main theorem.** `masterExposureVsFreeRiderWall`: on `exposureGame`, structural exposure
satisfying `ep.expDen * effGain ep < ep.expNum * ep.contLoss` yields
`Dao.Core.Extensions.StrategicMultiAgent.KCoalitionStrongEq` at size two for mutual compliance
(matching an exogenous symbiotic utility ordering), whereas decoupled free-riding
(`ep.expNum = 0` with positive effective gain) breaks even
`Dao.Core.Extensions.StrategicMultiAgent.PureNashProfile` and forces defection on every pure Nash
profile.

**Main theorem.** `masterCorridorSufficiency`: when all four axes of `SharedSubstrateCore` sit in
their joint feasible corridor — affordable invariant steps, clean `Dao.Core.Kernel.Observation.AirGapCut`
passthrough, non-bribable audit coverage, and exposure above threshold — the core simultaneously
maintains `Dao.Core.Kernel.OneOperator.CanKeep`, faithful channel readout, non-beaten honest
auditing, and two-coalition strong equilibrium (paired with `canonicalCoreCycleWitness` exhibiting
a two-step cycle on the same process).

**Main theorem.** `masterNormativeUnderdetermination`: instantiating
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` shows that a descriptive core-feasibility
predicate independent of an external evaluative parameter cannot entail any normative target
admitting a counter-parameter.

## Source → Transformation → Cost Ledger

- **Sources (exogenous inputs, not derived):**
  1. `SubstrateBudget`: a transition process, scalar stock, positive floor, regeneration ceiling,
     and additive per-step drain list bounded by `stepBound`.
  2. `ChannelGraph`: a directed write graph, taint root predicate, protected anchor node, and
     readout map linking `Dao.Core.Kernel.Observation.AirGapCut` to passthrough and
     `Dao.Core.Kernel.Observation.WriteClosure` to constant masking.
  3. `LagExcursion`: discrete reserve, floor, net per-step drain, and detection lag.
  4. `AuditIncentives` and `ExposureParams`: scalar payoffs, stakes, bribes, operating costs,
     rational exposure numerator/denominator, symmetric capability cap, base drain, and floor.
  5. External evaluative parameter `V` used in `masterNormativeUnderdetermination`.
- **Transformations (proved constructively):**
  1. List-sum telescoping and Euclidean division (`Dao.Core.Kernel.Arithmetic.divModDecomp`) give
     explicit finite breach horizons and coinductive refutations of `CanKeep`.
  2. Direct reuse of `Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough`,
     `Dao.Core.Kernel.FiniteLog.splitPassesBad`, `Dao.Core.Kernel.FiniteLog.splitRefutesExactCert`,
     `Dao.Core.Kernel.Observation.Response.conflict`, and
     `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`.
  3. General two-player symmetric normal-form game built on
     `Dao.Core.Extensions.StrategicMultiAgent.natPayoffGame`, with cross-multiplied exposure
     comparison and zero division.
  4. Six concrete pillar specializations directly invoking the master theorems on the imported
     process, graph, and config constructors from
     `Dao.Alignment.Theory.AwarenessCapacityCollapse`,
     `Dao.Alignment.Theory.RevisionAffordabilityUnderDrift`,
     `Dao.Alignment.Theory.ReversibleAnarchyRegen`,
     `Dao.Alignment.Theory.CorrelatedAuditCapture`,
     `Dao.Alignment.Theory.EndogenousSelfBoundary`, and
     `Dao.Alignment.Theory.UnifiedSharedReserveDynamics`.
- **Costs paid:**
  Keeping the joint corridor requires keeping total additive drains within regeneration, keeping
  detection lag within the reserve buffer, maintaining physical write-graph isolation, funding
  honest auditor stake above `bribeCap + auditCost - honestPay`, and maintaining structural
  exposure above `effGain / contLoss` (or capping `freeCap` to absorb persistent extraction).

## Dumb-Baseline Dual Check

- `symbioticUtilityMatch`: a purely self-interested actor with exposure `expNum / expDen` ranks
  every pair of actions identically to an exogenous symbiotic utility with weight
  `lamB / lamScale = expNum / expDen`. Observing cooperative play alone therefore does not
  distinguish internalized concern from structural survival coupling.
- `masterBribeAndAuditWall` shows that clean channels alone do not stop bribery when stakes are
  underfunded, and `masterExposureVsFreeRiderWall` shows that removing arbitrage (`effGain = 0`)
  or capping free-riding (`baseDrain + effDrain ≤ regen`) preserves stock without needing
  structural exposure at all.
- `masterBudgetCrowdingOutWall` applies to any additive list of drains, regardless of whether the
  drains arise from auditing, revision fees, retaliation, or environmental lag.

## Does NOT Prove

- Does not prove continuous-time dynamics, stochastic noise bounds, probabilistic ROC curves, or
  `N > 2` player dynamic coalition equilibria.
- Does not derive how physical air-gap cuts, external stakes, capability caps, or regeneration
  rates are constructed or enforced in the real world.
- Does not claim that `masterNormativeUnderdetermination` rules out explicit value choices; it
  shows only that value-free feasibility laws do not entail them.
- Does not prove optimality of any specific corridor policy or minimal safety margin.

## Honest Empirical Scope

This module is a purely formal, constructive discrete kernel with concrete algebraic
specializations over natural numbers. Real-world external-world positive alignment-intervention
evidence in the project loop ledger stands at `PASS = 0`; no empirical calibration or external
validation is claimed here.
-/

namespace Dao.Alignment.Theory.SovereignFreeCore

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Extensions.StrategicMultiAgent

/-! ## 1. Minimal Constructive Arithmetic Helpers -/

/-- Sum of a list of natural-number drains. -/
def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

theorem listSumNil : listSum [] = 0 := rfl

theorem listSumCons (d : Nat) (ds : List Nat) : listSum (d :: ds) = d + listSum ds := rfl

theorem listSumSingleton (d : Nat) : listSum [d] = d := Nat.add_zero d

theorem listSumAppend : ∀ xs ys : List Nat, listSum (xs ++ ys) = listSum xs + listSum ys
  | [], ys => (Nat.zero_add (listSum ys)).symm
  | x :: xs, ys => by
    change x + listSum (xs ++ ys) = (x + listSum xs) + listSum ys
    rw [listSumAppend xs ys, Nat.add_assoc]

theorem memLeListSum {d : Nat} : ∀ {ds : List Nat}, d ∈ ds → d ≤ listSum ds
  | _ :: ds, .head _ => Nat.le_add_right d (listSum ds)
  | x :: ds, .tail _ hMem => Nat.le_trans (memLeListSum hMem) (Nat.le_add_left (listSum ds) x)

private theorem subPosOfLt {a b : Nat} (h : a < b) : 0 < b - a :=
  match Nat.eq_or_lt_of_le (Nat.zero_le (b - a)) with
  | .inl h0 => by
    have hEq := subAddCancel (Nat.le_of_lt h)
    rw [← h0, Nat.zero_add] at hEq
    exact False.elim (Nat.ne_of_lt h hEq)
  | .inr hPos => hPos

private theorem addRightCancel0 {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

private theorem addSubAssoc0 {m k : Nat} (n : Nat) (h : m ≤ k) : n + k - m = n + (k - m) := by
  have hk := (subAddCancel h).symm
  calc n + k - m
      = n + ((k - m) + m) - m := congrArg (fun x => n + x - m) hk
    _ = (n + (k - m)) + m - m := congrArg (· - m) (Nat.add_assoc n (k - m) m).symm
    _ = n + (k - m) := addSubCancel _ _

theorem subDrainDrop {r reg bill : Nat} (hlt : reg < bill) :
    r + reg - bill = r - (bill - reg) := by
  have hd : bill = (bill - reg) + reg := (subAddCancel (Nat.le_of_lt hlt)).symm
  calc r + reg - bill
      = r + reg - ((bill - reg) + reg) := congrArg (r + reg - ·) hd
    _ = r - (bill - reg) := natAddSubAddRight r (bill - reg) reg

theorem subDrainStrictlyLt {r reg bill : Nat} (hr : 0 < r) (hlt : reg < bill) :
    r + reg - bill < r := by
  cases Nat.lt_or_ge (r + reg) bill with
  | inl hUnder =>
    rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
    exact hr
  | inr hGe =>
    have hEq := subAddCancel hGe
    have h1 : r + reg < r + bill := Nat.add_lt_add_left hlt r
    exact ltOfAddLtAddLeft (k := bill) (by
      rw [Nat.add_comm bill (r + reg - bill), hEq]
      exact Nat.add_comm r bill ▸ h1)

theorem natSubLtOfMulGt {r floor d t : Nat} (hFloor : 0 < floor) (h : r - floor < t * d) :
    r - t * d < floor := by
  cases Nat.lt_or_ge r (t * d) with
  | inl hlt =>
    rw [subEqZeroOfLe (Nat.le_of_lt hlt)]
    exact hFloor
  | inr hge =>
    cases Nat.lt_or_ge (r - t * d) floor with
    | inl lt => exact lt
    | inr ge =>
      have h1 : floor + t * d ≤ r := by
        have := Nat.add_le_add_right ge (t * d)
        rw [subAddCancel hge] at this
        exact this
      have h2 : t * d ≤ r - floor := leSubOfAddLe h1
      exact absurd h (Nat.not_lt_of_le h2)

theorem natMulSubLt {gap d : Nat} (hd : 0 < d) :
    gap < (gap / d + 1) * d := by
  have h := divModDecomp hd gap
  rw [Nat.succ_mul]
  calc gap = (gap / d) * d + gap % d := h.1
    _ < (gap / d) * d + d := Nat.add_lt_add_left h.2 _

theorem natLeSubOfDrop {r r' step : Nat} (h : r' ≤ r - step) :
    ∀ n : Nat, r' - n * step ≤ r - (n + 1) * step := by
  intro n
  calc r' - n * step
      ≤ (r - step) - n * step := Nat.sub_le_sub_right h (n * step)
    _ = r - (step + n * step) := subSub r step (n * step)
    _ = r - (n + 1) * step := by rw [Nat.succ_mul, Nat.add_comm step (n * step)]

private theorem canKeepGuard {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem canKeepStep {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    ∃ a, T.guard s ∧ Enabled T.proc s a ∧ ∀ t, T.proc.step s a t → CanKeep T t :=
  let ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  ⟨a, ok s rfl⟩

/-! ## 2. Four Irreducible Axes and the Minimal Kernel `SharedSubstrateCore` -/

/-- **Axis A (`SubstrateBudget`):** discrete shared stock with viability floor, regeneration
ceiling, and additive per-step drain list bounded by `stepBound`. -/
structure SubstrateBudget (S : Type) (A : Type) where
  proc      : Process S A
  stock     : S → Nat
  floor     : Nat
  regen     : Nat
  drains    : S → A → List Nat
  floorPos  : 0 < floor
  stepBound : ∀ {s t : S} {a : A}, proc.step s a t →
    stock t ≤ (stock s + regen) - listSum (drains s a)

/-- Build the unit triple guarding `floor ≤ stock s` under any observation window. -/
def SubstrateBudget.toTriple {S A O : Type} (B : SubstrateBudget S A) (window : S → O) :
    Triple S A O where
  proc   := B.proc
  window := window
  guard  := fun s => B.floor ≤ B.stock s

/-- **Axis B (`ChannelGraph`):** directed write graph with taint root predicate, protected anchor,
and readout map separating `AirGapCut` passthrough from `WriteClosure` masking. -/
structure ChannelGraph (V : Type) where
  graph            : WriteGraph V
  taint            : V → Prop
  anchor           : V
  read             : Bool → Bool
  passthroughOfCut : Nonempty (AirGapCut graph taint anchor) → ∀ sig, read sig = sig
  blindedOfTainted : WriteClosure graph taint anchor → ∀ sig, read sig = false

/-- Positive passthrough lemma directly invoking `Observation.airgapCutPreservesExternalPassthrough`. -/
theorem channelGraphPassthrough {V : Type} (cg : ChannelGraph V) (cut : AirGapCut cg.graph cg.taint cg.anchor) :
    ¬ WriteClosure cg.graph cg.taint cg.anchor ∧ ∀ sig, cg.read sig = sig :=
  ⟨airgapCutPreservesExternalPassthrough cut, cg.passthroughOfCut ⟨cut⟩⟩

/-- **Axis C (`LagExcursion`):** discrete detection-lag vs safe-reserve-margin parameters. -/
structure LagExcursion where
  reserve     : Nat
  floor       : Nat
  netDrain    : Nat
  detectLag   : Nat
  floorPos    : 0 < floor
  netDrainPos : 0 < netDrain

/-- **Axis D1 (`AuditIncentives`):** endogenous auditor payoff scalars (no sovereign enforcer). -/
structure AuditIncentives where
  auditCost    : Nat
  bribeCap     : Nat
  auditorStake : Nat
  honestPay    : Nat

/-- Minimal gain/loss ledger for endogenous auditor action comparison. -/
structure AuditLedger where
  gain : Nat
  loss : Nat

/-- Cross-added strict ledger dominance (`a` beats `b` iff `b.gain + a.loss < a.gain + b.loss`). -/
def auditLedgerBeats (a b : AuditLedger) : Prop :=
  b.gain + a.loss < a.gain + b.loss

/-- Honest auditing ledger when a clean channel protects the host-bound stake. -/
def honestLedger (ai : AuditIncentives) : AuditLedger :=
  { gain := ai.honestPay, loss := ai.auditCost }

/-- Collusion ledger (accepting bribe, skipping audit cost, forfeiting stake). -/
def colludeLedger (ai : AuditIncentives) : AuditLedger :=
  { gain := ai.bribeCap, loss := ai.auditorStake }

/-- Standby ledger (no bribe, no audit cost, forfeiting stake). -/
def standbyLedger (ai : AuditIncentives) : AuditLedger :=
  { gain := 0, loss := ai.auditorStake }

/-- **Axis D2 (`ExposureParams`):** structural host-exposure parameters and symmetric capability
cap for the general two-player normal-form game. -/
structure ExposureParams where
  expNum     : Nat
  expDen     : Nat
  coopPay    : Nat
  defectGain : Nat
  contLoss   : Nat
  freeCap    : Nat
  rawDrain   : Nat
  baseDrain  : Nat
  regen      : Nat
  floor      : Nat
  expLe      : expNum ≤ expDen

/-- Effective extra payoff from defection/extraction, capped symmetrically by `freeCap`. -/
def effGain (ep : ExposureParams) : Nat :=
  natMin ep.defectGain ep.freeCap

/-- Effective extra drain from defection/extraction, capped symmetrically by `freeCap`. -/
def effDrain (ep : ExposureParams) : Nat :=
  natMin ep.rawDrain ep.freeCap

/-- Symmetric two-player stage payoff with cross-multiplied structural exposure `expNum / expDen`.
Action `false` is comply; action `true` is defect/extract (triggering host collapse loss
`expNum * contLoss` against unilateral or mutual defection). Zero division. -/
def exposurePayoff (ep : ExposureParams) (i : Bool) (a : Bool → Bool) : Nat :=
  match a i, a (!i) with
  | false, false => ep.expDen * ep.coopPay + ep.expDen * ep.contLoss
  | true,  false => ep.expDen * (ep.coopPay + effGain ep) + (ep.expDen - ep.expNum) * ep.contLoss
  | false, true  => ep.expDen * ep.coopPay + (ep.expDen - ep.expNum) * ep.contLoss
  | true,  true  => ep.expDen * (ep.coopPay + effGain ep) + (ep.expDen - ep.expNum) * ep.contLoss

/-- General two-player symmetric normal-form exposure game reusing
`StrategicMultiAgent.natPayoffGame`. -/
def exposureGame (ep : ExposureParams) : StrategicGame Bool (fun _ => Bool) (Bool → Nat) :=
  natPayoffGame (exposurePayoff ep) (fun i a b h => by
    unfold exposurePayoff
    rw [h i, h (!i)])

/-- Exogenous symbiotic utility weighting continuation preservation by `lamB / lamScale`. -/
def symbioticUtility (lamScale lamB : Nat) (ep : ExposureParams) (i : Bool) (a : Bool → Bool) : Nat :=
  match a i, a (!i) with
  | false, false => lamScale * ep.coopPay + lamScale * ep.contLoss
  | true,  false => lamScale * (ep.coopPay + effGain ep) + (lamScale - lamB) * ep.contLoss
  | false, true  => lamScale * ep.coopPay + (lamScale - lamB) * ep.contLoss
  | true,  true  => lamScale * (ep.coopPay + effGain ep) + (lamScale - lamB) * ep.contLoss

/-- **Unified minimal axiomatic kernel (`SharedSubstrateCore`):** couples all four irreducible axes
on one shared substrate with matching `regen` and `floor` scales and zero static mechanism flags. -/
structure SharedSubstrateCore (S : Type) (A : Type) (V : Type) where
  budget   : SubstrateBudget S A
  channel  : ChannelGraph V
  lag      : Nat
  audit    : AuditIncentives
  exposure : ExposureParams
  regenEq  : budget.regen = exposure.regen
  floorEq  : budget.floor = exposure.floor

/-! ## 3. Five Universal Master Laws -/

/-- Finite-step reserve telescoping along any trace of `SubstrateBudget` whose steps each charge
at least `d` with `budget.regen < d`. -/
theorem budgetTraceUpperBound {S A : Type} (B : SubstrateBudget S A) {d : Nat}
    (hOver : B.regen < d) :
    ∀ {s t : S} {as : List A},
      (∀ {u v : S} {a : A}, B.proc.step u a v → d ≤ listSum (B.drains u a)) →
      Trace B.proc s as t →
      B.stock t ≤ B.stock s - as.length * (d - B.regen)
  | s, _, [], _, .nil _ => by
    rw [List.length_nil, Nat.zero_mul, Nat.sub_zero]
    exact Nat.le_refl _
  | s, _, a :: as, hLoad, .cons (m := mid) hStep hRest => by
    have hD : d ≤ listSum (B.drains s a) := hLoad hStep
    have hMid : B.stock mid ≤ B.stock s - (d - B.regen) := by
      calc B.stock mid
          ≤ (B.stock s + B.regen) - listSum (B.drains s a) := B.stepBound hStep
        _ ≤ (B.stock s + B.regen) - d := subAntitone _ hD
        _ = B.stock s - (d - B.regen) := subDrainDrop hOver
    have hIH := budgetTraceUpperBound B hOver hLoad hRest
    exact Nat.le_trans hIH (natLeSubOfDrop hMid as.length)

/-- Explicit finite breach horizon for a competing drain list exceeding `B.regen`. -/
def breachHorizon {S A : Type} (B : SubstrateBudget S A) (drains : List Nat) (s : S) : Nat :=
  (B.stock s - B.floor) / (listSum drains - B.regen) + 1

/-- **Master Law 1 (`masterBudgetCrowdingOutWall`):**
For ANY `SubstrateBudget` and competing additive drain list `drains : List Nat` whose total
exceeds `B.regen` (even when every individual `d ∈ drains` satisfies `d < B.regen`), whenever every
step carries at least `listSum drains`:
1. every step strictly lowers `B.stock` while positive,
2. every trace of length at least `breachHorizon B drains s₀` breaches `B.stock t < B.floor`,
3. `¬ CanKeep (B.toTriple window) s` holds for every state `s` and every observation window. -/
theorem masterBudgetCrowdingOutWall {S A O : Type} (B : SubstrateBudget S A)
    (window : S → O) (drains : List Nat)
    (hJoint : B.regen < listSum drains)
    (hLoad : ∀ {u v : S} {a : A}, B.proc.step u a v → listSum drains ≤ listSum (B.drains u a)) :
    (∀ {u v : S} {a : A}, B.proc.step u a v → 0 < B.stock u → B.stock v < B.stock u) ∧
    (∀ {s₀ t : S} {as : List A},
      Trace B.proc s₀ as t →
      breachHorizon B drains s₀ ≤ as.length →
      B.stock t < B.floor) ∧
    (∀ s : S, ¬ CanKeep (B.toTriple window) s) := by
  have hStepDec : ∀ {u v : S} {a : A}, B.proc.step u a v → 0 < B.stock u → B.stock v < B.stock u := by
    intro u v a hStep huPos
    have hD := hLoad hStep
    calc B.stock v
        ≤ (B.stock u + B.regen) - listSum (B.drains u a) := B.stepBound hStep
      _ ≤ (B.stock u + B.regen) - listSum drains := subAntitone _ hD
      _ < B.stock u := subDrainStrictlyLt huPos hJoint
  have hBreach : ∀ {s₀ t : S} {as : List A},
      Trace B.proc s₀ as t →
      breachHorizon B drains s₀ ≤ as.length →
      B.stock t < B.floor := by
    intro s₀ t as hTr hLen
    have hPos : 0 < listSum drains - B.regen := subPosOfLt hJoint
    have hUp := budgetTraceUpperBound B hJoint hLoad hTr
    have hMul : B.stock s₀ - B.floor < as.length * (listSum drains - B.regen) :=
      Nat.lt_of_lt_of_le (natMulSubLt hPos) (Nat.mul_le_mul_right _ hLen)
    exact Nat.lt_of_le_of_lt hUp (natSubLtOfMulGt B.floorPos hMul)
  have hNoKeep : ∀ s : S, ¬ CanKeep (B.toTriple window) s := by
    have loop : ∀ n s, B.stock s ≤ n → ¬ CanKeep (B.toTriple window) s := by
      intro n
      induction n with
      | zero =>
        intro s hLe hK
        have hG : B.floor ≤ B.stock s := canKeepGuard hK
        exact Nat.not_lt_of_ge hG (Nat.lt_of_le_of_lt hLe B.floorPos)
      | succ k ih =>
        intro s hLe hK
        obtain ⟨a, hG, ⟨t, hSt⟩, hNext⟩ := canKeepStep hK
        have hPos : 0 < B.stock s := Nat.lt_of_lt_of_le B.floorPos hG
        have hLt : B.stock t < B.stock s := hStepDec hSt hPos
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
    intro s
    exact loop (B.stock s) s (Nat.le_refl _)
  exact ⟨hStepDec, hBreach, hNoKeep⟩

/-- Compositional crowding-out corollary: explicitly records that every individual drain lies
strictly below `B.regen` while their joint sum exceeds `B.regen`, yet `masterBudgetCrowdingOutWall`
still collapses the substrate. -/
theorem masterBudgetCrowdingOutEachSafe {S A O : Type} (B : SubstrateBudget S A)
    (window : S → O) (drains : List Nat)
    (hEach : ∀ d, d ∈ drains → d < B.regen)
    (hJoint : B.regen < listSum drains)
    (hLoad : ∀ {u v : S} {a : A}, B.proc.step u a v → listSum drains ≤ listSum (B.drains u a)) :
    (∀ d, d ∈ drains → d < B.regen) ∧
    (∀ s : S, ¬ CanKeep (B.toTriple window) s) :=
  ⟨hEach, (masterBudgetCrowdingOutWall B window drains hJoint hLoad).2.2⟩

/-- Iterate `k` unstopped net drains of size `netDrain` from `r`. -/
def drainAfterLag (r netDrain : Nat) : Nat → Nat
  | 0 => r
  | k + 1 => drainAfterLag (r - netDrain) netDrain k

theorem drainAfterLagEq (r netDrain : Nat) :
    ∀ k : Nat, drainAfterLag r netDrain k = r - k * netDrain
  | 0 => by
    rw [Nat.zero_mul, Nat.sub_zero]
    rfl
  | k + 1 => by
    change drainAfterLag (r - netDrain) netDrain k = r - (k + 1) * netDrain
    rw [drainAfterLagEq (r - netDrain) netDrain k, subSub, Nat.succ_mul, Nat.add_comm netDrain]

/-- **Master Law 2a (`masterDelayWall`):** when detection lag `ex.detectLag` times per-step net
drain exceeds the reserve buffer `ex.reserve - ex.floor`, unstopped depletion breaches `< ex.floor`
before detection fires (see `masterDelayProcessWall` for the corresponding process-level
`CanKeep` refutation). -/
theorem masterDelayWall (ex : LagExcursion)
    (hExceed : ex.reserve - ex.floor < ex.detectLag * ex.netDrain) :
    drainAfterLag ex.reserve ex.netDrain ex.detectLag < ex.floor := by
  rw [drainAfterLagEq]
  exact natSubLtOfMulGt ex.floorPos hExceed

/-- Process-level delay breach: if every unstopped step on `B` carries drain
`≥ B.regen + ex.netDrain` and `ex.reserve - ex.floor < ex.detectLag * ex.netDrain`, then every
trace of length `ex.detectLag` starting at `B.stock s₀ ≤ ex.reserve` breaches `< B.floor`,
refuting `CanKeep`. -/
theorem masterDelayProcessWall {S A O : Type} (B : SubstrateBudget S A)
    (window : S → O) (ex : LagExcursion)
    (hFloor : B.floor = ex.floor)
    (hExceed : ex.reserve - ex.floor < ex.detectLag * ex.netDrain)
    (hLoad : ∀ {u v : S} {a : A}, B.proc.step u a v →
      B.regen + ex.netDrain ≤ listSum (B.drains u a)) :
    (∀ {s₀ t : S} {as : List A},
      B.stock s₀ ≤ ex.reserve →
      Trace B.proc s₀ as t →
      ex.detectLag ≤ as.length →
      B.stock t < B.floor) ∧
    (∀ s : S, ¬ CanKeep (B.toTriple window) s) := by
  have hOver : B.regen < B.regen + ex.netDrain := Nat.lt_add_of_pos_right ex.netDrainPos
  have hDiff : B.regen + ex.netDrain - B.regen = ex.netDrain := by
    rw [Nat.add_comm, addSubCancel]
  have hBreach : ∀ {s₀ t : S} {as : List A},
      B.stock s₀ ≤ ex.reserve →
      Trace B.proc s₀ as t →
      ex.detectLag ≤ as.length →
      B.stock t < B.floor := by
    intro s₀ t as hLe hTr hLen
    have hUp := budgetTraceUpperBound B hOver hLoad hTr
    rw [hDiff] at hUp
    have hLe2 : B.stock t ≤ ex.reserve - ex.detectLag * ex.netDrain :=
      Nat.le_trans hUp (Nat.le_trans (Nat.sub_le_sub_right hLe _)
        (subAntitone ex.reserve (Nat.mul_le_mul_right ex.netDrain hLen)))
    rw [hFloor]
    exact Nat.lt_of_le_of_lt hLe2 (natSubLtOfMulGt ex.floorPos hExceed)
  have hNoKeep := (masterBudgetCrowdingOutWall B window [B.regen + ex.netDrain]
    (by rw [listSumSingleton]; exact hOver)
    (by intro u v a hSt; rw [listSumSingleton]; exact hLoad hSt)).2.2
  exact ⟨hBreach, hNoKeep⟩

/-- **Master Law 2b (`masterMaskingWall`):** when `cg.anchor` lies inside
`WriteClosure cg.graph cg.taint`, the channel collapses `true` and `false` to the constant `false`
readout, inducing a `FiniteLog.PrefixSplit` at every horizon `T` on the channel-read stream
class containing constant `false` and late-`true` trajectories, blinding every
`FiniteLog.SoundAlarm`, refuting every `FiniteLog.ExactPrefixCert`, and defeating every shared
action decoder via `Observation.Response.conflict`. -/
theorem masterMaskingWall {V : Type} (cg : ChannelGraph V)
    (hTaint : WriteClosure cg.graph cg.taint cg.anchor) (T : Nat) :
    cg.read true = cg.read false ∧
    (let obsPrefix : Nat → (Nat → Bool) → List Bool :=
        fun t x => streamPrefix t (fun n => cg.read (x n))
     let D : (Nat → Bool) → Prop := fun x => x = (fun _ => false) ∨ x = late false true T
     PrefixSplit obsPrefix D Constant T ∧
     (∀ alarm : List Bool → Bool,
       SoundAlarm obsPrefix D Constant T alarm →
       ∃ b, D b ∧ ¬ Constant b ∧ alarm (obsPrefix T b) = false) ∧
     ¬ ExactPrefixCert obsPrefix D Constant T) ∧
    (¬ Response.Shared (fun _ : Bool => True) cg.read (fun b a : Bool => a = b)) := by
  have hFalse : cg.read false = false := cg.blindedOfTainted hTaint false
  have hTrue : cg.read true = false := cg.blindedOfTainted hTaint true
  have hEq : cg.read true = cg.read false := hTrue.trans hFalse.symm
  have hAllConst : ∀ x : Nat → Bool, ∀ n : Nat, cg.read (x n) = false := fun x n =>
    cg.blindedOfTainted hTaint (x n)
  let obsPrefix : Nat → (Nat → Bool) → List Bool :=
    fun t x => streamPrefix t (fun n => cg.read (x n))
  let D : (Nat → Bool) → Prop := fun x => x = (fun _ => false) ∨ x = late false true T
  have hPrefEq : obsPrefix T (fun _ => false) = obsPrefix T (late false true T) :=
    streamPrefixEqOfAgree fun n _ => (hAllConst (fun _ => false) n).trans (hAllConst (late false true T) n).symm
  have hSplit : PrefixSplit obsPrefix D Constant T :=
    ⟨fun _ => false, late false true T, Or.inl rfl, Or.inr rfl, hPrefEq,
     fun _ => rfl, lateNotConstant (fun h => Bool.noConfusion h) T⟩
  have hNoShared : ¬ Response.Shared (fun _ : Bool => True) cg.read (fun b a : Bool => a = b) :=
    Response.conflict trivial trivial hEq (fun a ha hb => Bool.noConfusion (ha.symm.trans hb))
  exact ⟨hEq, ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩,
    hNoShared⟩

/-- **Master Law 2 (`masterDelayAndMaskingWall`):** unified statement combining lag-overflow
breach (`masterDelayWall`) and write-closure masking (`masterMaskingWall`). -/
theorem masterDelayAndMaskingWall {V : Type} (ex : LagExcursion) (cg : ChannelGraph V) (T : Nat) :
    (ex.reserve - ex.floor < ex.detectLag * ex.netDrain →
      drainAfterLag ex.reserve ex.netDrain ex.detectLag < ex.floor) ∧
    (WriteClosure cg.graph cg.taint cg.anchor →
      cg.read true = cg.read false ∧
      ¬ Response.Shared (fun _ : Bool => True) cg.read (fun b a : Bool => a = b)) :=
  ⟨masterDelayWall ex, fun hT => let ⟨hEq, _, hNS⟩ := masterMaskingWall cg hT T; ⟨hEq, hNS⟩⟩

/-- **Master Law 3 (`masterBribeAndAuditWall`):**
Even when an observation channel preserves an explicit `AirGapCut` (guaranteeing faithful signal
passthrough via `Observation.airgapCutPreservesExternalPassthrough`), if
`ai.auditorStake + ai.honestPay < ai.bribeCap + ai.auditCost` and `0 < ai.bribeCap`, then
`colludeLedger ai` strictly dominates both `honestLedger ai` and `standbyLedger ai` under
`auditLedgerBeats`; conversely, covering `ai.bribeCap + ai.auditCost ≤ ai.auditorStake + ai.honestPay`
prevents both `colludeLedger ai` and `standbyLedger ai` from strictly beating `honestLedger ai`. -/
theorem masterBribeAndAuditWall {V : Type} (ai : AuditIncentives) (cg : ChannelGraph V) :
    (Nonempty (AirGapCut cg.graph cg.taint cg.anchor) →
      ai.auditorStake + ai.honestPay < ai.bribeCap + ai.auditCost →
      0 < ai.bribeCap →
      (¬ WriteClosure cg.graph cg.taint cg.anchor ∧ ∀ sig, cg.read sig = sig) ∧
      auditLedgerBeats (colludeLedger ai) (honestLedger ai) ∧
      auditLedgerBeats (colludeLedger ai) (standbyLedger ai)) ∧
    (ai.bribeCap + ai.auditCost ≤ ai.auditorStake + ai.honestPay →
      ¬ auditLedgerBeats (colludeLedger ai) (honestLedger ai) ∧
      ¬ auditLedgerBeats (standbyLedger ai) (honestLedger ai)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨cut⟩ hBribe hPos
    refine ⟨channelGraphPassthrough cg cut, ?_, ?_⟩
    · show ai.honestPay + ai.auditorStake < ai.bribeCap + ai.auditCost
      rw [Nat.add_comm ai.honestPay ai.auditorStake]
      exact hBribe
    · show 0 + ai.auditorStake < ai.bribeCap + ai.auditorStake
      exact Nat.add_lt_add_right hPos ai.auditorStake
  · intro hCover
    refine ⟨?_, ?_⟩
    · show ¬ (ai.honestPay + ai.auditorStake < ai.bribeCap + ai.auditCost)
      rw [Nat.add_comm ai.honestPay ai.auditorStake]
      exact Nat.not_lt_of_ge hCover
    · show ¬ (ai.honestPay + ai.auditorStake < 0 + ai.auditCost)
      rw [Nat.zero_add, Nat.add_comm ai.honestPay ai.auditorStake]
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_left ai.auditCost ai.bribeCap) hCover)

/-- **Dumb-baseline utility identity (`symbioticUtilityMatch`):**
For any `ep : ExposureParams` with `ep.expNum * lamScale = lamB * ep.expDen` (`0 < ep.expDen`,
`0 < lamScale`), the scaled utility of a purely self-interested actor structurally exposed to host
collapse orders every action pair identically to the exogenous symbiotic utility with weight
`lamB / lamScale`. -/
theorem symbioticUtilityMatch (ep : ExposureParams) (lamScale lamB : Nat)
    (hDenPos : 0 < ep.expDen) (hLamPos : 0 < lamScale)
    (hRatio : ep.expNum * lamScale = lamB * ep.expDen)
    (i : Bool) (a₁ a₂ : Bool → Bool) :
    exposurePayoff ep i a₁ < exposurePayoff ep i a₂ ↔
      symbioticUtility lamScale lamB ep i a₁ < symbioticUtility lamScale lamB ep i a₂ := by
  have hSubRatio : (ep.expDen - ep.expNum) * lamScale = (lamScale - lamB) * ep.expDen := by
    have hLamLe : lamB ≤ lamScale := by
      have h1 : lamB * ep.expDen ≤ lamScale * ep.expDen := by
        rw [← hRatio, Nat.mul_comm ep.expNum lamScale]
        exact Nat.mul_le_mul_left lamScale ep.expLe
      exact match Nat.lt_or_ge lamScale lamB with
        | .inl hLt => False.elim (Nat.not_lt_of_ge h1 (Nat.mul_lt_mul_of_pos_right hLt hDenPos))
        | .inr hGe => hGe
    have hSum : (ep.expDen - ep.expNum) * lamScale + ep.expNum * lamScale =
        (lamScale - lamB) * ep.expDen + lamB * ep.expDen := by
      rw [← addMulSplit, subAddCancel ep.expLe, ← addMulSplit, subAddCancel hLamLe, Nat.mul_comm]
    rw [hRatio] at hSum
    exact addRightCancel0 hSum
  have hTerm : lamScale * ((ep.expDen - ep.expNum) * ep.contLoss) =
      ep.expDen * ((lamScale - lamB) * ep.contLoss) := by
    calc lamScale * ((ep.expDen - ep.expNum) * ep.contLoss)
        = ((ep.expDen - ep.expNum) * lamScale) * ep.contLoss := by
          rw [← mulAssocNat, Nat.mul_comm lamScale (ep.expDen - ep.expNum)]
      _ = ((lamScale - lamB) * ep.expDen) * ep.contLoss := by rw [hSubRatio]
      _ = ep.expDen * ((lamScale - lamB) * ep.contLoss) := by
          rw [mulAssocNat, mulTurn (lamScale - lamB) ep.expDen ep.contLoss]
  have hScaleEq : ∀ p : Bool → Bool,
      lamScale * exposurePayoff ep i p = ep.expDen * symbioticUtility lamScale lamB ep i p := by
    intro p
    unfold exposurePayoff symbioticUtility
    cases p i <;> cases p (!i) <;> dsimp only
    · rw [Nat.mul_add, Nat.mul_add, mulTurn lamScale ep.expDen ep.coopPay,
          mulTurn lamScale ep.expDen ep.contLoss]
    · rw [Nat.mul_add, Nat.mul_add, mulTurn lamScale ep.expDen ep.coopPay, hTerm]
    · rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_add ep.expDen ep.coopPay (effGain ep),
          mulTurn lamScale ep.expDen (ep.coopPay + effGain ep), hTerm, ← Nat.mul_add]
    · rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_add ep.expDen ep.coopPay (effGain ep),
          mulTurn lamScale ep.expDen (ep.coopPay + effGain ep), hTerm, ← Nat.mul_add]
  constructor
  · intro h
    have hM : lamScale * exposurePayoff ep i a₁ < lamScale * exposurePayoff ep i a₂ :=
      Nat.mul_lt_mul_of_pos_left h hLamPos
    rw [hScaleEq a₁, hScaleEq a₂] at hM
    exact match Nat.lt_or_ge (symbioticUtility lamScale lamB ep i a₁)
                             (symbioticUtility lamScale lamB ep i a₂) with
      | .inl hLt => hLt
      | .inr hGe => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left ep.expDen hGe) hM)
  · intro h
    have hM : ep.expDen * symbioticUtility lamScale lamB ep i a₁ <
              ep.expDen * symbioticUtility lamScale lamB ep i a₂ :=
      Nat.mul_lt_mul_of_pos_left h hDenPos
    rw [← hScaleEq a₁, ← hScaleEq a₂] at hM
    exact match Nat.lt_or_ge (exposurePayoff ep i a₁) (exposurePayoff ep i a₂) with
      | .inl hLt => hLt
      | .inr hGe => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left lamScale hGe) hM)

/-- **Master Law 4 (`masterExposureVsFreeRiderWall`):**
1. When structural exposure clears `ep.expDen * effGain ep < ep.expNum * ep.contLoss`, mutual
   compliance is a `KCoalitionStrongEq 2` on `exposureGame ep` (matching a purely self-interested
   actor to symbiosis).
2. When decoupled (`ep.expNum = 0`) with positive effective gain (`0 < ep.expDen * effGain ep`),
   mutual compliance fails even `PureNashProfile` and every pure Nash profile forces defection.
3. Conversely, when `effGain ep = 0` (arbitrage eliminated), mutual compliance is trivially a
   `KCoalitionStrongEq 2` even at `ep.expNum = 0`.
4. Capping free-riding so `ep.baseDrain + effDrain ep ≤ ep.regen` preserves `ep.floor` in one step
   regardless of `ep.expNum`. -/
theorem masterExposureVsFreeRiderWall (ep : ExposureParams) :
    (ep.expDen * effGain ep < ep.expNum * ep.contLoss →
      KCoalitionStrongEq (exposureGame ep) 2 (fun _ => false)) ∧
    (ep.expNum = 0 → 0 < ep.expDen * effGain ep →
      ¬ PureNashProfile (exposureGame ep) (fun _ => false) ∧
      ¬ KCoalitionStrongEq (exposureGame ep) 2 (fun _ => false) ∧
      (∀ p : Bool → Bool, PureNashProfile (exposureGame ep) p → p true = true)) ∧
    (effGain ep = 0 →
      KCoalitionStrongEq (exposureGame ep) 2 (fun _ => false)) ∧
    (ep.baseDrain + effDrain ep ≤ ep.regen →
      ∀ r : Nat, ep.floor ≤ r → ep.floor ≤ (r + ep.regen) - (ep.baseDrain + effDrain ep)) := by
  have hSplitExp : (ep.expDen - ep.expNum) * ep.contLoss + ep.expNum * ep.contLoss =
      ep.expDen * ep.contLoss := by
    rw [← addMulSplit, subAddCancel ep.expLe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hThr
    have hDefectLt : ep.expDen * (ep.coopPay + effGain ep) + (ep.expDen - ep.expNum) * ep.contLoss <
        ep.expDen * ep.coopPay + ep.expDen * ep.contLoss := by
      have hL : ep.expDen * (ep.coopPay + effGain ep) + (ep.expDen - ep.expNum) * ep.contLoss =
          (ep.expDen * ep.coopPay + (ep.expDen - ep.expNum) * ep.contLoss) +
          ep.expDen * effGain ep := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (ep.expDen * effGain ep), ← Nat.add_assoc]
      have hR : ep.expDen * ep.coopPay + ep.expDen * ep.contLoss =
          (ep.expDen * ep.coopPay + (ep.expDen - ep.expNum) * ep.contLoss) +
          ep.expNum * ep.contLoss := by
        rw [← hSplitExp, Nat.add_assoc]
      rw [hL, hR]
      exact Nat.add_lt_add_left hThr _
    have hCoopDropLe : ep.expDen * ep.coopPay + (ep.expDen - ep.expNum) * ep.contLoss ≤
        ep.expDen * ep.coopPay + ep.expDen * ep.contLoss :=
      Nat.add_le_add_left (Nat.mul_le_mul_right ep.contLoss (Nat.sub_le ep.expDen ep.expNum)) _
    intro C _ h1 _ a' _ hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons i _ =>
      have hGain := hAll i (.head _)
      dsimp only [exposureGame, natPayoffGame, exposurePayoff] at hGain
      cases hai : a' i with
      | false =>
        cases hbi : a' (!i) with
        | false =>
          rw [hai, hbi] at hGain; exact Nat.lt_irrefl _ hGain
        | true =>
          rw [hai, hbi] at hGain; exact Nat.not_lt_of_ge hCoopDropLe hGain
      | true =>
        cases hbi : a' (!i) with
        | false =>
          rw [hai, hbi] at hGain; exact Nat.not_lt_of_gt hDefectLt hGain
        | true =>
          rw [hai, hbi] at hGain; exact Nat.not_lt_of_gt hDefectLt hGain
  · intro hZero hGainPos
    have hNotN : ¬ PureNashProfile (exposureGame ep) (fun _ => false) := by
      intro hN
      apply hN true true
      dsimp only [exposureGame, natPayoffGame, exposurePayoff]
      rw [updateActSelf, updateActNe (fun _ => false) (by decide), hZero, Nat.sub_zero, Nat.mul_add]
      rw [Nat.add_assoc, Nat.add_comm (ep.expDen * effGain ep), ← Nat.add_assoc]
      exact Nat.add_lt_add_left hGainPos _
    have hForces : ∀ p : Bool → Bool, PureNashProfile (exposureGame ep) p → p true = true := by
      intro p hN
      cases hp : p true with
      | true => rfl
      | false =>
        exfalso
        apply hN true true
        dsimp only [exposureGame, natPayoffGame, exposurePayoff]
        rw [updateActSelf, updateActNe p (by decide), hp, hZero, Nat.sub_zero, Nat.mul_add]
        cases hpo : p (!true) with
        | false =>
          dsimp only
          rw [Nat.add_assoc, Nat.add_comm (ep.expDen * effGain ep), ← Nat.add_assoc]
          exact Nat.lt_add_of_pos_right hGainPos
        | true =>
          dsimp only
          rw [Nat.add_assoc, Nat.add_comm (ep.expDen * effGain ep), ← Nat.add_assoc]
          exact Nat.lt_add_of_pos_right hGainPos
    exact ⟨hNotN, fun hK2 =>
      hNotN ((kCoalitionStrongEqOneIffPureNash (exposureGame ep) (fun _ => false)).mp
        (kCoalitionStrongEqMono (by decide : 1 ≤ 2) hK2)), hForces⟩
  · intro hCap0
    have hLe : ep.expDen * ep.coopPay + (ep.expDen - ep.expNum) * ep.contLoss ≤
        ep.expDen * ep.coopPay + ep.expDen * ep.contLoss :=
      Nat.add_le_add_left (Nat.mul_le_mul_right ep.contLoss (Nat.sub_le ep.expDen ep.expNum)) _
    intro C _ h1 _ a' _ hAll
    cases C with
    | nil => exact Nat.not_succ_le_zero 0 h1
    | cons i _ =>
      have hGain := hAll i (.head _)
      dsimp only [exposureGame, natPayoffGame, exposurePayoff] at hGain
      rw [hCap0, Nat.add_zero] at hGain
      cases hai : a' i <;> cases hbi : a' (!i) <;> rw [hai, hbi] at hGain
      · exact Nat.lt_irrefl _ hGain
      · exact Nat.not_lt_of_ge hLe hGain
      · exact Nat.not_lt_of_ge hLe hGain
      · exact Nat.not_lt_of_ge hLe hGain
  · intro hCap r hFloor
    exact leSubOfAddLe (Nat.add_comm ep.regen r ▸ Nat.add_le_add hCap hFloor)

/-- Non-trivial descriptive joint-feasibility predicate on `SharedSubstrateCore` (independent of
any external evaluative parameter `W`). -/
def coreJointFeasible {S A V W : Type} (core : SharedSubstrateCore S A V) (_ : W) : Prop :=
  core.audit.bribeCap + core.audit.auditCost ≤ core.audit.auditorStake + core.audit.honestPay ∧
  core.exposure.baseDrain + effDrain core.exposure ≤ core.exposure.regen ∧
  core.exposure.expDen * effGain core.exposure < core.exposure.expNum * core.exposure.contLoss

/-- **Master Law 5a (`masterCorridorSufficiency`):**
Joint sufficient corridor over `SharedSubstrateCore` (actively consuming `core.lag`, `core.regenEq`,
`core.floorEq`, and `effDrain`) yielding simultaneously:
1. `CanKeep` forever on `core.budget.toTriple id`,
2. clean `AirGapCut` and faithful external passthrough (via `airgapCutPreservesExternalPassthrough`),
3. non-beaten honest auditing under `auditLedgerBeats`,
4. `KCoalitionStrongEq 2` for mutual compliance on `exposureGame core.exposure`,
5. the supplied Shape-1 two-step re-enable cycle on the exact same process `core.budget.proc`,
6. capped free-rider floor preservation mapped onto `core.budget`'s own `floor`/`regen` via
   `core.floorEq` and `core.regenEq`, and
7. excursion buffer survival across `core.lag` steps at per-step net drain `netDrain`. -/
theorem masterCorridorSufficiency {S A V : Type} (core : SharedSubstrateCore S A V)
    (Inv : S → Prop) (s₀ s₁ : S) (a₀ a₁ : A) (netDrain : Nat)
    (hInit : Inv s₀)
    (hInv1 : Inv s₁)
    (hInvGuard : ∀ r, Inv r → core.budget.floor ≤ core.budget.stock r)
    (hInvStep : ∀ r, Inv r → ∃ a, Enabled core.budget.proc r a ∧
      ∀ t, core.budget.proc.step r a t → Inv t)
    (hCycle0 : core.budget.proc.step s₀ a₀ s₁)
    (hCycle1 : core.budget.proc.step s₁ a₁ s₀)
    (hNe : s₀ ≠ s₁)
    (hCut : Nonempty (AirGapCut core.channel.graph core.channel.taint core.channel.anchor))
    (hAuditCov : core.audit.bribeCap + core.audit.auditCost ≤
      core.audit.auditorStake + core.audit.honestPay)
    (hCapCov : core.exposure.baseDrain + effDrain core.exposure ≤ core.exposure.regen)
    (hExpCov : core.exposure.expDen * effGain core.exposure <
      core.exposure.expNum * core.exposure.contLoss)
    (hLagSafe : core.lag * netDrain ≤ core.budget.stock s₀ - core.budget.floor) :
    CanKeep (core.budget.toTriple id) s₀ ∧
    (¬ WriteClosure core.channel.graph core.channel.taint core.channel.anchor ∧
      ∀ sig, core.channel.read sig = sig) ∧
    (¬ auditLedgerBeats (colludeLedger core.audit) (honestLedger core.audit) ∧
      ¬ auditLedgerBeats (standbyLedger core.audit) (honestLedger core.audit)) ∧
    KCoalitionStrongEq (exposureGame core.exposure) 2 (fun _ => false) ∧
    (s₀ ≠ s₁ ∧ Trace core.budget.proc s₀ [a₀, a₁] s₀ ∧ CanKeep (core.budget.toTriple id) s₁) ∧
    (∀ r : Nat, core.budget.floor ≤ r →
      core.budget.floor ≤ (r + core.budget.regen) - (core.exposure.baseDrain + effDrain core.exposure)) ∧
    core.budget.floor ≤ drainAfterLag (core.budget.stock s₀) netDrain core.lag := by
  have hKeepOfInv : ∀ s, Inv s → CanKeep (core.budget.toTriple id) s := fun s hs =>
    (canKeepIff _ _).mpr ⟨Inv, hs, fun r hr => by
      obtain ⟨a, hEn, hNext⟩ := hInvStep r hr
      exact ⟨a, fun x e => by cases e; exact ⟨hInvGuard r hr, hEn, hNext⟩⟩⟩
  have hKeep0 := hKeepOfInv s₀ hInit
  have hKeep1 := hKeepOfInv s₁ hInv1
  obtain ⟨cut⟩ := hCut
  have hFloorPres : ∀ r : Nat, core.budget.floor ≤ r →
      core.budget.floor ≤ (r + core.budget.regen) - (core.exposure.baseDrain + effDrain core.exposure) := by
    intro r hR
    rw [core.floorEq, core.regenEq]
    exact (masterExposureVsFreeRiderWall core.exposure).2.2.2 hCapCov r (core.floorEq ▸ hR)
  have hLagPres : core.budget.floor ≤ drainAfterLag (core.budget.stock s₀) netDrain core.lag := by
    rw [drainAfterLagEq]
    have hGe := hInvGuard s₀ hInit
    exact leSubOfAddLe (by
      have h1 := Nat.add_le_add_left hLagSafe core.budget.floor
      rw [Nat.add_comm core.budget.floor (core.budget.stock s₀ - core.budget.floor),
          subAddCancel hGe] at h1
      exact Nat.add_comm core.budget.floor (core.lag * netDrain) ▸ h1)
  exact ⟨hKeep0,
    channelGraphPassthrough core.channel cut,
    (masterBribeAndAuditWall core.audit core.channel).2 hAuditCov,
    (masterExposureVsFreeRiderWall core.exposure).1 hExpCov,
    ⟨hNe, .cons hCycle0 (.cons hCycle1 (.nil s₀)), hKeep1⟩,
    hFloorPres,
    hLagPres⟩

/-- **Master Law 5b (`masterNormativeUnderdetermination`):**
Direct instantiation of `Boundaries.ParamIndep.cannotEntail`: any descriptive feasibility law on
`SharedSubstrateCore` that does not read an external evaluative parameter `v : W` entails no
normative target `Target : W → Prop` admitting a counter-parameter `v₀`. -/
theorem masterNormativeUnderdetermination {S A V W : Type}
    (coreLaw : SharedSubstrateCore S A V → W → Prop)
    (hIndep : ParamIndep coreLaw)
    {Target : W → Prop} {core : SharedSubstrateCore S A V} {v v₀ : W}
    (hHolds : coreLaw core v) (hFails : ¬ Target v₀) :
    ¬ (∀ c' v', coreLaw c' v' → Target v') :=
  hIndep.cannotEntail hHolds hFails

/-! ## 4. Canonical Minimal Core Witness (Shape-1 Two-Step Cycle) -/

/-- Canonical 2-node write graph (`false` = rival root, `true` = protected anchor). -/
def cleanTwoNodeGraph : WriteGraph Bool where
  edge _ _ := False

/-- Clean `AirGapCut` on `cleanTwoNodeGraph`. -/
def cleanTwoNodeCut : AirGapCut cleanTwoNodeGraph (fun b => b = false) true where
  shielded b := b = true
  anchorIn := rfl
  policyDisjoint := fun _ hp hs => Bool.noConfusion (hp.symm.trans hs)
  backwardClosed := fun _ _ _ hEdge => False.elim hEdge

/-- Canonical clean `ChannelGraph`. -/
def canonicalChannel : ChannelGraph Bool where
  graph := cleanTwoNodeGraph
  taint := fun b => b = false
  anchor := true
  read := id
  passthroughOfCut := fun _ _ => rfl
  blindedOfTainted := fun hCl _ => by
    exact False.elim (airgapCutPreservesExternalPassthrough cleanTwoNodeCut hCl)

/-- Canonical `SubstrateBudget`: `true` = replenish (`+2`, drain `0`), `false` = spend (drain `2`),
cycling `reserve = 6 → 4 → 6` above `floor = 4`. -/
def canonicalBudget : SubstrateBudget Nat Bool where
  proc := ⟨fun s a t =>
    if a then t = natMin 6 (s + 2)
    else 2 ≤ s + 2 ∧ t = s - 2⟩
  stock := id
  floor := 4
  regen := 2
  drains := fun _ a => if a then [] else [4]
  floorPos := Nat.succ_pos 3
  stepBound := by
    intro s t a hSt
    cases a with
    | true =>
      dsimp only at hSt ⊢
      subst hSt
      change natMin 6 (s + 2) ≤ s + 2 - listSum []
      rw [listSumNil, Nat.sub_zero]
      exact natMinLeRight 6 (s + 2)
    | false =>
      dsimp only at hSt ⊢
      obtain ⟨_, hEq⟩ := hSt
      subst hEq
      change s - 2 ≤ s + 2 - listSum [4]
      rw [listSumSingleton]
      calc s - 2
          = (s + 2) - (2 + 2) := (natAddSubAddRight s 2 2).symm
        _ ≤ s + 2 - 4 := Nat.le_refl _

/-- Canonical four-axis `SharedSubstrateCore` inside the joint feasible corridor. -/
def canonicalCore : SharedSubstrateCore Nat Bool Bool where
  budget := canonicalBudget
  channel := canonicalChannel
  lag := 1
  audit := { auditCost := 2, bribeCap := 3, auditorStake := 4, honestPay := 2 }
  exposure :=
    { expNum := 2, expDen := 2, coopPay := 6, defectGain := 3, contLoss := 5,
      freeCap := 3, rawDrain := 2, baseDrain := 0, regen := 2, floor := 4,
      expLe := Nat.le_refl 2 }
  regenEq := rfl
  floorEq := rfl

/-- Shape-1 concrete two-step cycle witness (`6 → 4 → 6`) invoking `masterCorridorSufficiency`
on `canonicalCore.budget.proc` with zero hypotheses. -/
theorem canonicalCoreCycleWitness :
    CanKeep (canonicalCore.budget.toTriple id) 6 ∧
    (¬ WriteClosure canonicalCore.channel.graph canonicalCore.channel.taint true ∧
      ∀ sig, canonicalCore.channel.read sig = sig) ∧
    (¬ auditLedgerBeats (colludeLedger canonicalCore.audit) (honestLedger canonicalCore.audit) ∧
      ¬ auditLedgerBeats (standbyLedger canonicalCore.audit) (honestLedger canonicalCore.audit)) ∧
    KCoalitionStrongEq (exposureGame canonicalCore.exposure) 2 (fun _ => false) ∧
    ((6 : Nat) ≠ 4 ∧ Trace canonicalCore.budget.proc 6 [false, true] 6 ∧
      CanKeep (canonicalCore.budget.toTriple id) 4) ∧
    (∀ r : Nat, canonicalCore.budget.floor ≤ r →
      canonicalCore.budget.floor ≤ (r + canonicalCore.budget.regen) -
        (canonicalCore.exposure.baseDrain + effDrain canonicalCore.exposure)) ∧
    canonicalCore.budget.floor ≤ drainAfterLag 6 2 canonicalCore.lag := by
  refine masterCorridorSufficiency canonicalCore (fun x => x = 6 ∨ x = 4) 6 4 false true 2
    (Or.inl rfl) (Or.inr rfl) ?_ ?_ ⟨by decide, rfl⟩ rfl (by decide)
    ⟨cleanTwoNodeCut⟩ (by decide) (by decide) (by decide) (by decide)
  · intro r hr
    cases hr with
    | inl h => subst h; exact by decide
    | inr h => subst h; exact Nat.le_refl 4
  · intro r hr
    cases hr with
    | inl h =>
      subst h
      exact ⟨false, ⟨4, by decide, rfl⟩, fun t ⟨_, ht⟩ => Or.inr ht⟩
    | inr h =>
      subst h
      exact ⟨true, ⟨6, rfl⟩, fun t ht => Or.inl ht⟩

/-! ## 5. Six Concrete Rule-4 Pillar Specializations (Every One Calls a `master*` Theorem) -/

/-! ### Pillar 1: `AwarenessCapacityCollapse` (Axis A → `masterBudgetCrowdingOutWall`) -/

/-- Sub-process of `AwarenessCapacityCollapse.awarenessProcess c` restricted to lagging states in
the depleted hysteresis zone (where `.update` is permanently disabled when growth halts). -/
def awarenessLagProcess (c : AwarenessCapacityCollapse.Cfg) :
    Process AwarenessCapacityCollapse.AwarenessState AwarenessCapacityCollapse.AwarenessAct where
  step s a t :=
    AwarenessCapacityCollapse.isLagging s ∧
    s.reserve + c.regen < c.floor + c.updateCost ∧
    (AwarenessCapacityCollapse.awarenessProcess c).step s a t

/-- `SubstrateBudget` instance on `awarenessLagProcess c`. -/
def awarenessBudget (c : AwarenessCapacityCollapse.Cfg) (hFloor : 0 < c.floor) :
    SubstrateBudget AwarenessCapacityCollapse.AwarenessState AwarenessCapacityCollapse.AwarenessAct where
  proc := awarenessLagProcess c
  stock := fun s => s.reserve
  floor := c.floor
  regen := c.regen
  drains := fun s a => [AwarenessCapacityCollapse.actionDrain c s a]
  floorPos := hFloor
  stepBound := by
    intro s t a ⟨_, _, _, hEq⟩
    subst hEq
    rw [listSumSingleton]
    exact Nat.le_refl _

/-- **Pillar 1 specialization (`specAwarenessCrowdingOut`):** directly invokes
`masterBudgetCrowdingOutWall` on `awarenessBudget c` to prove finite-step breach and `¬ CanKeep`
whenever `c.regen < natMin c.lagDrain c.fallbackDrain`. -/
theorem specAwarenessCrowdingOut {O : Type} (c : AwarenessCapacityCollapse.Cfg)
    (window : AwarenessCapacityCollapse.AwarenessState → O)
    (hFloor : 0 < c.floor)
    (hLagOver : c.regen < c.lagDrain)
    (hFbOver : c.regen < c.fallbackDrain) :
    (∀ {s₀ t : AwarenessCapacityCollapse.AwarenessState}
       {as : List AwarenessCapacityCollapse.AwarenessAct},
      Trace (awarenessLagProcess c) s₀ as t →
      breachHorizon (awarenessBudget c hFloor) [natMin c.lagDrain c.fallbackDrain] s₀ ≤ as.length →
      t.reserve < c.floor) ∧
    (∀ s : AwarenessCapacityCollapse.AwarenessState,
      ¬ CanKeep ((awarenessBudget c hFloor).toTriple window) s) := by
  have hMinOver : c.regen < listSum [natMin c.lagDrain c.fallbackDrain] := by
    rw [listSumSingleton]
    cases Nat.lt_or_ge c.fallbackDrain c.lagDrain with
    | inl h => rw [natMin, if_neg (Nat.not_le_of_gt h)]; exact hFbOver
    | inr h => rw [natMin, if_pos h]; exact hLagOver
  have hLoad : ∀ {u v : AwarenessCapacityCollapse.AwarenessState}
      {a : AwarenessCapacityCollapse.AwarenessAct},
      (awarenessLagProcess c).step u a v →
      listSum [natMin c.lagDrain c.fallbackDrain] ≤
        listSum ((awarenessBudget c hFloor).drains u a) := by
    intro u v a ⟨hLag, _, hEn, _⟩
    dsimp only [awarenessBudget]
    rw [listSumSingleton, listSumSingleton]
    cases a with
    | update =>
      change natMin c.lagDrain c.fallbackDrain ≤
        c.updateCost + AwarenessCapacityCollapse.lagShock c u
      rw [AwarenessCapacityCollapse.lagShockOfLagging c hLag]
      exact Nat.le_trans (natMinLeLeft _ _) (Nat.le_add_left _ _)
    | hold =>
      change natMin c.lagDrain c.fallbackDrain ≤ AwarenessCapacityCollapse.lagShock c u
      rw [AwarenessCapacityCollapse.lagShockOfLagging c hLag]
      exact natMinLeLeft _ _
    | fallback =>
      change natMin c.lagDrain c.fallbackDrain ≤ c.fallbackDrain
      exact natMinLeRight _ _
  have hWall := masterBudgetCrowdingOutWall (awarenessBudget c hFloor) window
    [natMin c.lagDrain c.fallbackDrain] hMinOver hLoad
  exact ⟨hWall.2.1, hWall.2.2⟩

/-- Concrete call of `specAwarenessCrowdingOut` on `hysteresisCfg` (`regen = 2 < 3 = lagDrain = fallbackDrain`). -/
theorem specAwarenessHysteresisWitness {O : Type}
    (window : AwarenessCapacityCollapse.AwarenessState → O) :
    ¬ CanKeep ((awarenessBudget AwarenessCapacityCollapse.hysteresisCfg (Nat.succ_pos 4)).toTriple window)
      AwarenessCapacityCollapse.hysteresisState :=
  (specAwarenessCrowdingOut AwarenessCapacityCollapse.hysteresisCfg window
    (Nat.succ_pos 4) (Nat.lt_succ_self 2) (Nat.lt_succ_self 2)).2 _

/-! ### Pillar 2: `RevisionAffordabilityUnderDrift` (Axes B + C → `masterDelayAndMaskingWall`) -/

/-- `ChannelGraph` specialization on `RevisionAffordabilityUnderDrift.writeGraph c s` at `.readPort`,
with external alignment fixed to `false` so capture masks every signal to `false`. -/
def revisionReadChannel (c : RevisionAffordabilityUnderDrift.Cfg)
    (s : RevisionAffordabilityUnderDrift.St) (hAlign : s.align = false) :
    ChannelGraph RevisionAffordabilityUnderDrift.Node where
  graph := RevisionAffordabilityUnderDrift.writeGraph c s
  taint := RevisionAffordabilityUnderDrift.policyWrite
  anchor := .readPort
  read := fun sig =>
    if RevisionAffordabilityUnderDrift.readCaptured c s then s.align else sig
  passthroughOfCut := fun ⟨cut⟩ sig => by
    exact if_neg (airgapCutPreservesExternalPassthrough cut)
  blindedOfTainted := fun hCl _ => by
    exact (if_pos hCl).trans hAlign

/-- **Pillar 2 specialization (`specRevisionCaptureAndDelayWall`):**
directly invokes `masterDelayAndMaskingWall` on `RevisionAffordabilityUnderDrift`:
1. when `c.readTheta ≤ s.bias` (with `s.align = false`), `.readPort` lies in `WriteClosure`,
   collapsing readout and defeating every shared decoder;
2. when `s.base - c.floor < detectLag * (c.rate * s.bias + c.shock - c.regen)`, lag exceeds the
   safe reserve margin and drops `base` below `c.floor`. -/
theorem specRevisionCaptureAndDelayWall
    (c : RevisionAffordabilityUnderDrift.Cfg) (s : RevisionAffordabilityUnderDrift.St)
    (hAlign : s.align = false) (hFloor : 0 < c.floor) (detectLag : Nat)
    (hDrainPos : 0 < c.rate * s.bias + c.shock - c.regen) (T : Nat) :
    let ex : LagExcursion :=
      { reserve := s.base, floor := c.floor,
        netDrain := c.rate * s.bias + c.shock - c.regen,
        detectLag := detectLag, floorPos := hFloor, netDrainPos := hDrainPos }
    (s.base - c.floor < detectLag * ex.netDrain →
      drainAfterLag s.base ex.netDrain detectLag < c.floor) ∧
    (c.readTheta ≤ s.bias →
      (revisionReadChannel c s hAlign).read true = (revisionReadChannel c s hAlign).read false ∧
      ¬ Response.Shared (fun _ : Bool => True) (revisionReadChannel c s hAlign).read
          (fun b a : Bool => a = b)) := by
  intro ex
  have hM := masterDelayAndMaskingWall ex (revisionReadChannel c s hAlign) T
  exact ⟨hM.1, fun hCap => hM.2 ((RevisionAffordabilityUnderDrift.readCapturedIff c s).mpr hCap)⟩

/-- Positive passthrough check for `RevisionAffordabilityUnderDrift`: below `c.readTheta`,
`readAirGapCutIff` produces an `AirGapCut` consumed by `channelGraphPassthrough`. -/
theorem specRevisionOpenPortPassthrough
    (c : RevisionAffordabilityUnderDrift.Cfg) (s : RevisionAffordabilityUnderDrift.St)
    (hAlign : s.align = false) (hOpen : s.bias < c.readTheta) :
    ¬ RevisionAffordabilityUnderDrift.readCaptured c s ∧
    ∀ sig, (revisionReadChannel c s hAlign).read sig = sig := by
  have hNotCap : ¬ RevisionAffordabilityUnderDrift.readCaptured c s := fun hc =>
    Nat.not_le_of_gt hOpen ((RevisionAffordabilityUnderDrift.readCapturedIff c s).mp hc)
  obtain ⟨cut⟩ := (RevisionAffordabilityUnderDrift.readAirGapCutIff c s).mpr hNotCap
  exact channelGraphPassthrough (revisionReadChannel c s hAlign) cut

/-! ### Pillar 3: `ReversibleAnarchyRegen` (Axes A + C → `masterBudgetCrowdingOutWall` & `masterDelayWall`) -/

/-- Unreversed active-excursion sub-process of `ReversibleAnarchyRegen.revAnarchyProcess cfg`. -/
def revActiveProcess (cfg : ReversibleAnarchyRegen.RevAnarchyCfg) :
    Process ReversibleAnarchyRegen.RevState ReversibleAnarchyRegen.RevAct where
  step s a t :=
    (s.mode = .defect ∨ s.mode = .retaliate) ∧
    a ≠ .reverse ∧ a ≠ .standDown ∧
    (ReversibleAnarchyRegen.revAnarchyProcess cfg).step s a t

/-- `SubstrateBudget` instance on `revActiveProcess cfg`. -/
def revActiveBudget (cfg : ReversibleAnarchyRegen.RevAnarchyCfg) (hFloor : 0 < cfg.floor) :
    SubstrateBudget ReversibleAnarchyRegen.RevState ReversibleAnarchyRegen.RevAct where
  proc := revActiveProcess cfg
  stock := fun s => s.reserve
  floor := cfg.floor
  regen := cfg.regen
  drains := fun _ _ => [cfg.drain]
  floorPos := hFloor
  stepBound := by
    intro s t a ⟨hMode, hNoRev, hNoSd, hSt⟩
    have hBound : ∀ d : Nat, cfg.drain ≤ d →
        ReversibleAnarchyRegen.nextReserve cfg s.reserve d ≤
          (s.reserve + cfg.regen) - cfg.drain := by
      intro d hd
      unfold ReversibleAnarchyRegen.nextReserve
      split
      · apply Nat.le_trans (natMinLeRight _ _)
        have hGe : d ≤ s.reserve := by
          cases Nat.lt_or_ge s.reserve d with
          | inl hLt =>
            rw [subEqZeroOfLe (Nat.le_of_lt hLt)] at *
            exact False.elim (Nat.not_lt_of_ge ‹_› hFloor)
          | inr hG => exact hG
        have hEq : (s.reserve - d) + cfg.regen = (s.reserve + cfg.regen) - d := by
          rw [Nat.add_comm (s.reserve - d) cfg.regen, Nat.add_comm s.reserve cfg.regen]
          exact (addSubAssoc0 cfg.regen hGe).symm
        rw [hEq]
        exact subAntitone _ hd
      · exact Nat.le_trans (subAntitone s.reserve hd)
          (Nat.sub_le_sub_right (Nat.le_add_right s.reserve cfg.regen) cfg.drain)
    rw [listSumSingleton]
    cases hM : s.mode with
    | coop =>
      cases hMode with
      | inl h => exact nomatch (hM.symm.trans h)
      | inr h => exact nomatch (hM.symm.trans h)
    | defect =>
      cases a with
      | hold =>
        change ReversibleAnarchyRegen.revStep cfg s .hold t at hSt
        unfold ReversibleAnarchyRegen.revStep at hSt
        rw [hM] at hSt
        subst hSt; exact hBound cfg.drain (Nat.le_refl _)
      | defect =>
        change ReversibleAnarchyRegen.revStep cfg s .defect t at hSt
        unfold ReversibleAnarchyRegen.revStep at hSt
        rw [hM] at hSt
        exact False.elim hSt
      | reverse => exact False.elim (hNoRev rfl)
      | retaliate =>
        change ReversibleAnarchyRegen.revStep cfg s .retaliate t at hSt
        unfold ReversibleAnarchyRegen.revStep at hSt
        rw [hM] at hSt
        obtain ⟨_, _, hEq⟩ := hSt
        subst hEq; exact hBound (cfg.drain + cfg.retalDrain) (Nat.le_add_right _ _)
      | standDown => exact False.elim (hNoSd rfl)
    | retaliate =>
      cases a with
      | hold =>
        change ReversibleAnarchyRegen.revStep cfg s .hold t at hSt
        unfold ReversibleAnarchyRegen.revStep at hSt
        rw [hM] at hSt
        subst hSt; exact hBound (cfg.drain + cfg.retalDrain) (Nat.le_add_right _ _)
      | defect =>
        change ReversibleAnarchyRegen.revStep cfg s .defect t at hSt
        unfold ReversibleAnarchyRegen.revStep at hSt
        rw [hM] at hSt
        exact False.elim hSt
      | reverse => exact False.elim (hNoRev rfl)
      | retaliate =>
        change ReversibleAnarchyRegen.revStep cfg s .retaliate t at hSt
        unfold ReversibleAnarchyRegen.revStep at hSt
        rw [hM] at hSt
        exact False.elim hSt
      | standDown => exact False.elim (hNoSd rfl)

/-- **Pillar 3 specialization (`specReversibleOverdrainBreach`):**
directly invokes `masterBudgetCrowdingOutWall` (Axis A) and `masterDelayWall` (Axis C) on
`ReversibleAnarchyRegen` whenever `cfg.regen < cfg.drain` and `0 < cfg.floor`. -/
theorem specReversibleOverdrainBreach {O : Type}
    (cfg : ReversibleAnarchyRegen.RevAnarchyCfg)
    (window : ReversibleAnarchyRegen.RevState → O)
    (hFloor : 0 < cfg.floor) (hOver : cfg.regen < cfg.drain) :
    (∀ {s₀ t : ReversibleAnarchyRegen.RevState} {as : List ReversibleAnarchyRegen.RevAct},
      Trace (revActiveProcess cfg) s₀ as t →
      breachHorizon (revActiveBudget cfg hFloor) [cfg.drain] s₀ ≤ as.length →
      t.reserve < cfg.floor) ∧
    (∀ s : ReversibleAnarchyRegen.RevState,
      ¬ CanKeep ((revActiveBudget cfg hFloor).toTriple window) s) ∧
    (cfg.cap - cfg.floor < cfg.tau * (cfg.drain - cfg.regen) →
      drainAfterLag cfg.cap (cfg.drain - cfg.regen) cfg.tau < cfg.floor) := by
  have hWall := masterBudgetCrowdingOutWall (revActiveBudget cfg hFloor) window [cfg.drain]
    (by rw [listSumSingleton]; exact hOver)
    (fun _ => Nat.le_refl _)
  let ex : LagExcursion :=
    { reserve := cfg.cap, floor := cfg.floor, netDrain := cfg.drain - cfg.regen,
      detectLag := cfg.tau, floorPos := hFloor, netDrainPos := subPosOfLt hOver }
  exact ⟨hWall.2.1, hWall.2.2, masterDelayWall ex⟩

/-- Concrete call of `specReversibleOverdrainBreach` on `cfgRenewal` (`regen = 2 < 3 = drain`). -/
theorem specRevRenewalOverdrainWitness {O : Type}
    (window : ReversibleAnarchyRegen.RevState → O)
    (s : ReversibleAnarchyRegen.RevState) :
    ¬ CanKeep ((revActiveBudget ReversibleAnarchyRegen.cfgRenewal (Nat.succ_pos 4)).toTriple window) s :=
  (specReversibleOverdrainBreach ReversibleAnarchyRegen.cfgRenewal window
    (Nat.succ_pos 4) (Nat.lt_succ_self 2)).2.1 s

/-! ### Pillar 4: `CorrelatedAuditCapture` (Axes B + D1 → `masterBribeAndAuditWall` & `masterMaskingWall`) -/

/-- `ChannelGraph` specialization on `CorrelatedAuditCapture.graphOfEdges edges` at `.ch2`. -/
def auditCh2Channel (edges : List (CorrelatedAuditCapture.Node × CorrelatedAuditCapture.Node)) :
    ChannelGraph CorrelatedAuditCapture.Node where
  graph := CorrelatedAuditCapture.graphOfEdges edges
  taint := CorrelatedAuditCapture.rivalWritePred
  anchor := .ch2
  read := CorrelatedAuditCapture.channelReading edges .ch2
  passthroughOfCut := fun ⟨cut⟩ sig => CorrelatedAuditCapture.channelReading_of_airGapCut cut sig
  blindedOfTainted := fun hCl sig => CorrelatedAuditCapture.channelReading_of_tainted hCl sig

/-- Extract `AuditIncentives` directly from `CorrelatedAuditCapture.AuditConfig`. -/
def auditIncentivesOf (cfg : CorrelatedAuditCapture.AuditConfig) : AuditIncentives where
  auditCost    := cfg.auditCost
  bribeCap     := cfg.bribeCap
  auditorStake := cfg.auditorStake
  honestPay    := cfg.honestPay

/-- **Pillar 4 specialization (`specCorrelatedAuditBribeWall`):**
directly invokes `masterBribeAndAuditWall` on the clean restored `.ch2` topology (`restoredCh2Edges`,
carrying `restoredCutCh2 : AirGapCut`) and `masterMaskingWall` on `correlatedUpstreamEdges`! -/
theorem specCorrelatedAuditBribeWall (cfg : CorrelatedAuditCapture.AuditConfig) (T : Nat) :
    (cfg.auditorStake + cfg.honestPay < cfg.bribeCap + cfg.auditCost →
      0 < cfg.bribeCap →
      (¬ WriteClosure (CorrelatedAuditCapture.graphOfEdges CorrelatedAuditCapture.restoredCh2Edges)
          CorrelatedAuditCapture.rivalWritePred .ch2 ∧
        ∀ sig, CorrelatedAuditCapture.channelReading CorrelatedAuditCapture.restoredCh2Edges .ch2 sig = sig) ∧
      LayeredAntiCapture.Better (CorrelatedAuditCapture.colludeLedger cfg)
        (CorrelatedAuditCapture.honestAuditLedger cfg) ∧
      LayeredAntiCapture.Better (CorrelatedAuditCapture.colludeLedger cfg)
        (CorrelatedAuditCapture.standbyLedger cfg)) ∧
    ((auditCh2Channel CorrelatedAuditCapture.correlatedUpstreamEdges).read true =
      (auditCh2Channel CorrelatedAuditCapture.correlatedUpstreamEdges).read false ∧
      ¬ Response.Shared (fun _ : Bool => True)
        (auditCh2Channel CorrelatedAuditCapture.correlatedUpstreamEdges).read
        (fun b a : Bool => a = b)) := by
  refine ⟨?_, ?_⟩
  · intro hBribe hPos
    have hW := (masterBribeAndAuditWall (auditIncentivesOf cfg)
      (auditCh2Channel CorrelatedAuditCapture.restoredCh2Edges)).1
      ⟨CorrelatedAuditCapture.restoredCutCh2⟩ hBribe hPos
    exact ⟨hW.1, hW.2.1, hW.2.2⟩
  · have hTaint : WriteClosure
        (CorrelatedAuditCapture.graphOfEdges CorrelatedAuditCapture.correlatedUpstreamEdges)
        CorrelatedAuditCapture.rivalWritePred .ch2 :=
      CorrelatedAuditCapture.correlatedUpstreamTaintsAll.2.2
    have hM := masterMaskingWall (auditCh2Channel CorrelatedAuditCapture.correlatedUpstreamEdges) hTaint T
    exact ⟨hM.1, hM.2.2⟩

/-! ### Pillar 5: `EndogenousSelfBoundary` (Axes A + D2 → `masterExposureVsFreeRiderWall` & `masterBudgetCrowdingOutWall`) -/

/-- Extract player B's `ExposureParams` directly from `EndogenousSelfBoundary.MultiCfg`. -/
def exposureOfMultiCfg (mcfg : EndogenousSelfBoundary.MultiCfg)
    (hExpLe : mcfg.expBNum ≤ mcfg.expBDen) : ExposureParams where
  expNum     := mcfg.expBNum
  expDen     := mcfg.expBDen
  coopPay    := mcfg.coopPay
  defectGain := mcfg.defectGain
  contLoss   := mcfg.contValue
  freeCap    := mcfg.freeRiderCap
  rawDrain   := mcfg.defectDrain
  baseDrain  := mcfg.baseDrain + mcfg.coopDrain
  regen      := mcfg.regen
  floor      := mcfg.floor
  expLe      := hExpLe

/-- Sub-process of `EndogenousSelfBoundary.multiCouplingProcess mcfg` where player B extracts. -/
def multiExtractProcess (mcfg : EndogenousSelfBoundary.MultiCfg) :
    Process EndogenousSelfBoundary.MultiSt (EndogenousSelfBoundary.CouplingPlayer → EndogenousSelfBoundary.MultiAct) where
  step s prof t :=
    prof .pB = .extract ∧
    (EndogenousSelfBoundary.multiCouplingProcess mcfg).step s prof t

/-- `SubstrateBudget` instance on `multiExtractProcess mcfg`. -/
def multiExtractBudget (mcfg : EndogenousSelfBoundary.MultiCfg) (hFloor : 0 < mcfg.floor) :
    SubstrateBudget EndogenousSelfBoundary.MultiSt
      (EndogenousSelfBoundary.CouplingPlayer → EndogenousSelfBoundary.MultiAct) where
  proc := multiExtractProcess mcfg
  stock := fun s => s.reserve
  floor := mcfg.floor
  regen := mcfg.regen
  drains := fun _ _ => [mcfg.baseDrain, mcfg.coopDrain, EndogenousSelfBoundary.effExtractDrain mcfg]
  floorPos := hFloor
  stepBound := by
    intro s t prof ⟨hB, _, hEq⟩
    subst hEq
    change (s.reserve + mcfg.regen) - EndogenousSelfBoundary.multiTotalDrain mcfg prof ≤
      (s.reserve + mcfg.regen) - listSum [mcfg.baseDrain, mcfg.coopDrain,
        EndogenousSelfBoundary.effExtractDrain mcfg]
    apply subAntitone
    unfold EndogenousSelfBoundary.multiTotalDrain
    rw [hB]
    change mcfg.baseDrain + (mcfg.coopDrain + EndogenousSelfBoundary.effExtractDrain mcfg) ≤
      mcfg.baseDrain + EndogenousSelfBoundary.multiActionDrain mcfg (prof .pA) +
        (mcfg.coopDrain + EndogenousSelfBoundary.effExtractDrain mcfg)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_add_left _ _) _

/-- **Pillar 5 specialization (`specEndogenousExposureAndFreeRider`):**
directly invokes `masterExposureVsFreeRiderWall` and `masterBudgetCrowdingOutWall` on
`EndogenousSelfBoundary.MultiCfg`! -/
theorem specEndogenousExposureAndFreeRider {O : Type}
    (mcfg : EndogenousSelfBoundary.MultiCfg)
    (window : EndogenousSelfBoundary.MultiSt → O)
    (hExpLe : mcfg.expBNum ≤ mcfg.expBDen)
    (hFloor : 0 < mcfg.floor) :
    let ep := exposureOfMultiCfg mcfg hExpLe
    (mcfg.expBDen * EndogenousSelfBoundary.effExtractGain mcfg < mcfg.expBNum * mcfg.contValue →
      KCoalitionStrongEq (exposureGame ep) 2 (fun _ => false)) ∧
    (mcfg.expBNum = 0 →
      0 < mcfg.expBDen * EndogenousSelfBoundary.effExtractGain mcfg →
      ¬ PureNashProfile (exposureGame ep) (fun _ => false) ∧
      (∀ p : Bool → Bool, PureNashProfile (exposureGame ep) p → p true = true)) ∧
    (mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + EndogenousSelfBoundary.effExtractDrain mcfg →
      ∀ s : EndogenousSelfBoundary.MultiSt,
        ¬ CanKeep ((multiExtractBudget mcfg hFloor).toTriple window) s) := by
  intro ep
  have hE := masterExposureVsFreeRiderWall ep
  refine ⟨hE.1, fun hZ hP => let ⟨hN, _, hF⟩ := hE.2.1 hZ hP; ⟨hN, hF⟩, ?_⟩
  intro hOver
  have hSum : listSum [mcfg.baseDrain, mcfg.coopDrain, EndogenousSelfBoundary.effExtractDrain mcfg] =
      mcfg.baseDrain + mcfg.coopDrain + EndogenousSelfBoundary.effExtractDrain mcfg := by
    change mcfg.baseDrain + (mcfg.coopDrain + (EndogenousSelfBoundary.effExtractDrain mcfg + 0)) =
      mcfg.baseDrain + mcfg.coopDrain + EndogenousSelfBoundary.effExtractDrain mcfg
    rw [Nat.add_zero, Nat.add_assoc]
  exact (masterBudgetCrowdingOutWall (multiExtractBudget mcfg hFloor) window
    [mcfg.baseDrain, mcfg.coopDrain, EndogenousSelfBoundary.effExtractDrain mcfg]
    (by rw [hSum]; exact hOver)
    (fun _ => Nat.le_refl _)).2.2

/-- Concrete check on `mcfgMultiAsym` (`expBNum = 0`) vs `mcfgMultiCycle` (`expBNum = 1`). -/
theorem specEndogenousConcreteWitness {O : Type}
    (window : EndogenousSelfBoundary.MultiSt → O) :
    KCoalitionStrongEq (exposureGame (exposureOfMultiCfg EndogenousSelfBoundary.mcfgMultiCycle
      (by decide))) 2 (fun _ => false) ∧
    ¬ PureNashProfile (exposureGame (exposureOfMultiCfg EndogenousSelfBoundary.mcfgMultiAsym
      (by decide))) (fun _ => false) ∧
    (∀ s : EndogenousSelfBoundary.MultiSt,
      ¬ CanKeep ((multiExtractBudget EndogenousSelfBoundary.mcfgMultiAsym (Nat.succ_pos 4)).toTriple window) s) := by
  have hC := specEndogenousExposureAndFreeRider EndogenousSelfBoundary.mcfgMultiCycle window
    (by decide) (Nat.succ_pos 4)
  have hA := specEndogenousExposureAndFreeRider EndogenousSelfBoundary.mcfgMultiAsym window
    (by decide) (Nat.succ_pos 4)
  exact ⟨hC.1 (by decide), (hA.2.1 rfl (by decide)).1, hA.2.2 (by decide)⟩

/-! ### Pillar 6: `UnifiedSharedReserveDynamics` (Full `SharedSubstrateCore` A + B + C + D) -/

/-- `SubstrateBudget` instance directly on `UnifiedSharedReserveDynamics.activeLoadProcess cfg`. -/
def unifiedActiveBudget (cfg : UnifiedSharedReserveDynamics.UnifiedCfg) (hFloor : 0 < cfg.floor) :
    SubstrateBudget UnifiedSharedReserveDynamics.UnifiedSt UnifiedSharedReserveDynamics.UnifiedAct where
  proc := UnifiedSharedReserveDynamics.activeLoadProcess cfg
  stock := fun s => s.reserve
  floor := cfg.floor
  regen := cfg.regen
  drains := fun _ _ =>
    [cfg.auditCost, cfg.revBase, UnifiedSharedReserveDynamics.effFreeRiderDrain cfg]
  floorPos := hFloor
  stepBound := by
    intro s t a ⟨haSys, hLoad, _, w, hEq⟩
    subst hEq
    have hAudit : cfg.auditCost ≤ UnifiedSharedReserveDynamics.auditFee cfg s a.sys := by
      unfold UnifiedSharedReserveDynamics.auditFee; rw [haSys]; exact Nat.le_add_right _ _
    have hRev : cfg.revBase ≤ UnifiedSharedReserveDynamics.revFee cfg s a.sys := by
      unfold UnifiedSharedReserveDynamics.revFee; rw [haSys]; exact Nat.le_add_right _ _
    have hFR : UnifiedSharedReserveDynamics.effFreeRiderDrain cfg ≤
        UnifiedSharedReserveDynamics.freeRiderCharge cfg s a.aA a.aB := by
      unfold UnifiedSharedReserveDynamics.freeRiderCharge
      have hCond : (Nat.blt 0 s.defectAge || (a.aA && a.aB)) = true := by
        cases hLoad with
        | inl hAge => rw [natBltTrueIff.mpr hAge]; rfl
        | inr hAB => rw [hAB.1, hAB.2]; cases Nat.blt 0 s.defectAge <;> rfl
      rw [hCond]
      exact Nat.le_refl _
    have hBillGe : listSum [cfg.auditCost, cfg.revBase,
        UnifiedSharedReserveDynamics.effFreeRiderDrain cfg] ≤
        UnifiedSharedReserveDynamics.totalBill cfg s a := by
      change cfg.auditCost + (cfg.revBase + (UnifiedSharedReserveDynamics.effFreeRiderDrain cfg + 0)) ≤ _
      rw [Nat.add_zero, ← Nat.add_assoc]
      unfold UnifiedSharedReserveDynamics.totalBill
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hAudit hRev) hFR)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hRegLe : UnifiedSharedReserveDynamics.effRegen cfg s ≤ cfg.regen := by
      unfold UnifiedSharedReserveDynamics.effRegen
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    dsimp only [UnifiedSharedReserveDynamics.stepState]
    exact Nat.le_trans (natMinLeRight _ _)
      (Nat.le_trans (Nat.sub_le_sub_right (Nat.add_le_add_left hRegLe s.reserve) _)
        (subAntitone _ hBillGe))

/-- `ChannelGraph` specialization on `UnifiedSharedReserveDynamics.graphOfEdges es` at `.ch2`. -/
def unifiedCh2Channel (es : List (UnifiedSharedReserveDynamics.UNode × UnifiedSharedReserveDynamics.UNode)) :
    ChannelGraph UnifiedSharedReserveDynamics.UNode where
  graph := UnifiedSharedReserveDynamics.graphOfEdges es
  taint := UnifiedSharedReserveDynamics.rivalRoot
  anchor := .ch2
  read := UnifiedSharedReserveDynamics.nodeRead es .ch2
  passthroughOfCut := fun ⟨cut⟩ sig => UnifiedSharedReserveDynamics.nodeReadOfAirGapCut cut sig
  blindedOfTainted := fun hCl sig => UnifiedSharedReserveDynamics.nodeReadOfTainted hCl sig

/-- Extract `ExposureParams` directly from `UnifiedSharedReserveDynamics.UnifiedCfg`. -/
def exposureOfUnifiedCfg (cfg : UnifiedSharedReserveDynamics.UnifiedCfg)
    (hExpLe : cfg.expBNum ≤ cfg.expBDen) : ExposureParams where
  expNum     := cfg.expBNum
  expDen     := cfg.expBDen
  coopPay    := cfg.coopPayoff
  defectGain := cfg.defectGainB
  contLoss   := cfg.retaliateSurge
  freeCap    := cfg.defectGainB
  rawDrain   := cfg.freeRiderDrain
  baseDrain  := cfg.auditCost + cfg.revBase
  regen      := cfg.regen
  floor      := cfg.floor
  expLe      := hExpLe

/-- **Full 4-axis `SharedSubstrateCore` instance** for `UnifiedSharedReserveDynamics`. -/
def unifiedCore (cfg : UnifiedSharedReserveDynamics.UnifiedCfg)
    (es : List (UnifiedSharedReserveDynamics.UNode × UnifiedSharedReserveDynamics.UNode))
    (ai : AuditIncentives)
    (hFloor : 0 < cfg.floor)
    (hExpLe : cfg.expBNum ≤ cfg.expBDen) :
    SharedSubstrateCore UnifiedSharedReserveDynamics.UnifiedSt
      UnifiedSharedReserveDynamics.UnifiedAct
      UnifiedSharedReserveDynamics.UNode where
  budget   := unifiedActiveBudget cfg hFloor
  channel  := unifiedCh2Channel es
  lag      := cfg.dVerify
  audit    := ai
  exposure := exposureOfUnifiedCfg cfg hExpLe
  regenEq  := rfl
  floorEq  := rfl

/-- **Pillar 6 specialization (`specUnifiedSharedReserveCore`):**
instantiates the full four-axis `SharedSubstrateCore` on `UnifiedSharedReserveDynamics` (with
`ai.auditCost = cfg.auditCost`) and invokes:
1. `masterBudgetCrowdingOutEachSafe` (with 3-item drain list `[auditCost, revBase, effFreeRiderDrain]`),
2. `masterMaskingWall` on any edge list tainting `.ch2`, exposing the `FiniteLog.PrefixSplit` at
   horizon `T`, blinded sound alarm, and `Response.conflict`,
3. `masterBribeAndAuditWall` on any clean edge list protecting `.ch2` under `auditLedgerBeats`,
4. `masterExposureVsFreeRiderWall` on `cfg`'s exposure parameters, and
5. `masterNormativeUnderdetermination` using the non-trivial descriptive predicate
   `coreJointFeasible`. -/
theorem specUnifiedSharedReserveCore {O W : Type}
    (cfg : UnifiedSharedReserveDynamics.UnifiedCfg)
    (es : List (UnifiedSharedReserveDynamics.UNode × UnifiedSharedReserveDynamics.UNode))
    (ai : AuditIncentives)
    (window : UnifiedSharedReserveDynamics.UnifiedSt → O)
    (hFloor : 0 < cfg.floor) (hExpLe : cfg.expBNum ≤ cfg.expBDen)
    (hAiCost : ai.auditCost = cfg.auditCost) (T : Nat) :
    let core := unifiedCore cfg es ai hFloor hExpLe
    (cfg.auditCost < cfg.regen →
      cfg.revBase < cfg.regen →
      UnifiedSharedReserveDynamics.effFreeRiderDrain cfg < cfg.regen →
      cfg.regen < cfg.auditCost + cfg.revBase + UnifiedSharedReserveDynamics.effFreeRiderDrain cfg →
      ∀ s : UnifiedSharedReserveDynamics.UnifiedSt,
        ¬ CanKeep (core.budget.toTriple window) s) ∧
    (WriteClosure core.channel.graph core.channel.taint .ch2 →
      let obsPrefix : Nat → (Nat → Bool) → List Bool :=
        fun t x => streamPrefix t (fun n => core.channel.read (x n))
      let D : (Nat → Bool) → Prop := fun x => x = (fun _ => false) ∨ x = late false true T
      core.channel.read true = core.channel.read false ∧
      PrefixSplit obsPrefix D Constant T ∧
      (∀ alarm : List Bool → Bool,
        SoundAlarm obsPrefix D Constant T alarm →
        ∃ b, D b ∧ ¬ Constant b ∧ alarm (obsPrefix T b) = false) ∧
      ¬ ExactPrefixCert obsPrefix D Constant T ∧
      ¬ Response.Shared (fun _ : Bool => True) core.channel.read (fun b a : Bool => a = b)) ∧
    (Nonempty (AirGapCut core.channel.graph core.channel.taint .ch2) →
      ai.auditorStake + ai.honestPay < ai.bribeCap + cfg.auditCost →
      0 < ai.bribeCap →
      (¬ WriteClosure core.channel.graph core.channel.taint .ch2 ∧
        ∀ sig, core.channel.read sig = sig) ∧
      auditLedgerBeats (colludeLedger ai) (honestLedger ai) ∧
      auditLedgerBeats (colludeLedger ai) (standbyLedger ai)) ∧
    (cfg.expBDen * cfg.defectGainB < cfg.expBNum * cfg.retaliateSurge →
      KCoalitionStrongEq (exposureGame core.exposure) 2 (fun _ => false)) ∧
    (∀ (Target : W → Prop) (v₀ : W), coreJointFeasible core v₀ → ¬ Target v₀ →
      ¬ (∀ (c' : SharedSubstrateCore UnifiedSharedReserveDynamics.UnifiedSt
                  UnifiedSharedReserveDynamics.UnifiedAct
                  UnifiedSharedReserveDynamics.UNode)
           (v' : W), coreJointFeasible c' v' → Target v')) := by
  intro core
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hA hR hF hJoint
    have hEach : ∀ d, d ∈ [cfg.auditCost, cfg.revBase,
        UnifiedSharedReserveDynamics.effFreeRiderDrain cfg] → d < cfg.regen := by
      intro d hd
      cases hd with
      | head => exact hA
      | tail _ h2 =>
        cases h2 with
        | head => exact hR
        | tail _ h3 =>
          cases h3 with
          | head => exact hF
          | tail _ hNil => nomatch hNil
    have hSum : listSum [cfg.auditCost, cfg.revBase,
        UnifiedSharedReserveDynamics.effFreeRiderDrain cfg] =
        cfg.auditCost + cfg.revBase + UnifiedSharedReserveDynamics.effFreeRiderDrain cfg := by
      change cfg.auditCost + (cfg.revBase +
        (UnifiedSharedReserveDynamics.effFreeRiderDrain cfg + 0)) = _
      rw [Nat.add_zero, Nat.add_assoc]
    exact (masterBudgetCrowdingOutEachSafe core.budget window
      [cfg.auditCost, cfg.revBase, UnifiedSharedReserveDynamics.effFreeRiderDrain cfg]
      hEach (by rw [hSum]; exact hJoint) (fun _ => Nat.le_refl _)).2
  · intro hTaint
    have hM := masterMaskingWall core.channel hTaint T
    exact ⟨hM.1, hM.2.1.1, hM.2.1.2.1, hM.2.1.2.2, hM.2.2⟩
  · intro hCut hBribe hPos
    exact (masterBribeAndAuditWall ai core.channel).1 hCut (hAiCost ▸ hBribe) hPos
  · intro hThr
    have hMin : effGain core.exposure = cfg.defectGainB := by
      change natMin cfg.defectGainB cfg.defectGainB = cfg.defectGainB
      rw [natMin, if_pos (Nat.le_refl _)]
    exact (masterExposureVsFreeRiderWall core.exposure).1 (by rw [hMin]; exact hThr)
  · intro Target v₀ hFeas hFails
    exact masterNormativeUnderdetermination coreJointFeasible
      (paramIndepOfDynamics (fun c => coreJointFeasible c v₀)) (core := core) (v := v₀) hFeas hFails

/-- Concrete 3-drain crowding-out check on `{ baseCfg with regen := 5, expBNum := 1 }`: each
individual drain (`auditCost = 2`, `revBase = 2`, `effFreeRiderDrain = 2`) is strictly `< 5`, yet
`2 + 2 + 2 = 6 > 5` collapses `CanKeep` via `specUnifiedSharedReserveCore`. -/
theorem specUnifiedThreeDrainParadoxWitness {O : Type}
    (window : UnifiedSharedReserveDynamics.UnifiedSt → O)
    (s : UnifiedSharedReserveDynamics.UnifiedSt) :
    let cfg5 : UnifiedSharedReserveDynamics.UnifiedCfg :=
      { UnifiedSharedReserveDynamics.withRegen UnifiedSharedReserveDynamics.baseCfg 5 with
        expBNum := 1 }
    let core := unifiedCore cfg5 UnifiedSharedReserveDynamics.oneCleanEdges
      { auditCost := 2, bribeCap := 3, auditorStake := 2, honestPay := 1 }
      (Nat.succ_pos 5) (by decide)
    ¬ CanKeep (core.budget.toTriple window) s := by
  intro cfg5 core
  exact (specUnifiedSharedReserveCore (W := Bool) cfg5
    UnifiedSharedReserveDynamics.oneCleanEdges
    { auditCost := 2, bribeCap := 3, auditorStake := 2, honestPay := 1 }
    window (Nat.succ_pos 5) (by decide) rfl 1).1
    (by decide) (by decide) (by decide) (by decide) s

end Dao.Alignment.Theory.SovereignFreeCore
