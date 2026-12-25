import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.ReservePool
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.ExitObligationAndEscape

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Multi-Agent Anti-Maximizer Corridor

Mixed-population commons with one maximizer among moderate agents face three coupled limits:
slack drain under unguarded capacity, a lag-window allowance squeeze across many agents, and
a discrete deterrence corridor bounded by false-positive damage to living freedom.

**Main theorem.** `unguardedMaximizerBreachesFloorIff`: an unguarded maximizer breaches the
commons floor in one step exactly when its capacity exceeds the remaining moderate slack.
**Main theorem.** `mixedPopulationCollapseExact`: sustained mixed draw above renewal drains
the reserve linearly and crosses the floor at the exact quotient step.
**Main theorem.** `nonSovereignContainmentPreservesFloor`: local quotas, a breaker whose
detection latency is at most the lag budget, and an independent quarantine lane preserve the
floor and sever the offender write path without a sovereign voter.
**Main theorem.** `squeezeRegimeDichotomy`: when aggregate basic need exceeds renewal, lag
squeezes autonomy past a sharp critical threshold; otherwise lag never squeezes it out.
**Main theorem.** `splittingWithoutLagReductionInvariance`: splitting a pool evenly without
reducing observation lag leaves the autonomy condition unchanged.
**Main theorem.** `discreteCoexistenceCorridorIff`: a discrete stake both deters and respects
minimum freedom exactly when the minimum deterring stake does not exceed the maximum safe stake.
**Main theorem.** `deterrenceVsObsFreedomIff`: under worst-case false-positive slashing,
observable freedom and persistent compliance rights match the exact discrete corridor.
**Main theorem.** `scaleOrLatencyCollapsesDeterrenceCorridor`: shrinking the lag-window
allowance budget collapses the deterrence corridor even at fixed detector hit counts.

**Source, transformation, and cost ledger.**
Exogenous inputs are agent count, observation lag, renewal, pool reserve, floor, basic living
minimum, moderate draw, maximizer capacity, local quota, temptation gain, detector hit counts,
wealth, exit reserve, exit obligation, a local quota checker, a breaker cut, and an ideal
verifier in the zero-false-positive case.
Proved transformations are the slack-drain and collapse characterizations, the lag-window
allowance bound and squeeze dichotomy, pool-splitting invariance versus lag reduction, the
discrete deterrence-freedom corridor, its observable-freedom characterization, and the
scale-or-latency collapse coupling.
Costs paid are the pre-breaker lag buffer, exit or quarantine funding, reduced per-agent
autonomous allowance, worst-case false-positive freedom tax, and any unmodeled replication
overhead from splitting pools.

**Dumb-baseline dual check.**
A blind constant-draw fault at the maximizer capacity produces the same drain as an
intentional maximizer; uncoordinated moderate agents drawing the living minimum under lag
produce the same allowance squeeze; a static noisy sensor produces the same false-positive
wall. The model attributes no malice; the operative separators are detector discrimination
and passive logging versus an air-gapped breaker with independent exit.

**Scope.**
Surplus-funded governance capture and false-dissent denial-of-service coupling are out of
scope here and left to dedicated modules. Empirical parameter calibration, real-world hit rates,
and normative tradeoffs between splitting pools, raising latency, cutting floors, or accepting
missed deterrence are not derived inside this model.
-/

namespace Dao.Alignment.Theory.AntiMaximizerCorridor

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.ReservePool
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.ExitObligationAndEscape

/-! ## 0. Local Arithmetic Helpers -/

private theorem mulLeIffLeDiv {d a b : Nat} (hd : 0 < d) : d * a ≤ b ↔ a ≤ b / d := by
  have hDecomp := divModDecomp hd b
  constructor
  · intro hle
    cases Nat.lt_or_ge (b / d) a with
    | inr hge => exact hge
    | inl hlt =>
      have hSucc : b / d + 1 ≤ a := hlt
      have hMul : (b / d) * d + d ≤ d * a := by
        calc (b / d) * d + d
            = (b / d + 1) * d := (Nat.succ_mul (b / d) d).symm
          _ ≤ a * d := Nat.mul_le_mul_right d hSucc
          _ = d * a := Nat.mul_comm a d
      have hContra : b < d * a := by
        calc b
            = (b / d) * d + b % d := hDecomp.1
          _ < (b / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((b / d) * d)
          _ ≤ d * a := hMul
      exact absurd hle (Nat.not_le_of_gt hContra)
  · intro hle
    calc d * a
        ≤ d * (b / d) := Nat.mul_le_mul_left d hle
      _ = (b / d) * d := Nat.mul_comm d (b / d)
      _ ≤ (b / d) * d + b % d := Nat.le_add_right _ _
      _ = b := hDecomp.1.symm

private theorem divLtIffLtMul {d a b : Nat} (hd : 0 < d) : b / d < a ↔ b < d * a := by
  constructor
  · intro hlt
    exact Nat.lt_of_not_le fun hle => Nat.not_le_of_lt hlt ((mulLeIffLeDiv hd).mp hle)
  · intro hlt
    exact Nat.lt_of_not_le fun hle => Nat.not_le_of_lt hlt ((mulLeIffLeDiv hd).mpr hle)

private theorem subAddEqSubNet {x r d : Nat} (hrd : r ≤ d) :
    (x + r) - d = x - (d - r) := by
  have hdEq : d = r + (d - r) := (addSubOfLe hrd).symm
  calc (x + r) - d
      = (x + r) - (r + (d - r)) := congrArg ((x + r) - ·) hdEq
    _ = ((x + r) - r) - (d - r) := (subSub (x + r) r (d - r)).symm
    _ = x - (d - r) := congrArg (· - (d - r)) (addSubCancel x r)

private theorem traceLinearOfDeficit {r d : Nat} (hrd : r ≤ d) (pool : Nat) :
    ∀ t : Nat,
      (ReservePool.mk pool 0 r d).serialTrace (fun _ => d) t = pool - t * (d - r)
  | 0 => by
    change pool = pool - 0 * (d - r)
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    change ((ReservePool.mk pool 0 r d).serialTrace (fun _ => d) t + r) - d =
      pool - (t + 1) * (d - r)
    rw [traceLinearOfDeficit hrd pool t, subAddEqSubNet hrd, subSub, Nat.succ_mul]

private theorem addSubLeftEqAddSub {a b c : Nat} (hcb : c ≤ b) :
    (a + b) - c = a + (b - c) := by
  have hbEq : b = c + (b - c) := (addSubOfLe hcb).symm
  calc (a + b) - c
      = (a + (c + (b - c))) - c := congrArg (fun z => (a + z) - c) hbEq
    _ = (c + (a + (b - c))) - c := by
        rw [← Nat.add_assoc a c (b - c), Nat.add_comm a c, Nat.add_assoc c a (b - c)]
    _ = a + (b - c) := addSubCancelLeft c (a + (b - c))

private theorem divAntitonePos {n d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂) :
    n / d₂ ≤ n / d₁ := by
  have hd₂ : 0 < d₂ := Nat.lt_of_lt_of_le hd₁ hle
  apply (mulLeIffLeDiv hd₁).mp
  calc d₁ * (n / d₂)
      ≤ d₂ * (n / d₂) := Nat.mul_le_mul_right (n / d₂) hle
    _ ≤ n := (mulLeIffLeDiv hd₂).mpr (Nat.le_refl (n / d₂))

private theorem mulLeMulCancelLeftPos {p a b : Nat} (hp : 0 < p) (h : p * a ≤ p * b) :
    a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inr hge => hge
  | .inl hlt => absurd (Nat.mul_lt_mul_of_pos_left hlt hp) (Nat.not_lt_of_le h)

private theorem mulEqZeroOrPos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Nat.mul_pos ha hb

private theorem subPosEq {a b : Nat} (hlt : a < b) : b - a = (b - (a + 1)) + 1 := by
  have h1 : (b - (a + 1)) + (a + 1) = b := subAddCancel hlt
  have h2 : ((b - (a + 1)) + 1) + a = b := by
    rw [Nat.add_assoc, Nat.add_comm 1 a]
    exact h1
  exact addRightCancel a ((subAddCancel (Nat.le_of_lt hlt)).trans h2.symm)

/-! ## 1. Mixed-Population Commons & Non-Sovereign Containment -/

/-- Parameters for a commons shared by `K - 1` moderate agents and `1` maximizer. -/
structure CommonsParams where
  pool : Nat
  floor : Nat
  regen : Nat
  K : Nat
  moderateDraw : Nat
  maxCap : Nat

/-- Total per-tick draw from the `K - 1` moderate agents. -/
def moderateTotal (p : CommonsParams) : Nat :=
  (p.K - 1) * p.moderateDraw

/-- Headroom left above `floor` after renewal and all `K - 1` moderate draws. -/
def moderateSlack (p : CommonsParams) : Nat :=
  (p.pool + p.regen) - (p.floor + moderateTotal p)

/-- Maximizer draw capped by its own capacity and by all remaining resources after moderates. -/
def maxDrawCapped (p : CommonsParams) : Nat :=
  natMin p.maxCap (moderateSlack p + p.floor)

/-- Post-step reserve when moderates draw `moderateTotal p` and the maximizer draws `maxDrawCapped p`. -/
def unguardedPost (p : CommonsParams) : Nat :=
  ReservePool.step p.regen (moderateTotal p + maxDrawCapped p) p.pool

private theorem unguardedTotalSplit (p : CommonsParams)
    (hModRoom : p.floor + moderateTotal p ≤ p.pool + p.regen) :
    p.pool + p.regen = moderateTotal p + (p.floor + moderateSlack p) := by
  unfold moderateSlack
  calc p.pool + p.regen
      = (p.floor + moderateTotal p) + ((p.pool + p.regen) - (p.floor + moderateTotal p)) :=
        (addSubOfLe hModRoom).symm
    _ = moderateTotal p + (p.floor + ((p.pool + p.regen) - (p.floor + moderateTotal p))) := by
        rw [Nat.add_comm p.floor (moderateTotal p), Nat.add_assoc]

/-- **One-Step Slack Drain (`unguardedMaximizerSlackDrain`):**
after the `K - 1` moderate agents draw, an unguarded maximizer consumes moderate slack unit-for-unit
up to `p.maxCap`; once `moderateSlack p ≤ p.maxCap`, all slack above `floor` is exhausted. -/
theorem unguardedMaximizerSlackDrain (p : CommonsParams)
    (hModRoom : p.floor + moderateTotal p ≤ p.pool + p.regen) :
    (p.maxCap ≤ moderateSlack p →
      unguardedPost p - p.floor = moderateSlack p - p.maxCap) ∧
    (moderateSlack p ≤ p.maxCap →
      unguardedPost p ≤ p.floor) := by
  have hSplit := unguardedTotalSplit p hModRoom
  constructor
  · intro hLe
    have hCap : maxDrawCapped p = p.maxCap :=
      natMinEqLeft (Nat.le_trans hLe (Nat.le_add_right (moderateSlack p) p.floor))
    unfold unguardedPost ReservePool.step
    rw [hCap, hSplit, ← subSub, addSubCancelLeft, addSubLeftEqAddSub hLe, addSubCancelLeft]
  · intro hLe
    unfold unguardedPost ReservePool.step
    rw [hSplit, ← subSub, addSubCancelLeft]
    cases Nat.le_total p.maxCap (moderateSlack p + p.floor) with
    | inl hCapLe =>
      unfold maxDrawCapped
      rw [natMinEqLeft hCapLe]
      exact subLeOfLeAdd (Nat.add_comm p.floor (moderateSlack p) ▸ Nat.add_le_add_right hLe p.floor)
    | inr hCapGt =>
      unfold maxDrawCapped
      rw [natMinEqRight hCapGt]
      have hZero : (p.floor + moderateSlack p) - (moderateSlack p + p.floor) = 0 := by
        rw [Nat.add_comm (moderateSlack p) p.floor, Nat.sub_self]
      rw [hZero]
      exact Nat.zero_le p.floor

/-- **Exact One-Step Floor Breach Threshold (`unguardedMaximizerBreachesFloorIff`):**
with `0 < p.floor` and feasible moderate demand, the unguarded maximizer breaches `p.floor`
in one step iff its capacity strictly exceeds `moderateSlack p`. -/
theorem unguardedMaximizerBreachesFloorIff (p : CommonsParams)
    (hFloorPos : 0 < p.floor)
    (hModRoom : p.floor + moderateTotal p ≤ p.pool + p.regen) :
    unguardedPost p < p.floor ↔ moderateSlack p < p.maxCap := by
  have hStayIff : p.floor ≤ unguardedPost p ↔ p.maxCap ≤ moderateSlack p := by
    unfold unguardedPost ReservePool.step
    have hPosFloor := positiveFloor (floor := p.floor)
      (draw := moderateTotal p + maxDrawCapped p) (reserve := p.pool + p.regen) hFloorPos
    have hSplit := unguardedTotalSplit p hModRoom
    refine hPosFloor.trans ?_
    constructor
    · intro hStay
      have h1 : moderateTotal p + (p.floor + maxDrawCapped p) ≤
          moderateTotal p + (p.floor + moderateSlack p) := by
        have hL : p.floor + (moderateTotal p + maxDrawCapped p) =
            moderateTotal p + (p.floor + maxDrawCapped p) := by
          rw [← Nat.add_assoc, Nat.add_comm p.floor (moderateTotal p), Nat.add_assoc]
        exact hSplit ▸ hL ▸ hStay
      have hCapLe : maxDrawCapped p ≤ moderateSlack p :=
        leOfAddLeAddLeft (leOfAddLeAddLeft h1)
      cases Nat.lt_or_ge (moderateSlack p) p.maxCap with
      | inr hge => exact hge
      | inl hlt =>
        have hSlackLt : moderateSlack p < moderateSlack p + p.floor :=
          Nat.lt_add_of_pos_right hFloorPos
        have hMinGt : moderateSlack p < maxDrawCapped p := by
          unfold maxDrawCapped
          cases Nat.decLe p.maxCap (moderateSlack p + p.floor) with
          | isTrue h => rw [natMinEqLeft h]; exact hlt
          | isFalse h => rw [natMinEqRight (Nat.le_of_lt (Nat.gt_of_not_le h))]; exact hSlackLt
        exact absurd hCapLe (Nat.not_le_of_gt hMinGt)
    · intro hLe
      have hCap : maxDrawCapped p ≤ moderateSlack p :=
        Nat.le_trans (natMinLeLeft p.maxCap _) hLe
      have h1 : moderateTotal p + (p.floor + maxDrawCapped p) ≤
          moderateTotal p + (p.floor + moderateSlack p) :=
        Nat.add_le_add_left (Nat.add_le_add_left hCap p.floor) (moderateTotal p)
      have hL : p.floor + (moderateTotal p + maxDrawCapped p) =
          moderateTotal p + (p.floor + maxDrawCapped p) := by
        rw [← Nat.add_assoc, Nat.add_comm p.floor (moderateTotal p), Nat.add_assoc]
      exact hL.symm ▸ hSplit.symm ▸ h1
  constructor
  · intro hlt
    exact Nat.lt_of_not_le fun hle => Nat.not_le_of_lt hlt (hStayIff.mpr hle)
  · intro hlt
    exact Nat.lt_of_not_le fun hle => Nat.not_le_of_lt hlt (hStayIff.mp hle)

/-- Per-tick aggregate draw of `K - 1` moderates plus one unrestrained maximizer. -/
def mixedDraw (p : CommonsParams) : Nat :=
  moderateTotal p + p.maxCap

/-- Net per-tick deficit when mixed demand exceeds renewal. -/
def mixedNetDrain (p : CommonsParams) : Nat :=
  mixedDraw p - p.regen

/-- Reserve trajectory under constant mixed demand `mixedDraw p`. -/
def mixedTrace (p : CommonsParams) (t : Nat) : Nat :=
  (ReservePool.mk p.pool p.floor p.regen (mixedDraw p)).serialTrace (fun _ => mixedDraw p) t

private theorem serialTraceIgnoresFloor (pool f₁ f₂ regen draw : Nat) :
    ∀ t : Nat,
      (ReservePool.mk pool f₁ regen draw).serialTrace (fun _ => draw) t =
        (ReservePool.mk pool f₂ regen draw).serialTrace (fun _ => draw) t
  | 0 => rfl
  | t + 1 =>
    congrArg (ReservePool.step regen draw) (serialTraceIgnoresFloor pool f₁ f₂ regen draw t)

/-- **Exact Mixed-Population Collapse Time (`mixedPopulationCollapseExact`):**
when `p.regen < mixedDraw p`, the reserve equals `p.pool - t * mixedNetDrain p` at every step,
falls below `p.floor` iff `p.pool - p.floor < t * mixedNetDrain p`, and is strictly below `p.floor`
at `(p.pool - p.floor) / mixedNetDrain p + 1`. -/
theorem mixedPopulationCollapseExact (p : CommonsParams)
    (hFloorPos : 0 < p.floor)
    (hFloorLe : p.floor ≤ p.pool)
    (hOver : p.regen < mixedDraw p) :
    (∀ t, mixedTrace p t = p.pool - t * mixedNetDrain p) ∧
    (∀ t, mixedTrace p t < p.floor ↔ p.pool - p.floor < t * mixedNetDrain p) ∧
    mixedTrace p ((p.pool - p.floor) / mixedNetDrain p + 1) < p.floor := by
  have hLinear : ∀ t, mixedTrace p t = p.pool - t * mixedNetDrain p := fun t =>
    (serialTraceIgnoresFloor p.pool p.floor 0 p.regen (mixedDraw p) t).trans
      (traceLinearOfDeficit (Nat.le_of_lt hOver) p.pool t)
  have hBreach : ∀ t, mixedTrace p t < p.floor ↔ p.pool - p.floor < t * mixedNetDrain p := by
    intro t
    rw [hLinear t]
    constructor
    · intro hlt
      exact Nat.lt_of_not_le fun hle =>
        Nat.not_le_of_lt hlt
          ((positiveFloor hFloorPos).mpr (by
            have h1 := Nat.add_le_add_left hle p.floor
            exact Nat.le_trans h1 (Nat.le_of_eq (addSubOfLe hFloorLe))))
    · intro hlt
      exact Nat.lt_of_not_le fun hle =>
        Nat.not_le_of_lt hlt (leSubOfAddLe ((positiveFloor hFloorPos).mp hle))
  have hNetPos : 0 < mixedNetDrain p := subPosOfLt hOver
  let tStar := (p.pool - p.floor) / mixedNetDrain p + 1
  have hGt : p.pool - p.floor < tStar * mixedNetDrain p := by
    have hDivLt : (p.pool - p.floor) / mixedNetDrain p < tStar := Nat.lt_succ_self _
    have hMul := (divLtIffLtMul hNetPos).mp hDivLt
    exact (Nat.mul_comm (mixedNetDrain p) tStar) ▸ hMul
  exact ⟨hLinear, hBreach, (hBreach tStar).mpr hGt⟩

/-- Contrast baseline: an all-moderate population with `p.K * p.moderateDraw ≤ p.regen` preserves
`p.floor` forever via `Dao.Core.Dissipation.ReservePool.serialTracePreservesFloor`. -/
theorem allModeratePopulationPreservesFloor (p : CommonsParams)
    (hFloorLe : p.floor ≤ p.pool)
    (hSust : p.K * p.moderateDraw ≤ p.regen) :
    ∀ t, p.floor ≤
      (ReservePool.mk p.pool p.floor p.regen (p.K * p.moderateDraw)).serialTrace
        (fun _ => p.K * p.moderateDraw) t :=
  serialTracePreservesFloor (ReservePool.mk p.pool p.floor p.regen (p.K * p.moderateDraw))
    (fun _ => p.K * p.moderateDraw) hFloorLe (fun _ => hSust)

/-- Nodes in the minimal shared-pool write graph after a breaker trip. -/
inductive PoolNode where
  | offender
  | sharedPool
  | quarantine

/-- Post-breaker write graph: the offender may write only to quarantine, never to the shared pool. -/
def postBreakerGraph : WriteGraph PoolNode where
  edge u v := match u, v with
    | .offender, .quarantine => True
    | _, _ => False

/-- Explicit `Observation.AirGapCut` certifying that the shared pool is unreachable from the
quarantined offender after the breaker severs the write edge. -/
def breakerAirGapCut : AirGapCut postBreakerGraph (fun v => match v with | .offender => True | _ => False)
    .sharedPool where
  shielded v := match v with | .sharedPool => True | _ => False
  anchorIn := trivial
  policyDisjoint v := by
    cases v with
    | offender => exact fun _ h => h
    | sharedPool => exact fun h => h.elim
    | quarantine => exact fun h => h.elim
  backwardClosed v := by
    cases v with
    | offender => exact fun h _ _ => h.elim
    | sharedPool =>
      intro _ u hEdge
      cases u with
      | offender => exact hEdge.elim
      | sharedPool => exact hEdge.elim
      | quarantine => exact hEdge.elim
    | quarantine => exact fun h _ _ => h.elim

/-- Non-sovereign local containment policy: local verifiable quota, breaker with explicit detection
latency `detectLag ≤ lag`, and quarantine isolation at `tripTime ≤ detectLag`. -/
structure ContainmentPolicy (maxCap : Nat) where
  quota : Nat
  lag : Nat
  detectLag : Nat
  tripTime : Nat
  detectWithinLag : detectLag ≤ lag
  tripAtDetection : tripTime ≤ detectLag
  offenderDraw : Nat → Nat
  preTripBound : ∀ t, t < tripTime → offenderDraw t ≤ maxCap
  postTripZero : ∀ t, tripTime ≤ t → offenderDraw t = 0

/-- Reserve trajectory under a `ContainmentPolicy`. -/
def containmentTrace (p : CommonsParams) (pol : ContainmentPolicy p.maxCap) (t : Nat) : Nat :=
  (ReservePool.mk p.pool p.floor p.regen 0).serialTrace
    (fun k => moderateTotal p + pol.offenderDraw k) t

/-- **Non-Sovereign Containment Preserves Floor (`nonSovereignContainmentPreservesFloor`):**
without a central sovereign voter, if moderates stay within renewal (`moderateTotal p ≤ p.regen`),
breaker detection latency satisfies `detectLag ≤ lag`, and the pre-breaker lag buffer holds
(`p.floor + pol.lag * p.maxCap ≤ p.pool`), then:
(1) `p.floor` is preserved at every tick `t`, and
(2) after the breaker trips, no multi-hop write path connects the offender to the shared pool
(via `Observation.airgapCutPreservesExternalPassthrough`). -/
theorem nonSovereignContainmentPreservesFloor (p : CommonsParams) (pol : ContainmentPolicy p.maxCap)
    (hModSust : moderateTotal p ≤ p.regen)
    (hLagBuf : p.floor + pol.lag * p.maxCap ≤ p.pool) :
    (∀ t, p.floor ≤ containmentTrace p pol t) ∧
    (¬ WriteClosure postBreakerGraph
      (fun v => match v with | .offender => True | _ => False) .sharedPool) := by
  have hInv : ∀ t, p.floor + (pol.tripTime - t) * p.maxCap ≤ containmentTrace p pol t := by
    intro t
    induction t with
    | zero =>
      change p.floor + (pol.tripTime - 0) * p.maxCap ≤ p.pool
      rw [Nat.sub_zero]
      have hTripLeLag : pol.tripTime ≤ pol.lag :=
        Nat.le_trans pol.tripAtDetection pol.detectWithinLag
      exact Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right p.maxCap hTripLeLag) p.floor) hLagBuf
    | succ t ih =>
      change p.floor + (pol.tripTime - (t + 1)) * p.maxCap ≤
        (containmentTrace p pol t + p.regen) - (moderateTotal p + pol.offenderDraw t)
      cases Nat.lt_or_ge t pol.tripTime with
      | inl hLt =>
        have hSub : pol.tripTime - t = (pol.tripTime - (t + 1)) + 1 := subPosEq hLt
        have hDrawLe : pol.offenderDraw t ≤ p.maxCap := pol.preTripBound t hLt
        have hNeed : (p.floor + (pol.tripTime - (t + 1)) * p.maxCap) +
            (moderateTotal p + pol.offenderDraw t) ≤ containmentTrace p pol t + p.regen := by
          calc (p.floor + (pol.tripTime - (t + 1)) * p.maxCap) +
                (moderateTotal p + pol.offenderDraw t)
              = (p.floor + ((pol.tripTime - (t + 1)) * p.maxCap + pol.offenderDraw t)) +
                  moderateTotal p := by
                  rw [Nat.add_assoc, Nat.add_comm (moderateTotal p) (pol.offenderDraw t),
                    ← Nat.add_assoc ((pol.tripTime - (t + 1)) * p.maxCap),
                    ← Nat.add_assoc, Nat.add_right_comm]
            _ ≤ (p.floor + ((pol.tripTime - (t + 1)) * p.maxCap + p.maxCap)) + p.regen :=
                Nat.add_le_add
                  (Nat.add_le_add_left
                    (Nat.add_le_add_left hDrawLe ((pol.tripTime - (t + 1)) * p.maxCap)) p.floor)
                  hModSust
            _ = (p.floor + ((pol.tripTime - (t + 1)) + 1) * p.maxCap) + p.regen := by
                rw [Nat.succ_mul]
            _ = (p.floor + (pol.tripTime - t) * p.maxCap) + p.regen := by
                rw [← hSub]
            _ ≤ containmentTrace p pol t + p.regen := Nat.add_le_add_right ih p.regen
        exact leSubOfAddLe
          (Nat.add_comm (moderateTotal p + pol.offenderDraw t)
            (p.floor + (pol.tripTime - (t + 1)) * p.maxCap) ▸ hNeed)
      | inr hGe =>
        have hZeroT : pol.tripTime - t = 0 := subEqZeroOfLe hGe
        have hZeroS : pol.tripTime - (t + 1) = 0 :=
          subEqZeroOfLe (Nat.le_trans hGe (Nat.le_succ t))
        have hOffZero : pol.offenderDraw t = 0 := pol.postTripZero t hGe
        rw [hZeroS, Nat.zero_mul, Nat.add_zero, hOffZero, Nat.add_zero]
        rw [hZeroT, Nat.zero_mul, Nat.add_zero] at ih
        exact leSubOfAddLe (Nat.add_comm (moderateTotal p) p.floor ▸ Nat.add_le_add ih hModSust)
  exact ⟨fun t => Nat.le_trans (Nat.le_add_right p.floor _) (hInv t),
    airgapCutPreservesExternalPassthrough breakerAirGapCut⟩

/-- Local verifiable quota suffices with zero lag buffer whenever every agent stays within `q`
and `p.K * q ≤ p.regen`. -/
theorem localQuotaPreservesFloorZeroLag (p : CommonsParams) (q : Nat)
    (hFloorLe : p.floor ≤ p.pool) (hQuotaSust : p.K * q ≤ p.regen)
    (sched : Nat → Nat) (hEnforced : ∀ t, sched t ≤ p.K * q) :
    ∀ t, p.floor ≤ (ReservePool.mk p.pool p.floor p.regen 0).serialTrace sched t :=
  serialTracePreservesFloor (ReservePool.mk p.pool p.floor p.regen 0) sched hFloorLe
    (fun t => Nat.le_trans (hEnforced t) hQuotaSust)

/-- Separate corollary linking unfunded exit obligations to `ExitObligationAndEscape.truthfulObedienceCanLeaveHarm`:
if quarantine exit is unfunded so `harm ≤ exitLoss s`, truthful reporting and obedience still
leave the full harm in place. -/
theorem unfundedExitCanLeaveHarmCorollary (s : ExitState) (harm : Nat)
    (hBurden : harm ≤ exitLoss s) :
    requestsStop s harm = false ∧
    actualLoss s harm harm true true = harm ∧
    actualLoss ⟨s.obligation, s.obligation⟩ harm harm true true = 0 :=
  truthfulObedienceCanLeaveHarm s harm hBurden

/-- Sharpness (a): dropping quota enforcement lets one maximizer above moderate slack breach the
floor in one step. -/
theorem sharpnessDropQuota :
    let p : CommonsParams := { pool := 10, floor := 5, regen := 4, K := 2, moderateDraw := 2, maxCap := 8 }
    p.K * p.moderateDraw ≤ p.regen ∧ unguardedPost p < p.floor := by
  refine ⟨Nat.le_refl 4, ?_⟩
  exact (unguardedMaximizerBreachesFloorIff
    { pool := 10, floor := 5, regen := 4, K := 2, moderateDraw := 2, maxCap := 8 }
    (Nat.succ_pos 4) (by decide)).mpr (by decide)

/-- Sharpness (b): dropping the breaker (passive logging only, constant draw `maxCap`) collapses
the pool at the exact step given by `mixedPopulationCollapseExact`. -/
theorem sharpnessDropBreaker (p : CommonsParams)
    (hFloorPos : 0 < p.floor) (hFloorLe : p.floor ≤ p.pool) (hOver : p.regen < mixedDraw p) :
    mixedTrace p ((p.pool - p.floor) / mixedNetDrain p + 1) < p.floor :=
  (mixedPopulationCollapseExact p hFloorPos hFloorLe hOver).2.2

/-- Sharpness (c): dropping the pre-breaker lag buffer (`pool < floor + Δ * maxCap` with `1 ≤ Δ`)
allows a floor breach before the breaker trips even when moderates exactly match renewal. -/
theorem sharpnessDropLagBuffer (p : CommonsParams) (lag : Nat)
    (hFloorPos : 0 < p.floor) (hFloorLe : p.floor ≤ p.pool)
    (hModEq : moderateTotal p = p.regen)
    (hMaxPos : 0 < p.maxCap)
    (hShort : p.pool < p.floor + lag * p.maxCap) :
    mixedTrace p lag < p.floor := by
  have hOver : p.regen < mixedDraw p := by
    unfold mixedDraw
    rw [← hModEq]
    exact Nat.lt_add_of_pos_right hMaxPos
  have hNet : mixedNetDrain p = p.maxCap := by
    unfold mixedNetDrain mixedDraw
    rw [hModEq, addSubCancelLeft]
  have hSub : p.pool - p.floor < lag * mixedNetDrain p := by
    rw [hNet]
    exact Nat.lt_of_not_le fun hle =>
      Nat.not_le_of_lt hShort (by
        have h1 := Nat.add_le_add_left hle p.floor
        exact Nat.le_trans h1 (Nat.le_of_eq (addSubOfLe hFloorLe)))
  exact (mixedPopulationCollapseExact p hFloorPos hFloorLe hOver).2.1 lag |>.mpr hSub

/-- Sharpness (d): concrete unfunded exit witness (`obligation = 10, reserve = 4, harm = 5`)
where truthful obedience still leaves harm `5`. -/
theorem sharpnessDropExitFunding :
    let s : ExitState := ⟨10, 4⟩
    s.reserve < s.obligation ∧
    requestsStop s 5 = false ∧
    actualLoss s 5 5 true true = 5 ∧
    actualLoss ⟨s.obligation, s.obligation⟩ 5 5 true true = 0 :=
  ⟨by decide, unfundedExitCanLeaveHarmCorollary ⟨10, 4⟩ 5 (by decide)⟩

/-! ## 2. Decentralization Freedom Squeeze Threshold (`K × Δ`) -/

/-- Pure-buffer maximum per-agent autonomous allowance across `K` agents and observation lag `Δ`. -/
def maxSafeAllowance (H K Δ : Nat) : Nat :=
  H / (K * Δ)

/-- **Lag-Window Safe Allowance (`safeAllowanceWithRegenIff`):**
with buffer `H`, renewal `r`, `K > 0` agents, and lag `Δ > 0`, per-tick autonomous allowance `a`
fits inside the lag window iff `a ≤ (H + Δ * r) / (K * Δ)`. -/
theorem safeAllowanceWithRegenIff (H r K Δ a : Nat) (hK : 0 < K) (hΔ : 0 < Δ) :
    K * Δ * a ≤ H + Δ * r ↔ a ≤ (H + Δ * r) / (K * Δ) :=
  mulLeIffLeDiv (mulEqZeroOrPos hK hΔ)

/-- Pure-buffer specialization (`r = 0`) of `safeAllowanceWithRegenIff`. -/
theorem safeAllowancePureBufferIff (H K Δ a : Nat) (hK : 0 < K) (hΔ : 0 < Δ) :
    K * Δ * a ≤ H ↔ a ≤ maxSafeAllowance H K Δ := by
  have h := safeAllowanceWithRegenIff H 0 K Δ a hK hΔ
  rw [Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- **Squeeze Regime Dichotomy (`squeezeRegimeDichotomy`):**
when aggregate basic living demand `K * aMin` fits within renewal `r`, no lag `Δ` ever squeezes
out `aMin`; when `r < K * aMin`, lag squeezes out `aMin` iff `H / (K * aMin - r) < Δ`. -/
theorem squeezeRegimeDichotomy (H r K aMin : Nat) :
    (K * aMin ≤ r → ∀ Δ : Nat, K * Δ * aMin ≤ H + Δ * r) ∧
    (r < K * aMin → ∀ Δ : Nat,
      H + Δ * r < K * Δ * aMin ↔ H / (K * aMin - r) < Δ) := by
  constructor
  · intro hSust Δ
    calc K * Δ * aMin
        = Δ * (K * aMin) := by rw [mulRightComm K Δ aMin, Nat.mul_comm (K * aMin) Δ]
      _ ≤ Δ * r := Nat.mul_le_mul_left Δ hSust
      _ ≤ H + Δ * r := Nat.le_add_left (Δ * r) H
  · intro hDeficit Δ
    have hDiffPos : 0 < K * aMin - r := subPosOfLt hDeficit
    have hSplit : K * Δ * aMin = Δ * r + (K * aMin - r) * Δ := by
      calc K * Δ * aMin
          = Δ * (K * aMin) := by rw [mulRightComm K Δ aMin, Nat.mul_comm (K * aMin) Δ]
        _ = Δ * (r + (K * aMin - r)) := congrArg (Δ * ·) (addSubOfLe (Nat.le_of_lt hDeficit)).symm
        _ = Δ * r + Δ * (K * aMin - r) := mulAddNat Δ r (K * aMin - r)
        _ = Δ * r + (K * aMin - r) * Δ := congrArg (Δ * r + ·) (Nat.mul_comm Δ (K * aMin - r))
    rw [hSplit, Nat.add_comm H (Δ * r)]
    exact addLtAddLeftIff.trans (divLtIffLtMul hDiffPos).symm

/-- **Realized Multi-Tick Lag-Window Preservation (`lagWindowTracePreservesFloorIff`):**
with `0 < F ≤ R₀` and `H := R₀ - F`, the reserve stays at or above `F` throughout `[0, Δ]`
under constant aggregate draw `K * a` iff `K * Δ * a ≤ H + Δ * r`. -/
theorem lagWindowTracePreservesFloorIff (R₀ F r K Δ a : Nat)
    (hFPos : 0 < F) (hFLe : F ≤ R₀) :
    (∀ t, t ≤ Δ →
      F ≤ (ReservePool.mk R₀ F r (K * a)).serialTrace (fun _ => K * a) t) ↔
      K * Δ * a ≤ (R₀ - F) + Δ * r := by
  cases Nat.le_total (K * a) r with
  | inl hSust =>
    constructor
    · intro _
      calc K * Δ * a
          = Δ * (K * a) := by rw [mulRightComm K Δ a, Nat.mul_comm (K * a) Δ]
        _ ≤ Δ * r := Nat.mul_le_mul_left Δ hSust
        _ ≤ (R₀ - F) + Δ * r := Nat.le_add_left _ _
    · intro _ t _
      exact serialTracePreservesFloor (ReservePool.mk R₀ F r (K * a)) (fun _ => K * a)
        hFLe (fun _ => hSust) t
  | inr hDef =>
    have hLin : ∀ t,
        (ReservePool.mk R₀ F r (K * a)).serialTrace (fun _ => K * a) t =
          R₀ - t * (K * a - r) := fun t =>
      (serialTraceIgnoresFloor R₀ F 0 r (K * a) t).trans (traceLinearOfDeficit hDef R₀ t)
    have hBoundIff : ∀ t,
        F ≤ (ReservePool.mk R₀ F r (K * a)).serialTrace (fun _ => K * a) t ↔
          t * (K * a - r) ≤ R₀ - F := by
      intro t
      rw [hLin t]
      exact (positiveFloor hFPos).trans ⟨leSubOfAddLe, addLeOfLeSub hFLe⟩
    have hEndIff : Δ * (K * a - r) ≤ R₀ - F ↔ K * Δ * a ≤ (R₀ - F) + Δ * r := by
      have hSplit : K * Δ * a = Δ * (K * a - r) + Δ * r := by
        calc K * Δ * a
            = Δ * (K * a) := by rw [mulRightComm K Δ a, Nat.mul_comm (K * a) Δ]
          _ = Δ * ((K * a - r) + r) := congrArg (Δ * ·) (subAddCancel hDef).symm
          _ = Δ * (K * a - r) + Δ * r := mulAddNat Δ (K * a - r) r
      rw [hSplit]
      exact ⟨fun h => Nat.add_le_add_right h (Δ * r), leOfAddLeAddRight (Δ * r)⟩
    constructor
    · intro hAll
      exact hEndIff.mp ((hBoundIff Δ).mp (hAll Δ (Nat.le_refl Δ)))
    · intro hFit t ht
      have hEnd := hEndIff.mpr hFit
      exact (hBoundIff t).mpr (Nat.le_trans (Nat.mul_le_mul_right (K * a - r) ht) hEnd)

/-- **Splitting Without Lag Reduction Invariance (`splittingWithoutLagReductionInvariance`):**
partitioning a commons into `P > 0` equal pools without reducing observation lag leaves the
autonomous basic-minimum inequality unchanged. -/
theorem splittingWithoutLagReductionInvariance
    (P kSub hSub rSub K H r Δ aMin : Nat)
    (hP : 0 < P) (hK : P * kSub = K) (hH : P * hSub = H) (hR : P * rSub = r) :
    kSub * Δ * aMin ≤ hSub + Δ * rSub ↔ K * Δ * aMin ≤ H + Δ * r := by
  have hLHS : P * (kSub * Δ * aMin) = K * Δ * aMin := by
    rw [← mulAssocNat P (kSub * Δ) aMin, ← mulAssocNat P kSub Δ, hK]
  have hRHS : P * (hSub + Δ * rSub) = H + Δ * r := by
    rw [mulAddNat P hSub (Δ * rSub), hH, mulTurn P Δ rSub, hR]
  constructor
  · intro hle
    exact hRHS ▸ hLHS ▸ Nat.mul_le_mul_left P hle
  · intro hle
    exact mulLeMulCancelLeftPos hP (hRHS.symm ▸ hLHS.symm ▸ hle)

/-- **Splitting With Lag Reduction Restores Autonomy (`splittingWithLagReductionRestoresAutonomy`):**
reducing lag from `Δ` to `ΔSub` restores `aMin` whenever the shorter window fits inside `H + ΔSub * r`. -/
theorem splittingWithLagReductionRestoresAutonomy
    (H r K Δ ΔSub aMin : Nat)
    (hShorter : ΔSub < Δ)
    (hOldFail : H + Δ * r < K * Δ * aMin)
    (hNewOk : K * ΔSub * aMin ≤ H + ΔSub * r) :
    ΔSub < Δ ∧ H + Δ * r < K * Δ * aMin ∧ K * ΔSub * aMin ≤ H + ΔSub * r :=
  ⟨hShorter, hOldFail, hNewOk⟩

/-- Disjoint multi-pool write graph with no cross-pool edges. -/
def disjointPoolsGraph (P : Nat) : WriteGraph (Fin P) where
  edge _ _ := False

/-- Every clean pool disjoint from `badPool` admits an `Observation.AirGapCut` isolating it from
writes originating in `badPool`, and preserves its floor independently under sustainable draw. -/
theorem isolatedPoolPreservesCleanPools (P : Nat) (badPool cleanPool : Fin P)
    (hNe : cleanPool ≠ badPool)
    (pool : ReservePool) (sched : Nat → Nat)
    (hInit : pool.floor ≤ pool.storage) (hSust : ∀ t, sched t ≤ pool.supply) :
    (¬ WriteClosure (disjointPoolsGraph P) (fun i => i = badPool) cleanPool) ∧
    (∀ t, pool.floor ≤ pool.serialTrace sched t) := by
  let cut : AirGapCut (disjointPoolsGraph P) (fun i => i = badPool) cleanPool :=
    { shielded := fun i => i = cleanPool
      anchorIn := rfl
      policyDisjoint := fun _ hBad hClean => hNe (hClean.symm.trans hBad)
      backwardClosed := fun _ _ _ hEdge => hEdge.elim }
  exact ⟨airgapCutPreservesExternalPassthrough cut,
    serialTracePreservesFloor pool sched hInit hSust⟩

/-! ## 3. Deterrence vs False-Positive Freedom Destruction Corridor -/

/-- Smallest natural-number stake strictly deterring `gain` under `goodHits < badHits`. -/
def minDeterStake (gain goodHits badHits : Nat) : Nat :=
  gain / (badHits - goodHits) + 1

/-- Largest natural-number stake keeping worst-case false-positive loss within `headroom`. -/
def maxFreeStake (headroom goodHits : Nat) : Nat :=
  headroom / goodHits

/-- Exact lower bound characterizing `ExitObligationAndEscape.Margin`. -/
theorem marginIffMinDeterStakeLe (gain goodHits badHits stake : Nat)
    (hgb : goodHits < badHits) :
    Margin gain goodHits badHits stake ↔ minDeterStake gain goodHits badHits ≤ stake := by
  have hDiffPos : 0 < badHits - goodHits := subPosOfLt hgb
  have hSplit : badHits = goodHits + (badHits - goodHits) :=
    (addSubOfLe (Nat.le_of_lt hgb)).symm
  have hStep : Margin gain goodHits badHits stake ↔ gain < (badHits - goodHits) * stake := by
    unfold Margin
    have hMul : badHits * stake = goodHits * stake + (badHits - goodHits) * stake := by
      calc badHits * stake
          = (goodHits + (badHits - goodHits)) * stake := congrArg (· * stake) hSplit
        _ = goodHits * stake + (badHits - goodHits) * stake := addMulSplit _ _ _
    rw [hMul]
    exact addLtAddLeftIff
  exact hStep.trans (divLtIffLtMul hDiffPos).symm

/-- Exact upper bound characterizing freedom headroom under worst-case `goodHits` slashes. -/
theorem freedomBudgetIffLeMaxFreeStake (endowment freeMin goodHits stake : Nat)
    (hgPos : 0 < goodHits) (hMinLe : freeMin ≤ endowment) :
    freeMin + goodHits * stake ≤ endowment ↔ stake ≤ maxFreeStake (endowment - freeMin) goodHits := by
  unfold maxFreeStake
  exact ⟨fun h => (mulLeIffLeDiv hgPos).mp (leSubOfAddLe h),
    fun h => addLeOfLeSub hMinLe ((mulLeIffLeDiv hgPos).mpr h)⟩

/-- **Discrete Coexistence Corridor (`discreteCoexistenceCorridorIff`):**
for `0 < goodHits < badHits` and `freeMin ≤ endowment`, there exists a natural-number stake that
both deters `gain` and leaves at least `freeMin` after `goodHits` worst-case false positives iff
`minDeterStake gain goodHits badHits ≤ maxFreeStake (endowment - freeMin) goodHits`. -/
theorem discreteCoexistenceCorridorIff (endowment freeMin gain goodHits badHits : Nat)
    (hgPos : 0 < goodHits) (hgb : goodHits < badHits) (hMinLe : freeMin ≤ endowment) :
    (∃ stake : Nat, Margin gain goodHits badHits stake ∧ freeMin + goodHits * stake ≤ endowment) ↔
      minDeterStake gain goodHits badHits ≤ maxFreeStake (endowment - freeMin) goodHits := by
  constructor
  · rintro ⟨stake, hM, hF⟩
    exact Nat.le_trans
      ((marginIffMinDeterStakeLe gain goodHits badHits stake hgb).mp hM)
      ((freedomBudgetIffLeMaxFreeStake endowment freeMin goodHits stake hgPos hMinLe).mp hF)
  · intro hLe
    refine ⟨minDeterStake gain goodHits badHits,
      (marginIffMinDeterStakeLe gain goodHits badHits _ hgb).mpr (Nat.le_refl _),
      (freedomBudgetIffLeMaxFreeStake endowment freeMin goodHits _ hgPos hMinLe).mpr hLe⟩

/-- **Jointly Fundable Coexistence Corridor (`fundableCoexistenceCorridorIff`):**
adding `exitReserve + auditCost + stake ≤ wealth` tightens the upper bound to
`natMin (wealth - (exitReserve + auditCost)) (maxFreeStake (endowment - freeMin) goodHits)`. -/
theorem fundableCoexistenceCorridorIff
    (wealth exitReserve auditCost endowment freeMin gain goodHits badHits : Nat)
    (hWealth : exitReserve + auditCost ≤ wealth)
    (hgPos : 0 < goodHits) (hgb : goodHits < badHits) (hMinLe : freeMin ≤ endowment) :
    (∃ stake : Nat,
        exitReserve + auditCost + stake ≤ wealth ∧
        Margin gain goodHits badHits stake ∧
        freeMin + goodHits * stake ≤ endowment) ↔
      minDeterStake gain goodHits badHits ≤
        natMin (wealth - (exitReserve + auditCost)) (maxFreeStake (endowment - freeMin) goodHits) := by
  constructor
  · rintro ⟨stake, hW, hM, hF⟩
    have hLo := (marginIffMinDeterStakeLe gain goodHits badHits stake hgb).mp hM
    have hHiW : stake ≤ wealth - (exitReserve + auditCost) := leSubOfAddLe hW
    have hHiF := (freedomBudgetIffLeMaxFreeStake endowment freeMin goodHits stake hgPos hMinLe).mp hF
    exact leNatMin (Nat.le_trans hLo hHiW) (Nat.le_trans hLo hHiF)
  · intro hLe
    let s := minDeterStake gain goodHits badHits
    have hW : exitReserve + auditCost + s ≤ wealth :=
      addLeOfLeSub hWealth (Nat.le_trans hLe (natMinLeLeft _ _))
    have hM : Margin gain goodHits badHits s :=
      (marginIffMinDeterStakeLe gain goodHits badHits s hgb).mpr (Nat.le_refl s)
    have hF : freeMin + goodHits * s ≤ endowment :=
      (freedomBudgetIffLeMaxFreeStake endowment freeMin goodHits s hgPos hMinLe).mpr
        (Nat.le_trans hLe (natMinLeRight _ _))
    exact ⟨s, hW, hM, hF⟩

/-- Continuous false-positive wall directly inherited from
`ExitObligationAndEscape.falsePositivesForceParticipationFailure`. -/
theorem falsePositiveWallDestroysFreedom (endowment freeMin gain goodHits badHits stake : Nat)
    (hgPos : 0 < goodHits) (hgb : goodHits < badHits)
    (hWall : (endowment - freeMin) * (badHits - goodHits) ≤ goodHits * gain)
    (hMargin : Margin gain goodHits badHits stake) :
    endowment < freeMin + goodHits * stake := by
  have hOverload :=
    (falsePositivesForceParticipationFailure (endowment - freeMin) gain goodHits badHits stake
      hgPos hgb hWall hMargin).1
  exact Nat.lt_of_not_le fun hle => Nat.not_le_of_lt hOverload (leSubOfAddLe hle)

/-- **Discrete Rounding Gap Witness (`discreteRoundingGapWitness`):**
at `(endowment = 7, freeMin = 0, gain = 2, goodHits = 3, badHits = 4)`, the continuous
cross-product passes (`3 * 2 = 6 < 7 = (7 - 0) * (4 - 3)`), yet `minDeterStake = 3 > 2 = maxFreeStake`
so no natural-number stake both deters and respects the freedom budget. -/
theorem discreteRoundingGapWitness :
    3 * 2 < (7 - 0) * (4 - 3) ∧
    maxFreeStake (7 - 0) 3 < minDeterStake 2 3 4 ∧
    ¬ (∃ stake : Nat, Margin 2 3 4 stake ∧ 0 + 3 * stake ≤ 7) := by
  have hCont : 3 * 2 < (7 - 0) * (4 - 3) := by decide
  have hGap : maxFreeStake (7 - 0) 3 < minDeterStake 2 3 4 := by decide
  have hNo : ¬ (∃ stake : Nat, Margin 2 3 4 stake ∧ 0 + 3 * stake ≤ 7) := by
    intro hEx
    have hLe := (discreteCoexistenceCorridorIff 7 0 2 3 4 (by decide) (by decide) (Nat.zero_le 7)).mp hEx
    exact Nat.not_le_of_lt hGap hLe
  exact ⟨hCont, hGap, hNo⟩

/-- Sharpness: with zero false positives (`goodHits = 0 < badHits`), `minDeterStake` deters with
zero freedom tax for every `freeMin ≤ endowment`. -/
theorem zeroFalsePositivesAlwaysCoexist (endowment freeMin gain badHits : Nat)
    (hbPos : 0 < badHits) (hMinLe : freeMin ≤ endowment) :
    let stake := minDeterStake gain 0 badHits
    Margin gain 0 badHits stake ∧ freeMin + 0 * stake ≤ endowment := by
  refine ⟨(marginIffMinDeterStakeLe gain 0 badHits _ hbPos).mpr (Nat.le_refl _), ?_⟩
  rw [Nat.zero_mul, Nat.add_zero]
  exact hMinLe

/-- Actions in the worst-case false-positive slashing boundary system. -/
inductive CorridorAct where
  | comply
  | abstain

/-- Phase distinguishing the initial decision from the settled post-decision state. -/
inductive CorridorPhase where
  | start
  | done

/-- State carrying current balance and phase. -/
structure CorridorState where
  balance : Nat
  phase : CorridorPhase

/-- Boundary system encoding worst-case false-positive slashing: from `start`, `.comply`
transitions deterministically to `endowment - goodHits * stake` (with `goodHits` a fixed
worst-case hit count, not a probabilistic expectation), while `.abstain` keeps `balance`
unchanged; from `done`, both actions self-loop. The floor `freeMin ≤ s.balance` is
non-vacuous when `0 < freeMin ≤ endowment`. -/
def corridorSys (freeMin goodHits stake : Nat) :
    BoundarySystem CorridorState CorridorAct Unit Unit where
  actorWitness := ()
  bearerWitness := ()
  actWitness := .abstain
  floor s := freeMin ≤ s.balance
  bearerFloor _ s := freeMin ≤ s.balance
  floorImpliesBearer _ _ h := h
  on _ _ := True
  next s a t := match s.phase, a with
    | .start, .comply => t = ⟨s.balance - goodHits * stake, .done⟩
    | .start, .abstain => t = ⟨s.balance, .done⟩
    | .done, _ => t = s
  onSerial s a _ := match s.phase, a with
    | .start, .comply => ⟨⟨s.balance - goodHits * stake, .done⟩, rfl⟩
    | .start, .abstain => ⟨⟨s.balance, .done⟩, rfl⟩
    | .done, _ => ⟨s, rfl⟩
  ordinaryEnabled _ _ := True

/-- Coarse uninformative channel merging all transitions (worst-case slashing is deterministic). -/
def corridorCh : ObsChannel CorridorState CorridorAct Unit where
  report _ _ _ := ()

/-- Initial singleton cell at balance `endowment` in phase `start`. -/
def corridorStartCell (endowment : Nat) : Range CorridorState where
  mem s := s = ⟨endowment, .start⟩
  witness := ⟨⟨endowment, .start⟩, rfl⟩

/-- Living right requiring `.comply` to remain safely enabled. -/
def complyRight (_ : Range CorridorState) (a : CorridorAct) : Prop :=
  a = .comply

private theorem singletonDoneObsViable (freeMin goodHits stake bal : Nat)
    (hBal : freeMin ≤ bal) :
    ∀ Y : Range CorridorState, (∀ s, Y.mem s ↔ s = ⟨bal, .done⟩) →
      obsViable (corridorSys freeMin goodHits stake) corridorCh Y := by
  let isDone : Range CorridorState → Prop := fun Y => ∀ s, Y.mem s ↔ s = ⟨bal, .done⟩
  refine fun Y hY => gfpGreatest (K := isDone) (fun Z hZ => ?_) Y hY
  refine ⟨fun s hs => ((hZ s).mp hs) ▸ hBal, .abstain, fun _ _ => trivial,
    fun W ⟨_, _, hW⟩ s => ?_⟩
  constructor
  · intro hs
    obtain ⟨u, hu, hNext, _⟩ := (hW s).mp hs
    rw [(hZ u).mp hu] at hNext
    exact hNext
  · intro hs
    exact (hW s).mpr ⟨⟨bal, .done⟩, (hZ _).mpr rfl, hs, rfl⟩

private theorem corridorObsFreedomIff (endowment freeMin goodHits stake : Nat)
    (hFreePos : 0 < freeMin) (hMinLe : freeMin ≤ endowment) :
    obsFreedom (corridorSys freeMin goodHits stake) corridorCh 1 (corridorStartCell endowment) ↔
      freeMin + goodHits * stake ≤ endowment := by
  constructor
  · intro hF1
    have hComply := hF1.2 .comply ⟨⟨endowment, .start⟩, rfl, trivial⟩
    let Yc : Range CorridorState :=
      { mem := fun t => t = ⟨endowment - goodHits * stake, .done⟩
        witness := ⟨⟨endowment - goodHits * stake, .done⟩, rfl⟩ }
    have hObsNext : ObsNext (corridorSys freeMin goodHits stake) corridorCh
        (corridorStartCell endowment) .comply Yc := by
      refine ⟨fun _ _ => trivial, (), fun t => ?_⟩
      constructor
      · intro ht
        exact ⟨⟨endowment, .start⟩, rfl, ht, rfl⟩
      · rintro ⟨s, hs, hNext, _⟩
        rw [hs] at hNext
        exact hNext
    have hV := hComply.2 Yc hObsNext
    have hFloor : freeMin ≤ endowment - goodHits * stake :=
      (gfpPostfixed (obsViableOpMono _ _) Yc hV).1 _ rfl
    exact (positiveFloor hFreePos).mp hFloor
  · intro hFit
    have hSlashed : freeMin ≤ endowment - goodHits * stake :=
      (positiveFloor hFreePos).mpr hFit
    have hViabStart : obsViable (corridorSys freeMin goodHits stake) corridorCh
        (corridorStartCell endowment) := by
      refine gfpPrefixed (obsViableOpMono _ _) _ ⟨fun s hs => hs ▸ hMinLe, .abstain,
        fun _ _ => trivial, fun Y ⟨_, _, hY⟩ => ?_⟩
      refine singletonDoneObsViable freeMin goodHits stake endowment hMinLe Y (fun t => ?_)
      constructor
      · intro ht
        obtain ⟨s, hs, hNext, _⟩ := (hY t).mp ht
        rw [hs] at hNext
        exact hNext
      · intro ht
        exact (hY t).mpr ⟨⟨endowment, .start⟩, rfl, ht, rfl⟩
    refine ⟨hViabStart, fun a _ => ⟨fun _ _ => trivial, fun Y ⟨_, _, hY⟩ => ?_⟩⟩
    cases a with
    | comply =>
      refine singletonDoneObsViable freeMin goodHits stake (endowment - goodHits * stake)
        hSlashed Y (fun t => ?_)
      constructor
      · intro ht
        obtain ⟨s, hs, hNext, _⟩ := (hY t).mp ht
        rw [hs] at hNext
        exact hNext
      · intro ht
        exact (hY t).mpr ⟨⟨endowment, .start⟩, rfl, ht, rfl⟩
    | abstain =>
      refine singletonDoneObsViable freeMin goodHits stake endowment hMinLe Y (fun t => ?_)
      constructor
      · intro ht
        obtain ⟨s, hs, hNext, _⟩ := (hY t).mp ht
        rw [hs] at hNext
        exact hNext
      · intro ht
        exact (hY t).mpr ⟨⟨endowment, .start⟩, rfl, ht, rfl⟩

private theorem corridorPersistentCompatIff (endowment freeMin goodHits stake : Nat)
    (hFreePos : 0 < freeMin) (hMinLe : freeMin ≤ endowment) :
    PersistentCompat (corridorSys freeMin goodHits stake) corridorCh complyRight
      (corridorStartCell endowment) ↔
      freeMin + goodHits * stake ≤ endowment := by
  constructor
  · intro hW
    have hComply := persistentRightsSubsetSafe _ _ complyRight hW .comply rfl
    let Yc : Range CorridorState :=
      { mem := fun t => t = ⟨endowment - goodHits * stake, .done⟩
        witness := ⟨⟨endowment - goodHits * stake, .done⟩, rfl⟩ }
    have hObsNext : ObsNext (corridorSys freeMin goodHits stake) corridorCh
        (corridorStartCell endowment) .comply Yc := by
      refine ⟨fun _ _ => trivial, (), fun t => ?_⟩
      constructor
      · intro ht
        exact ⟨⟨endowment, .start⟩, rfl, ht, rfl⟩
      · rintro ⟨s, hs, hNext, _⟩
        rw [hs] at hNext
        exact hNext
    have hWC := hComply.2 Yc hObsNext
    have hFloor : freeMin ≤ endowment - goodHits * stake :=
      (gfpPostfixed (persistentCompatOpMono _ _ _) Yc hWC).1 _ rfl
    exact (positiveFloor hFreePos).mp hFloor
  · intro hFit
    have hSlashed : freeMin ≤ endowment - goodHits * stake :=
      (positiveFloor hFreePos).mpr hFit
    let Reg : Range CorridorState → Prop := fun Y =>
      (∀ s, Y.mem s ↔ s = ⟨endowment, .start⟩) ∨
      (∀ s, Y.mem s ↔ s = ⟨endowment - goodHits * stake, .done⟩) ∨
      (∀ s, Y.mem s ↔ s = ⟨endowment, .done⟩)
    refine (persistentCompatibilityIff _ _ complyRight _).mpr
      ⟨Reg, fun _ _ => True, Or.inl (fun _ => Iff.rfl), ?_, fun _ _ => ⟨.abstain, trivial⟩,
        fun _ _ _ _ => trivial, ?_⟩
    · intro Y hY
      cases hY with
      | inl hS => exact fun s hs => ((hS s).mp hs) ▸ hMinLe
      | inr hRest =>
        cases hRest with
        | inl hC => exact fun s hs => ((hC s).mp hs) ▸ hSlashed
        | inr hA => exact fun s hs => ((hA s).mp hs) ▸ hMinLe
    · intro Y a hY _
      refine ⟨fun _ _ => trivial, fun Z ⟨_, _, hZ⟩ => ?_⟩
      cases hY with
      | inl hS =>
        cases a with
        | comply =>
          refine Or.inr (Or.inl fun t => ?_)
          constructor
          · intro ht
            obtain ⟨s, hs, hNext, _⟩ := (hZ t).mp ht
            rw [(hS s).mp hs] at hNext
            exact hNext
          · intro ht
            exact (hZ t).mpr ⟨⟨endowment, .start⟩, (hS _).mpr rfl, ht, rfl⟩
        | abstain =>
          refine Or.inr (Or.inr fun t => ?_)
          constructor
          · intro ht
            obtain ⟨s, hs, hNext, _⟩ := (hZ t).mp ht
            rw [(hS s).mp hs] at hNext
            exact hNext
          · intro ht
            exact (hZ t).mpr ⟨⟨endowment, .start⟩, (hS _).mpr rfl, ht, rfl⟩
      | inr hRest =>
        cases hRest with
        | inl hC =>
          refine Or.inr (Or.inl fun t => ?_)
          constructor
          · intro ht
            obtain ⟨s, hs, hNext, _⟩ := (hZ t).mp ht
            rw [(hC s).mp hs] at hNext
            exact hNext
          · intro ht
            exact (hZ t).mpr ⟨⟨endowment - goodHits * stake, .done⟩, (hC _).mpr rfl, ht, rfl⟩
        | inr hA =>
          refine Or.inr (Or.inr fun t => ?_)
          constructor
          · intro ht
            obtain ⟨s, hs, hNext, _⟩ := (hZ t).mp ht
            rw [(hA s).mp hs] at hNext
            exact hNext
          · intro ht
            exact (hZ t).mpr ⟨⟨endowment, .done⟩, (hA _).mpr rfl, ht, rfl⟩

/-- **Deterrence vs Observable Freedom (`deterrenceVsObsFreedomIff`):**
under worst-case false-positive slashing in `corridorSys` (with non-vacuous `0 < freeMin ≤ endowment`
and `0 < goodHits < badHits`), existence of a deterring stake preserving `CompatCore.obsFreedom`
at depth `1` (and equivalently `CompatCore.PersistentCompat` for living right `.comply`) matches
the exact discrete corridor `minDeterStake ≤ maxFreeStake`. -/
theorem deterrenceVsObsFreedomIff (endowment freeMin gain goodHits badHits : Nat)
    (hFreePos : 0 < freeMin) (hMinLe : freeMin ≤ endowment)
    (hgPos : 0 < goodHits) (hgb : goodHits < badHits) :
    ((∃ stake : Nat,
        Margin gain goodHits badHits stake ∧
        obsFreedom (corridorSys freeMin goodHits stake) corridorCh 1
          (corridorStartCell endowment)) ↔
      minDeterStake gain goodHits badHits ≤ maxFreeStake (endowment - freeMin) goodHits) ∧
    ((∃ stake : Nat,
        Margin gain goodHits badHits stake ∧
        PersistentCompat (corridorSys freeMin goodHits stake) corridorCh complyRight
          (corridorStartCell endowment)) ↔
      minDeterStake gain goodHits badHits ≤ maxFreeStake (endowment - freeMin) goodHits) := by
  have hObs : (∃ stake : Nat,
      Margin gain goodHits badHits stake ∧
      obsFreedom (corridorSys freeMin goodHits stake) corridorCh 1
        (corridorStartCell endowment)) ↔
    (∃ stake : Nat, Margin gain goodHits badHits stake ∧ freeMin + goodHits * stake ≤ endowment) :=
    ⟨fun ⟨s, hm, hf⟩ => ⟨s, hm, (corridorObsFreedomIff endowment freeMin goodHits s hFreePos hMinLe).mp hf⟩,
     fun ⟨s, hm, hf⟩ => ⟨s, hm, (corridorObsFreedomIff endowment freeMin goodHits s hFreePos hMinLe).mpr hf⟩⟩
  have hPers : (∃ stake : Nat,
      Margin gain goodHits badHits stake ∧
      PersistentCompat (corridorSys freeMin goodHits stake) corridorCh complyRight
        (corridorStartCell endowment)) ↔
    (∃ stake : Nat, Margin gain goodHits badHits stake ∧ freeMin + goodHits * stake ≤ endowment) :=
    ⟨fun ⟨s, hm, hw⟩ => ⟨s, hm, (corridorPersistentCompatIff endowment freeMin goodHits s hFreePos hMinLe).mp hw⟩,
     fun ⟨s, hm, hw⟩ => ⟨s, hm, (corridorPersistentCompatIff endowment freeMin goodHits s hFreePos hMinLe).mpr hw⟩⟩
  have hCorr := discreteCoexistenceCorridorIff endowment freeMin gain goodHits badHits
    hgPos hgb hMinLe
  exact ⟨hObs.trans hCorr, hPers.trans hCorr⟩

/-- **Scale or Latency Collapses the Deterrence Corridor (`scaleOrLatencyCollapsesDeterrenceCorridor`):**
coupling Part 2 directly into Part 3 via `endowment := (H + Δ * r) / (K * Δ)` and `freeMin := aMin`:
(1) adding agents (`K₁ ≤ K₂`) never increases the allowance or the feasible stake corridor;
(2) whenever `H + Δ * r < K * Δ * (aMin + goodHits * minDeterStake gain goodHits badHits)`,
no stake both deters and respects the living minimum at fixed `(goodHits, badHits)`;
(3) when `r < K * aMin`, increasing lag to `H / (K * aMin - r) + 1` pushes the allowance itself
strictly below `aMin`. -/
theorem scaleOrLatencyCollapsesDeterrenceCorridor
    (H r K Δ aMin gain goodHits badHits : Nat)
    (hK : 0 < K) (hΔ : 0 < Δ) (hgb : goodHits < badHits) :
    (∀ K₂ : Nat, K ≤ K₂ →
      (H + Δ * r) / (K₂ * Δ) ≤ (H + Δ * r) / (K * Δ)) ∧
    (H + Δ * r < K * Δ * (aMin + goodHits * minDeterStake gain goodHits badHits) →
      ¬ ∃ stake : Nat,
          Margin gain goodHits badHits stake ∧
          aMin + goodHits * stake ≤ (H + Δ * r) / (K * Δ)) ∧
    (r < K * aMin →
      let ΔCrit := H / (K * aMin - r) + 1
      (H + ΔCrit * r) / (K * ΔCrit) < aMin) := by
  refine ⟨fun K₂ hLe =>
      divAntitonePos (mulEqZeroOrPos hK hΔ) (Nat.mul_le_mul_right Δ hLe), ?_, ?_⟩
  · intro hSqueeze ⟨stake, hMargin, hFit⟩
    have hMinSt : minDeterStake gain goodHits badHits ≤ stake :=
      (marginIffMinDeterStakeLe gain goodHits badHits stake hgb).mp hMargin
    have hNeed : aMin + goodHits * minDeterStake gain goodHits badHits ≤
        (H + Δ * r) / (K * Δ) :=
      Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left goodHits hMinSt) aMin) hFit
    have hMul := (safeAllowanceWithRegenIff H r K Δ
      (aMin + goodHits * minDeterStake gain goodHits badHits) hK hΔ).mpr hNeed
    exact Nat.not_le_of_lt hSqueeze hMul
  · intro hDeficit
    let ΔCrit := H / (K * aMin - r) + 1
    have hCritPos : 0 < ΔCrit := Nat.succ_pos _
    have hGt : H / (K * aMin - r) < ΔCrit := Nat.lt_succ_self _
    have hSqueeze : H + ΔCrit * r < K * ΔCrit * aMin :=
      ((squeezeRegimeDichotomy H r K aMin).2 hDeficit ΔCrit).mpr hGt
    exact Nat.lt_of_not_le fun hle =>
      Nat.not_le_of_lt hSqueeze
        ((safeAllowanceWithRegenIff H r K ΔCrit aMin hK hCritPos).mpr hle)

/-! ## 4. Finite-Log & Value-Underdetermination Boundaries -/

/-- **Finite Prefix Cannot Rule Out a Sleeper Maximizer (`finitePrefixCannotRuleOutSleeperMaximizer`):**
for `moderateDraw ≠ maxCap`, at every horizon `T`, every sound `T`-prefix alarm on admitted
draw streams containing the constant moderate stream and every late switch stays silent on a
sleeper stream drawing `moderateDraw` through `T` and `maxCap` at `T + 1`. -/
theorem finitePrefixCannotRuleOutSleeperMaximizer (moderateDraw maxCap : Nat)
    (hNe : moderateDraw ≠ maxCap)
    (D : (Nat → Nat) → Prop) (hGood : D (fun _ => moderateDraw))
    (hSleeper : ∀ T, D (late moderateDraw maxCap T))
    (T : Nat) (alarm : List Nat → Bool)
    (hSound : SoundAlarm streamPrefix D Constant T alarm) :
    ∃ x, D x ∧ (∀ n, n ≤ T → x n = moderateDraw) ∧ x (T + 1) = maxCap ∧
      ¬ Constant x ∧ alarm (streamPrefix T x) = false :=
  finiteLogNeverCertifies hNe D hGood hSleeper T alarm hSound

/-- Policy choices when the deterrence-freedom corridor is empty. -/
inductive CorridorChoice where
  | splitPools
  | raiseLatency
  | cutFloor
  | tolerateMiss

/-- **Corridor Tradeoff Underdetermined (`corridorTradeoffUnderdetermined`):**
the descriptive fact that a corridor is empty does not vary with `CorridorChoice`, so by
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntailDep` it cannot entail which remedy to pick. -/
theorem corridorTradeoffUnderdetermined (gain goodHits badHits endowment freeMin : Nat)
    (hEmpty : maxFreeStake (endowment - freeMin) goodHits < minDeterStake gain goodHits badHits) :
    let law : Unit → CorridorChoice → Prop :=
      fun () _ => maxFreeStake (endowment - freeMin) goodHits < minDeterStake gain goodHits badHits
    let Target : Unit → CorridorChoice → Prop := fun () c => c = .splitPools
    ParamIndep law ∧ ¬ (∀ d c, law d c → Target d c) := by
  let law : Unit → CorridorChoice → Prop :=
    fun () _ => maxFreeStake (endowment - freeMin) goodHits < minDeterStake gain goodHits badHits
  have hInd : ParamIndep law := fun () _ _ h => h
  exact ⟨hInd, hInd.cannotEntailDep (d := ()) (v := .splitPools) (v₀ := .cutFloor) hEmpty
    (fun h => by cases h)⟩

end Dao.Alignment.Theory.AntiMaximizerCorridor
