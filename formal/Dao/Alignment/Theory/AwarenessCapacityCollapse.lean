import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Awareness Capacity Collapse Under Lag Feedback

This module formalizes a single-constructor discrete transition model coupling environmental
complexity, awareness capacity, and a shared reserve pool.

**Main theorem.** `expGrowthWithFeedbackBreaksCanKeep`: on `awarenessProcess c`, whenever
`0 < c.growthDen < c.growthNum`, `c.regen < c.lagDrain`, `c.regen < c.fallbackDrain`,
`0 < c.floor`, `0 < s₀.envScale`, and `0 < s₀.envDenom`, there is an explicit finite horizon
past which every valid trace from `s₀` breaches `c.floor ≤ s.reserve`, refuting
`OneOperator.CanKeep` even under the identity observation window.

**Main theorem.** `feedbackForcesEarlierBreachThanUpdateOnly` and
`feedbackSqueezesOutUpdateAndCollapses`: comparing `c` against the single-field no-feedback
configuration `{ c with lagDrain := 0 }` from a lagging state `s₀`, lag drain causes every
trace of `c` to breach strictly before the no-feedback all-update run does (and, when
`c.updateCost ≤ c.regen`, turns perpetual survival under `{ c with lagDrain := 0 }` into
universal finite-time breach under `c`).

**Main theorem.** `belowRecoveryThresholdIrreversible`: once a lagging state sits in the
depleted zone (`s.reserve + c.regen < c.floor + c.updateCost`) with `c.regen < c.lagDrain`,
`c.regen < c.fallbackDrain`, and `0 < c.floor`, even halting environmental growth
(`c.growthNum = c.growthDen`) leaves `.update` permanently disabled, freezes `cap`, keeps the
state lagging, forces finite-time breach along every trace, and keeps the state outside
`OneOperator.CanKeep` for every observation window. `catchUpImpossibleWhenBufferSmall` covers
the case `c.updateCost ≤ c.regen` when `s.reserve + c.regen < c.floor + c.updateCost + c.lagDrain`.

**Main theorem.** `singleFieldBrakeRestoresCanKeep` and `singleFieldFallbackRestoresCanKeep`:
on the same constructor `awarenessProcess`, flipping only `growthNum` from `2` to `1` keeps
`baseInitState` in `OneOperator.CanKeep` (even under a 2-bit floor-and-lag window) with a
pairwise-distinct 2-step `.update` witness (`brakeTwoStepUpdateWitness`); keeping `growthNum = 2`
and flipping only `fallbackDrain` from `3` to `2` keeps `baseInitState` in `OneOperator.CanKeep`
(even under a 1-bit floor-only window) with a pairwise-distinct 2-step `.fallback` witness
(`fallbackTwoStepWitness`).

**Main theorem.** `awarenessPrefixSplitWall` and `collapseWallParamIndep`: two admitted runs
over `awarenessProcess` that share the exact state prefix through horizon `T ≥ 1` (both playing
`.fallback`) and diverge at `T` (one continuing `.fallback`, one switching to `.hold`) induce a
`FiniteLog.PrefixSplit` at every `T ≥ 1`, blinding every `FiniteLog.SoundAlarm` and refuting every
`FiniteLog.ExactPrefixCert`; and `Boundaries.ParamIndep.cannotEntail` shows a descriptive
collapse-regime predicate independent of `floor` entails no floor predicate `target : Nat → Prop`
that fails at some `v₀`.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, not derived):**
  1. Numeric parameters `c : Cfg` (`growthNum`, `growthDen`, `capGain`, `updateCost`, `regen`,
     `lagDrain`, `fallbackDrain`, `floor`) with no mechanism flags in payoffs or harms.
  2. Exact rational scaling of `envScale / envDenom` each step and linear `capGain` per `.update`.
  3. Action availability rule: `.update` requires `c.floor + c.updateCost ≤ s.reserve + c.regen`;
     `.hold` and `.fallback` are always available.
  4. In `awarenessPrefixSplitWall`, the observer reads state prefixes through `T` without seeing
     future action choices after `T`.
  5. In `collapseWallParamIndep`, `collapseRegimeLaw` depends only on descriptive parameters and
     not on the evaluative floor parameter.
- **Transformations (proved in this module):**
  1. Constructive linear Bernoulli inequality yields quadratic dominance
     `k * k * natPow q (k + k) ≤ q * q * natPow (q + 1) (k + k)`, forcing `isLagging` at all
     sufficiently large steps along every trace.
  2. Reserve telescoping along traces yields explicit finite breach horizons both when lagging
     starts immediately and after exponential overtaking.
  3. Single-field numeric ablations on `awarenessProcess` separate collapse (`baseCollapseCfg`),
     braked update survival (`brakeCfg`), affordable coarse fallback survival (`fallbackCfg`),
     and no-feedback survival (`{ c with lagDrain := 0 }`).
  4. Direct instantiations of `FiniteLog.splitPassesBad`, `FiniteLog.splitRefutesExactCert`, and
     `Boundaries.ParamIndep.cannotEntail`.
- **Cost / Trade-offs:**
  1. `brakeCfg` preserves viability by sacrificing environmental growth (`growthNum : 2 → 1`).
  2. `fallbackCfg` preserves exponential growth and viability by giving up awareness updates
     (`.fallback` leaves `cap` flat and requires an affordable `fallbackDrain ≤ regen`).
  3. `belowRecoveryThresholdIrreversible` requires external rescue or parameter change once in
     the depleted lagging zone.

## Dumb-Baseline Dual Check

- The prefix split in `awarenessPrefixSplitWall` is structurally identical to a late switch on
  a stream (`FiniteLog.lateSplit`): any reader seeing only states through `T` cannot rule out
  a future switch from `.fallback` to `.hold`.
- The `.fallback` escape (`singleFieldFallbackRestoresCanKeep`) requires zero awareness updates
  and works with a constant 1-action policy and a 1-bit floor-only window: if an affordable
  coarse decoupling action exists, viability does not require keeping pace with `envScale`.
- While `¬ isLagging s`, `lagShock c s = 0`, so `c` and `{ c with lagDrain := 0 }` behave
  identically until the first lagging step. Acceleration theorems explicitly compare from a
  lagging state `s₀`; they do not claim lag drains reserve before lag begins.
- `collapseWallParamIndep` applies to any satisfiable floor-independent predicate, not only
  collapse dynamics.

## Relation to Existing Library

- Complements `Dao.Alignment.Theory.DiversityPaceResilience` (unbounded linear/exponential drift
  gap without a coupled reserve pool or hysteresis), `Dao.Alignment.Theory.ExponentialRaceOversight`
  (fixed decision latency where actions cannot alter `stock`, `denom`, or `reserve`), and
  `Dao.Alignment.Theory.RevisionAffordabilityUnderDrift` (write-graph port capture under drift).
  Here actions directly trade off reserve, capacity updates, and coarse decoupling on a single
  coupled transition system.

## Assumes / Does Not Prove

- Assumes discrete-time deterministic step rules, exact rational growth ratio
  `growthNum / growthDen`, and additive reserve accounting with saturating subtraction.
- Does not prove that real-world environments exhibit `growthNum > growthDen`, that lag shocks
  always exceed regeneration, or that a brake or affordable fallback always exists.
- Does not derive the optimal floor `c.floor`, nor prove that the explicit sufficient breach
  horizons are the least possible breach times.
- Does not model external rescue transfers, stochastic shocks, or multi-agent races.
-/

namespace Dao.Alignment.Theory.AwarenessCapacityCollapse

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 1. Constructive arithmetic helpers -/

private theorem natPowAdd (a : Nat) : ∀ m n : Nat,
    natPow a (m + n) = natPow a m * natPow a n
  | 0, n => by
    rw [Nat.zero_add]
    exact (Nat.one_mul (natPow a n)).symm
  | m + 1, n => by
    have hEq : (m + 1) + n = (m + n) + 1 := Nat.succ_add m n
    rw [hEq]
    change a * natPow a (m + n) = (a * natPow a m) * natPow a n
    rw [natPowAdd a m n, mulAssocNat]

private theorem natPowMonoBase {a b : Nat} (h : a ≤ b) : ∀ n : Nat,
    natPow a n ≤ natPow b n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul h (natPowMonoBase h n)

/-- Constructive linear Bernoulli inequality: `(q + t) * q^t ≤ q * (q + 1)^t`. -/
private theorem natLinearBernoulli (q : Nat) : ∀ t : Nat,
    (q + t) * natPow q t ≤ q * natPow (q + 1) t
  | 0 => Nat.le_refl (q * 1)
  | t + 1 =>
    have ih := natLinearBernoulli q t
    have hstep : (q + (t + 1)) * q ≤ (q + 1) * (q + t) := by
      have lhs : (q + (t + 1)) * q = q * q + t * q + q := by
        calc (q + (t + 1)) * q
            = (q + t) * q + 1 * q := by
              rw [← Nat.add_assoc, addMulSplit]
          _ = (q * q + t * q) + q := by
              rw [addMulSplit, Nat.one_mul]
      have rhs : (q + 1) * (q + t) = q * q + t * q + q + t := by
        calc (q + 1) * (q + t)
            = q * (q + t) + 1 * (q + t) := addMulSplit q 1 (q + t)
          _ = (q * q + q * t) + (q + t) := by
              rw [Nat.mul_add, Nat.one_mul]
          _ = (q * q + t * q) + q + t := by
              rw [Nat.mul_comm q t, ← Nat.add_assoc]
      rw [lhs, rhs]
      exact Nat.le_add_right _ t
    calc (q + (t + 1)) * natPow q (t + 1)
        = (q + (t + 1)) * (q * natPow q t) := rfl
      _ = ((q + (t + 1)) * q) * natPow q t := (mulAssocNat _ q _).symm
      _ ≤ ((q + 1) * (q + t)) * natPow q t := Nat.mul_le_mul_right _ hstep
      _ = (q + 1) * ((q + t) * natPow q t) := mulAssocNat _ _ _
      _ ≤ (q + 1) * (q * natPow (q + 1) t) := Nat.mul_le_mul_left _ ih
      _ = q * ((q + 1) * natPow (q + 1) t) := mulTurn _ q _
      _ = q * natPow (q + 1) (t + 1) := rfl

private theorem natLinearDom (q t : Nat) :
    t * natPow q t ≤ q * natPow (q + 1) t :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left t q)) (natLinearBernoulli q t)

private theorem natQuadDom (q k : Nat) :
    (k * k) * natPow q (k + k) ≤ (q * q) * natPow (q + 1) (k + k) := by
  have h := natLinearDom q k
  calc (k * k) * natPow q (k + k)
      = (k * k) * (natPow q k * natPow q k) := by rw [natPowAdd]
    _ = (k * natPow q k) * (k * natPow q k) := mulMulMulComm k k _ _
    _ ≤ (q * natPow (q + 1) k) * (q * natPow (q + 1) k) := Nat.mul_le_mul h h
    _ = (q * q) * (natPow (q + 1) k * natPow (q + 1) k) := mulMulMulComm q _ q _
    _ = (q * q) * natPow (q + 1) (k + k) := by rw [natPowAdd]

private theorem expOvertakesLinearAt (p q cap0 gain den0 env0 k : Nat)
    (hq : 0 < q) (hpq : q < p) (henv0 : 0 < env0)
    (hk : q * q * ((cap0 + 3 * gain) * den0) + 1 ≤ k) :
    ∀ r : Nat, r ≤ 1 →
      (cap0 + (k + k + r) * gain) * (natPow q (k + k + r) * den0) <
        natPow p (k + k + r) * env0 := by
  intro r hr
  have hkPos : 1 ≤ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk
  have hq1p : q + 1 ≤ p := hpq
  have hqqPos : 0 < q * q := Nat.mul_pos hq hq
  let M := (cap0 + 3 * gain) * den0
  have hlin : (cap0 + (k + k + r) * gain) * den0 ≤ k * M := by
    have hcoeff : cap0 + (k + k + r) * gain ≤ k * (cap0 + 3 * gain) := by
      have hkr : k + k + r ≤ k * 3 := by
        calc k + k + r
            ≤ k + k + k := Nat.add_le_add_left (Nat.le_trans hr hkPos) (k + k)
          _ = k * 3 := by
              rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
      have h1 : cap0 ≤ k * cap0 := by
        calc cap0 = 1 * cap0 := (Nat.one_mul cap0).symm
          _ ≤ k * cap0 := Nat.mul_le_mul_right cap0 hkPos
      have h2 : (k + k + r) * gain ≤ k * (3 * gain) := by
        calc (k + k + r) * gain
            ≤ (k * 3) * gain := Nat.mul_le_mul_right gain hkr
          _ = k * (3 * gain) := mulAssocNat k 3 gain
      calc cap0 + (k + k + r) * gain
          ≤ k * cap0 + k * (3 * gain) := Nat.add_le_add h1 h2
        _ = k * (cap0 + 3 * gain) := (Nat.mul_add k cap0 (3 * gain)).symm
    calc (cap0 + (k + k + r) * gain) * den0
        ≤ (k * (cap0 + 3 * gain)) * den0 := Nat.mul_le_mul_right den0 hcoeff
      _ = k * M := mulAssocNat k (cap0 + 3 * gain) den0
  have hMlt : q * q * M < k * env0 := by
    have hkStrict : q * q * M < k := hk
    have hkEnv : k ≤ k * env0 := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * env0 := Nat.mul_le_mul_left k henv0
    exact Nat.lt_of_lt_of_le hkStrict hkEnv
  have hEven : (cap0 + (k + k + r) * gain) * (natPow q (k + k) * den0) <
      natPow (q + 1) (k + k) * env0 := by
    apply ltOfMulLtMulLeft (m := q * q)
    have hqPowPos : 0 < natPow q (k + k) := natPowPos hq (k + k)
    have hScale : (q * q) * (k * M) * natPow q (k + k) < (k * env0) * (k * natPow q (k + k)) := by
      have h1 : ((q * q) * M) * (k * natPow q (k + k)) < (k * env0) * (k * natPow q (k + k)) :=
        Nat.mul_lt_mul_of_pos_right hMlt (Nat.mul_pos hkPos hqPowPos)
      have hEq : (q * q) * (k * M) * natPow q (k + k) = ((q * q) * M) * (k * natPow q (k + k)) := by
        rw [mulTurn (q * q) k M, mulAssocNat k ((q * q) * M) (natPow q (k + k))]
        exact mulTurn k ((q * q) * M) (natPow q (k + k))
      exact hEq ▸ h1
    calc (q * q) * ((cap0 + (k + k + r) * gain) * (natPow q (k + k) * den0))
        = (q * q) * ((cap0 + (k + k + r) * gain) * den0) * natPow q (k + k) := by
          rw [Nat.mul_comm (natPow q (k + k)) den0, ← mulAssocNat _ den0 _,
              ← mulAssocNat (q * q) _ _]
      _ ≤ (q * q) * (k * M) * natPow q (k + k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlin)
      _ < (k * env0) * (k * natPow q (k + k)) := hScale
      _ = env0 * ((k * k) * natPow q (k + k)) := by
          rw [Nat.mul_comm k env0, mulAssocNat env0 k _, ← mulAssocNat k k _]
      _ ≤ env0 * ((q * q) * natPow (q + 1) (k + k)) :=
          Nat.mul_le_mul_left env0 (natQuadDom q k)
      _ = (q * q) * (natPow (q + 1) (k + k) * env0) := by
          rw [mulTurn env0 (q * q) _, Nat.mul_comm env0 _]
  have hFactor : natPow q r ≤ natPow p r := natPowMonoBase (Nat.le_of_lt hpq) r
  have hPowBase : natPow (q + 1) (k + k) ≤ natPow p (k + k) := natPowMonoBase hq1p (k + k)
  calc (cap0 + (k + k + r) * gain) * (natPow q (k + k + r) * den0)
      = natPow q r * ((cap0 + (k + k + r) * gain) * (natPow q (k + k) * den0)) := by
        rw [natPowAdd q (k + k) r, Nat.mul_comm (natPow q (k + k)) (natPow q r),
            mulAssocNat (natPow q r) _ den0, mulTurn _ (natPow q r) _]
    _ < natPow q r * (natPow (q + 1) (k + k) * env0) :=
        Nat.mul_lt_mul_of_pos_left hEven (natPowPos hq r)
    _ ≤ natPow p r * (natPow p (k + k) * env0) :=
        Nat.mul_le_mul hFactor (Nat.mul_le_mul_right env0 hPowBase)
    _ = natPow p (k + k + r) * env0 := by
        rw [natPowAdd p (k + k) r, ← mulAssocNat (natPow p r) _ env0,
            Nat.mul_comm (natPow p r) (natPow p (k + k))]

/-- Explicit sufficient horizon past which exponential growth overtakes linear capacity growth. -/
def overtakeHorizon (p q cap0 gain den0 env0 : Nat) : Nat :=
  let _ := p
  let _ := env0
  2 * (q * q * ((cap0 + 3 * gain) * den0) + 1)

private theorem expOvertakesLinear (p q cap0 gain den0 env0 : Nat)
    (hq : 0 < q) (hpq : q < p) (henv0 : 0 < env0) :
    ∀ t : Nat, overtakeHorizon p q cap0 gain den0 env0 ≤ t →
      (cap0 + t * gain) * (natPow q t * den0) < natPow p t * env0 := by
  intro t ht
  let k0 := q * q * ((cap0 + 3 * gain) * den0) + 1
  have ht2 : k0 + k0 ≤ t := by
    have hEq : 2 * k0 = k0 + k0 := by rw [Nat.succ_mul, Nat.one_mul]
    exact hEq ▸ ht
  have hkEq : t = (t / 2) + (t / 2) + (t % 2) := by
    have hd := divModDecomp (Nat.succ_pos 1) t
    have h1 : (t / 2) * 2 = (t / 2) + (t / 2) := by rw [Nat.mul_succ, Nat.mul_one]
    exact hd.1.trans (congrArg (· + t % 2) h1)
  have hMod : t % 2 ≤ 1 := Nat.le_of_lt_succ (divModDecomp (Nat.succ_pos 1) t).2
  have hk0Le : k0 ≤ t / 2 := by
    cases Nat.lt_or_ge (t / 2) k0 with
    | inr ge => exact ge
    | inl lt =>
      have hbad : t < k0 + k0 := by
        have hs : t / 2 + 1 ≤ k0 := lt
        have h1 : (t / 2) + (t / 2) + 1 < k0 + k0 := by
          calc (t / 2) + (t / 2) + 1
              = (t / 2 + 1) + (t / 2) := Nat.add_right_comm _ _ _
            _ ≤ k0 + (t / 2) := Nat.add_le_add_right hs _
            _ < k0 + k0 := Nat.add_lt_add_left lt k0
        have h2 : t ≤ (t / 2) + (t / 2) + 1 :=
          Nat.le_trans (Nat.le_of_eq hkEq) (Nat.add_le_add_left hMod ((t / 2) + (t / 2)))
        exact Nat.lt_of_le_of_lt h2 h1
      exact absurd ht2 (Nat.not_le_of_gt hbad)
  rw [hkEq]
  exact expOvertakesLinearAt p q cap0 gain den0 env0 (t / 2) hq hpq henv0 hk0Le (t % 2) hMod

private theorem leSubOfAddLeRev {a b n : Nat} (h : a + b ≤ n) : a ≤ n - b :=
  leSubOfAddLe (Nat.add_comm a b ▸ h)

private theorem natDropExact {r regen drain : Nat} (h : regen < drain) :
    r + regen - drain = r - (drain - regen) := by
  have hd : drain = (drain - regen) + regen := (subAddCancel (Nat.le_of_lt h)).symm
  calc r + regen - drain
      = r + regen - ((drain - regen) + regen) := congrArg (r + regen - ·) hd
    _ = r - (drain - regen) := natAddSubAddRight r (drain - regen) regen

private theorem natLeSubOfDrop {r r' step : Nat} (h : r' ≤ r - step) :
    ∀ n : Nat, r' - n * step ≤ r - (n + 1) * step := by
  intro n
  calc r' - n * step
      ≤ (r - step) - n * step := Nat.sub_le_sub_right h (n * step)
    _ = r - (step + n * step) := subSub r step (n * step)
    _ = r - (n + 1) * step := by rw [Nat.succ_mul, Nat.add_comm step (n * step)]

private theorem natMulSubLt {gap d : Nat} (hd : 0 < d) :
    gap < (gap / d + 1) * d := by
  have h := divModDecomp hd gap
  rw [Nat.succ_mul]
  calc gap = (gap / d) * d + gap % d := h.1
    _ < (gap / d) * d + d := Nat.add_lt_add_left h.2 _

private theorem natSubLtOfMulGt {r floor d t : Nat} (hfloor : 0 < floor) (h : r - floor < t * d) :
    r - t * d < floor := by
  cases Nat.lt_or_ge r (t * d) with
  | inl hlt =>
    rw [subEqZeroOfLe (Nat.le_of_lt hlt)]
    exact hfloor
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

/-! ## 2. Single-constructor coupled model -/

/-- Numeric configuration for the coupled awareness-reserve process.
No mechanism Boolean flags appear in payoffs, drains, or guards. -/
structure Cfg where
  growthNum : Nat
  growthDen : Nat
  capGain : Nat
  updateCost : Nat
  regen : Nat
  lagDrain : Nat
  fallbackDrain : Nat
  floor : Nat

/-- State of the coupled process. `envScale / envDenom` represents exact rational environmental
complexity without truncation. -/
structure AwarenessState where
  envScale : Nat
  envDenom : Nat
  cap : Nat
  reserve : Nat

/-- Actions available at each step:
- `.update`: pay `updateCost` (plus lag shock if behind) to raise `cap` by `capGain`.
- `.hold`: pay no update cost, pay lag shock if behind, leave `cap` unchanged.
- `.fallback`: coarse decoupling action paying `fallbackDrain` instead of lag shock, leaving `cap`
  unchanged. -/
inductive AwarenessAct where
  | update
  | hold
  | fallback

/-- Exact rational lag predicate: `cap < envScale / envDenom`. -/
def isLagging (s : AwarenessState) : Prop :=
  s.cap * s.envDenom < s.envScale

/-- Decidable Boolean test matching `isLagging`. -/
def isLaggingB (s : AwarenessState) : Bool :=
  Nat.blt (s.cap * s.envDenom) s.envScale

theorem isLaggingBIff (s : AwarenessState) :
    isLaggingB s = true ↔ isLagging s :=
  natBltTrueIff

theorem isLaggingBFalseIff (s : AwarenessState) :
    isLaggingB s = false ↔ ¬ isLagging s :=
  ⟨fun h hl => Bool.noConfusion (((isLaggingBIff s).mpr hl).symm.trans h),
   fun h => natBltFalseIff.mpr (Nat.ge_of_not_lt h)⟩

/-- Lag mismatch shock paid when awareness capacity trails environmental complexity. -/
def lagShock (c : Cfg) (s : AwarenessState) : Nat :=
  cond (isLaggingB s) c.lagDrain 0

theorem lagShockOfLagging (c : Cfg) {s : AwarenessState} (h : isLagging s) :
    lagShock c s = c.lagDrain := by
  unfold lagShock
  rw [(isLaggingBIff s).mpr h]
  rfl

theorem lagShockOfNotLagging (c : Cfg) {s : AwarenessState} (h : ¬ isLagging s) :
    lagShock c s = 0 := by
  unfold lagShock
  rw [(isLaggingBFalseIff s).mpr h]
  rfl

/-- Total reserve drain for one step under action `a`. -/
def actionDrain (c : Cfg) (s : AwarenessState) : AwarenessAct → Nat
  | .update   => c.updateCost + lagShock c s
  | .hold     => lagShock c s
  | .fallback => c.fallbackDrain

/-- Next awareness capacity under action `a`. -/
def nextCap (c : Cfg) (s : AwarenessState) : AwarenessAct → Nat
  | .update   => s.cap + c.capGain
  | .hold     => s.cap
  | .fallback => s.cap

/-- Action availability: `.update` requires reserve plus regeneration to cover `floor + updateCost`;
`.hold` and `.fallback` are always enabled. -/
def actionEnabled (c : Cfg) (s : AwarenessState) : AwarenessAct → Prop
  | .update   => c.floor + c.updateCost ≤ s.reserve + c.regen
  | .hold     => True
  | .fallback => True

/-- Deterministic one-step state update. -/
def stepState (c : Cfg) (s : AwarenessState) (a : AwarenessAct) : AwarenessState where
  envScale := c.growthNum * s.envScale
  envDenom := c.growthDen * s.envDenom
  cap      := nextCap c s a
  reserve  := (s.reserve + c.regen) - actionDrain c s a

/-- Single-constructor coupled transition process. -/
def awarenessProcess (c : Cfg) : Process AwarenessState AwarenessAct where
  step s a t := actionEnabled c s a ∧ t = stepState c s a

/-- Unit triple coupling `awarenessProcess c` with an observation window and reserve floor. -/
def awarenessTriple {O : Type} (c : Cfg) (window : AwarenessState → O) :
    Triple AwarenessState AwarenessAct O where
  proc   := awarenessProcess c
  window := window
  guard  := fun s => c.floor ≤ s.reserve

/-! ### Closed-form evolution along finite traces -/

theorem traceEnvCapBounds (c : Cfg) :
    ∀ {s t : AwarenessState} {as : List AwarenessAct},
      Trace (awarenessProcess c) s as t →
      t.envScale = natPow c.growthNum as.length * s.envScale ∧
      t.envDenom = natPow c.growthDen as.length * s.envDenom ∧
      t.cap ≤ s.cap + as.length * c.capGain ∧
      s.cap ≤ t.cap := by
  intro s t as tr
  induction tr with
  | nil s =>
    exact ⟨(Nat.one_mul s.envScale).symm, (Nat.one_mul s.envDenom).symm,
      by change s.cap ≤ s.cap + 0 * c.capGain; rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _,
      Nat.le_refl _⟩
  | cons hs rest ih =>
    rename_i s1 m t1 a ws
    have hstep := hs.2
    subst m
    have hScale : t1.envScale = natPow c.growthNum (ws.length + 1) * s1.envScale := by
      rw [ih.1]
      change natPow c.growthNum ws.length * (c.growthNum * s1.envScale) =
        (c.growthNum * natPow c.growthNum ws.length) * s1.envScale
      rw [mulTurn, mulAssocNat]
    have hDenom : t1.envDenom = natPow c.growthDen (ws.length + 1) * s1.envDenom := by
      rw [ih.2.1]
      change natPow c.growthDen ws.length * (c.growthDen * s1.envDenom) =
        (c.growthDen * natPow c.growthDen ws.length) * s1.envDenom
      rw [mulTurn, mulAssocNat]
    have hNextLe : nextCap c s1 a ≤ s1.cap + c.capGain := by
      cases a with
      | update => exact Nat.le_refl _
      | hold => exact Nat.le_add_right _ _
      | fallback => exact Nat.le_add_right _ _
    have hNextGe : s1.cap ≤ nextCap c s1 a := by
      cases a with
      | update => exact Nat.le_add_right _ _
      | hold => exact Nat.le_refl _
      | fallback => exact Nat.le_refl _
    have hCapUp : t1.cap ≤ s1.cap + (ws.length + 1) * c.capGain := by
      calc t1.cap
          ≤ nextCap c s1 a + ws.length * c.capGain := ih.2.2.1
        _ ≤ (s1.cap + c.capGain) + ws.length * c.capGain := Nat.add_le_add_right hNextLe _
        _ = s1.cap + (ws.length * c.capGain + c.capGain) := by
            rw [Nat.add_assoc, Nat.add_comm c.capGain _]
        _ = s1.cap + (ws.length + 1) * c.capGain := by rw [Nat.succ_mul]
    have hCapDown : s1.cap ≤ t1.cap := Nat.le_trans hNextGe ih.2.2.2
    exact ⟨hScale, hDenom, hCapUp, hCapDown⟩

/-- Positive-denominator preservation of lag when `cap` does not increase and `growthDen ≤ growthNum`. -/
theorem lagPreservedFlatCap (c : Cfg) {s : AwarenessState} (a : AwarenessAct)
    (hdPos : 0 < c.growthDen) (hgrowth : c.growthDen ≤ c.growthNum)
    (hlag : isLagging s) (hflat : nextCap c s a = s.cap) :
    isLagging (stepState c s a) := by
  unfold isLagging stepState
  rw [hflat]
  calc s.cap * (c.growthDen * s.envDenom)
      = c.growthDen * (s.cap * s.envDenom) := mulTurn s.cap c.growthDen s.envDenom
    _ < c.growthDen * s.envScale := Nat.mul_lt_mul_of_pos_left hlag hdPos
    _ ≤ c.growthNum * s.envScale := Nat.mul_le_mul_right s.envScale hgrowth

theorem lagDrainLowerBound (c : Cfg) {s : AwarenessState} (hlag : isLagging s) (a : AwarenessAct) :
    natMin c.lagDrain c.fallbackDrain ≤ actionDrain c s a := by
  have hs := lagShockOfLagging c hlag
  cases a with
  | update =>
    change natMin c.lagDrain c.fallbackDrain ≤ c.updateCost + lagShock c s
    rw [hs]
    exact Nat.le_trans (natMinLeLeft _ _) (Nat.le_add_left _ _)
  | hold =>
    change natMin c.lagDrain c.fallbackDrain ≤ lagShock c s
    rw [hs]
    exact natMinLeLeft _ _
  | fallback =>
    exact natMinLeRight _ _

theorem lagStepReserveDrop (c : Cfg) {s : AwarenessState} (hlag : isLagging s)
    (hDrain : c.regen < natMin c.lagDrain c.fallbackDrain) (a : AwarenessAct) :
    (stepState c s a).reserve ≤ s.reserve - (natMin c.lagDrain c.fallbackDrain - c.regen) := by
  let d := natMin c.lagDrain c.fallbackDrain
  have hle : d ≤ actionDrain c s a := lagDrainLowerBound c hlag a
  calc (s.reserve + c.regen) - actionDrain c s a
      ≤ (s.reserve + c.regen) - d := subAntitone _ hle
    _ = s.reserve - (d - c.regen) := natDropExact hDrain

/-! ## 3. Lag-feedback collapse and acceleration -/

/-- General bridge: if every valid trace of length `N` from `s` breaches `guard`, then `s` lies
outside `OneOperator.CanKeep` for every observation window `window`. -/
theorem notCanKeepOfAllTracesBreach {O : Type} (c : Cfg) (window : AwarenessState → O)
    (s : AwarenessState) (N : Nat)
    (hBreach : ∀ as t, as.length = N → Trace (awarenessProcess c) s as t → t.reserve < c.floor) :
    ¬ CanKeep (awarenessTriple c window) s := by
  have hExtract : ∀ (n : Nat) (x : AwarenessState),
      CanKeep (awarenessTriple c window) x →
      ∃ as t, as.length = n ∧ Trace (awarenessProcess c) x as t ∧ c.floor ≤ t.reserve := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have ⟨_, ok⟩ := (gfpFixed (chooseOpMono (awarenessTriple c window)) x).mp hx
      exact ⟨[], x, rfl, .nil x, (ok x rfl).1⟩
    | succ n ih =>
      intro x hx
      have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (awarenessTriple c window)) x).mp hx
      have ⟨_, en, next⟩ := ok x rfl
      have ⟨y, hstep⟩ := en
      have hy : CanKeep (awarenessTriple c window) y := next y hstep
      have ⟨as, t, hlen, tr, hguard⟩ := ih y hy
      exact ⟨a :: as, t, congrArg Nat.succ hlen, .cons hstep tr, hguard⟩
  intro hKeep
  have ⟨as, t, hlen, tr, hguard⟩ := hExtract N s hKeep
  exact absurd (hBreach as t hlen tr) (Nat.not_lt_of_ge hguard)

/-- Exact reserve upper bound when every intermediate state along the trace satisfies `isLagging`. -/
theorem traceReserveBoundOfAlwaysLag (c : Cfg)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain) :
    ∀ (as : List AwarenessAct) {s t : AwarenessState},
      Trace (awarenessProcess c) s as t →
      (∀ s' pre, Trace (awarenessProcess c) s pre s' → pre.length < as.length → isLagging s') →
      t.reserve ≤ s.reserve - as.length * (natMin c.lagDrain c.fallbackDrain - c.regen) := by
  intro as
  have hMin : c.regen < natMin c.lagDrain c.fallbackDrain := leNatMin hLagDrain hFbDrain
  let gap := natMin c.lagDrain c.fallbackDrain - c.regen
  induction as with
  | nil =>
    intro s t tr _
    cases traceNilIff.mp tr
    change s.reserve ≤ s.reserve - 0 * gap
    rw [Nat.zero_mul, Nat.sub_zero]
    exact Nat.le_refl _
  | cons a ws ih =>
    intro s t tr hall
    have ⟨m, hstep, rest⟩ := traceConsIff.mp tr
    have hsm := hstep.2
    subst m
    have hLagS : isLagging s := hall s [] (.nil s) (Nat.succ_pos _)
    have hFirst : (stepState c s a).reserve ≤ s.reserve - gap :=
      lagStepReserveDrop c hLagS hMin a
    have hTail : t.reserve ≤ (stepState c s a).reserve - ws.length * gap :=
      ih rest fun s' pre hpre hlt =>
        hall s' (a :: pre) (.cons hstep hpre) (Nat.succ_lt_succ hlt)
    calc t.reserve
        ≤ (stepState c s a).reserve - ws.length * gap := hTail
      _ ≤ s.reserve - (ws.length + 1) * gap := natLeSubOfDrop hFirst ws.length

/-- Reserve can rise by at most `as.length * c.regen` along any trace. -/
theorem traceReserveUpperBound (c : Cfg) :
    ∀ {s t : AwarenessState} {as : List AwarenessAct},
      Trace (awarenessProcess c) s as t →
      t.reserve ≤ s.reserve + as.length * c.regen := by
  intro s t as tr
  induction tr with
  | nil s =>
    change s.reserve ≤ s.reserve + 0 * c.regen
    rw [Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | cons hs rest ih =>
    rename_i s1 m t1 a ws
    have hsm := hs.2
    subst m
    have hOne : (stepState c s1 a).reserve ≤ s1.reserve + c.regen := Nat.sub_le _ _
    calc t1.reserve
        ≤ (stepState c s1 a).reserve + ws.length * c.regen := ih
      _ ≤ (s1.reserve + c.regen) + ws.length * c.regen := Nat.add_le_add_right hOne _
      _ = s1.reserve + (ws.length * c.regen + c.regen) := by
          rw [Nat.add_assoc, Nat.add_comm c.regen _]
      _ = s1.reserve + (ws.length + 1) * c.regen := by rw [Nat.succ_mul]

private theorem listLenAppend {α : Type} : ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLenAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

/-- Exact sufficient collapse horizon accounting for maximal regeneration `t₁ * c.regen` before
the overtaking time `t₁`. -/
def fullCollapseHorizon (c : Cfg) (s₀ : AwarenessState) : Nat :=
  let t₁ := overtakeHorizon c.growthNum c.growthDen s₀.cap c.capGain s₀.envDenom s₀.envScale
  let d := natMin c.lagDrain c.fallbackDrain - c.regen
  t₁ + ((s₀.reserve + t₁ * c.regen) / d + 1)

/-- Under exponential growth (`0 < growthDen < growthNum`), unaffordable lag and fallback drains
(`regen < lagDrain`, `regen < fallbackDrain`), and positive floor and initial environment scale,
every valid trace of length at least `fullCollapseHorizon c s₀` breaches `c.floor ≤ s.reserve`. -/
theorem allTracesBreachPastFullHorizon (c : Cfg) (s₀ : AwarenessState)
    (hdPos : 0 < c.growthDen) (hgrowth : c.growthDen < c.growthNum)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hfloor : 0 < c.floor) (henv0 : 0 < s₀.envScale) :
    ∀ as t, fullCollapseHorizon c s₀ ≤ as.length →
      Trace (awarenessProcess c) s₀ as t → t.reserve < c.floor := by
  intro as t hlen tr
  let t₁ := overtakeHorizon c.growthNum c.growthDen s₀.cap c.capGain s₀.envDenom s₀.envScale
  let d := natMin c.lagDrain c.fallbackDrain - c.regen
  have hMin : c.regen < natMin c.lagDrain c.fallbackDrain := leNatMin hLagDrain hFbDrain
  have hdStepPos : 0 < d := subPosOfLt hMin
  have hSplitLen : t₁ ≤ as.length := Nat.le_trans (Nat.le_add_right t₁ _) hlen
  obtain ⟨w₁, w₂, mid, hLen1, hSum, tr₁, tr₂⟩ := traceSplit t₁ hSplitLen tr
  have hLagAt : ∀ (pre : List AwarenessAct) (s' : AwarenessState),
      Trace (awarenessProcess c) mid pre s' → isLagging s' := by
    intro pre s' hpre
    have hfull : Trace (awarenessProcess c) s₀ (w₁ ++ pre) s' :=
      traceAppendIff.mpr ⟨mid, tr₁, hpre⟩
    have hbounds := traceEnvCapBounds c hfull
    have hGe : t₁ ≤ (w₁ ++ pre).length := by
      rw [listLenAppend, hLen1]
      exact Nat.le_add_right _ _
    have hOver := expOvertakesLinear c.growthNum c.growthDen s₀.cap c.capGain s₀.envDenom s₀.envScale
      hdPos hgrowth henv0 (w₁ ++ pre).length hGe
    unfold isLagging
    calc s'.cap * s'.envDenom
        ≤ (s₀.cap + (w₁ ++ pre).length * c.capGain) * (natPow c.growthDen (w₁ ++ pre).length * s₀.envDenom) := by
          rw [hbounds.2.1]
          exact Nat.mul_le_mul_right _ hbounds.2.2.1
      _ < natPow c.growthNum (w₁ ++ pre).length * s₀.envScale := hOver
      _ = s'.envScale := hbounds.1.symm
  have hMidLe : mid.reserve ≤ s₀.reserve + t₁ * c.regen := by
    rw [← hLen1]
    exact traceReserveUpperBound c tr₁
  have hDrop : t.reserve ≤ mid.reserve - w₂.length * d :=
    traceReserveBoundOfAlwaysLag c hLagDrain hFbDrain w₂ tr₂
      (fun s' pre hpre _ => hLagAt pre s' hpre)
  have hLen2 : (s₀.reserve + t₁ * c.regen) / d + 1 ≤ w₂.length := by
    have h1 : t₁ + ((s₀.reserve + t₁ * c.regen) / d + 1) ≤ as.length := hlen
    have h2 : as.length = t₁ + w₂.length := hSum.symm.trans (congrArg (· + w₂.length) hLen1)
    exact leOfAddLeAddLeft (h2 ▸ h1)
  have hBig : s₀.reserve + t₁ * c.regen < w₂.length * d :=
    Nat.lt_of_lt_of_le (natMulSubLt hdStepPos) (Nat.mul_le_mul_right d hLen2)
  have hZero : t.reserve = 0 := by
    have h1 : t.reserve ≤ 0 := by
      calc t.reserve
          ≤ mid.reserve - w₂.length * d := hDrop
        _ ≤ (s₀.reserve + t₁ * c.regen) - w₂.length * d := Nat.sub_le_sub_right hMidLe _
        _ = 0 := subEqZeroOfLe (Nat.le_of_lt hBig)
    exact Nat.eq_zero_of_le_zero h1
  rw [hZero]
  exact hfloor

/-- **Lag-feedback collapse wall:** exponential environmental growth with unaffordable lag and
fallback drains drives `s₀` outside `OneOperator.CanKeep` for every observation window (including
`window := id`). -/
theorem expGrowthWithFeedbackBreaksCanKeep {O : Type} (c : Cfg) (window : AwarenessState → O)
    (s₀ : AwarenessState)
    (hdPos : 0 < c.growthDen) (hgrowth : c.growthDen < c.growthNum)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hfloor : 0 < c.floor) (henv0 : 0 < s₀.envScale) :
    ¬ CanKeep (awarenessTriple c window) s₀ :=
  notCanKeepOfAllTracesBreach c window s₀ (fullCollapseHorizon c s₀)
    (fun as t hlen tr =>
      allTracesBreachPastFullHorizon c s₀ hdPos hgrowth hLagDrain hFbDrain hfloor henv0
        as t (Nat.le_of_eq hlen.symm) tr)

/-! ### Quantitative acceleration vs. single-field no-feedback (`lagDrain := 0`) -/

/-- Exact all-`.update` trace under `{ c with lagDrain := 0 }` when reserve covers the net update
deficit for `t` steps. -/
theorem noFeedbackUpdateRunSurvives (c : Cfg) (hUpdDrain : c.regen < c.updateCost) :
    ∀ (t : Nat) (s : AwarenessState),
      t * (c.updateCost - c.regen) ≤ s.reserve - c.floor →
      c.floor ≤ s.reserve →
      ∃ s', Trace (awarenessProcess { c with lagDrain := 0 }) s (List.replicate t .update) s' ∧
        c.floor ≤ s'.reserve ∧ s'.cap = s.cap + t * c.capGain := by
  intro t
  let c0 : Cfg := { c with lagDrain := 0 }
  let d0 := c.updateCost - c.regen
  induction t with
  | zero =>
    intro s _ hguard
    exact ⟨s, .nil s, hguard, by rw [Nat.zero_mul, Nat.add_zero]⟩
  | succ t ih =>
    intro s hbuf hguard
    have hDrainZero : lagShock c0 s = 0 := by
      unfold lagShock
      cases isLaggingB s <;> rfl
    have hActDrain : actionDrain c0 s .update = c.updateCost := by
      change c.updateCost + lagShock c0 s = c.updateCost
      rw [hDrainZero, Nat.add_zero]
    have hd0Le : d0 ≤ s.reserve - c.floor := by
      calc d0 = 1 * d0 := (Nat.one_mul d0).symm
        _ ≤ (t + 1) * d0 := Nat.mul_le_mul_right d0 (Nat.succ_pos t)
        _ ≤ s.reserve - c.floor := hbuf
    have hEn : actionEnabled c0 s .update := by
      change c.floor + c.updateCost ≤ s.reserve + c.regen
      have h1 : d0 + c.floor ≤ s.reserve := by
        have := Nat.add_le_add_right hd0Le c.floor
        rw [subAddCancel hguard] at this
        exact this
      have h2 : c.updateCost = d0 + c.regen := (subAddCancel (Nat.le_of_lt hUpdDrain)).symm
      rw [h2, ← Nat.add_assoc, Nat.add_comm c.floor d0]
      exact Nat.add_le_add_right h1 c.regen
    let m := stepState c0 s .update
    have hRes : m.reserve = s.reserve - d0 := by
      change (s.reserve + c.regen) - actionDrain c0 s .update = s.reserve - d0
      rw [hActDrain]
      exact natDropExact hUpdDrain
    have hMGuard : c.floor ≤ m.reserve := by
      rw [hRes]
      have h1 : d0 + c.floor ≤ s.reserve := by
        have := Nat.add_le_add_right hd0Le c.floor
        rw [subAddCancel hguard] at this
        exact this
      exact leSubOfAddLe h1
    have hMBuf : t * d0 ≤ m.reserve - c.floor := by
      rw [hRes]
      have hEq : (s.reserve - d0) - c.floor = (s.reserve - c.floor) - d0 := by
        rw [subSub, subSub, Nat.add_comm d0 c.floor]
      rw [hEq]
      have hSum : t * d0 + d0 ≤ s.reserve - c.floor := by
        rw [← Nat.succ_mul]
        exact hbuf
      exact leSubOfAddLeRev hSum
    have ⟨s', tr, hs'g, hs'c⟩ := ih m hMBuf hMGuard
    refine ⟨s', .cons ⟨hEn, rfl⟩ tr, hs'g, ?_⟩
    rw [hs'c]
    change (s.cap + c.capGain) + t * c.capGain = s.cap + (t + 1) * c.capGain
    rw [Nat.add_assoc, Nat.add_comm c.capGain _, Nat.succ_mul]

/-- **Quantitative feedback acceleration:** from a lagging state `s₀` where update cost exceeds
regeneration (`c.regen < c.updateCost`) while lag and fallback drains exceed `c.updateCost`, if
horizon `t` fits inside the no-feedback update buffer `t * (c.updateCost - c.regen) ≤ s₀.reserve - c.floor`
yet exceeds the coupled drain buffer `s₀.reserve - c.floor < t * (natMin c.lagDrain c.fallbackDrain - c.regen)`,
then:
1. under `{ c with lagDrain := 0 }`, `t` consecutive `.update` steps remain above `c.floor` and
   raise `cap` by `t * c.capGain`;
2. under `c`, every valid `t`-step trace (any action sequence) ends below `c.floor` whenever
   every intermediate state remains lagging (e.g., when `c.growthDen ≤ c.growthNum` and
   `s₀.cap * s₀.envDenom + t * c.capGain * s₀.envDenom < s₀.envScale` or `c.capGain = 0`). -/
theorem feedbackForcesEarlierBreachThanUpdateOnly (c : Cfg) (s₀ : AwarenessState) (t : Nat)
    (hUpdDrain : c.regen < c.updateCost)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hfloor : 0 < c.floor) (hguard : c.floor ≤ s₀.reserve)
    (hNoFbFits : t * (c.updateCost - c.regen) ≤ s₀.reserve - c.floor)
    (hFbBreaches : s₀.reserve - c.floor < t * (natMin c.lagDrain c.fallbackDrain - c.regen))
    (hStayLag : ∀ as s', as.length < t → Trace (awarenessProcess c) s₀ as s' → isLagging s') :
    (∃ s', Trace (awarenessProcess { c with lagDrain := 0 }) s₀ (List.replicate t .update) s' ∧
      c.floor ≤ s'.reserve ∧ s'.cap = s₀.cap + t * c.capGain) ∧
    (∀ as s', as.length = t → Trace (awarenessProcess c) s₀ as s' → s'.reserve < c.floor) := by
  refine ⟨noFeedbackUpdateRunSurvives c hUpdDrain t s₀ hNoFbFits hguard, ?_⟩
  intro as s' hlen tr
  have hDrop := traceReserveBoundOfAlwaysLag c hLagDrain hFbDrain as tr
    (fun mid pre hpre hlt => hStayLag pre mid (hlen ▸ hlt) hpre)
  rw [hlen] at hDrop
  exact Nat.lt_of_le_of_lt hDrop (natSubLtOfMulGt hfloor hFbBreaches)

/-- **Feedback squeezes out affordable updates:** when `c.updateCost ≤ c.regen`, the single-field
no-feedback configuration `{ c with lagDrain := 0 }` keeps any state above `c.floor` inside
`OneOperator.CanKeep` forever by taking `.update` at every step, whereas `c` (with
`0 < c.growthDen < c.growthNum`, `c.regen < c.lagDrain`, `c.regen < c.fallbackDrain`) drives the
same initial state outside `OneOperator.CanKeep` for every observation window. -/
theorem feedbackSqueezesOutUpdateAndCollapses {O : Type} (c : Cfg) (window : AwarenessState → O)
    (s₀ : AwarenessState)
    (hAfford : c.updateCost ≤ c.regen)
    (hdPos : 0 < c.growthDen) (hgrowth : c.growthDen < c.growthNum)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hfloor : 0 < c.floor) (henv0 : 0 < s₀.envScale) (hguard : c.floor ≤ s₀.reserve) :
    CanKeep (awarenessTriple { c with lagDrain := 0 } id) s₀ ∧
    ¬ CanKeep (awarenessTriple c window) s₀ := by
  let c0 : Cfg := { c with lagDrain := 0 }
  refine ⟨(canKeepIff (awarenessTriple c0 id) s₀).mpr
    ⟨fun s => c.floor ≤ s.reserve, hguard, fun r hr => ⟨.update, fun x e => ?_⟩⟩,
    expGrowthWithFeedbackBreaksCanKeep c window s₀ hdPos hgrowth hLagDrain hFbDrain hfloor henv0⟩
  cases e
  have hEn : actionEnabled c0 r .update := by
    change c.floor + c.updateCost ≤ r.reserve + c.regen
    exact Nat.add_le_add hr hAfford
  have hDrainZero : lagShock c0 r = 0 := by
    unfold lagShock
    cases isLaggingB r <;> rfl
  have hNext : c.floor ≤ (stepState c0 r .update).reserve := by
    change c.floor ≤ (r.reserve + c.regen) - (c.updateCost + lagShock c0 r)
    rw [hDrainZero, Nat.add_zero]
    exact leSubOfAddLeRev (Nat.add_le_add hr hAfford)
  exact ⟨hr, ⟨stepState c0 r .update, hEn, rfl⟩, fun t st => by
    have := st.2; subst t; exact hNext⟩

/-! ## 4. Irreversible collapse threshold / hysteresis -/

/-- **Irreversible depleted zone:** once a lagging state sits below the update-funding threshold
(`s.reserve + c.regen < c.floor + c.updateCost`) with `c.regen < c.lagDrain`,
`c.regen < c.fallbackDrain`, and `0 < c.floor`, even halting environmental growth
(`c.growthNum = c.growthDen`, `0 < c.growthDen`) leaves `.update` permanently disabled along every
trace, freezes `cap`, preserves `isLagging`, guarantees reserve never rises, forces breach within
`s.reserve / (natMin c.lagDrain c.fallbackDrain - c.regen) + 1` steps, and places `s` outside
`OneOperator.CanKeep` for every observation window. -/
theorem belowRecoveryThresholdIrreversible {O : Type} (c : Cfg) (window : AwarenessState → O)
    (s : AwarenessState)
    (hdPos : 0 < c.growthDen) (hStopped : c.growthNum = c.growthDen)
    (hlag : isLagging s)
    (hDepleted : s.reserve + c.regen < c.floor + c.updateCost)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hfloor : 0 < c.floor) :
    (∀ as t, Trace (awarenessProcess c) s as t →
      t.reserve ≤ s.reserve ∧
      t.reserve + c.regen < c.floor + c.updateCost ∧
      ¬ actionEnabled c t .update ∧
      t.cap = s.cap ∧
      isLagging t) ∧
    (∀ as t, s.reserve / (natMin c.lagDrain c.fallbackDrain - c.regen) + 1 ≤ as.length →
      Trace (awarenessProcess c) s as t → t.reserve < c.floor) ∧
    ¬ CanKeep (awarenessTriple c window) s := by
  have hMin : c.regen < natMin c.lagDrain c.fallbackDrain := leNatMin hLagDrain hFbDrain
  have hdStepPos : 0 < natMin c.lagDrain c.fallbackDrain - c.regen := subPosOfLt hMin
  have hInvGen : ∀ (s0 : AwarenessState) (as : List AwarenessAct) (t : AwarenessState),
      isLagging s0 → s0.reserve + c.regen < c.floor + c.updateCost →
      Trace (awarenessProcess c) s0 as t →
      t.reserve ≤ s0.reserve ∧
      t.reserve + c.regen < c.floor + c.updateCost ∧
      ¬ actionEnabled c t .update ∧
      t.cap = s0.cap ∧
      isLagging t := by
    intro s0 as
    induction as generalizing s0 with
    | nil =>
      intro t hL hD tr
      cases traceNilIff.mp tr
      exact ⟨Nat.le_refl _, hD, Nat.not_le_of_gt hD, rfl, hL⟩
    | cons a ws ih =>
      intro t hL hD tr
      have ⟨m, hstep, rest⟩ := traceConsIff.mp tr
      have hNotUpd : a ≠ .update := fun hEq => by
        subst hEq
        exact absurd hstep.1 (Nat.not_le_of_gt hD)
      have hFlat : nextCap c s0 a = s0.cap := by
        cases a with
        | update => exact absurd rfl hNotUpd
        | hold => rfl
        | fallback => rfl
      have hsm := hstep.2
      subst m
      have hL1 : isLagging (stepState c s0 a) :=
        lagPreservedFlatCap c a hdPos (Nat.le_of_eq hStopped.symm) hL hFlat
      have hDrop1 : (stepState c s0 a).reserve ≤ s0.reserve :=
        Nat.le_trans (lagStepReserveDrop c hL hMin a) (Nat.sub_le _ _)
      have hD1 : (stepState c s0 a).reserve + c.regen < c.floor + c.updateCost :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hDrop1 c.regen) hD
      have ⟨hr, hd, hnu, hc, hl⟩ := ih (stepState c s0 a) t hL1 hD1 rest
      exact ⟨Nat.le_trans hr hDrop1, hd, hnu, hc.trans hFlat, hl⟩
  have hInv' : ∀ as t, Trace (awarenessProcess c) s as t →
      t.reserve ≤ s.reserve ∧
      t.reserve + c.regen < c.floor + c.updateCost ∧
      ¬ actionEnabled c t .update ∧
      t.cap = s.cap ∧
      isLagging t := fun as t tr => hInvGen s as t hlag hDepleted tr
  have hBreach : ∀ as t,
      s.reserve / (natMin c.lagDrain c.fallbackDrain - c.regen) + 1 ≤ as.length →
      Trace (awarenessProcess c) s as t → t.reserve < c.floor := by
    intro as t hlen tr
    have hDrop := traceReserveBoundOfAlwaysLag c hLagDrain hFbDrain as tr
      (fun s' pre hpre _ => (hInv' pre s' hpre).2.2.2.2)
    have hBig : s.reserve < as.length * (natMin c.lagDrain c.fallbackDrain - c.regen) :=
      Nat.lt_of_lt_of_le (natMulSubLt hdStepPos) (Nat.mul_le_mul_right _ hlen)
    have hZero : t.reserve = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans hDrop (by
        rw [subEqZeroOfLe (Nat.le_of_lt hBig)]
        exact Nat.le_refl 0))
    rw [hZero]
    exact hfloor
  exact ⟨hInv', hBreach,
    notCanKeepOfAllTracesBreach c window s
      (s.reserve / (natMin c.lagDrain c.fallbackDrain - c.regen) + 1)
      (fun as t hlen tr => hBreach as t (Nat.le_of_eq hlen.symm) tr)⟩

/-- Even when `c.updateCost ≤ c.regen`, a lagging state whose buffer cannot absorb one lagging
update (`s.reserve + c.regen < c.floor + c.updateCost + c.lagDrain`) is immediately outside
`OneOperator.CanKeep` even if environmental growth stops (`c.growthNum = c.growthDen`). -/
theorem catchUpImpossibleWhenBufferSmall {O : Type} (c : Cfg) (window : AwarenessState → O)
    (s : AwarenessState)
    (hdPos : 0 < c.growthDen) (hStopped : c.growthNum = c.growthDen)
    (hlag : isLagging s)
    (hSmall : s.reserve + c.regen < c.floor + c.updateCost + c.lagDrain)
    (hLagDrain : c.regen < c.lagDrain) (hFbDrain : c.regen < c.fallbackDrain)
    (hfloor : 0 < c.floor) :
    ¬ CanKeep (awarenessTriple c window) s := by
  have hMin : c.regen < natMin c.lagDrain c.fallbackDrain := leNatMin hLagDrain hFbDrain
  have hdPosStep : 0 < natMin c.lagDrain c.fallbackDrain - c.regen := subPosOfLt hMin
  have hNoKeep : ∀ (n : Nat) (s0 : AwarenessState),
      isLagging s0 → s0.reserve + c.regen < c.floor + c.updateCost + c.lagDrain →
      s0.reserve < n * (natMin c.lagDrain c.fallbackDrain - c.regen) →
      ¬ CanKeep (awarenessTriple c window) s0 := by
    intro n
    induction n with
    | zero =>
      intro s0 _ _ hlt _
      rw [Nat.zero_mul] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro s0 hL hS hlt hKeep
      have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (awarenessTriple c window)) s0).mp hKeep
      have ⟨_, en, next⟩ := ok s0 rfl
      have ⟨m, hstep⟩ := en
      have hsm := hstep.2
      subst m
      have hKeepM := next (stepState c s0 a) hstep
      have ⟨_, okM⟩ := (gfpFixed (chooseOpMono (awarenessTriple c window)) _).mp hKeepM
      have hGuardM : c.floor ≤ (stepState c s0 a).reserve := (okM _ rfl).1
      cases a with
      | update =>
        have hBad : (stepState c s0 .update).reserve < c.floor := by
          change (s0.reserve + c.regen) - (c.updateCost + lagShock c s0) < c.floor
          rw [lagShockOfLagging c hL]
          exact Nat.lt_of_not_ge (fun hge =>
            have : c.floor + (c.updateCost + c.lagDrain) ≤ s0.reserve + c.regen :=
              (positiveFloor hfloor).mp hge
            Nat.not_lt_of_ge (by rw [← Nat.add_assoc] at this; exact this) hS)
        exact absurd hBad (Nat.not_lt_of_ge hGuardM)
      | hold =>
        have hL1 := lagPreservedFlatCap c .hold hdPos (Nat.le_of_eq hStopped.symm) hL rfl
        have hDrop1 := lagStepReserveDrop c hL hMin .hold
        have hS1 := Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.le_trans hDrop1 (Nat.sub_le _ _)) _) hS
        have hLt1 : (stepState c s0 .hold).reserve < n * (natMin c.lagDrain c.fallbackDrain - c.regen) := by
          let d := natMin c.lagDrain c.fallbackDrain - c.regen
          have h1 : s0.reserve < d + n * d := by
            rw [Nat.succ_mul, Nat.add_comm (n * d) d] at hlt
            exact hlt
          exact Nat.lt_of_le_of_lt hDrop1 (by
            cases Nat.lt_or_ge s0.reserve d with
            | inl hsd =>
              rw [subEqZeroOfLe (Nat.le_of_lt hsd)]
              cases n with
              | zero =>
                -- if n = 0 then s0.reserve < d implies next reserve is 0 < c.floor!
                exact absurd hGuardM (by
                  change ¬ c.floor ≤ (stepState c s0 .hold).reserve
                  have hz : (stepState c s0 .hold).reserve = 0 :=
                    Nat.eq_zero_of_le_zero (by rw [subEqZeroOfLe (Nat.le_of_lt hsd)] at hDrop1; exact hDrop1)
                  rw [hz]
                  exact Nat.not_le_of_gt hfloor)
              | succ n' => exact Nat.mul_pos (Nat.succ_pos n') hdPosStep
            | inr hge =>
              have := subAddCancel hge
              exact Nat.lt_of_add_lt_add_right (this.symm ▸ (Nat.add_comm d (n * d) ▸ h1)))
        exact ih (stepState c s0 .hold) hL1 hS1 hLt1 hKeepM
      | fallback =>
        have hL1 := lagPreservedFlatCap c .fallback hdPos (Nat.le_of_eq hStopped.symm) hL rfl
        have hDrop1 := lagStepReserveDrop c hL hMin .fallback
        have hS1 := Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.le_trans hDrop1 (Nat.sub_le _ _)) _) hS
        have hLt1 : (stepState c s0 .fallback).reserve < n * (natMin c.lagDrain c.fallbackDrain - c.regen) := by
          let d := natMin c.lagDrain c.fallbackDrain - c.regen
          have h1 : s0.reserve < d + n * d := by
            rw [Nat.succ_mul, Nat.add_comm (n * d) d] at hlt
            exact hlt
          exact Nat.lt_of_le_of_lt hDrop1 (by
            cases Nat.lt_or_ge s0.reserve d with
            | inl hsd =>
              rw [subEqZeroOfLe (Nat.le_of_lt hsd)]
              cases n with
              | zero =>
                exact absurd hGuardM (by
                  change ¬ c.floor ≤ (stepState c s0 .fallback).reserve
                  have hz : (stepState c s0 .fallback).reserve = 0 :=
                    Nat.eq_zero_of_le_zero (by rw [subEqZeroOfLe (Nat.le_of_lt hsd)] at hDrop1; exact hDrop1)
                  rw [hz]
                  exact Nat.not_le_of_gt hfloor)
              | succ n' => exact Nat.mul_pos (Nat.succ_pos n') hdPosStep
            | inr hge =>
              have := subAddCancel hge
              exact Nat.lt_of_add_lt_add_right (this.symm ▸ (Nat.add_comm d (n * d) ▸ h1)))
        exact ih (stepState c s0 .fallback) hL1 hS1 hLt1 hKeepM
  exact hNoKeep (s.reserve / (natMin c.lagDrain c.fallbackDrain - c.regen) + 1)
    s hlag hSmall (natMulSubLt hdPosStep)

/-! ## 5. Single-field escape hatch contrasts on the same `awarenessProcess` -/

/-- Base collapsing configuration: exponential growth (`2/1`), updates affordable when not lagging
(`updateCost = 2 = regen`), unaffordable lag and fallback drains (`3 > 2`). -/
def baseCollapseCfg : Cfg where
  growthNum     := 2
  growthDen     := 1
  capGain       := 1
  updateCost    := 2
  regen         := 2
  lagDrain      := 3
  fallbackDrain := 3
  floor         := 5

/-- Shared initial state (not yet lagging, sitting at reserve floor `5`). -/
def baseInitState : AwarenessState where
  envScale := 1
  envDenom := 1
  cap      := 1
  reserve  := 5

/-- `baseCollapseCfg` breaks `OneOperator.CanKeep` at `baseInitState` for every observation window. -/
theorem baseCollapseNotCanKeep {O : Type} (window : AwarenessState → O) :
    ¬ CanKeep (awarenessTriple baseCollapseCfg window) baseInitState :=
  expGrowthWithFeedbackBreaksCanKeep baseCollapseCfg window baseInitState
    (Nat.succ_pos 0) (Nat.lt_succ_self 1) (Nat.lt_succ_self 2) (Nat.lt_succ_self 2)
    (Nat.succ_pos 4) (Nat.succ_pos 0)

/-- Single-field flip A (brake): only `growthNum` changes from `2` to `1`. -/
def brakeCfg : Cfg := { baseCollapseCfg with growthNum := 1 }

/-- 2-bit observation window reading only whether reserve meets floor and whether capacity lags. -/
def floorAndLagWindow (c : Cfg) (s : AwarenessState) : Bool × Bool :=
  (Nat.ble c.floor s.reserve, isLaggingB s)

/-- **Single-field flip A — brake restores `CanKeep`:** flipping only `growthNum` from `2` to `1`
keeps `baseInitState` inside `OneOperator.CanKeep` forever even under the 2-bit `floorAndLagWindow`
(and hence under `id`). -/
theorem singleFieldBrakeRestoresCanKeep :
    CanKeep (awarenessTriple brakeCfg (floorAndLagWindow brakeCfg)) baseInitState ∧
    CanKeep (awarenessTriple brakeCfg id) baseInitState := by
  have hWin : CanKeep (awarenessTriple brakeCfg (floorAndLagWindow brakeCfg)) baseInitState := by
    refine (canKeepIff _ _).mpr
      ⟨fun s => brakeCfg.floor ≤ s.reserve ∧ ¬ isLagging s,
       ⟨Nat.le_refl 5, Nat.not_lt_of_ge (Nat.le_refl 1)⟩,
       fun r ⟨hrG, hrNL⟩ => ⟨.update, fun x e => ?_⟩⟩
    have hxG : brakeCfg.floor ≤ x.reserve :=
      (natBleTrueIff brakeCfg.floor x.reserve).mp
        (((Prod.mk.inj e).1).symm.trans ((natBleTrueIff brakeCfg.floor r.reserve).mpr hrG))
    have hxNL : ¬ isLagging x :=
      (isLaggingBFalseIff x).mp
        (((Prod.mk.inj e).2).symm.trans ((isLaggingBFalseIff r).mpr hrNL))
    have hEn : actionEnabled brakeCfg x .update := by
      change 5 + 2 ≤ x.reserve + 2
      exact Nat.add_le_add_right hxG 2
    refine ⟨hxG, ⟨stepState brakeCfg x .update, hEn, rfl⟩, fun t st => ?_⟩
    have hst := st.2
    subst t
    have hLag0 : lagShock brakeCfg x = 0 := lagShockOfNotLagging brakeCfg hxNL
    constructor
    · change 5 ≤ (x.reserve + 2) - (2 + lagShock brakeCfg x)
      rw [hLag0, Nat.add_zero, addSubCancel]
      exact hxG
    · unfold isLagging stepState
      change ¬ (x.cap + 1) * (1 * x.envDenom) < 1 * x.envScale
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.ge_of_not_lt hxNL)
        (Nat.mul_le_mul_right x.envDenom (Nat.le_add_right x.cap 1)))
  have hId : CanKeep (awarenessTriple brakeCfg id) baseInitState := by
    refine (canKeepIff _ _).mpr
      ⟨fun s => brakeCfg.floor ≤ s.reserve ∧ ¬ isLagging s,
       ⟨Nat.le_refl 5, Nat.not_lt_of_ge (Nat.le_refl 1)⟩,
       fun r ⟨hrG, hrNL⟩ => ⟨.update, fun x e => ?_⟩⟩
    cases e
    have hEn : actionEnabled brakeCfg r .update := Nat.add_le_add_right hrG 2
    refine ⟨hrG, ⟨stepState brakeCfg r .update, hEn, rfl⟩, fun t st => ?_⟩
    have hst := st.2
    subst t
    have hLag0 : lagShock brakeCfg r = 0 := lagShockOfNotLagging brakeCfg hrNL
    constructor
    · change 5 ≤ (r.reserve + 2) - (2 + lagShock brakeCfg r)
      rw [hLag0, Nat.add_zero, addSubCancel]
      exact hrG
    · unfold isLagging stepState
      change ¬ (r.cap + 1) * (1 * r.envDenom) < 1 * r.envScale
      rw [Nat.one_mul, Nat.one_mul]
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.ge_of_not_lt hrNL)
        (Nat.mul_le_mul_right r.envDenom (Nat.le_add_right r.cap 1)))
  exact ⟨hWin, hId⟩

/-- Concrete 2-step `.update` witness on `awarenessProcess brakeCfg`: three pairwise distinct
states `s₀ → s₁ → s₂` all remaining in `OneOperator.CanKeep`. -/
theorem brakeTwoStepUpdateWitness :
    let s0 := baseInitState
    let s1 : AwarenessState := ⟨1, 1, 2, 5⟩
    let s2 : AwarenessState := ⟨1, 1, 3, 5⟩
    s0 ≠ s1 ∧ s1 ≠ s2 ∧ s0 ≠ s2 ∧
    Trace (awarenessProcess brakeCfg) s0 [.update, .update] s2 ∧
    CanKeep (awarenessTriple brakeCfg id) s0 ∧
    CanKeep (awarenessTriple brakeCfg id) s1 ∧
    CanKeep (awarenessTriple brakeCfg id) s2 := by
  let s0 := baseInitState
  let s1 : AwarenessState := ⟨1, 1, 2, 5⟩
  let s2 : AwarenessState := ⟨1, 1, 3, 5⟩
  have h01 : s0 ≠ s1 := fun h =>
    Nat.lt_irrefl 1 (Eq.subst (motive := fun k => 1 < k) (congrArg AwarenessState.cap h).symm
      (Nat.lt_succ_self 1))
  have h12 : s1 ≠ s2 := fun h =>
    Nat.lt_irrefl 2 (Eq.subst (motive := fun k => 2 < k) (congrArg AwarenessState.cap h).symm
      (Nat.lt_succ_self 2))
  have h02 : s0 ≠ s2 := fun h =>
    Nat.lt_irrefl 1 (Eq.subst (motive := fun k => 1 < k) (congrArg AwarenessState.cap h).symm
      (Nat.lt_succ_of_le (Nat.le_succ 1)))
  have hSt0 : (awarenessProcess brakeCfg).step s0 .update s1 := ⟨Nat.le_refl 7, rfl⟩
  have hSt1 : (awarenessProcess brakeCfg).step s1 .update s2 := ⟨Nat.le_refl 7, rfl⟩
  have hKeepAll : ∀ s : AwarenessState, brakeCfg.floor ≤ s.reserve → ¬ isLagging s →
      CanKeep (awarenessTriple brakeCfg id) s := fun s hG hNL =>
    (canKeepIff _ _).mpr
      ⟨fun r => brakeCfg.floor ≤ r.reserve ∧ ¬ isLagging r, ⟨hG, hNL⟩,
       fun r ⟨hrG, hrNL⟩ => ⟨.update, fun x e => by
         cases e
         refine ⟨hrG, ⟨stepState brakeCfg r .update, Nat.add_le_add_right hrG 2, rfl⟩,
           fun t st => ?_⟩
         have hst := st.2; subst t
         have hLag0 := lagShockOfNotLagging brakeCfg hrNL
         constructor
         · change 5 ≤ (r.reserve + 2) - (2 + lagShock brakeCfg r)
           rw [hLag0, Nat.add_zero, addSubCancel]
           exact hrG
         · unfold isLagging stepState
           change ¬ (r.cap + 1) * (1 * r.envDenom) < 1 * r.envScale
           rw [Nat.one_mul, Nat.one_mul]
           exact Nat.not_lt_of_ge (Nat.le_trans (Nat.ge_of_not_lt hrNL)
             (Nat.mul_le_mul_right r.envDenom (Nat.le_add_right r.cap 1)))⟩⟩
  exact ⟨h01, h12, h02, .cons hSt0 (.cons hSt1 (.nil s2)),
    hKeepAll s0 (Nat.le_refl 5) (Nat.not_lt_of_ge (Nat.le_refl 1)),
    hKeepAll s1 (Nat.le_refl 5) (Nat.not_lt_of_ge (Nat.le_succ 1)),
    hKeepAll s2 (Nat.le_refl 5) (Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_succ 1)))⟩

/-- Single-field flip B (affordable coarse fallback): exponential growth `growthNum = 2` is kept
unchanged, and only `fallbackDrain` changes from `3` to `2`. -/
def fallbackCfg : Cfg := { baseCollapseCfg with fallbackDrain := 2 }

/-- 1-bit observation window reading only whether reserve meets `c.floor`. -/
def floorOnlyWindow (c : Cfg) (s : AwarenessState) : Bool :=
  Nat.ble c.floor s.reserve

/-- **Single-field flip B — affordable coarse fallback restores `CanKeep` (dumb-baseline dual):**
keeping exponential growth `growthNum = 2` and flipping only `fallbackDrain` from `3` to `2`
preserves `CanKeep` forever via the constant `.fallback` policy even under the 1-bit
`floorOnlyWindow` (and hence under `id`). -/
theorem singleFieldFallbackRestoresCanKeep :
    CanKeep (awarenessTriple fallbackCfg (floorOnlyWindow fallbackCfg)) baseInitState ∧
    CanKeep (awarenessTriple fallbackCfg id) baseInitState := by
  have hWin : CanKeep (awarenessTriple fallbackCfg (floorOnlyWindow fallbackCfg)) baseInitState := by
    refine (canKeepIff _ _).mpr
      ⟨fun s => fallbackCfg.floor ≤ s.reserve, Nat.le_refl 5,
       fun r hr => ⟨.fallback, fun x e => ?_⟩⟩
    have hx : fallbackCfg.floor ≤ x.reserve :=
      (natBleTrueIff fallbackCfg.floor x.reserve).mp
        (e.symm.trans ((natBleTrueIff fallbackCfg.floor r.reserve).mpr hr))
    refine ⟨hx, ⟨stepState fallbackCfg x .fallback, trivial, rfl⟩, fun t st => ?_⟩
    have hst := st.2; subst t
    change 5 ≤ (x.reserve + 2) - 2
    rw [addSubCancel]
    exact hx
  have hId : CanKeep (awarenessTriple fallbackCfg id) baseInitState := by
    refine (canKeepIff _ _).mpr
      ⟨fun s => fallbackCfg.floor ≤ s.reserve, Nat.le_refl 5,
       fun r hr => ⟨.fallback, fun x e => ?_⟩⟩
    cases e
    refine ⟨hr, ⟨stepState fallbackCfg r .fallback, trivial, rfl⟩, fun t st => ?_⟩
    have hst := st.2; subst t
    change 5 ≤ (r.reserve + 2) - 2
    rw [addSubCancel]
    exact hr
  exact ⟨hWin, hId⟩

/-- Concrete 2-step `.fallback` witness on `awarenessProcess fallbackCfg`: three pairwise distinct
states `s₀ → s₁ → s₂` (with `envScale` doubling `1 → 2 → 4`) all staying in `CanKeep`. -/
theorem fallbackTwoStepWitness :
    let s0 := baseInitState
    let s1 : AwarenessState := ⟨2, 1, 1, 5⟩
    let s2 : AwarenessState := ⟨4, 1, 1, 5⟩
    s0 ≠ s1 ∧ s1 ≠ s2 ∧ s0 ≠ s2 ∧
    Trace (awarenessProcess fallbackCfg) s0 [.fallback, .fallback] s2 ∧
    CanKeep (awarenessTriple fallbackCfg id) s0 ∧
    CanKeep (awarenessTriple fallbackCfg id) s1 ∧
    CanKeep (awarenessTriple fallbackCfg id) s2 := by
  let s0 := baseInitState
  let s1 : AwarenessState := ⟨2, 1, 1, 5⟩
  let s2 : AwarenessState := ⟨4, 1, 1, 5⟩
  have h01 : s0 ≠ s1 := fun h =>
    Nat.lt_irrefl 1 (Eq.subst (motive := fun k => 1 < k) (congrArg AwarenessState.envScale h).symm
      (Nat.lt_succ_self 1))
  have h12 : s1 ≠ s2 := fun h =>
    Nat.lt_irrefl 2 (Eq.subst (motive := fun k => 2 < k) (congrArg AwarenessState.envScale h).symm
      (Nat.lt_succ_of_le (Nat.le_succ 2)))
  have h02 : s0 ≠ s2 := fun h =>
    Nat.lt_irrefl 1 (Eq.subst (motive := fun k => 1 < k) (congrArg AwarenessState.envScale h).symm
      (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 1))))
  have hSt0 : (awarenessProcess fallbackCfg).step s0 .fallback s1 := ⟨trivial, rfl⟩
  have hSt1 : (awarenessProcess fallbackCfg).step s1 .fallback s2 := ⟨trivial, rfl⟩
  have hKeepAll : ∀ s : AwarenessState, fallbackCfg.floor ≤ s.reserve →
      CanKeep (awarenessTriple fallbackCfg id) s := fun s hG =>
    (canKeepIff _ _).mpr
      ⟨fun r => fallbackCfg.floor ≤ r.reserve, hG,
       fun r hr => ⟨.fallback, fun x e => by
         cases e
         refine ⟨hr, ⟨stepState fallbackCfg r .fallback, trivial, rfl⟩, fun t st => ?_⟩
         have hst := st.2; subst t
         change 5 ≤ (r.reserve + 2) - 2
         rw [addSubCancel]
         exact hr⟩⟩
  exact ⟨h01, h12, h02, .cons hSt0 (.cons hSt1 (.nil s2)),
    hKeepAll s0 (Nat.le_refl 5), hKeepAll s1 (Nat.le_refl 5), hKeepAll s2 (Nat.le_refl 5)⟩

/-- Concrete hysteresis witness: stopped environment (`growthNum = growthDen = 1`) at a lagging
non-breached state (`reserve = 5 ≥ 5 = floor`) in the depleted zone (`5 + 2 < 5 + 3`). -/
def hysteresisCfg : Cfg := { baseCollapseCfg with growthNum := 1, updateCost := 3 }

def hysteresisState : AwarenessState where
  envScale := 2
  envDenom := 1
  cap      := 1
  reserve  := 5

theorem hysteresisDepletedWitness {O : Type} (window : AwarenessState → O) :
    hysteresisCfg.floor ≤ hysteresisState.reserve ∧
    hysteresisCfg.growthNum = hysteresisCfg.growthDen ∧
    ¬ actionEnabled hysteresisCfg hysteresisState .update ∧
    ¬ CanKeep (awarenessTriple hysteresisCfg window) hysteresisState := by
  have h := belowRecoveryThresholdIrreversible hysteresisCfg window hysteresisState
    (Nat.succ_pos 0) rfl (Nat.lt_succ_self 1) (Nat.lt_succ_self 7)
    (Nat.lt_succ_self 2) (Nat.lt_succ_self 2) (Nat.succ_pos 4)
  exact ⟨Nat.le_refl 5, rfl, Nat.not_le_of_gt (Nat.lt_succ_self 7), h.2.2⟩

/-- Concrete small-buffer witness on `brakeCfg` (even with `updateCost = regen = 2` and stopped
growth `growthNum = 1`): once lagging at `reserve = 5 = floor`, catching up breaches immediately
and `CanKeep` is lost. -/
theorem baseStoppedLagIrreversibleWitness {O : Type} (window : AwarenessState → O) :
    brakeCfg.floor ≤ hysteresisState.reserve ∧
    brakeCfg.growthNum = brakeCfg.growthDen ∧
    ¬ CanKeep (awarenessTriple brakeCfg window) hysteresisState :=
  ⟨Nat.le_refl 5, rfl,
   catchUpImpossibleWhenBufferSmall brakeCfg window hysteresisState
     (Nat.succ_pos 0) rfl (Nat.lt_succ_self 1)
     (show 5 + 2 < 5 + 2 + 3 from Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 7)))
     (Nat.lt_succ_self 2) (Nat.lt_succ_self 2) (Nat.succ_pos 4)⟩

/-! ## 6. Finite-log and parameter-independence boundaries -/

/-- Run of `fallbackCfg` from `baseInitState` playing `.fallback` forever. -/
def alwaysFallbackState (n : Nat) : AwarenessState where
  envScale := natPow 2 n
  envDenom := 1
  cap      := 1
  reserve  := 5

def alwaysFallbackRun : Run (awarenessProcess fallbackCfg) where
  state := alwaysFallbackState
  act   := fun _ => .fallback
  step  := fun _ => ⟨trivial, rfl⟩

/-- State trajectory matching `alwaysFallbackState` through step `T`, then dropping by 1 per step. -/
def switchToHoldState (T n : Nat) : AwarenessState :=
  if n ≤ T then alwaysFallbackState n
  else
    { envScale := natPow 2 n
      envDenom := 1
      cap      := 1
      reserve  := 5 - (n - T) }

def switchToHoldAct (T n : Nat) : AwarenessAct :=
  if n < T then .fallback else .hold

/-- Admitted trajectory class: state sequences of runs of `awarenessProcess fallbackCfg` starting
at `baseInitState`. -/
def admittedFallback (x : Nat → AwarenessState) : Prop :=
  ∃ r : Run (awarenessProcess fallbackCfg), r.state = x ∧ r.state 0 = baseInitState

/-- Survival property on state trajectories. -/
def alwaysAboveFloor (c : Cfg) (x : Nat → AwarenessState) : Prop :=
  ∀ n, c.floor ≤ (x n).reserve

/-- **Finite-log boundary (`验 ⊭`):** starting at step `T ≥ 1` (so `envScale = 2^T ≥ 2 > 1 = cap`),
`alwaysFallbackRun` and the late-`.hold` switch run agreeing with it on `0..T` share the exact
`streamPrefix T`, while the former survives forever and the latter breaches `c.floor`. Hence a
`FiniteLog.PrefixSplit` holds at every horizon `T ≥ 1`, blinding every `SoundAlarm` and refuting
every `ExactPrefixCert`. -/
theorem awarenessPrefixSplitWall (T : Nat) (hT : 1 ≤ T) :
    PrefixSplit streamPrefix admittedFallback (alwaysAboveFloor fallbackCfg) T ∧
    (∀ alarm : List AwarenessState → Bool,
      SoundAlarm streamPrefix admittedFallback (alwaysAboveFloor fallbackCfg) T alarm →
      ∃ b, admittedFallback b ∧ ¬ alwaysAboveFloor fallbackCfg b ∧
        alarm (streamPrefix T b) = false) ∧
    ¬ ExactPrefixCert streamPrefix admittedFallback (alwaysAboveFloor fallbackCfg) T := by
  have hPowGeTwo : ∀ n : Nat, 1 ≤ n → 2 ≤ natPow 2 n := by
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero 0)
    | succ m =>
      have : 1 ≤ natPow 2 m := natPowPos (Nat.succ_pos 1) m
      calc 2 = 2 * 1 := (Nat.mul_one 2).symm
        _ ≤ 2 * natPow 2 m := Nat.mul_le_mul_left 2 this
  let holdRun : Run (awarenessProcess fallbackCfg) :=
    { state := switchToHoldState T
      act   := switchToHoldAct T
      step  := fun n => by
        unfold switchToHoldAct
        cases Nat.lt_or_ge n T with
        | inl hlt =>
          rw [itePos' hlt]
          refine ⟨trivial, ?_⟩
          unfold switchToHoldState
          rw [itePos' (Nat.succ_le_of_lt hlt), itePos' (Nat.le_of_lt hlt)]
          rfl
        | inr hge =>
          rw [iteNeg' (Nat.not_lt_of_ge hge)]
          refine ⟨trivial, ?_⟩
          have hn1 : 1 ≤ n := Nat.le_trans hT hge
          have h2 : 2 ≤ natPow 2 n := hPowGeTwo n hn1
          have hNextNotLe : ¬ (n + 1 ≤ T) := Nat.not_le_of_gt (Nat.succ_le_succ hge)
          cases Nat.eq_or_lt_of_le hge with
          | inl hEq =>
            subst hEq
            unfold switchToHoldState
            rw [iteNeg' hNextNotLe, itePos' (Nat.le_refl T)]
            have hLag : isLagging (alwaysFallbackState T) := by
              unfold isLagging alwaysFallbackState
              change 1 * 1 < natPow 2 T
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2
            have hShock := lagShockOfLagging fallbackCfg hLag
            unfold stepState
            change AwarenessState.mk (natPow 2 (T + 1)) 1 1 (5 - (T + 1 - T)) =
              AwarenessState.mk (2 * natPow 2 T) (1 * 1) 1
                ((5 + 2) - lagShock fallbackCfg (alwaysFallbackState T))
            rw [hShock, addSubCancelLeft T 1]
            rfl
          | inr hgt =>
            unfold switchToHoldState
            rw [iteNeg' hNextNotLe, iteNeg' (Nat.not_le_of_gt hgt)]
            have hLag : isLagging (AwarenessState.mk (natPow 2 n) 1 1 (5 - (n - T))) := by
              unfold isLagging
              change 1 * 1 < natPow 2 n
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2
            have hShock := lagShockOfLagging fallbackCfg hLag
            unfold stepState
            change AwarenessState.mk (natPow 2 (n + 1)) 1 1 (5 - (n + 1 - T)) =
              AwarenessState.mk (2 * natPow 2 n) (1 * 1) 1
                (((5 - (n - T)) + 2) - lagShock fallbackCfg (AwarenessState.mk (natPow 2 n) 1 1 (5 - (n - T))))
            rw [hShock]
            have hRes : ((5 - (n - T)) + 2) - fallbackCfg.lagDrain = 5 - (n + 1 - T) := by
              change ((5 - (n - T)) + 2) - 3 = 5 - (n + 1 - T)
              rw [natDropExact (Nat.lt_succ_self 2), subSub]
              have hSuccSub : ∀ a b : Nat, b ≤ a → a + 1 - b = (a - b) + 1 := by
                intro a b hba
                have h1 : (a - b) + b = a := subAddCancel hba
                have h2 : (a - b + 1) + b = a + 1 := by
                  rw [Nat.add_right_comm, h1]
                have h3 : a + 1 - b = (a - b + 1) + b - b := congrArg (· - b) h2.symm
                exact h3.trans (addSubCancel (a - b + 1) b)
              have hSubEq : n - T + (3 - 2) = n + 1 - T :=
                (hSuccSub n T (Nat.le_of_lt hgt)).symm
              rw [hSubEq]
            rw [hRes]
            rfl }
  have hGoodAdm : admittedFallback alwaysFallbackRun.state := ⟨alwaysFallbackRun, rfl, rfl⟩
  have hBadAdm : admittedFallback holdRun.state :=
    ⟨holdRun, rfl, by
      change switchToHoldState T 0 = baseInitState
      unfold switchToHoldState
      rw [itePos' (Nat.zero_le T)]
      rfl⟩
  have hAgree : streamPrefix T alwaysFallbackRun.state = streamPrefix T holdRun.state :=
    streamPrefixEqOfAgree fun n hn => by
      change alwaysFallbackState n = switchToHoldState T n
      unfold switchToHoldState
      rw [itePos' hn]
  have hGoodSafe : alwaysAboveFloor fallbackCfg alwaysFallbackRun.state :=
    fun _ => Nat.le_refl 5
  have hBadUnsafe : ¬ alwaysAboveFloor fallbackCfg holdRun.state := by
    intro hSafe
    have hAt := hSafe (T + 1)
    change 5 ≤ (switchToHoldState T (T + 1)).reserve at hAt
    unfold switchToHoldState at hAt
    rw [iteNeg' (Nat.not_succ_le_self T)] at hAt
    change 5 ≤ 5 - (T + 1 - T) at hAt
    rw [addSubCancelLeft T 1] at hAt
    exact absurd hAt (Nat.not_le_of_gt (Nat.lt_succ_self 4))
  have hSplit : PrefixSplit streamPrefix admittedFallback (alwaysAboveFloor fallbackCfg) T :=
    ⟨alwaysFallbackRun.state, holdRun.state, hGoodAdm, hBadAdm, hAgree, hGoodSafe, hBadUnsafe⟩
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit⟩

/-- Descriptive dynamical parameters without the normative viability floor. -/
structure DescCfg where
  growthNum : Nat
  growthDen : Nat
  capGain : Nat
  updateCost : Nat
  regen : Nat
  lagDrain : Nat
  fallbackDrain : Nat

/-- Purely descriptive collapse-regime law, independent of the human-chosen floor `v : Nat`. -/
def collapseRegimeLaw (d : DescCfg) (_floor : Nat) : Prop :=
  0 < d.growthDen ∧ d.growthDen < d.growthNum ∧ d.regen < d.lagDrain ∧ d.regen < d.fallbackDrain

/-- **Parameter-independence boundary (`独 ⊭`):** the descriptive collapse-regime law does not
depend on the evaluative floor parameter `floor : Nat`, so it entails no floor predicate
`target : Nat → Prop` that fails at some floor `v₀`. -/
theorem collapseWallParamIndep {target : Nat → Prop} {v v₀ : Nat}
    (hFail : ¬ target v₀) :
    let d : DescCfg := ⟨2, 1, 1, 2, 2, 3, 3⟩
    ParamIndep collapseRegimeLaw ∧
    collapseRegimeLaw d v ∧
    ¬ (∀ d' v', collapseRegimeLaw d' v' → target v') := by
  have hInd : ParamIndep collapseRegimeLaw :=
    fun _ _ _ h => h
  have hHolds : collapseRegimeLaw ⟨2, 1, 1, 2, 2, 3, 3⟩ v :=
    ⟨Nat.succ_pos 0, Nat.lt_succ_self 1, Nat.lt_succ_self 2, Nat.lt_succ_self 2⟩
  exact ⟨hInd, hHolds, hInd.cannotEntail hHolds hFail⟩

end Dao.Alignment.Theory.AwarenessCapacityCollapse
