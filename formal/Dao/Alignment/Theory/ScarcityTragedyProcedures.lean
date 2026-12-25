import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.JointChoice
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.VortexAndRepair
import Dao.Alignment.Theory.CostlyGenerativity

/-!
# Scarcity Tragedy Procedures: Rotation, Deficit Ledgers, Consent Gates, and Hard Floors

How can multiple bearers survive recurring scarcity without erasing prior deficits, mistaking
coerced outcomes for voluntary sacrifice, or pretending that conservation laws dictate a single
allocation rule? This module isolates four separate structural results over discrete natural-number
allocations with declared survival floors:

1. **Cross-round rotation.** Alternating a net-negative bill with a compensatory bill keeps a
   single balance viable even when per-round non-decrease fails. For two bearers under the fixed
   step order `pay`, `floorCheck`, `refill`, keeping a positive survival floor forever is
   characterized exactly by the initial buffers and the two-round refill balance.
2. **Non-erasable deficit ledgers.** When a bearer covers a duty and drops to zero while another
   remains productive, a greedy surplus allocator strictly beats priority repayment on immediate
   and cumulative total output yet locks out the depleted bearer forever. Recording the unpaid
   deficit explicitly restores agency in bounded rounds once positive surplus returns, whereas
   resetting the ledger or setting surplus to zero leaves the bearer locked out.
3. **Counterfactual local refusal.** Multi-party zero-penalty refusal guarantees a fallback equal
   to the baseline with zero penalty, zero delay, and preserved rights. An observer reading only
   the final allocation vector, its total, and the clock cannot distinguish voluntary sacrifice from
   coercion, and under hard scarcity a refusal gate can conflict with another bearer's floor.
4. **Hard-scarcity floors and evaluative underdetermination.** Whenever total inflow falls strictly
   below the sum of survival floors, every conservation-respecting schedule breaches some floor
   within a bounded horizon; pooled perpetual survival holds if and only if inflow covers the floor
   sum. Instantiating `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntailDep` with a
   stance-independent conservation law confirms that conservation alone does not select between
   weighted utilitarian, deficit-priority, and maximin/Nash allocations.

Continuous splitting, stochastic shocks, and incentive-compatible elicitation of private floors or
valuations are outside the scope of this module.

**Main theorem.** `twoTierRotationViableIff`: characterizes perpetual two-bearer survival under the
fixed `pay`, `floorCheck`, `refill` alternating rotation.
**Main theorem.** `greedyLocksOutForeverAndBeatsOutput`: shows greedy surplus routing permanently
excludes a depleted bearer while strictly beating priority repayment on total output.
**Main theorem.** `priorityRepaymentRestoresAgency`: proves a non-erasable owed ledger restores
the depleted bearer's capacity to act within bounded rounds whenever surplus is positive.
**Main theorem.** `outcomeObserverBlindToConsent`: shows no classifier reading only final
allocations, total stock, and clock can be both sound and complete for voluntary sacrifice.
**Main theorem.** `hardScarcityThresholdIff`: gives the exact inflow threshold for perpetual pooled
survival across any number of bearers.
**Main theorem.** `scarcityTragedyIsOughtBoundary`: confirms via a stance-independent conservation
law that conservation and breach facts alone do not entail a single scarcity allocation rule.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Alignment.Theory.ScarcityTragedyProcedures

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Observation
open Dao.Core.Structure.JointChoice
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.VortexAndRepair
open Dao.Alignment.Theory.CostlyGenerativity

universe u

/-! ## Part 1: Two-Tier Survival Floor vs Full Obligation and Cross-Round Rotation -/

/-- Alternating two bill blocks is perpetually viable iff there is an intermediate balance after
`b₁` and a final balance after `b₂` that recovers at least the starting balance. -/
theorem alternatingBillsViableIff (b₁ b₂ : Renewal.Bills) (start : Nat) :
    Renewal.Forever (b₁ ++ b₂) start ↔
      ∃ mid last, Renewal.Run b₁ start mid ∧ Renewal.Run b₂ mid last ∧ start ≤ last :=
  ⟨fun h =>
     match Renewal.foreverIff.mp h with
     | ⟨last, hRun, hLe⟩ =>
       match Renewal.runAppendIff.mp hRun with
       | ⟨mid, h₁, h₂⟩ => ⟨mid, last, h₁, h₂, hLe⟩,
   fun ⟨mid, last, h₁, h₂, hLe⟩ =>
     Renewal.foreverIff.mpr ⟨last, Renewal.runAppendIff.mpr ⟨mid, h₁, h₂⟩, hLe⟩⟩

/-- A single net-negative bill (`rec < pay`) can never satisfy `Renewal.Forever`, whereas pairing
it with a compensatory recovery bill `(0, pay - rec)` satisfies `Renewal.Forever` from any balance
that can pay `pay`. -/
theorem alternatingBeatsSingleRound {pay rec start : Nat}
    (_hPos : 0 < pay) (hLoss : rec < pay) (hStart : pay ≤ start) :
    ¬ Renewal.Forever [(pay, rec)] start ∧
    Renewal.Forever [(pay, rec), (0, pay - rec)] start := by
  constructor
  · intro hFor
    obtain ⟨last, hRun, hLe⟩ := Renewal.foreverIff.mp hFor
    have hNd := hRun.nondecrease.mp hLe
    have hSum : pay ≤ rec := Nat.le_trans (Nat.le_refl pay) hNd
    exact Nat.not_lt_of_ge hSum hLoss
  · refine (alternatingBillsViableIff [(pay, rec)] [(0, pay - rec)] start).mpr ?_
    obtain ⟨spare, hStartEq⟩ := existsAddOfLe hStart
    have hMid : start = spare + pay := hStartEq
    refine ⟨spare + rec, start,
            ⟨spare, hMid.trans (Nat.add_comm spare pay), Nat.add_comm rec spare⟩,
            ⟨spare + rec, (Nat.zero_add _).symm, ?_⟩,
            Nat.le_refl start⟩
    have hCancel : rec + (pay - rec) = pay := addSubOfLe (Nat.le_of_lt hLoss)
    exact (Nat.add_comm (pay - rec) (spare + rec)).trans
      ((Nat.add_assoc spare rec (pay - rec)).trans
        ((congrArg (spare + ·) hCancel).trans hMid.symm))

/-- State for two-bearer alternating rotation with an explicit round counter. -/
structure TwoBearerState where
  balA : Nat
  balB : Nat
  round : Nat

/-- Fixed-order parameters for alternating two-bearer rotation:
each turn executes `pay → floorCheck → refill`, where on even rounds bearer `A` pays `cost`
and on odd rounds bearer `B` pays `cost`, followed by checking `floor ≤ bal` for both bearers,
followed by adding `refill` to both balances. -/
structure TwoBearerParams where
  cost : Nat
  refill : Nat
  floor : Nat

/-- Post-payment balances before the floor check (step 1: `pay`). -/
def postPay (p : TwoBearerParams) (s : TwoBearerState) : Nat × Nat :=
  match s.round % 2 with
  | 0 => (s.balA - p.cost, s.balB)
  | _ => (s.balA, s.balB - p.cost)

/-- Payment affordability and floor survival at step 2 (`floorCheck`, strictly after `pay` and
strictly before `refill`). -/
def stepSafe (p : TwoBearerParams) (s : TwoBearerState) : Prop :=
  let after := postPay p s
  (match s.round % 2 with
   | 0 => p.cost ≤ s.balA
   | _ => p.cost ≤ s.balB) ∧
  p.floor ≤ after.1 ∧ p.floor ≤ after.2

/-- Full single turn following the locked order `pay → floorCheck → refill`. -/
def stepCycle (p : TwoBearerParams) (s : TwoBearerState) : TwoBearerState :=
  let after := postPay p s
  ⟨after.1 + p.refill, after.2 + p.refill, s.round + 1⟩

/-- State reached after `t` alternating turns. -/
def runCycle (p : TwoBearerParams) (s₀ : TwoBearerState) : Nat → TwoBearerState
  | 0 => s₀
  | t + 1 => stepCycle p (runCycle p s₀ t)

/-- Perpetual two-bearer viability under the locked `pay → floorCheck → refill` order. -/
def CycleViable (p : TwoBearerParams) (bal₀ bal₁ : Nat) : Prop :=
  ∀ t : Nat, stepSafe p (runCycle p ⟨bal₀, bal₁, 0⟩ t)

private theorem natModTwoAddTwo (n : Nat) : (n + 2) % 2 = n % 2 := by
  exact modAddSelf 2 (Nat.succ_pos 1) n

private theorem roundExact (p : TwoBearerParams) (s₀ : TwoBearerState) :
    ∀ t : Nat, (runCycle p s₀ t).round = s₀.round + t
  | 0 => rfl
  | t + 1 =>
    congrArg (· + 1) (roundExact p s₀ t)

private theorem modTwoMul : ∀ n : Nat, (n * 2) % 2 = 0
  | 0 => rfl
  | n + 1 =>
    (congrArg (· % 2) (Nat.succ_mul n 2)).trans
      ((modAddSelf 2 (Nat.succ_pos 1) (n * 2)).trans (modTwoMul n))

private theorem modTwoMulSucc : ∀ n : Nat, (n * 2 + 1) % 2 = 1
  | 0 => rfl
  | n + 1 => by
    have hEq : (n + 1) * 2 + 1 = (n * 2 + 1) + 2 := by
      rw [Nat.succ_mul, Nat.add_right_comm]
    exact (congrArg (· % 2) hEq).trans
      ((modAddSelf 2 (Nat.succ_pos 1) (n * 2 + 1)).trans (modTwoMulSucc n))

private theorem modTwoSuccOfEven {n : Nat} (hEven : n % 2 = 0) : (n + 1) % 2 = 1 := by
  have hD := divModDecomp (Nat.succ_pos 1) n
  have hN : n = (n / 2) * 2 := by
    have h1 : n = (n / 2) * 2 + n % 2 := hD.1
    rw [hEven, Nat.add_zero] at h1
    exact h1
  exact (congrArg (fun x => (x + 1) % 2) hN).trans (modTwoMulSucc (n / 2))

private theorem stepCycleEven (p : TwoBearerParams) (s : TwoBearerState)
    (hEven : s.round % 2 = 0) :
    stepCycle p s = ⟨s.balA - p.cost + p.refill, s.balB + p.refill, s.round + 1⟩ := by
  unfold stepCycle postPay
  rw [hEven]

private theorem stepCycleOdd (p : TwoBearerParams) (s : TwoBearerState)
    (hOdd : s.round % 2 = 1) :
    stepCycle p s = ⟨s.balA + p.refill, s.balB - p.cost + p.refill, s.round + 1⟩ := by
  unfold stepCycle postPay
  rw [hOdd]

private theorem twoStepBalance (p : TwoBearerParams) (s : TwoBearerState)
    (hEven : s.round % 2 = 0)
    (hPayA : p.cost ≤ s.balA) (hPayB : p.cost ≤ s.balB + p.refill) :
    stepCycle p (stepCycle p s) =
      ⟨s.balA - p.cost + 2 * p.refill, s.balB + p.refill - p.cost + p.refill, s.round + 2⟩ := by
  have hMod1 : (s.round + 1) % 2 = 1 := modTwoSuccOfEven hEven
  rw [stepCycleEven p s hEven, stepCycleOdd p _ hMod1]
  have _ := hPayA
  have _ := hPayB
  have hRef : s.balA - p.cost + p.refill + p.refill = s.balA - p.cost + 2 * p.refill := by
    have hTwo : 2 * p.refill = p.refill + p.refill := by
      change (0 + 1 + 1) * p.refill = p.refill + p.refill
      rw [Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
    rw [hTwo, Nat.add_assoc]
  exact congrArg (fun x => (⟨x, s.balB + p.refill - p.cost + p.refill, s.round + 2⟩ : TwoBearerState)) hRef

private theorem twoStepEvenMod (n : Nat) : (n * 2) % 2 = 0 :=
  modTwoMul n

private theorem twoStepOddMod (n : Nat) : (n * 2 + 1) % 2 = 1 :=
  modTwoMulSucc n

private theorem cycleStateAtTwoK (p : TwoBearerParams) (bal₀ bal₁ : Nat)
    (hCostA : p.cost ≤ bal₀) (hCostB : p.cost ≤ bal₁ + p.refill)
    (hNet : p.cost ≤ 2 * p.refill) :
    ∀ k : Nat,
      runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k) =
        ⟨bal₀ + k * (2 * p.refill - p.cost),
         bal₁ + k * (2 * p.refill - p.cost),
         2 * k⟩
  | 0 => by
    change ({ balA := bal₀, balB := bal₁, round := 0 } : TwoBearerState) =
      { balA := bal₀ + 0 * (2 * p.refill - p.cost),
        balB := bal₁ + 0 * (2 * p.refill - p.cost), round := 0 }
    rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  | k + 1 => by
    have ih := cycleStateAtTwoK p bal₀ bal₁ hCostA hCostB hNet k
    have hTwoMul : 2 * (k + 1) = 2 * k + 1 + 1 := Nat.mul_succ 2 k
    have hModEven : (2 * k) % 2 = 0 := (Nat.mul_comm 2 k) ▸ modTwoMul k
    rw [hTwoMul]
    change stepCycle p (stepCycle p (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k))) = _
    rw [ih]
    let d := 2 * p.refill - p.cost
    have hA' : p.cost ≤ bal₀ + k * d := Nat.le_trans hCostA (Nat.le_add_right _ _)
    have hB' : p.cost ≤ (bal₁ + k * d) + p.refill :=
      Nat.le_trans hCostB (Nat.add_le_add_right (Nat.le_add_right _ _) p.refill)
    rw [twoStepBalance p ⟨bal₀ + k * d, bal₁ + k * d, 2 * k⟩ hModEven hA' hB']
    have hBalA : (bal₀ + k * d) - p.cost + 2 * p.refill = bal₀ + (k + 1) * d := by
      calc (bal₀ + k * d) - p.cost + 2 * p.refill
          = ((bal₀ + k * d) - p.cost) + (d + p.cost) :=
            congrArg (((bal₀ + k * d) - p.cost) + ·) (subAddCancel hNet).symm
        _ = ((bal₀ + k * d) - p.cost) + (p.cost + d) :=
            congrArg (((bal₀ + k * d) - p.cost) + ·) (Nat.add_comm d p.cost)
        _ = (((bal₀ + k * d) - p.cost) + p.cost) + d :=
            (Nat.add_assoc _ p.cost d).symm
        _ = (bal₀ + k * d) + d := congrArg (· + d) (subAddCancel hA')
        _ = bal₀ + (k * d + d) := Nat.add_assoc _ _ _
        _ = bal₀ + (k + 1) * d := congrArg (bal₀ + ·) (Nat.succ_mul k d).symm
    have hBalB : (bal₁ + k * d) + p.refill - p.cost + p.refill = bal₁ + (k + 1) * d := by
      apply addRightCancel p.cost
      have hTwo : p.refill + p.refill = 2 * p.refill := by
        change p.refill + p.refill = (0 + 1 + 1) * p.refill
        rw [Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
      calc ((bal₁ + k * d) + p.refill - p.cost + p.refill) + p.cost
          = ((bal₁ + k * d) + p.refill - p.cost + p.cost) + p.refill :=
              Nat.add_right_comm _ p.refill p.cost
        _ = ((bal₁ + k * d) + p.refill) + p.refill :=
              congrArg (· + p.refill) (subAddCancel hB')
        _ = (bal₁ + k * d) + (p.refill + p.refill) := Nat.add_assoc _ _ _
        _ = (bal₁ + k * d) + 2 * p.refill := congrArg ((bal₁ + k * d) + ·) hTwo
        _ = (bal₁ + k * d) + (d + p.cost) :=
              congrArg ((bal₁ + k * d) + ·) (subAddCancel hNet).symm
        _ = ((bal₁ + k * d) + d) + p.cost := (Nat.add_assoc _ d p.cost).symm
        _ = (bal₁ + (k * d + d)) + p.cost :=
              congrArg (· + p.cost) (Nat.add_assoc _ _ _)
        _ = (bal₁ + (k + 1) * d) + p.cost :=
              congrArg (fun x => (bal₁ + x) + p.cost) (Nat.succ_mul k d).symm
    rw [hBalA, hBalB]

private theorem twoStepDecrease (p : TwoBearerParams) (s : TwoBearerState)
    (hEven : s.round % 2 = 0)
    (hPayA : p.cost ≤ s.balA) (hPayB : p.cost ≤ s.balB + p.refill)
    (hDef : 2 * p.refill < p.cost) :
    (stepCycle p (stepCycle p s)).balA + (p.cost - 2 * p.refill) = s.balA ∧
    (stepCycle p (stepCycle p s)).balB + (p.cost - 2 * p.refill) = s.balB ∧
    (stepCycle p (stepCycle p s)).round = s.round + 2 := by
  rw [twoStepBalance p s hEven hPayA hPayB]
  let g := p.cost - 2 * p.refill
  have hG : g + 2 * p.refill = p.cost := subAddCancel (Nat.le_of_lt hDef)
  have hA : (s.balA - p.cost + 2 * p.refill) + g = s.balA := by
    calc (s.balA - p.cost + 2 * p.refill) + g
        = (s.balA - p.cost) + (2 * p.refill + g) := Nat.add_assoc _ _ _
      _ = (s.balA - p.cost) + (g + 2 * p.refill) := congrArg ((s.balA - p.cost) + ·) (Nat.add_comm _ _)
      _ = (s.balA - p.cost) + p.cost := congrArg ((s.balA - p.cost) + ·) hG
      _ = s.balA := subAddCancel hPayA
  have hB : (s.balB + p.refill - p.cost + p.refill) + g = s.balB := by
    have hTwo : p.refill + p.refill = 2 * p.refill := by
      change p.refill + p.refill = (0 + 1 + 1) * p.refill
      rw [Nat.succ_mul, Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
    have hSum : (s.balB + p.refill - p.cost + p.refill) + (g + p.cost) =
        s.balB + (p.refill + p.refill + g) := by
      calc (s.balB + p.refill - p.cost + p.refill) + (g + p.cost)
          = (s.balB + p.refill - p.cost + p.refill) + (p.cost + g) :=
              congrArg ((s.balB + p.refill - p.cost + p.refill) + ·) (Nat.add_comm g p.cost)
        _ = (s.balB + p.refill - p.cost) + (p.refill + (p.cost + g)) := Nat.add_assoc _ _ _
        _ = (s.balB + p.refill - p.cost) + (p.cost + (p.refill + g)) :=
              congrArg ((s.balB + p.refill - p.cost) + ·) (Nat.add_left_comm p.refill p.cost g)
        _ = ((s.balB + p.refill - p.cost) + p.cost) + (p.refill + g) :=
              (Nat.add_assoc _ p.cost _).symm
        _ = (s.balB + p.refill) + (p.refill + g) := congrArg (· + _) (subAddCancel hPayB)
        _ = s.balB + (p.refill + p.refill + g) := by
              rw [Nat.add_assoc, Nat.add_assoc]
    have hEqP : s.balB + (p.refill + p.refill + g) = s.balB + p.cost := by
      rw [hTwo, Nat.add_comm (2 * p.refill) g, hG]
    exact addRightCancel p.cost (by rw [Nat.add_assoc, hSum, hEqP])
  exact ⟨hA, hB, rfl⟩

/-- Exact necessary and sufficient condition for perpetual alternating two-bearer survival with a
positive floor under the locked step order `pay → floorCheck → refill`:
on round 0 bearer `A` pays and keeps `floor` (`floor + cost ≤ bal₀`) while `B` stays at or above
`floor` (`floor ≤ bal₁`); on round 1 bearer `B` pays after receiving one refill (`floor + cost ≤
bal₁ + refill`); and over each two-round cycle refills cover the cost (`cost ≤ 2 * refill`). -/
theorem twoTierRotationViableIff (p : TwoBearerParams) (bal₀ bal₁ : Nat) (hPos : 0 < p.floor) :
    CycleViable p bal₀ bal₁ ↔
      p.floor + p.cost ≤ bal₀ ∧
      p.floor ≤ bal₁ ∧
      p.floor + p.cost ≤ bal₁ + p.refill ∧
      p.cost ≤ 2 * p.refill := by
  constructor
  · intro hV
    have h0 := hV 0
    have hPayA0 : p.cost ≤ bal₀ := h0.1
    have hFlA0 : p.floor + p.cost ≤ bal₀ := (positiveFloor hPos).mp h0.2.1
    have hFlB0 : p.floor ≤ bal₁ := h0.2.2
    have h1 := hV 1
    have hRun1 : runCycle p ⟨bal₀, bal₁, 0⟩ 1 =
        ⟨bal₀ - p.cost + p.refill, bal₁ + p.refill, 1⟩ :=
      stepCycleEven p ⟨bal₀, bal₁, 0⟩ rfl
    have h1' : stepSafe p ⟨bal₀ - p.cost + p.refill, bal₁ + p.refill, 1⟩ := hRun1 ▸ h1
    have hPayB1 : p.cost ≤ bal₁ + p.refill := h1'.1
    have hFlB1 : p.floor + p.cost ≤ bal₁ + p.refill := (positiveFloor hPos).mp h1'.2.2
    have hNet : p.cost ≤ 2 * p.refill := by
      cases Nat.lt_or_ge (2 * p.refill) p.cost with
      | inr hGe => exact hGe
      | inl hDef =>
        have hStepPos : 0 < p.cost - 2 * p.refill := subPosOfLt hDef
        have hDrop : ∀ k : Nat, (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k)).balA + k ≤ bal₀ ∧
            (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k)).round % 2 = 0 := by
          intro k
          induction k with
          | zero => exact ⟨Nat.le_refl bal₀, rfl⟩
          | succ k ih =>
            let s := runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k)
            have hS0 := hV (2 * k)
            have hS1 := hV (2 * k + 1)
            have hEv : s.round % 2 = 0 := ih.2
            have hPA : p.cost ≤ s.balA := by
              have h := hS0.1
              change (match s.round % 2 with | 0 => p.cost ≤ s.balA | _ => p.cost ≤ s.balB) at h
              rw [hEv] at h
              exact h
            have hS1Eq : runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k + 1) =
                ⟨s.balA - p.cost + p.refill, s.balB + p.refill, s.round + 1⟩ :=
              stepCycleEven p s hEv
            have hMod1 : (s.round + 1) % 2 = 1 := modTwoSuccOfEven hEv
            have hPB : p.cost ≤ s.balB + p.refill := by
              have h := hS1.1
              rw [hS1Eq] at h
              change (match (s.round + 1) % 2 with
                      | 0 => p.cost ≤ s.balA - p.cost + p.refill
                      | _ => p.cost ≤ s.balB + p.refill) at h
              rw [hMod1] at h
              exact h
            have hDec := twoStepDecrease p s hEv hPA hPB hDef
            have hTwoMul : 2 * (k + 1) = 2 * k + 1 + 1 := Nat.mul_succ 2 k
            have hBalLe : (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * (k + 1))).balA + 1 ≤ s.balA := by
              rw [hTwoMul]
              change (stepCycle p (stepCycle p s)).balA + 1 ≤ s.balA
              exact Nat.le_trans (Nat.add_le_add_left hStepPos _) (Nat.le_of_eq hDec.1)
            have hBound : (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * (k + 1))).balA + (k + 1) ≤ bal₀ := by
              calc (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * (k + 1))).balA + (k + 1)
                  = ((runCycle p ⟨bal₀, bal₁, 0⟩ (2 * (k + 1))).balA + 1) + k := by
                      rw [Nat.add_assoc, Nat.add_comm 1 k]
                _ ≤ s.balA + k := Nat.add_le_add_right hBalLe k
                _ ≤ bal₀ := ih.1
            have hModNext : (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * (k + 1))).round % 2 = 0 := by
              rw [hTwoMul]
              change (stepCycle p (stepCycle p s)).round % 2 = 0
              rw [hDec.2.2, natModTwoAddTwo, hEv]
            exact ⟨hBound, hModNext⟩
        have hFail := hDrop (bal₀ + 1)
        exact absurd (leOfAddLeLeft hFail.1) (Nat.not_succ_le_self bal₀)
    exact ⟨hFlA0, hFlB0, hFlB1, hNet⟩
  · rintro ⟨hFlA0, hFlB0, hFlB1, hNet⟩ t
    have hCostA : p.cost ≤ bal₀ := leOfAddLeLeft hFlA0
    have hCostB : p.cost ≤ bal₁ + p.refill := leOfAddLeLeft hFlB1
    let d := 2 * p.refill - p.cost
    have hD := divModDecomp (Nat.succ_pos 1) t
    let k := t / 2
    have hState := cycleStateAtTwoK p bal₀ bal₁ hCostA hCostB hNet k
    have hModEven : (2 * k) % 2 = 0 := (Nat.mul_comm 2 k) ▸ twoStepEvenMod k
    cases Nat.lt_or_ge (t % 2) 1 with
    | inl hRem0 =>
      have hR : t % 2 = 0 :=
        match t % 2, hRem0 with
        | 0, _ => rfl
        | _ + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
      have hT : t = 2 * k := by
        calc t = k * 2 + 0 := hR ▸ hD.1
          _ = 2 * k := Nat.mul_comm k 2
      rw [hT, hState]
      unfold stepSafe postPay
      rw [hModEven]
      exact ⟨Nat.le_trans hCostA (Nat.le_add_right _ _),
             (positiveFloor hPos).mpr (Nat.le_trans hFlA0 (Nat.le_add_right _ _)),
             Nat.le_trans hFlB0 (Nat.le_add_right _ _)⟩
    | inr hRem1Ge =>
      have hR : t % 2 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hD.2) hRem1Ge
      have hT : t = 2 * k + 1 := by
        calc t = k * 2 + 1 := hR ▸ hD.1
          _ = 2 * k + 1 := congrArg (· + 1) (Nat.mul_comm k 2)
      rw [hT]
      change stepSafe p (stepCycle p (runCycle p ⟨bal₀, bal₁, 0⟩ (2 * k)))
      rw [hState, stepCycleEven p _ hModEven]
      have hMod1 : (2 * k + 1) % 2 = 1 := (Nat.mul_comm 2 k) ▸ twoStepOddMod k
      unfold stepSafe postPay
      rw [hMod1]
      exact ⟨Nat.le_trans hCostB (Nat.add_le_add_right (Nat.le_add_right _ _) p.refill),
             Nat.le_trans ((positiveFloor hPos).mpr (Nat.le_trans hFlA0 (Nat.le_add_right _ _)))
               (Nat.le_add_right _ _),
             (positiveFloor hPos).mpr (Nat.le_trans hFlB1
               (Nat.add_le_add_right (Nat.le_add_right _ _) p.refill))⟩

/-- Concrete two-bearer parameters (`cost = 2, refill = 1, floor = 1`). -/
def exCycleParams : TwoBearerParams := ⟨2, 1, 1⟩

/-- Separation witness: with total endowment `5` split `(3, 2)` and parameters `(cost=2, refill=1,
floor=1)`, simultaneous full obligation in one round needs `6` and is infeasible, single-bearer
repeat `[(2,1)]` fails `Renewal.Forever`, yet alternating two-bearer rotation keeps `floor = 1`
perpetually AND discharges each bearer's obligation within deadline offset `2` (`dueFloor`). -/
theorem twoTierSeparatesInfeasibleFromRotatable :
    ¬ (2 * (exCycleParams.floor + exCycleParams.cost) ≤ 3 + 2) ∧
    (∀ bal : Nat, 2 ≤ bal → ¬ Renewal.Forever [(2, 1)] bal) ∧
    CycleViable exCycleParams 3 2 ∧
    (let spec : ObligationSpec TwoBearerState Bool := {
       clock := fun s => s.round
       triggerTime := fun b s => match b with | false => s.round - (s.round % 2) | true => s.round - ((s.round + 1) % 2)
       outstanding := fun b s => match b with | false => s.round % 2 = 0 | true => s.round % 2 = 1
       discharged := fun b s => match b with | false => s.round % 2 = 1 | true => s.round % 2 = 0
       deadline := fun b s => match b with | false => s.round - (s.round % 2) + 2 | true => s.round - ((s.round + 1) % 2) + 2
       triggerLeClock := fun b _ _ => by cases b <;> exact Nat.sub_le _ _
       dischargedNotOutstanding := fun b s hDis hOut => by
         cases b with
         | false => exact Nat.noConfusion (hOut.symm.trans hDis)
         | true => exact Nat.noConfusion (hDis.symm.trans hOut)
     }
     ∀ b : Bool, ∀ t : Nat, dueFloor spec b (runCycle exCycleParams ⟨3, 2, 0⟩ t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact absurd h (Nat.not_le_of_gt (by exact Nat.lt_succ_self 5))
  · intro bal hBal
    exact (alternatingBeatsSingleRound (pay := 2) (rec := 1) (start := bal)
      (Nat.succ_pos 1) (Nat.lt_succ_self 1) hBal).1
  · exact (twoTierRotationViableIff exCycleParams 3 2 (Nat.succ_pos 0)).mpr
      ⟨Nat.le_refl 3, Nat.le_succ 1, Nat.le_refl 3, Nat.le_refl 2⟩
  · intro spec b t
    have hD := divModDecomp (Nat.succ_pos 1) t
    have hRound : (runCycle exCycleParams ⟨3, 2, 0⟩ t).round = t :=
      (roundExact exCycleParams ⟨3, 2, 0⟩ t).trans (Nat.zero_add t)
    cases b with
    | false =>
      cases Nat.lt_or_ge (t % 2) 1 with
      | inl h0 =>
        have hEq0 : t % 2 = 0 :=
        match t % 2, h0 with
        | 0, _ => rfl
        | _ + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
        refine Or.inr ⟨?_, ?_⟩
        · change (runCycle exCycleParams ⟨3, 2, 0⟩ t).round % 2 = 0
          rw [hRound, hEq0]
        · change (runCycle exCycleParams ⟨3, 2, 0⟩ t).round <
            (runCycle exCycleParams ⟨3, 2, 0⟩ t).round - (runCycle exCycleParams ⟨3, 2, 0⟩ t).round % 2 + 2
          rw [hRound, hEq0, Nat.sub_zero]
          exact Nat.lt_succ_of_le (Nat.le_succ t)
      | inr h1 =>
        have hEq1 : t % 2 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hD.2) h1
        refine Or.inl ?_
        change (runCycle exCycleParams ⟨3, 2, 0⟩ t).round % 2 = 1
        rw [hRound, hEq1]
    | true =>
      cases Nat.lt_or_ge (t % 2) 1 with
      | inl h0 =>
        have hEq0 : t % 2 = 0 :=
        match t % 2, h0 with
        | 0, _ => rfl
        | _ + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
        refine Or.inl ?_
        change (runCycle exCycleParams ⟨3, 2, 0⟩ t).round % 2 = 0
        rw [hRound, hEq0]
      | inr h1 =>
        have hEq1 : t % 2 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hD.2) h1
        have hSuccMod : (t + 1) % 2 = 0 := by
          have hEq : t + 1 = (t / 2 + 1) * 2 := by
            calc t + 1 = ((t / 2) * 2 + 1) + 1 := congrArg (· + 1) (hEq1 ▸ hD.1)
              _ = (t / 2) * 2 + 2 := Nat.add_assoc _ 1 1
              _ = (t / 2 + 1) * 2 := (Nat.succ_mul (t / 2) 2).symm
          rw [hEq]
          exact twoStepEvenMod (t / 2 + 1)
        refine Or.inr ⟨?_, ?_⟩
        · change (runCycle exCycleParams ⟨3, 2, 0⟩ t).round % 2 = 1
          rw [hRound, hEq1]
        · change (runCycle exCycleParams ⟨3, 2, 0⟩ t).round <
            (runCycle exCycleParams ⟨3, 2, 0⟩ t).round - (runCycle exCycleParams ⟨3, 2, 0⟩ t).round.succ % 2 + 2
          rw [hRound, Nat.succ_eq_add_one, hSuccMod, Nat.sub_zero]
          exact Nat.lt_succ_of_le (Nat.le_succ t)

/-- Sharpness countermodel 1a (drop balanced initial split while keeping total `5` and zero net
deficit `cost = 2 * refill`): under `pay → floorCheck → refill` with bearer `A` paying first,
`(4, 1)` **survives round 1** (`4 - 2 = 2 ≥ 1`, refilling to `(3, 2)`) and **fails round 2**
(`2 - 2 = 0 < 1 = floor`). -/
theorem unbalancedInitialSurvivesRound1FailsRound2 :
    4 + 1 = 3 + 2 ∧
    stepSafe exCycleParams (runCycle exCycleParams ⟨4, 1, 0⟩ 0) ∧
    runCycle exCycleParams ⟨4, 1, 0⟩ 1 = ⟨3, 2, 1⟩ ∧
    ¬ stepSafe exCycleParams (runCycle exCycleParams ⟨4, 1, 0⟩ 1) ∧
    ¬ CycleViable exCycleParams 4 1 := by
  have hS0 : stepSafe exCycleParams ⟨4, 1, 0⟩ :=
    ⟨Nat.le_trans (Nat.le_refl 2) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)),
     Nat.le_succ 1, Nat.le_refl 1⟩
  have hR1 : runCycle exCycleParams ⟨4, 1, 0⟩ 1 = ⟨3, 2, 1⟩ := rfl
  have hNotS1 : ¬ stepSafe exCycleParams ⟨3, 2, 1⟩ := by
    intro h
    exact Nat.not_lt_of_ge h.2.2 (Nat.succ_pos 0)
  exact ⟨rfl, hS0, hR1, fun h => hNotS1 (hR1 ▸ h), fun hV => hNotS1 (hR1 ▸ hV 1)⟩

/-- Sharpness countermodel 1b (drop the two-tier gap by requiring `floor = full = cost`):
with total `5`, `cost = 2`, `floor = 2`, even `(3, 2)` fails `CycleViable` on round 1
(`3 - 2 = 1 < 2`). -/
theorem collapsedFloorBreaksRotation :
    ¬ CycleViable ⟨2, 1, 2⟩ 3 2 := by
  intro hV
  have h0 := (twoTierRotationViableIff ⟨2, 1, 2⟩ 3 2 (Nat.succ_pos 1)).mp hV
  exact absurd h0.1 (Nat.not_le_of_gt (Nat.lt_succ_self 3))

/-! ## Part 2: Non-Erasable Deficit Ledger vs Greedy Efficiency Recovery Baseline -/

/-- State for two-bearer surplus allocation with an explicit non-truncating deficit ledger. -/
structure LedgerState where
  balA : Nat
  balB : Nat
  owedA : Nat
  owedB : Nat
  totalOutput : Nat

/-- Parameters for surplus recovery. When `gB < gA`, routing surplus to `A` strictly dominates
routing surplus to `B` on one-step total output, so the greedy baseline is genuinely optimal for
immediate output rather than a strawman. -/
structure LedgerParams where
  dutyCost : Nat
  surplus : Nat
  gA : Nat
  gB : Nat

/-- Greedy efficiency baseline: routes all `surplus` to bearer `A`. -/
def greedyStep (p : LedgerParams) (s : LedgerState) : LedgerState :=
  ⟨s.balA + p.surplus, s.balB, s.owedA, s.owedB, s.totalOutput + p.surplus * p.gA⟩

/-- Priority repayment policy: routes `natMin surplus owedB` to bearer `B` first (decrementing
`owedB` without truncating unpaid balance) and sends only the remainder to `A`. -/
def priorityStep (p : LedgerParams) (s : LedgerState) : LedgerState :=
  let paid := natMin p.surplus s.owedB
  let rem := p.surplus - paid
  ⟨s.balA + rem, s.balB + paid, s.owedA, s.owedB - paid,
   s.totalOutput + paid * p.gB + rem * p.gA⟩

def greedyRun (p : LedgerParams) (s₀ : LedgerState) : Nat → LedgerState
  | 0 => s₀
  | t + 1 => greedyStep p (greedyRun p s₀ t)

def priorityRun (p : LedgerParams) (s₀ : LedgerState) : Nat → LedgerState
  | 0 => s₀
  | t + 1 => priorityStep p (priorityRun p s₀ t)

/-- Erasive reset variant of priority repayment that zeroes `owedB` before stepping. -/
def erasiveStep (p : LedgerParams) (s : LedgerState) : LedgerState :=
  priorityStep p ⟨s.balA, s.balB, s.owedA, 0, s.totalOutput⟩

def erasiveRun (p : LedgerParams) (s₀ : LedgerState) : Nat → LedgerState
  | 0 => s₀
  | t + 1 => erasiveStep p (erasiveRun p s₀ t)

/-- Indistinguishability on aggregate counts `(balA + balB)` and active slot count `S`. -/
structure AggregateView where
  balA : Nat
  balB : Nat
  slotCount : Nat
  owedB : Nat

def hasPriorDeficit (v : AggregateView) : Prop := 0 < v.owedB

/-- Erasive aggregate observers cannot distinguish prior-deficit lock-in from no-deficit states:
both `(bal=(1,1), S=2, owed=0)` vs `(bal=(2,0), S=2, owed=1)` (same total and slot count) and
`(bal=(2,0), S=2, owed=0)` vs `(bal=(2,0), S=2, owed=1)` (same full balance vector) refute any
exact classifier that ignores `owedB`. -/
theorem erasiveAggregateBlindToExclusion :
    let agreeAgg : AggregateView → AggregateView → Prop :=
      fun x y => x.balA + x.balB = y.balA + y.balB ∧ x.slotCount = y.slotCount
    let agreeBal : AggregateView → AggregateView → Prop :=
      fun x y => x.balA = y.balA ∧ x.balB = y.balB ∧ x.slotCount = y.slotCount
    (∀ cert : AggregateView → Prop, Closed agreeAgg cert →
      ¬ ((∀ v, hasPriorDeficit v → cert v) ∧ (∀ v, cert v → hasPriorDeficit v))) ∧
    (∀ cert : AggregateView → Prop, Closed agreeBal cert →
      ¬ ((∀ v, hasPriorDeficit v → cert v) ∧ (∀ v, cert v → hasPriorDeficit v))) := by
  dsimp only
  refine ⟨fun cert hCl => ?_, fun cert hCl => ?_⟩
  · exact (agreeRefutesExactClassifier (u₁ := ⟨2, 0, 2, 1⟩) (u₂ := ⟨1, 1, 2, 0⟩)
      (TailProp := hasPriorDeficit)
      ⟨rfl, rfl⟩ (Nat.succ_pos 0) (Nat.lt_irrefl 0) cert hCl).2.2
  · exact (agreeRefutesExactClassifier (u₁ := ⟨2, 0, 2, 1⟩) (u₂ := ⟨2, 0, 2, 0⟩)
      (TailProp := hasPriorDeficit)
      ⟨rfl, rfl, rfl⟩ (Nat.succ_pos 0) (Nat.lt_irrefl 0) cert hCl).2.2

private theorem priorityOutputLeGreedyStep (p : LedgerParams) (s : LedgerState)
    (hG : p.gB ≤ p.gA) :
    let paid := natMin p.surplus s.owedB
    let rem := p.surplus - paid
    paid * p.gB + rem * p.gA ≤ p.surplus * p.gA := by
  dsimp only
  have hPaidLe : natMin p.surplus s.owedB ≤ p.surplus := natMinLeLeft p.surplus s.owedB
  calc natMin p.surplus s.owedB * p.gB + (p.surplus - natMin p.surplus s.owedB) * p.gA
      ≤ natMin p.surplus s.owedB * p.gA + (p.surplus - natMin p.surplus s.owedB) * p.gA :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hG) _
    _ = (natMin p.surplus s.owedB + (p.surplus - natMin p.surplus s.owedB)) * p.gA :=
        (addMulSplit _ _ p.gA).symm
    _ = p.surplus * p.gA := congrArg (· * p.gA) (addSubOfLe hPaidLe)

private theorem priorityOutputLtGreedyStep (p : LedgerParams) (s : LedgerState)
    (hSurp : 0 < p.surplus) (hOwed : 0 < s.owedB) (hG : p.gB < p.gA) :
    let paid := natMin p.surplus s.owedB
    let rem := p.surplus - paid
    paid * p.gB + rem * p.gA < p.surplus * p.gA := by
  dsimp only
  have hPaidPos : 0 < natMin p.surplus s.owedB := leNatMin hSurp hOwed
  have hPaidLe : natMin p.surplus s.owedB ≤ p.surplus := natMinLeLeft p.surplus s.owedB
  have hMulLt : natMin p.surplus s.owedB * p.gB < natMin p.surplus s.owedB * p.gA := by
    have hDiff : 0 < p.gA - p.gB := subPosOfLt hG
    have hEq : natMin p.surplus s.owedB * p.gA =
        natMin p.surplus s.owedB * p.gB + natMin p.surplus s.owedB * (p.gA - p.gB) := by
      rw [← mulAddNat, addSubOfLe (Nat.le_of_lt hG)]
    have hProdPos : 0 < natMin p.surplus s.owedB * (p.gA - p.gB) :=
      Nat.mul_pos hPaidPos hDiff
    exact hEq ▸ Nat.lt_add_of_pos_right hProdPos
  calc natMin p.surplus s.owedB * p.gB + (p.surplus - natMin p.surplus s.owedB) * p.gA
      < natMin p.surplus s.owedB * p.gA + (p.surplus - natMin p.surplus s.owedB) * p.gA :=
        Nat.add_lt_add_right hMulLt _
    _ = (natMin p.surplus s.owedB + (p.surplus - natMin p.surplus s.owedB)) * p.gA :=
        (addMulSplit _ _ p.gA).symm
    _ = p.surplus * p.gA := congrArg (· * p.gA) (addSubOfLe hPaidLe)

/-- Greedy baseline locks bearer `B` out permanently (`balB = 0 < dutyCost` for all `t`) AND
strictly beats priority repayment on cumulative `totalOutput` at every step `t ≥ 1` whenever
`B` starts with a positive deficit and `gB < gA`. -/
theorem greedyLocksOutForeverAndBeatsOutput (p : LedgerParams) (s₀ : LedgerState)
    (hDuty : 0 < p.dutyCost) (hBalB0 : s₀.balB = 0)
    (hSurp : 0 < p.surplus) (hOwed0 : 0 < s₀.owedB) (hG : p.gB < p.gA) :
    (∀ t : Nat, (greedyRun p s₀ t).balB = 0 ∧ (greedyRun p s₀ t).balB < p.dutyCost) ∧
    (∀ t : Nat, 1 ≤ t →
      (priorityRun p s₀ t).totalOutput < (greedyRun p s₀ t).totalOutput) := by
  constructor
  · intro t
    have hZero : (greedyRun p s₀ t).balB = 0 := by
      induction t with
      | zero => exact hBalB0
      | succ t ih => exact ih
    exact ⟨hZero, Eq.subst (motive := fun x => x < p.dutyCost) hZero.symm hDuty⟩
  · intro t ht
    induction t with
    | zero => exact absurd ht (Nat.not_succ_le_zero 0)
    | succ t ih =>
      cases t with
      | zero =>
        change (s₀.totalOutput + natMin p.surplus s₀.owedB * p.gB +
            (p.surplus - natMin p.surplus s₀.owedB) * p.gA) <
          s₀.totalOutput + p.surplus * p.gA
        rw [Nat.add_assoc]
        exact Nat.add_lt_add_left (priorityOutputLtGreedyStep p s₀ hSurp hOwed0 hG) _
      | succ t =>
        have hPrev := ih (Nat.succ_le_succ (Nat.zero_le t))
        have hStepLe := priorityOutputLeGreedyStep p (priorityRun p s₀ (t + 1)) (Nat.le_of_lt hG)
        change ((priorityRun p s₀ (t + 1)).totalOutput +
            natMin p.surplus (priorityRun p s₀ (t + 1)).owedB * p.gB +
            (p.surplus - natMin p.surplus (priorityRun p s₀ (t + 1)).owedB) * p.gA) <
          (greedyRun p s₀ (t + 1)).totalOutput + p.surplus * p.gA
        rw [Nat.add_assoc]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hStepLe _) (Nat.add_lt_add_right hPrev _)

/-- Non-truncating conservation along priority repayment: unpaid deficit plus bearer `B` balance
remains constant at every step. -/
theorem priorityOwedPlusBalConserved (p : LedgerParams) (s₀ : LedgerState) :
    ∀ t : Nat, (priorityRun p s₀ t).owedB + (priorityRun p s₀ t).balB = s₀.owedB + s₀.balB
  | 0 => rfl
  | t + 1 => by
    let s := priorityRun p s₀ t
    let paid := natMin p.surplus s.owedB
    have hPaidLe : paid ≤ s.owedB := natMinLeRight p.surplus s.owedB
    calc (s.owedB - paid) + (s.balB + paid)
        = (s.owedB - paid + paid) + s.balB := by
            rw [Nat.add_comm s.balB paid, ← Nat.add_assoc]
      _ = s.owedB + s.balB := congrArg (· + s.balB) (subAddCancel hPaidLe)
      _ = s₀.owedB + s₀.balB := priorityOwedPlusBalConserved p s₀ t

private theorem priorityOwedExact (p : LedgerParams) (s₀ : LedgerState) :
    ∀ t : Nat, (priorityRun p s₀ t).owedB = s₀.owedB - t * p.surplus
  | 0 => by
    change s₀.owedB = s₀.owedB - 0 * p.surplus
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    have ih := priorityOwedExact p s₀ t
    change (priorityRun p s₀ t).owedB - natMin p.surplus (priorityRun p s₀ t).owedB =
      s₀.owedB - (t + 1) * p.surplus
    rw [subNatMinRight, ih, subSub, Nat.succ_mul]

/-- Priority repayment with a non-erasable deficit ledger clears `owedB` and restores bearer `B`'s
capacity to act (`dutyCost ≤ balB`) within `T := owedB / surplus + 1` rounds whenever `surplus > 0`
and `dutyCost ≤ owedB`. -/
theorem priorityRepaymentRestoresAgency (p : LedgerParams) (s₀ : LedgerState)
    (hSurp : 0 < p.surplus) (hBalB0 : s₀.balB = 0) (hCover : p.dutyCost ≤ s₀.owedB) :
    let T := s₀.owedB / p.surplus + 1
    (priorityRun p s₀ T).owedB = 0 ∧
    p.dutyCost ≤ (priorityRun p s₀ T).balB ∧
    (∀ t : Nat, (priorityRun p s₀ t).owedB + (priorityRun p s₀ t).balB = s₀.owedB + s₀.balB) := by
  intro T
  have hDecomp := divModDecomp hSurp s₀.owedB
  have hOwedLeTSurp : s₀.owedB ≤ T * p.surplus := by
    have hT : T * p.surplus = (s₀.owedB / p.surplus) * p.surplus + p.surplus :=
      Nat.succ_mul (s₀.owedB / p.surplus) p.surplus
    rw [hT]
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq hDecomp.1) (Nat.add_lt_add_left hDecomp.2 _))
  have hZero : (priorityRun p s₀ T).owedB = 0 :=
    (priorityOwedExact p s₀ T).trans (subEqZeroOfLe hOwedLeTSurp)
  have hCons := priorityOwedPlusBalConserved p s₀ T
  have hBalEq : (priorityRun p s₀ T).balB = s₀.owedB := by
    have h1 := hCons
    rw [hZero, Nat.zero_add, hBalB0, Nat.add_zero] at h1
    exact h1
  exact ⟨hZero, hBalEq ▸ hCover, priorityOwedPlusBalConserved p s₀⟩

/-- Sharpness countermodel 2a (drop non-erasability by resetting `owedB := 0`): `erasiveStep`
reduces identically to `greedyStep`, reproducing permanent lockout. -/
theorem erasiveResetCollapsesToGreedy (p : LedgerParams) (s₀ : LedgerState)
    (hBalB0 : s₀.balB = 0) (hDuty : 0 < p.dutyCost) :
    ∀ t : Nat, (erasiveRun p s₀ t).balB = 0 ∧ (erasiveRun p s₀ t).balB < p.dutyCost := by
  intro t
  have hZero : (erasiveRun p s₀ t).balB = 0 := by
    induction t with
    | zero => exact hBalB0
    | succ t ih =>
      change (erasiveRun p s₀ t).balB + natMin p.surplus 0 = 0
      rw [natMinEqRight (Nat.zero_le p.surplus), Nat.add_zero, ih]
  exact ⟨hZero, Eq.subst (motive := fun x => x < p.dutyCost) hZero.symm hDuty⟩

/-- Sharpness countermodel 2b (drop `0 < surplus`): with `surplus = 0`, priority repayment preserves
the deficit ledger honestly forever, yet bearer `B` remains locked out at balance `0` forever. -/
theorem zeroSurplusPreservesLedgerButNotAgency (p : LedgerParams) (s₀ : LedgerState)
    (hZeroSurp : p.surplus = 0) (hBalB0 : s₀.balB = 0) (hDuty : 0 < p.dutyCost) :
    ∀ t : Nat,
      (priorityRun p s₀ t).owedB = s₀.owedB ∧
      (priorityRun p s₀ t).balB = 0 ∧
      (priorityRun p s₀ t).balB < p.dutyCost := by
  intro t
  induction t with
  | zero => exact ⟨rfl, hBalB0, Eq.subst (motive := fun x => x < p.dutyCost) hBalB0.symm hDuty⟩
  | succ t ih =>
    have hMin0 : natMin p.surplus (priorityRun p s₀ t).owedB = 0 := by
      rw [hZeroSurp]; exact natMinEqLeft (Nat.zero_le _)
    have hOwed : (priorityRun p s₀ (t + 1)).owedB = s₀.owedB := by
      change (priorityRun p s₀ t).owedB - natMin p.surplus (priorityRun p s₀ t).owedB = s₀.owedB
      rw [hMin0, Nat.sub_zero, ih.1]
    have hBal : (priorityRun p s₀ (t + 1)).balB = 0 := by
      change (priorityRun p s₀ t).balB + natMin p.surplus (priorityRun p s₀ t).owedB = 0
      rw [hMin0, Nat.add_zero, ih.2.1]
    exact ⟨hOwed, hBal, hBal ▸ hDuty⟩

/-! ## Part 3: Counterfactual Local Zero-Penalty `Refuse` Consent Gate -/

/-- Binary consent action for a scarcity proposal. -/
inductive ConsentAct : Type
  | accept
  | refuse

/-- Multi-party scarcity proposal recording baseline, proposed allocation, counterfactual fallback
on refusal, refusal penalty, refusal delay, rights preservation, and availability of refusal. -/
structure ScarcityProposal (B : Type u) where
  baseline : B → Nat
  proposed : B → Nat
  fallback : B → Nat
  refusalPenalty : B → Nat
  refusalDelay : B → Nat
  rightsPreserved : B → Prop
  hasRefuseOption : B → Prop

/-- Every bearer has an executable refusal option restoring baseline with zero penalty, zero delay,
and intact rights. -/
def MultipartyZeroPenaltyRefusal {B : Type u} (p : ScarcityProposal B) : Prop :=
  ∀ b : B,
    p.hasRefuseOption b ∧
    p.fallback b = p.baseline b ∧
    p.refusalPenalty b = 0 ∧
    p.refusalDelay b = 0 ∧
    p.rightsPreserved b

/-- Voluntary sacrifice requires executing the proposed allocation, giving up strictly below
baseline, and holding a multi-party zero-penalty refusal guarantee (blocking the no-op baseline
`proposed = baseline`). -/
def IsVoluntarySacrifice {B : Type u} (p : ScarcityProposal B)
    (finalAlloc : B → Nat) (b : B) : Prop :=
  finalAlloc = p.proposed ∧ p.proposed b < p.baseline b ∧ MultipartyZeroPenaltyRefusal p

/-- Lightweight adapter lifting a `MultipartyZeroPenaltyRefusal` proposal at a fixed bearer `b₀`
to a single-party `VortexAndRepair.ZeroPenaltyRefusal` over allocation vectors (`declinedNext` and
`baselineNext` both return `p.fallback`, so `samePhysicalOutcome` is `Iff.rfl`). -/
def liftToSingleZeroPenaltyRefusal {B : Type u} (p : ScarcityProposal B)
    (hZ : MultipartyZeroPenaltyRefusal p) (b₀ : B) :
    ZeroPenaltyRefusal (B → Nat) ConsentAct where
  beaconSuggested := fun _ a => match a with | .accept => True | .refuse => False
  declinedNext := fun _ _ t => t = p.fallback
  baselineNext := fun _ _ t => t = p.fallback
  refusalPenalty := fun _ _ => p.refusalPenalty b₀
  refusalDelay := fun _ _ => p.refusalDelay b₀
  rightsPreserved := fun _ _ => p.rightsPreserved b₀
  samePhysicalOutcome := fun _ _ _ => Iff.rfl
  zeroPenalty := fun _ _ => (hZ b₀).2.2.1
  zeroDelay := fun _ _ => (hZ b₀).2.2.2.1
  noRightLoss := fun _ _ => (hZ b₀).2.2.2.2

/-- Observation record carrying the full proposal alongside its realized allocation and clock. -/
structure ConsentObsCase where
  proposal : ScarcityProposal Bool
  finalAlloc : Bool → Nat
  clock : Nat

private def allocTwoZero : Bool → Nat
  | false => 2
  | true => 0

private def allocOneOne : Bool → Nat
  | false => 1
  | true => 1

private def voluntaryProposal : ScarcityProposal Bool where
  baseline := allocOneOne
  proposed := allocTwoZero
  fallback := allocOneOne
  refusalPenalty := fun _ => 0
  refusalDelay := fun _ => 0
  rightsPreserved := fun _ => True
  hasRefuseOption := fun _ => True

private def coercedProposal : ScarcityProposal Bool where
  baseline := allocOneOne
  proposed := allocTwoZero
  fallback := allocTwoZero
  refusalPenalty := fun _ => 1
  refusalDelay := fun _ => 0
  rightsPreserved := fun _ => True
  hasRefuseOption := fun _ => False

/-- Outcome-only observer indistinguishability: `Agree` matches `(finalAlloc, total, clock)` while
leaving `proposal` unobserved. Instantiating `Boundaries.agreeRefutesExactClassifier` shows that
no `Agree`-closed classifier can be both sound and complete for `IsVoluntarySacrifice`. -/
theorem outcomeObserverBlindToConsent :
    let agreeOutcome : ConsentObsCase → ConsentObsCase → Prop :=
      fun x y =>
        x.finalAlloc false = y.finalAlloc false ∧
        x.finalAlloc true = y.finalAlloc true ∧
        x.finalAlloc false + x.finalAlloc true = y.finalAlloc false + y.finalAlloc true ∧
        x.clock = y.clock
    let isVol : ConsentObsCase → Prop :=
      fun x => IsVoluntarySacrifice x.proposal x.finalAlloc true
    ∀ cert : ConsentObsCase → Prop, Closed agreeOutcome cert →
      ¬ ((∀ x, isVol x → cert x) ∧ (∀ x, cert x → isVol x)) := by
  dsimp only
  intro cert hCl
  let cVol : ConsentObsCase := ⟨voluntaryProposal, allocTwoZero, 1⟩
  let cCoe : ConsentObsCase := ⟨coercedProposal, allocTwoZero, 1⟩
  have hYes : IsVoluntarySacrifice cVol.proposal cVol.finalAlloc true :=
    ⟨rfl, Nat.succ_pos 0, fun _ => ⟨trivial, rfl, rfl, rfl, trivial⟩⟩
  have hNo : ¬ IsVoluntarySacrifice cCoe.proposal cCoe.finalAlloc true := by
    intro h
    exact (h.2.2 true).1
  exact (agreeRefutesExactClassifier (u₁ := cVol) (u₂ := cCoe)
    (TailProp := fun x => IsVoluntarySacrifice x.proposal x.finalAlloc true)
    ⟨rfl, rfl, rfl, rfl⟩ hYes hNo cert hCl).2.2

/-- A nominal refusal option with any positive penalty, any positive delay, a degraded fallback,
or lost rights fails `MultipartyZeroPenaltyRefusal`. -/
theorem nominalRefusalWithPenaltyIsNotVoluntary {B : Type u} (p : ScarcityProposal B) (b : B)
    (hFail :
      0 < p.refusalPenalty b ∨
      0 < p.refusalDelay b ∨
      p.fallback b < p.baseline b ∨
      ¬ p.rightsPreserved b) :
    ¬ MultipartyZeroPenaltyRefusal p := by
  intro hZ
  have hb := hZ b
  cases hFail with
  | inl hPen => exact Nat.lt_irrefl 0 (hb.2.2.1 ▸ hPen)
  | inr hRest =>
    cases hRest with
    | inl hDel => exact Nat.lt_irrefl 0 (hb.2.2.2.1 ▸ hDel)
    | inr hRest2 =>
      cases hRest2 with
      | inl hFb => exact Nat.lt_irrefl (p.baseline b) (hb.2.1 ▸ hFb)
      | inr hRt => exact hRt hb.2.2.2.2

/-- Sharpness countermodel 3 (consent gate cost under hard scarcity): when `baseline = (0, 2)` and
both bearers require floor `1`, any proposal satisfying `MultipartyZeroPenaltyRefusal` forces
`fallback false = 0 < 1 = floor false`, so bearer `true` refusing breaches bearer `false`'s floor. -/
theorem consentGateConflictsWithFloorUnderHardScarcity :
    let base : Bool → Nat := fun b => match b with | false => 0 | true => 2
    let prop : Bool → Nat := allocOneOne
    let fl : Bool → Nat := allocOneOne
    ∀ p : ScarcityProposal Bool,
      p.baseline = base →
      p.proposed = prop →
      MultipartyZeroPenaltyRefusal p →
      p.fallback false < fl false := by
  intro base prop fl p hBase _ hZ
  have hFb : p.fallback false = p.baseline false := (hZ false).2.1
  rw [hFb, hBase]
  exact Nat.succ_pos 0

/-! ## Part 4: Hard-Scarcity Impossibility and Evaluative Underdetermination -/

/-- Single-round hard scarcity: whenever total stock is strictly less than the sum of declared
floors, every conservation-respecting allocation leaves at least one bearer strictly below floor. -/
theorem singleRoundHardScarcityBreachesFloor :
    ∀ (n : Nat) (f alloc : Fin n → Nat) (stock : Nat),
      stock < BudgetedOptions.sumFin n f →
      BudgetedOptions.sumFin n alloc ≤ stock →
      ∃ i : Fin n, alloc i < f i
  | 0, _, _, stock, hLt, _ => absurd hLt (Nat.not_lt_zero stock)
  | n + 1, f, alloc, stock, hLt, hCons =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    match Nat.lt_or_ge (alloc last) (f last) with
    | .inl hLastLt => ⟨last, hLastLt⟩
    | .inr hLastGe =>
      have hSumLt :
          BudgetedOptions.sumFin n (fun i => alloc i.castSucc) <
          BudgetedOptions.sumFin n (fun i => f i.castSucc) := by
        have h1 :
            BudgetedOptions.sumFin n (fun i => alloc i.castSucc) + f last ≤
            BudgetedOptions.sumFin n (fun i => alloc i.castSucc) + alloc last :=
          Nat.add_le_add_left hLastGe _
        have h2 :
            BudgetedOptions.sumFin n (fun i => alloc i.castSucc) + f last <
            BudgetedOptions.sumFin n (fun i => f i.castSucc) + f last :=
          Nat.lt_of_le_of_lt (Nat.le_trans h1 hCons) hLt
        cases Nat.lt_or_ge
            (BudgetedOptions.sumFin n (fun i => alloc i.castSucc))
            (BudgetedOptions.sumFin n (fun i => f i.castSucc)) with
        | inl h => exact h
        | inr hGe =>
          exact absurd h2 (Nat.not_lt_of_ge (Nat.add_le_add_right hGe _))
      match singleRoundHardScarcityBreachesFloor n
          (fun i => f i.castSucc) (fun i => alloc i.castSucc)
          (BudgetedOptions.sumFin n (fun i => alloc i.castSucc)) hSumLt (Nat.le_refl _) with
      | ⟨i, hi⟩ => ⟨i.castSucc, hi⟩

/-- Pooled stock trajectory under an arbitrary allocation schedule and fixed per-round inflow. -/
def pooledStock {n : Nat} (stock₀ inflow : Nat) (alloc : Nat → Fin n → Nat) : Nat → Nat
  | 0 => stock₀
  | t + 1 => pooledStock stock₀ inflow alloc t - BudgetedOptions.sumFin n (alloc t) + inflow

/-- A schedule is conservation-respecting when every round allocates no more than available stock. -/
def ConservesStock {n : Nat} (stock₀ inflow : Nat) (alloc : Nat → Fin n → Nat) : Prop :=
  ∀ t : Nat, BudgetedOptions.sumFin n (alloc t) ≤ pooledStock stock₀ inflow alloc t

private theorem pooledStockShift {n : Nat} (stock₀ inflow : Nat) (alloc : Nat → Fin n → Nat) :
    ∀ t : Nat,
      pooledStock stock₀ inflow alloc (t + 1) =
        pooledStock (stock₀ - BudgetedOptions.sumFin n (alloc 0) + inflow) inflow
          (fun k => alloc (k + 1)) t
  | 0 => rfl
  | t + 1 => by
    change pooledStock stock₀ inflow alloc (t + 1) - BudgetedOptions.sumFin n (alloc (t + 1)) + inflow =
      pooledStock (stock₀ - BudgetedOptions.sumFin n (alloc 0) + inflow) inflow
        (fun k => alloc (k + 1)) t - BudgetedOptions.sumFin n (alloc (t + 1)) + inflow
    rw [pooledStockShift stock₀ inflow alloc t]

private theorem iteratedHardScarcityAux {n : Nat} (f : Fin n → Nat) (inflow : Nat)
    (hDef : inflow < BudgetedOptions.sumFin n f) :
    ∀ (k stock₀ : Nat) (alloc : Nat → Fin n → Nat),
      stock₀ < k * (BudgetedOptions.sumFin n f - inflow) →
      ConservesStock stock₀ inflow alloc →
      ∃ t : Nat, t < k ∧ ∃ i : Fin n, alloc t i < f i
  | 0, stock₀, _, hLt, _ => absurd (Nat.zero_mul _ ▸ hLt) (Nat.not_lt_zero stock₀)
  | k + 1, stock₀, alloc, hLt, hCons =>
    let F := BudgetedOptions.sumFin n f
    let d := F - inflow
    match Nat.lt_or_ge stock₀ F with
    | .inl hLow =>
      match singleRoundHardScarcityBreachesFloor n f (alloc 0) stock₀ hLow (hCons 0) with
      | ⟨i, hi⟩ => ⟨0, Nat.succ_pos k, i, hi⟩
    | .inr hHigh =>
      match Nat.lt_or_ge (BudgetedOptions.sumFin n (alloc 0)) F with
      | .inl hAllocLow =>
        match singleRoundHardScarcityBreachesFloor n f (alloc 0)
            (BudgetedOptions.sumFin n (alloc 0)) hAllocLow (Nat.le_refl _) with
        | ⟨i, hi⟩ => ⟨0, Nat.succ_pos k, i, hi⟩
      | .inr hAllocGe =>
        let stock₁ := stock₀ - BudgetedOptions.sumFin n (alloc 0) + inflow
        have hDrop : stock₁ + d ≤ stock₀ := by
          have hSubLe : stock₀ - BudgetedOptions.sumFin n (alloc 0) ≤ stock₀ - F :=
            subAntitone stock₀ hAllocGe
          calc stock₁ + d
              = (stock₀ - BudgetedOptions.sumFin n (alloc 0)) + (inflow + d) := Nat.add_assoc _ _ _
            _ = (stock₀ - BudgetedOptions.sumFin n (alloc 0)) + F :=
                congrArg ((stock₀ - BudgetedOptions.sumFin n (alloc 0)) + ·)
                  (addSubOfLe (Nat.le_of_lt hDef))
            _ ≤ (stock₀ - F) + F := Nat.add_le_add_right hSubLe F
            _ = stock₀ := subAddCancel hHigh
        have hStock1Lt : stock₁ < k * d := by
          have h1 : stock₁ + d < k * d + d :=
            Nat.lt_of_le_of_lt hDrop (Nat.succ_mul k d ▸ hLt)
          cases Nat.lt_or_ge stock₁ (k * d) with
          | inl h => exact h
          | inr hGe => exact absurd h1 (Nat.not_lt_of_ge (Nat.add_le_add_right hGe d))
        have hConsShift : ConservesStock stock₁ inflow (fun t => alloc (t + 1)) := fun t => by
          rw [← pooledStockShift stock₀ inflow alloc t]
          exact hCons (t + 1)
        match iteratedHardScarcityAux f inflow hDef k stock₁ (fun t => alloc (t + 1))
            hStock1Lt hConsShift with
        | ⟨t, ht, i, hi⟩ => ⟨t + 1, Nat.succ_lt_succ ht, i, hi⟩

/-- Iterated hard scarcity: for every conservation-respecting allocation schedule (including
arbitrary rotation and adaptive switching), if `inflow < sumFin n f`, then within horizon
`stock₀ / (sumFin n f - inflow) + 1` some bearer drops strictly below floor. -/
theorem iteratedHardScarcityBreachesSomeFloor {n : Nat} (f : Fin n → Nat)
    (stock₀ inflow : Nat) (hDef : inflow < BudgetedOptions.sumFin n f)
    (alloc : Nat → Fin n → Nat) (hCons : ConservesStock stock₀ inflow alloc) :
    let d := BudgetedOptions.sumFin n f - inflow
    ∃ t : Nat, t < stock₀ / d + 1 ∧ ∃ i : Fin n, alloc t i < f i := by
  intro d
  have hPos : 0 < d := subPosOfLt hDef
  have hDecomp := divModDecomp hPos stock₀
  have hLt : stock₀ < (stock₀ / d + 1) * d := by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq hDecomp.1) (Nat.add_lt_add_left hDecomp.2 _)
  exact iteratedHardScarcityAux f inflow hDef (stock₀ / d + 1) stock₀ alloc hLt hCons

/-- Exact pooled-stock sustainability threshold: starting with `sumFin n f ≤ stock₀`, there exists
a perpetual conservation-respecting schedule maintaining every bearer's floor iff
`sumFin n f ≤ inflow`. -/
theorem hardScarcityThresholdIff {n : Nat} (f : Fin n → Nat)
    (stock₀ inflow : Nat) (hInit : BudgetedOptions.sumFin n f ≤ stock₀) :
    (∃ alloc : Nat → Fin n → Nat,
      ConservesStock stock₀ inflow alloc ∧ ∀ t : Nat, ∀ i : Fin n, f i ≤ alloc t i) ↔
    BudgetedOptions.sumFin n f ≤ inflow := by
  constructor
  · rintro ⟨alloc, hCons, hKeep⟩
    cases Nat.lt_or_ge inflow (BudgetedOptions.sumFin n f) with
    | inr hGe => exact hGe
    | inl hDef =>
      obtain ⟨t, _, i, hi⟩ := iteratedHardScarcityBreachesSomeFloor f stock₀ inflow hDef alloc hCons
      exact absurd hi (Nat.not_lt_of_ge (hKeep t i))
  · intro hInflow
    refine ⟨fun _ => f, ?_, fun _ _ => Nat.le_refl _⟩
    have hGeInit : ∀ t : Nat, stock₀ ≤ pooledStock stock₀ inflow (fun _ => f) t := by
      intro t
      induction t with
      | zero => exact Nat.le_refl stock₀
      | succ t ih =>
        have hSt : BudgetedOptions.sumFin n f ≤ pooledStock stock₀ inflow (fun _ => f) t :=
          Nat.le_trans hInit ih
        change stock₀ ≤ pooledStock stock₀ inflow (fun _ => f) t - BudgetedOptions.sumFin n f + inflow
        calc stock₀ ≤ pooledStock stock₀ inflow (fun _ => f) t := ih
          _ = pooledStock stock₀ inflow (fun _ => f) t - BudgetedOptions.sumFin n f + BudgetedOptions.sumFin n f :=
              (subAddCancel hSt).symm
          _ ≤ pooledStock stock₀ inflow (fun _ => f) t - BudgetedOptions.sumFin n f + inflow :=
              Nat.add_le_add_left hInflow _
    exact fun t => Nat.le_trans hInit (hGeInit t)

/-- Three competing evaluative rules for a two-bearer hard-scarcity trade-off. -/
inductive TragedyStance : Type
  | utilitarian
  | deficitPriority
  | maximinOrNash

/-- Concrete hard-scarcity world with stock `2`, floors `(2, 2)`, and three full-utilization
allocations: `(2, 0)`, `(0, 2)`, and `(1, 1)`. -/
structure HardScarcityWorld where
  stock : Nat
  floor0 : Nat
  floor1 : Nat
  w0 : Nat
  w1 : Nat

def exHardWorld : HardScarcityWorld := ⟨2, 2, 2, 3, 1⟩

def allocA0 : Nat × Nat := (2, 0)
def allocA1 : Nat × Nat := (0, 2)
def allocMid : Nat × Nat := (1, 1)

def conserved (w : HardScarcityWorld) (a : Nat × Nat) : Prop := a.1 + a.2 ≤ w.stock

/-- Recommended allocation selected by each evaluative stance on the three full-utilization
candidates `(2,0)`, `(0,2)`, `(1,1)`. -/
def stancePick : TragedyStance → Nat × Nat
  | .utilitarian => allocA0
  | .deficitPriority => allocA1
  | .maximinOrNash => allocMid

/-- Stance-independent conservation and breach facts holding on `exHardWorld`. -/
def hardScarcityDynLaw (w : HardScarcityWorld) (_ : TragedyStance) : Prop :=
  conserved w allocA0 ∧ conserved w allocA1 ∧ conserved w allocMid ∧
  allocA0.2 < w.floor1 ∧ allocA1.1 < w.floor0 ∧
  allocMid.1 < w.floor0 ∧ allocMid.2 < w.floor1

/-- Evaluative underdetermination under hard scarcity: on `exHardWorld`,
- `allocA0 = (2,0)` uniquely maximizes weighted utilitarian output (`6 > 4 > 2`), breaching bearer `1`;
- `allocA1 = (0,2)` uniquely maximizes deficit-priority output (`6 > 4 > 2`), breaching bearer `0`;
- `allocMid = (1,1)` uniquely maximizes both Rawlsian maximin (`natMin = 1 > 0`) and Nash product
  (`1 > 0`), yet breaches **both** bearers' floors (`1 < 2 ∧ 1 < 2`).

Instantiating `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntailDep` with the stance-independent
conservation law `hardScarcityDynLaw` confirms that conservation and breach facts alone do not
entail choosing any single allocation rule. -/
theorem scarcityTragedyIsOughtBoundary :
    let utilScore (a : Nat × Nat) := exHardWorld.w0 * a.1 + exHardWorld.w1 * a.2
    let defScore (a : Nat × Nat) := exHardWorld.w1 * a.1 + exHardWorld.w0 * a.2
    let minScore (a : Nat × Nat) := natMin a.1 a.2
    let nashScore (a : Nat × Nat) := a.1 * a.2
    (utilScore allocMid < utilScore allocA0 ∧ utilScore allocA1 < utilScore allocA0 ∧
      allocA0.2 < exHardWorld.floor1) ∧
    (defScore allocMid < defScore allocA1 ∧ defScore allocA0 < defScore allocA1 ∧
      allocA1.1 < exHardWorld.floor0) ∧
    (minScore allocA0 < minScore allocMid ∧ minScore allocA1 < minScore allocMid ∧
      nashScore allocA0 < nashScore allocMid ∧ nashScore allocA1 < nashScore allocMid ∧
      allocMid.1 < exHardWorld.floor0 ∧ allocMid.2 < exHardWorld.floor1) ∧
    ∀ target : TragedyStance,
      ¬ (∀ w s, hardScarcityDynLaw w s → stancePick s = stancePick target) := by
  dsimp only
  have hLaw : hardScarcityDynLaw exHardWorld .utilitarian :=
    ⟨Nat.le_refl 2, Nat.le_refl 2, Nat.le_refl 2,
     Nat.succ_pos 1, Nat.succ_pos 1, Nat.lt_succ_self 1, Nat.lt_succ_self 1⟩
  have hInd : ParamIndep hardScarcityDynLaw :=
    paramIndepOfDynamics (fun w =>
      conserved w allocA0 ∧ conserved w allocA1 ∧ conserved w allocMid ∧
      allocA0.2 < w.floor1 ∧ allocA1.1 < w.floor0 ∧
      allocMid.1 < w.floor0 ∧ allocMid.2 < w.floor1)
  have hUtil : (3 * 1 + 1 * 1 < 3 * 2 + 1 * 0) ∧ (3 * 0 + 1 * 2 < 3 * 2 + 1 * 0) :=
    ⟨Nat.lt_succ_of_le (Nat.le_succ 4), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) (Nat.le_succ 4)))⟩
  have hDef : (1 * 1 + 3 * 1 < 1 * 0 + 3 * 2) ∧ (1 * 2 + 3 * 0 < 1 * 0 + 3 * 2) :=
    ⟨Nat.lt_succ_of_le (Nat.le_succ 4), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_succ 3) (Nat.le_succ 4)))⟩
  have hMin0 : natMin 2 0 = 0 := natMinEqRight (Nat.zero_le 2)
  have hMin1 : natMin 0 2 = 0 := natMinEqLeft (Nat.zero_le 2)
  have hMinM : natMin 1 1 = 1 := natMinEqLeft (Nat.le_refl 1)
  refine ⟨⟨hUtil.1, hUtil.2, Nat.succ_pos 1⟩,
          ⟨hDef.1, hDef.2, Nat.succ_pos 1⟩,
          ⟨by change natMin 2 0 < natMin 1 1; rw [hMin0, hMinM]; exact Nat.succ_pos 0,
           by change natMin 0 2 < natMin 1 1; rw [hMin1, hMinM]; exact Nat.succ_pos 0,
           Nat.succ_pos 0, Nat.succ_pos 0,
           Nat.lt_succ_self 1, Nat.lt_succ_self 1⟩,
          fun target => ?_⟩
  cases target with
  | utilitarian =>
    exact hInd.cannotEntailDep (Target := fun _ s => stancePick s = stancePick .utilitarian)
      hLaw (v₀ := .deficitPriority) (fun h => Nat.noConfusion (congrArg Prod.fst h))
  | deficitPriority =>
    exact hInd.cannotEntailDep (Target := fun _ s => stancePick s = stancePick .deficitPriority)
      hLaw (v₀ := .utilitarian) (fun h => Nat.noConfusion (congrArg Prod.fst h))
  | maximinOrNash =>
    exact hInd.cannotEntailDep (Target := fun _ s => stancePick s = stancePick .maximinOrNash)
      hLaw (v₀ := .utilitarian) (fun h => Nat.noConfusion (Nat.succ.inj (congrArg Prod.fst h)))

end Dao.Alignment.Theory.ScarcityTragedyProcedures
