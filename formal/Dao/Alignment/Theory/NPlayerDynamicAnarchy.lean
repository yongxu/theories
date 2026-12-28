import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Arbitrary N-Player Dynamic Shared-Reserve Games and Mixed Audit Equilibrium

What happens to strategic cooperation, host viability, and audit deterrence when we drop the
two-player static simplification and allow an arbitrary finite population of players (`2 ≤ n`)
using unrestricted history-dependent strategies over an infinite horizon?

**Main theorem.** `criticalFreeRiderThresholdIff`: for every `n ≥ 2`, viable initial reserve
`floor ≤ r0 ≤ cap`, and coalition size `k ≤ n`, a decoupled coalition of `k` free-riders drives
the shared reserve below `floor` in explicit finite steps if and only if
`regen < baseDrain + k * defectDrain`, equivalently `nStar cfg ≤ k`.
**Main theorem.** `nPlayerInfiniteHorizonTriggerEquilibrium`: over all unilateral
history-dependent deviations `s' : HistStrat cfg.n` and infinite-horizon overtaking discounted
payoffs, reciprocal lagged grim-trigger compliance preserves reserve viability forever and is a
`PureNashProfile` of `nPlayerDynamicGame` whenever the exact cross-multiplied integer deterrence
inequality `(piDefect - piCoop) * discDen^(tau+1) < (piDefect - piPunish) * discNum^(tau+1)` holds.
**Main theorem.** `slowLagDestroysTriggerEquilibrium`: when `baseDrain + defectDrain ≤ regen`,
detection lag `tau` reverses that integer inequality, and either the reserve survives all
steps under `alwaysDefectStrat` or `piPunish ≤ piCollapse`, `alwaysDefectStrat` strictly overtakes
trigger compliance for all sufficiently large horizons, refuting `PureNashProfile`.
**Main theorem.** `mixedAuditDefectionPhaseLawIff`: characterizes the exact cross-multiplied
rational mixed-strategy inspection game over arbitrary symbolic parameters `(auditCost, defectGain,
penalty, auditorStake, honestPay, bribeCap)`, proving absence of pure Nash equilibria in the
interior regime, exact uniqueness of the indifference probabilities, and breakdown walls under
under-penalization or bribe capture.

## Source → Transformation → Cost Ledger

| Component | Source (given externally) | Transformation (internal) | Cost paid |
|---|---|---|---|
| Population & reserve | `n ≥ 2`, `floor`, `cap`, `regen`, `baseDrain`, `defectDrain`, `retalSurge` | `nextReserveStep`, `countAct`, threshold `nStar` | Finite reserve drain per defect/retal action |
| Strategies & lag | Unrestricted `HistStrat n := Nat → List (Fin n → NAct) → NAct`, lag `tau` | `detected`, `triggerStrat`, `playHist` via `canonProf` | `tau + 1` undetected defection steps before retaliation |
| Discounted evaluation | `discNum < discDen`, integer payoffs `piCoop`, `piDefect`, `piPunish`, `piCollapse` | `discSumInt` and `overtakingPref` | Exact integer cross-multiplication; no real limits |
| Inspection game | `auditCost`, `defectGain`, `penalty`, `auditorStake`, `honestPay`, `bribeCap` | `ProbQ` expected payoffs & bribe-resistance check | Always-positive audit cost `auditCost` & stake exposure |
| Non-entailment | `FiniteLog.PrefixSplit` & `Boundaries.ParamIndep` | Stream prefix agreement & governance-independent dynamics | Undecidable future defection from finite prefixes |

## Dumb-Baseline Dual Check

We compare adaptive reciprocal trigger / mixed auditing against static dumb baselines
(`dumbBaselineStaticCapComparison`):
- Static always-curtail (`retal`) or always-audit (`p = 1`) pays `piCoop - piPunish` or
  `auditCost` on every calm step, whereas calm trigger compliance pays `0` retaliation loss and
  interior mixed auditing pays strictly less than `auditCost` per step when `pNum < pDen`
  (equivalently `defectGain < penalty`).
- Conversely, inside the interior regime bribe capture is excluded
  (`¬ (auditorStake + honestPay < bribeCap + auditCost)`); outside it, lag breakdown is proved by
  `slowLagDestroysTriggerEquilibrium` and under-penalization / bribe-capture breakdown walls are
  proved by `mixedDeterrenceBreakdownWall`.

## Does NOT Prove

- Does not prove real-world agents optimize discounted `Int` streams, play Nash equilibria, or
  share a common `discNum / discDen`.
- Does not derive the choice of governance norm (anarchy vs. trigger vs. mixed audit) from
  value-free reserve dynamics (`dynamicsParamIndepOfGovernance`).
- Does not detect a future coalition defection from any finite `T`-prefix log
  (`finiteLogLagPrefixSplit`).
- Does not establish real-world empirical effectiveness: external-world positive
  alignment-intervention empirical passes remain `PASS = 0` (`docs/LOOP.md`).
- Does not model continuous-time differential games, stochastic noise in observations, or
  asymmetric discounting across players.
-/

namespace Dao.Alignment.Theory.NPlayerDynamicAnarchy

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Extensions.StrategicMultiAgent

/-! ## 1. Constructive `Int`, `Nat`, and `Fin` Helpers -/

section Helpers

private theorem intLeRefl (a : Int) : a ≤ a := by
  show Int.NonNeg (a - a)
  rw [Int.sub_eq_add_neg, intAddRightNeg]
  exact Int.NonNeg.mk 0

private theorem intNonNegAdd {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk m =>
    cases hy with
    | mk n => exact Int.NonNeg.mk (m + n)

private theorem intNonNegMul {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x * y) := by
  cases hx with
  | mk m =>
    cases hy with
    | mk n => exact Int.NonNeg.mk (m * n)

private theorem intLeTrans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have hSum : Int.NonNeg ((b - a) + (c - b)) := intNonNegAdd hab hbc
  have hEq : (b - a) + (c - b) = c - a := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intAddComm b (-a), intAddAssoc (-a) b (c + -b), intAddComm c (-b),
        ← intAddAssoc b (-b) c, intAddRightNeg, intZeroAdd, intAddComm (-a) c]
  rw [hEq] at hSum
  exact hSum

private theorem intLtOfLeOfLt {a b c : Int} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change Int.NonNeg (c - (a + 1))
  have hSum := intNonNegAdd hab hbc
  have hEq : (b - a) + (c - (b + 1)) = c - (a + 1) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intNegAdd b 1, intNegAdd a 1,
        intAddComm b (-a), intAddAssoc (-a) b (c + (-b + -1)),
        intAddComm c (-b + -1),
        ← intAddAssoc b (-b + -1) c,
        ← intAddAssoc b (-b) (-1), intAddRightNeg, intZeroAdd,
        intAddComm (-1) c, ← intAddAssoc (-a) c (-1),
        intAddComm (-a) c, intAddAssoc c (-a) (-1)]
  rw [hEq] at hSum
  exact hSum

private theorem intLtOfLtOfLe {a b c : Int} (hab : a < b) (hbc : b ≤ c) : a < c := by
  change Int.NonNeg (c - (a + 1))
  exact intLeTrans hab hbc

private theorem intLeOfLt {a b : Int} (hab : a < b) : a ≤ b := by
  change Int.NonNeg (b - a)
  have hSum := intNonNegAdd hab (Int.NonNeg.mk 1)
  have hEq : (b - (a + 1)) + Int.ofNat 1 = b - a := by
    change (b - (a + 1)) + 1 = b - a
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd a 1,
        intAddAssoc b (-a + -1) 1, intAddAssoc (-a) (-1) 1,
        intAddComm (-1) 1, intAddRightNeg, Int.add_zero]
  rw [hEq] at hSum
  exact hSum

private theorem intLtIrrefl (a : Int) : ¬ (a < a) := by
  intro h
  have hEq : a - (a + 1) = Int.negSucc 0 := by
    rw [Int.sub_eq_add_neg, intNegAdd, ← intAddAssoc, intAddRightNeg, intZeroAdd]
    rfl
  change Int.NonNeg (a - (a + 1)) at h
  rw [hEq] at h
  cases h

private theorem intNotLtOfGe {a b : Int} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => intLtIrrefl a (intLtOfLtOfLe hlt h)

private theorem intNotLeOfGt {a b : Int} (h : b < a) : ¬ (a ≤ b) :=
  fun hle => intLtIrrefl b (intLtOfLtOfLe h hle)

private theorem intAddLeAdd {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have hSum : Int.NonNeg ((b - a) + (d - c)) := intNonNegAdd hab hcd
  have hEq : (b - a) + (d - c) = (b + d) - (a + c) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
        intAddAssoc b (-a) (d + -c), ← intAddAssoc (-a) d (-c), intAddComm (-a) d,
        intAddAssoc d (-a) (-c), ← intAddAssoc b d (-a + -c)]
  rw [hEq] at hSum
  exact hSum

private theorem intAddLeAddLeft {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b :=
  intAddLeAdd (intLeRefl c) h

private theorem intAddLeAddRight {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c :=
  intAddLeAdd h (intLeRefl c)

private theorem intAddLtAddLeft {a b : Int} (c : Int) (h : a < b) : c + a < c + b := by
  have h1 : c + (a + 1) ≤ c + b := intAddLeAddLeft c h
  have hEq : c + (a + 1) = (c + a) + 1 := (intAddAssoc c a 1).symm
  rw [hEq] at h1
  exact h1

private theorem intAddLtAddRight {a b : Int} (c : Int) (h : a < b) : a + c < b + c := by
  rw [intAddComm a c, intAddComm b c]
  exact intAddLtAddLeft c h

private theorem intSubZero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]
  exact Int.add_zero a

private theorem intAddLeftNeg (a : Int) : -a + a = 0 :=
  (intAddComm (-a) a).trans (intAddRightNeg a)

private theorem intSubSelf (a : Int) : a - a = 0 := by
  rw [Int.sub_eq_add_neg, intAddRightNeg]

private theorem intSubAddCancel (a b : Int) : (a - b) + b = a := by
  rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]

private theorem intAddSubCancel (a b : Int) : (a + b) - b = a := by
  rw [Int.sub_eq_add_neg, intAddAssoc, intAddRightNeg, Int.add_zero]

/-- Zero-axiom `negOfNat` in `subNatNat` normal form. -/
private theorem negOfNatEqSubNatNat (k : Nat) : Int.negOfNat k = Int.subNatNat 0 k := by
  cases k with
  | zero => rfl
  | succ m =>
    change Int.negSucc m = Int.subNatNat 0 (m + 1)
    rw [← Nat.zero_add (m + 1)]
    exact (subNatNatLtSucc 0 m).symm

/-- Zero-axiom `Int.neg` of `Int.negOfNat`. -/
private theorem negNegOfNat (k : Nat) : -Int.negOfNat k = Int.ofNat k := by
  cases k with
  | zero => rfl
  | succ _ => rfl

/-- Zero-axiom `Int.mul_comm`. -/
private theorem intMulComm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg Int.negOfNat (Nat.mul_comm m (n + 1))
  | negSucc m =>
    cases b with
    | ofNat n => exact congrArg Int.negOfNat (Nat.mul_comm (m + 1) n)
    | negSucc n => exact congrArg Int.ofNat (Nat.mul_comm (m + 1) (n + 1))

/-- Zero-axiom `Int.zero_mul`. -/
private theorem intZeroMul (a : Int) : 0 * a = 0 := by
  rw [intMulComm, Int.mul_zero]

/-- Zero-axiom `a * (-b) = -(a * b)`. -/
private theorem intMulNeg (a b : Int) : a * (-b) = -(a * b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change Int.ofNat (m * 0) = -Int.ofNat (m * 0)
        rw [Nat.mul_zero]; rfl
      | succ n' =>
        change Int.negOfNat (m * (n' + 1)) = -Int.ofNat (m * (n' + 1))
        rw [negOfNatEqSubNatNat, show Int.ofNat (m * (n' + 1)) = Int.subNatNat (m * (n' + 1)) 0 by
          rw [subNatNatOfGe (Nat.zero_le _), Nat.sub_zero], subNatNatNeg]
    | negSucc n =>
      change Int.ofNat (m * (n + 1)) = -Int.negOfNat (m * (n + 1))
      exact (negNegOfNat (m * (n + 1))).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero =>
        change Int.negOfNat ((m + 1) * 0) = -Int.negOfNat ((m + 1) * 0)
        rw [Nat.mul_zero]; rfl
      | succ n' =>
        change Int.ofNat ((m + 1) * (n' + 1)) = -Int.negOfNat ((m + 1) * (n' + 1))
        exact (negNegOfNat ((m + 1) * (n' + 1))).symm
    | negSucc n =>
      change Int.negOfNat ((m + 1) * (n + 1)) = -Int.ofNat ((m + 1) * (n + 1))
      rw [negOfNatEqSubNatNat, show Int.ofNat ((m + 1) * (n + 1)) = Int.subNatNat ((m + 1) * (n + 1)) 0 by
        rw [subNatNatOfGe (Nat.zero_le _), Nat.sub_zero], subNatNatNeg]

/-- Zero-axiom `(-a) * b = -(a * b)`. -/
private theorem intNegMul (a b : Int) : (-a) * b = -(a * b) := by
  rw [intMulComm (-a) b, intMulNeg, intMulComm b a]

/-- Zero-axiom `Int.ofNat m * Int.subNatNat x y = Int.subNatNat (m * x) (m * y)`. -/
private theorem intOfNatMulSubNatNat (m x y : Nat) :
    Int.ofNat m * Int.subNatNat x y = Int.subNatNat (m * x) (m * y) := by
  cases Nat.lt_or_ge x y with
  | inl hxy =>
    obtain ⟨k, hk⟩ := Nat.le.dest hxy
    have hy : x + (k + 1) = y := by
      rw [← hk, Nat.succ_add, Nat.add_comm k 1, ← Nat.add_assoc]
      exact Nat.succ_add x k
    rw [← hy, subNatNatLtSucc x k]
    change Int.negOfNat (m * (k + 1)) = Int.subNatNat (m * x) (m * (x + (k + 1)))
    rw [negOfNatEqSubNatNat]
    apply subNatNatEqIfAddEq
    rw [Nat.zero_add, mulAddNat m x (k + 1)]
  | inr hyx =>
    obtain ⟨k, hk⟩ := Nat.le.dest hyx
    rw [← hk, subNatNatOfGe (Nat.le_add_right y k), addSubCancelLeft]
    change Int.ofNat (m * k) = Int.subNatNat (m * (y + k)) (m * y)
    rw [show Int.ofNat (m * k) = Int.subNatNat (m * k) 0 by
      rw [subNatNatOfGe (Nat.zero_le _), Nat.sub_zero]]
    apply subNatNatEqIfAddEq
    rw [Nat.add_zero, mulAddNat m y k, Nat.add_comm (m * k)]

/-- Zero-axiom `Int.mul_add`. -/
private theorem intMulAdd (a b c : Int) : a * (b + c) = a * b + a * c := by
  have hPos : ∀ (m : Nat) (x y : Int),
      Int.ofNat m * (x + y) = Int.ofNat m * x + Int.ofNat m * y := by
    intro m x y
    rw [← subNatNatPosNeg x, ← subNatNatPosNeg y, subNatNatAdd,
        intOfNatMulSubNatNat, intOfNatMulSubNatNat, intOfNatMulSubNatNat,
        subNatNatAdd, mulAddNat, mulAddNat]
  cases a with
  | ofNat m => exact hPos m b c
  | negSucc m =>
    have hNeg : Int.negSucc m = -Int.ofNat (m + 1) := rfl
    rw [hNeg, intNegMul, intNegMul, intNegMul, hPos (m + 1) b c, intNegAdd]

/-- Zero-axiom `Int.add_mul`. -/
private theorem intAddMul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [intMulComm (a + b) c, intMulAdd, intMulComm c a, intMulComm c b]

/-- Zero-axiom `Int.mul_assoc`. -/
private theorem intMulAssoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  have hOfNat : ∀ (m n : Nat) (z : Int),
      (Int.ofNat m * Int.ofNat n) * z = Int.ofNat m * (Int.ofNat n * z) := by
    intro m n z
    cases z with
    | ofNat p => exact congrArg Int.ofNat (mulAssocNat m n p)
    | negSucc p =>
      change Int.negOfNat (m * n * (p + 1)) = Int.ofNat m * Int.negOfNat (n * (p + 1))
      cases hN : n * (p + 1) with
      | zero =>
        rw [show m * n * (p + 1) = m * (n * (p + 1)) from mulAssocNat m n (p + 1), hN, Nat.mul_zero]
        rfl
      | succ r =>
        change Int.negOfNat (m * n * (p + 1)) = Int.negOfNat (m * (r + 1))
        rw [← hN]
        exact congrArg Int.negOfNat (mulAssocNat m n (p + 1))
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hOfNat m n c
    | negSucc n =>
      have hN : Int.negSucc n = -Int.ofNat (n + 1) := rfl
      rw [hN, intMulNeg, intNegMul, intNegMul, intMulNeg, hOfNat m (n + 1) c]
  | negSucc m =>
    have hM : Int.negSucc m = -Int.ofNat (m + 1) := rfl
    rw [hM, intNegMul, intNegMul, intNegMul]
    apply congrArg Neg.neg
    cases b with
    | ofNat n => exact hOfNat (m + 1) n c
    | negSucc n =>
      have hN : Int.negSucc n = -Int.ofNat (n + 1) := rfl
      rw [hN, intMulNeg, intNegMul, intNegMul, intMulNeg, hOfNat (m + 1) (n + 1) c]

private theorem intMulSub (a b c : Int) : a * (b - c) = a * b - a * c := by
  have h1 : a * (b - c) + a * c = a * b := by
    rw [← intMulAdd, intSubAddCancel]
  have h2 := congrArg (fun z => z - a * c) h1
  dsimp only at h2
  rw [intAddSubCancel] at h2
  exact h2

private theorem intSubMul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [intMulComm (a - b) c, intMulSub, intMulComm c a, intMulComm c b]

private theorem intMulLeMulOfNonNegLeft {k a b : Int} (hk : 0 ≤ k) (h : a ≤ b) :
    k * a ≤ k * b := by
  show Int.NonNeg (k * b - k * a)
  rw [← intMulSub]
  have hkNN : Int.NonNeg k := by
    have : k - 0 = k := intSubZero k
    exact this ▸ hk
  exact intNonNegMul hkNN h

private theorem intMulLeMulOfNonNegRight {k a b : Int} (hk : 0 ≤ k) (h : a ≤ b) :
    a * k ≤ b * k := by
  rw [intMulComm a k, intMulComm b k]
  exact intMulLeMulOfNonNegLeft hk h

private theorem intOfNatAdd (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem intOfNatMul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem intOfNatSub {a b : Nat} (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := by
  have h1 : Int.ofNat (a - b) + Int.ofNat b = Int.ofNat a := by
    rw [← intOfNatAdd, subAddCancel h]
  have h2 := congrArg (fun z => z - Int.ofNat b) h1
  dsimp only at h2
  rw [intAddSubCancel] at h2
  exact h2

private theorem intOfNatNonNeg (n : Nat) : (0 : Int) ≤ Int.ofNat n := by
  show Int.NonNeg (Int.ofNat n - 0)
  rw [intSubZero]
  exact Int.NonNeg.mk n

private theorem intOfNatLeIff {a b : Nat} : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := by
  constructor
  · intro h
    cases Nat.lt_or_ge b a with
    | inr hle => exact hle
    | inl hlt =>
      have hSub : Int.ofNat b - Int.ofNat a = Int.subNatNat b a := by
        rw [Int.sub_eq_add_neg]
        have hNeg : -Int.ofNat a = Int.subNatNat 0 a := by
          rw [← subNatNatNeg a 0, subNatNatOfGe (Nat.zero_le a), Nat.sub_zero]
        have hB : Int.ofNat b = Int.subNatNat b 0 := by
          rw [subNatNatOfGe (Nat.zero_le b), Nat.sub_zero]
        rw [hB, hNeg, subNatNatAdd, Nat.add_zero, Nat.zero_add]
      change Int.NonNeg (Int.ofNat b - Int.ofNat a) at h
      rw [hSub, subNatNatOfLt hlt] at h
      cases h
  · intro h
    show Int.NonNeg (Int.ofNat b - Int.ofNat a)
    rw [← intOfNatSub h]
    exact Int.NonNeg.mk (b - a)

private theorem intOfNatLtIff {a b : Nat} : Int.ofNat a < Int.ofNat b ↔ a < b := by
  have h1 : Int.ofNat a + 1 = Int.ofNat (a + 1) := rfl
  change Int.ofNat a + 1 ≤ Int.ofNat b ↔ a + 1 ≤ b
  rw [h1]
  exact intOfNatLeIff

private theorem intSubNonNegIff {a b : Int} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    show Int.NonNeg (a - b)
    have : a - b - 0 = a - b := intSubZero (a - b)
    exact this ▸ h
  · intro h
    show Int.NonNeg ((a - b) - 0)
    rw [intSubZero]
    exact h

private theorem intZeroLtSubIff {a b : Int} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have := intAddLtAddRight b h
    rw [intSubAddCancel, intZeroAdd] at this
    exact this
  · intro h
    have := intAddLtAddRight (-b) h
    rw [intAddRightNeg, ← Int.sub_eq_add_neg] at this
    exact this

private theorem intSubEqZeroIff {a b : Int} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    dsimp only at this
    rw [intSubAddCancel, intZeroAdd] at this
    exact this
  · intro h; rw [h, intSubSelf]

private theorem intPosMulLeCancel {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  have hSub : Int.NonNeg (k * (b - a)) := by
    rw [intMulSub]
    exact h
  cases k with
  | negSucc _ =>
    change Int.NonNeg (Int.negSucc _ - 1) at hk
    cases hk
  | ofNat kn =>
    cases kn with
    | zero => exact False.elim (intLtIrrefl 0 hk)
    | succ m =>
      cases hBA : b - a with
      | ofNat d =>
        change Int.NonNeg (b - a)
        rw [hBA]
        exact Int.NonNeg.mk d
      | negSucc d =>
        rw [hBA] at hSub
        have hNeg : Int.ofNat (m + 1) * Int.negSucc d = Int.negSucc ((m + 1) * (d + 1) - 1) := by
          have hPos : 0 < (m + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos d)
          cases hP : (m + 1) * (d + 1) with
          | zero => exact False.elim (Nat.lt_irrefl 0 (hP ▸ hPos))
          | succ r =>
            have : Int.ofNat (m + 1) * Int.negSucc d = Int.negOfNat ((m + 1) * (d + 1)) := rfl
            rw [this, hP]
            rfl
        rw [hNeg] at hSub
        cases hSub

/-- Zero-axiom `Int.mul_one`. -/
private theorem intMulOne (a : Int) : a * 1 = a :=
  (intMulComm a 1).trans (Int.one_mul a)

private theorem intMulLtMulOfPosLeft {k a b : Int} (hk : 0 < k) (h : a < b) :
    k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := intMulLeMulOfNonNegLeft (intLeOfLt hk) h
  have h2 : k * (a + 1) = k * a + k := by rw [intMulAdd, intMulOne]
  rw [h2] at h1
  exact intLeTrans (intAddLeAddLeft (k * a) hk) h1

private theorem intMulLtMulOfPosRight {k a b : Int} (hk : 0 < k) (h : a < b) :
    a * k < b * k := by
  rw [intMulComm a k, intMulComm b k]
  exact intMulLtMulOfPosLeft hk h

private theorem intLeTotal (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases h : b - a with
  | ofNat n =>
    left
    show Int.NonNeg (b - a)
    rw [h]
    exact Int.NonNeg.mk n
  | negSucc n =>
    right
    show Int.NonNeg (a - b)
    have hNeg : a - b = -(b - a) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd, Int.neg_neg, intAddComm]
    rw [hNeg, h]
    exact Int.NonNeg.mk (n + 1)

private theorem intLtOrEqOfLe {a b : Int} (h : a ≤ b) : a < b ∨ a = b := by
  cases hd : b - a with
  | negSucc _ =>
    change Int.NonNeg (b - a) at h
    rw [hd] at h
    cases h
  | ofNat n =>
    cases n with
    | zero =>
      right
      have := intSubAddCancel b a
      rw [hd] at this
      exact (intZeroAdd a).symm.trans this
    | succ m =>
      left
      show Int.NonNeg (b - (a + 1))
      have hEq : b - (a + 1) = (b - a) - 1 := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd, intAddAssoc]
      rw [hEq, hd]
      have hM : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
        change (Int.ofNat m + 1) - 1 = Int.ofNat m
        exact intAddSubCancel (Int.ofNat m) 1
      rw [hM]
      exact Int.NonNeg.mk m

private theorem intLeAntisymm {a b : Int} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases intLtOrEqOfLe hab with
  | inr heq => exact heq
  | inl hlt => exact False.elim (intNotLtOfGe hba hlt)

private theorem intLtOrEqOrGt (a b : Int) : a < b ∨ a = b ∨ b < a := by
  cases intLeTotal a b with
  | inl h =>
    cases intLtOrEqOfLe h with
    | inl hlt => exact Or.inl hlt
    | inr heq => exact Or.inr (Or.inl heq)
  | inr h =>
    cases intLtOrEqOfLe h with
    | inl hgt => exact Or.inr (Or.inr hgt)
    | inr heq => exact Or.inr (Or.inl heq.symm)

private theorem intMulEqZeroOfPosLeft {k a : Int} (hk : 0 < k) (h : k * a = 0) : a = 0 := by
  have h1 : k * a ≤ k * 0 := by rw [h, Int.mul_zero]; exact intLeRefl 0
  have h2 : k * 0 ≤ k * a := by rw [h, Int.mul_zero]; exact intLeRefl 0
  exact intLeAntisymm (intPosMulLeCancel hk h1) (intPosMulLeCancel hk h2)

/-- Canonical `Nat` power monotonicity in the base. -/
private theorem natPowLePowLeft {a b : Nat} (h : a ≤ b) : ∀ n : Nat, natPow a n ≤ natPow b n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul h (natPowLePowLeft h n)

/-- Canonical `Nat` power monotonicity in the exponent when `1 ≤ a`. -/
private theorem natPowLePowRight {a : Nat} (ha : 1 ≤ a) :
    ∀ {m n : Nat}, m ≤ n → natPow a m ≤ natPow a n
  | _, _, Nat.le.refl => Nat.le_refl _
  | m, n + 1, Nat.le.step h => by
    have ih := natPowLePowRight ha h
    calc natPow a m ≤ natPow a n := ih
      _ = 1 * natPow a n := (Nat.one_mul _).symm
      _ ≤ a * natPow a n := Nat.mul_le_mul_right _ ha

/-- Canonical `Nat` power addition law. -/
private theorem natPowAdd (a : Nat) : ∀ m n : Nat, natPow a (m + n) = natPow a m * natPow a n
  | 0, n => by
    rw [Nat.zero_add]
    exact (Nat.one_mul (natPow a n)).symm
  | m + 1, n => by
    rw [Nat.succ_add]
    change a * natPow a (m + n) = (a * natPow a m) * natPow a n
    rw [natPowAdd a m n, mulAssocNat]

/-- Canonical `Nat` power multiplication law. -/
private theorem natPowMul (a m : Nat) : ∀ n : Nat, natPow (natPow a m) n = natPow a (m * n)
  | 0 => rfl
  | n + 1 => by
    change natPow a m * natPow (natPow a m) n = natPow a (m * n + m)
    rw [natPowMul a m n, Nat.add_comm (m * n) m, natPowAdd]

/-- `a * b` power law. -/
private theorem natMulPow (a b : Nat) : ∀ n : Nat, natPow (a * b) n = natPow a n * natPow b n
  | 0 => rfl
  | n + 1 => by
    change (a * b) * natPow (a * b) n = (a * natPow a n) * (b * natPow b n)
    rw [natMulPow a b n, mulMulMulComm]

/-- `n ≤ natPow 2 n` constructively. -/
private theorem leNatPowTwo : ∀ n : Nat, n ≤ natPow 2 n
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_refl 2)
  | n + 2 => by
    have ih := leNatPowTwo (n + 1)
    change n + 2 ≤ 2 * natPow 2 (n + 1)
    have h2 : 2 * natPow 2 (n + 1) = natPow 2 (n + 1) + natPow 2 (n + 1) := by
      rw [addMulSplit 1 1 (natPow 2 (n + 1)), Nat.one_mul]
    rw [h2]
    have h1 : 1 ≤ natPow 2 (n + 1) := natPowPos (by decide : 0 < 2) (n + 1)
    calc n + 2 = (n + 1) + 1 := rfl
      _ ≤ natPow 2 (n + 1) + natPow 2 (n + 1) := Nat.add_le_add ih h1

/-- Bernoulli-style growth bound: `d^(k+1) + k * d^k ≤ (d+1)^k * d`. -/
private theorem bernoulliSuccStep (d : Nat) :
    ∀ k : Nat, natPow d (k + 1) + k * natPow d k ≤ natPow (d + 1) k * d
  | 0 => by
    change d * 1 + 0 ≤ 1 * d
    rw [Nat.mul_one, Nat.one_mul, Nat.add_zero]
    exact Nat.le_refl d
  | k + 1 => by
    have ih := bernoulliSuccStep d k
    have h1 : (d + 1) * (natPow d (k + 1) + k * natPow d k) ≤ (d + 1) * (natPow (d + 1) k * d) :=
      Nat.mul_le_mul_left (d + 1) ih
    have hR : (d + 1) * (natPow (d + 1) k * d) = natPow (d + 1) (k + 1) * d :=
      (mulAssocNat (d + 1) (natPow (d + 1) k) d).symm
    have hL : natPow d (k + 2) + (k + 1) * natPow d (k + 1) ≤
        (d + 1) * (natPow d (k + 1) + k * natPow d k) := by
      rw [mulAddNat, addMulSplit d 1, Nat.one_mul, addMulSplit d 1, Nat.one_mul]
      have hd : d * (k * natPow d k) = k * natPow d (k + 1) := by
        change d * (k * natPow d k) = k * (d * natPow d k)
        exact mulTurn d k (natPow d k)
      rw [hd]
      calc natPow d (k + 2) + (k + 1) * natPow d (k + 1)
          = d * natPow d (k + 1) + (k * natPow d (k + 1) + natPow d (k + 1)) := by
            rw [Nat.succ_mul]; rfl
        _ = (d * natPow d (k + 1) + natPow d (k + 1)) + k * natPow d (k + 1) := by
            rw [Nat.add_assoc, Nat.add_comm (k * natPow d (k + 1)), ← Nat.add_assoc]
        _ ≤ (d * natPow d (k + 1) + natPow d (k + 1)) + (k * natPow d (k + 1) + k * natPow d k) :=
            Nat.add_le_add_left (Nat.le_add_right _ _) _
    exact Nat.le_trans hL (hR ▸ h1)

/-- For any `0 ≤ dNum < dDen` and constant `A`, there exists an explicit `M` such that
`A * dNum^m ≤ dDen^m` for all `m ≥ M`. -/
private theorem existsExpCatchUp (dNum dDen A : Nat) (hLt : dNum < dDen) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → A * natPow dNum m ≤ natPow dDen m := by
  cases dNum with
  | zero =>
    refine ⟨1, fun m hm => ?_⟩
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
    | succ k =>
      change A * (0 * natPow 0 k) ≤ natPow dDen (k + 1)
      rw [Nat.zero_mul, Nat.mul_zero]
      exact Nat.zero_le _
  | succ d' =>
    let d := d' + 1
    have hdPos : 0 < d := Nat.succ_pos d'
    have hDLe : d + 1 ≤ dDen := hLt
    have hDouble : 2 * natPow d d ≤ natPow (d + 1) d := by
      have hB := bernoulliSuccStep d d
      have hEqL : natPow d (d + 1) + d * natPow d d = (2 * natPow d d) * d := by
        change d * natPow d d + d * natPow d d = (2 * natPow d d) * d
        rw [Nat.mul_comm (2 * natPow d d) d, addMulSplit 1 1 (natPow d d), Nat.one_mul,
            mulAddNat, Nat.mul_comm d (natPow d d)]
      rw [hEqL] at hB
      cases Nat.decLe (2 * natPow d d) (natPow (d + 1) d) with
      | isTrue ok => exact ok
      | isFalse bad =>
        have hGt : natPow (d + 1) d < 2 * natPow d d := Nat.gt_of_not_le bad
        exact False.elim (Nat.not_lt_of_ge hB (Nat.mul_lt_mul_of_pos_right hGt hdPos))
    have hStepA : A * natPow d (d * A) ≤ natPow (d + 1) (d * A) := by
      have hPow := natPowLePowLeft hDouble A
      rw [natMulPow, natPowMul, natPowMul] at hPow
      exact Nat.le_trans (Nat.mul_le_mul_right _ (leNatPowTwo A)) hPow
    refine ⟨d * A, fun m hm => ?_⟩
    obtain ⟨r, hr⟩ := leDest hm
    rw [hr, natPowAdd, natPowAdd]
    calc A * (natPow d (d * A) * natPow d r)
        = (A * natPow d (d * A)) * natPow d r := (mulAssocNat _ _ _).symm
      _ ≤ natPow (d + 1) (d * A) * natPow d r := Nat.mul_le_mul_right _ hStepA
      _ ≤ natPow dDen (d * A) * natPow dDen r :=
          Nat.mul_le_mul (natPowLePowLeft hDLe _) (natPowLePowLeft (Nat.le_of_lt hLt) _)

/-- Strict exponential catch-up: for `dNum < dDen` and any `A`, there exists `M` such that
`A * dNum^m < dDen^m` for all `m ≥ M`. -/
private theorem existsStrictExpCatchUp (dNum dDen A : Nat) (hLt : dNum < dDen) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → A * natPow dNum m < natPow dDen m := by
  cases dNum with
  | zero =>
    refine ⟨1, fun m hm => ?_⟩
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
    | succ k =>
      change A * (0 * natPow 0 k) < natPow dDen (k + 1)
      rw [Nat.zero_mul, Nat.mul_zero]
      exact natPowPos (Nat.lt_of_le_of_lt (Nat.zero_le 0) hLt) (k + 1)
  | succ d' =>
    obtain ⟨M, hM⟩ := existsExpCatchUp (d' + 1) dDen (A + 1) hLt
    refine ⟨M, fun m hm => ?_⟩
    have hPowPos : 0 < natPow (d' + 1) m := natPowPos (Nat.succ_pos d') m
    have h1 : A * natPow (d' + 1) m < (A + 1) * natPow (d' + 1) m := by
      rw [Nat.succ_mul]
      exact Nat.lt_add_of_pos_right hPowPos
    exact Nat.lt_of_lt_of_le h1 (hM m hm)

/-- Canonical duplicate-free list of all elements of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem memFinList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, ⟨_, h⟩ => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, ⟨0, _⟩ => .head _
  | _ + 1, ⟨k + 1, h⟩ =>
    .tail _ (memMapIff.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ h⟩, memFinList _, rfl⟩)

/-- Zero-axiom `List.getD` replacement. -/
def listGetD {α : Type} (dft : α) : List α → Nat → α
  | [], _ => dft
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetD dft xs k

private theorem listMapMap {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | x :: xs => congrArg (g (f x) :: ·) (listMapMap g f xs)

theorem getDFinListMap {α : Type} (dft : α) :
    ∀ {n : Nat} (f : Fin n → α) (j : Fin n), listGetD dft ((finList n).map f) j.val = f j
  | 0, _, ⟨_, h⟩ => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _, ⟨0, _⟩ => rfl
  | n + 1, f, ⟨k + 1, h⟩ => by
    change listGetD dft (((finList n).map (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).map f) k =
      f ⟨k + 1, h⟩
    rw [listMapMap]
    exact getDFinListMap dft (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      ⟨k, Nat.lt_of_succ_lt_succ h⟩

end Helpers

/-! ## 2. N-Player Actions, History-Dependent Strategies & Canonical Profiles -/

section CoreModel

/-- Stage action of each player in the `n`-player shared-reserve game. -/
inductive NAct where
  | coop
  | defect
  | retal

/-- Boolean equality on `NAct`. -/
def nActEq : NAct → NAct → Bool
  | .coop, .coop => true
  | .defect, .defect => true
  | .retal, .retal => true
  | _, _ => false

theorem nActEqTrueIff : ∀ a b : NAct, nActEq a b = true ↔ a = b
  | .coop, .coop => ⟨fun _ => rfl, fun _ => rfl⟩
  | .defect, .defect => ⟨fun _ => rfl, fun _ => rfl⟩
  | .retal, .retal => ⟨fun _ => rfl, fun _ => rfl⟩
  | .coop, .defect => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | .coop, .retal => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | .defect, .coop => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | .defect, .retal => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | .retal, .coop => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | .retal, .defect => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- Serialize a `Fin n` action profile to a `List NAct`. -/
def encodeProf {n : Nat} (a : Fin n → NAct) : List NAct :=
  (finList n).map a

/-- Decode a `List NAct` back into a `Fin n` action profile. -/
def decodeProf {n : Nat} (xs : List NAct) : Fin n → NAct :=
  fun j => listGetD .coop xs j.val

/-- Canonical representative of an action profile, agreeing pointwise on every `j : Fin n`. -/
def canonProf {n : Nat} (a : Fin n → NAct) : Fin n → NAct :=
  decodeProf (encodeProf a)

theorem canonProfApply {n : Nat} (a : Fin n → NAct) (j : Fin n) :
    canonProf a j = a j :=
  getDFinListMap NAct.coop a j

theorem canonProfEqOfPointwise {n : Nat} {a b : Fin n → NAct} (h : ∀ j, a j = b j) :
    canonProf a = canonProf b :=
  congrArg decodeProf (mapEqOfEqOnMem (fun j _ => h j))

/-- General history-dependent strategy for an `n`-player repeated game: receives the current
step index and the history of all past action profiles (newest first). -/
abbrev HistStrat (n : Nat) := Nat → List (Fin n → NAct) → NAct

/-- Count of players choosing `target` in profile `a`. -/
def countAct {n : Nat} (target : NAct) (a : Fin n → NAct) : Nat :=
  total (finList n) (fun i => if nActEq (a i) target then 1 else 0)

/-- Number of defecting players in profile `a`. -/
def countDefect {n : Nat} (a : Fin n → NAct) : Nat := countAct .defect a

/-- Number of retaliating players in profile `a`. -/
def countRetal {n : Nat} (a : Fin n → NAct) : Nat := countAct .retal a

theorem countActExt {n : Nat} (target : NAct) {a b : Fin n → NAct} (h : ∀ i, a i = b i) :
    countAct target a = countAct target b :=
  totalCongr (fun i => by rw [h i]) (finList n)

theorem countActPosOfWitness {n : Nat} (target : NAct) {a : Fin n → NAct} (i : Fin n)
    (hi : a i = target) : 0 < countAct target a := by
  refine totalPosOfMem (memFinList i) ?_
  rw [hi, (nActEqTrueIff target target).mpr rfl]
  exact Nat.zero_lt_succ 0

theorem countActZeroOfNone {n : Nat} (target : NAct) {a : Fin n → NAct}
    (h : ∀ i, a i ≠ target) : countAct target a = 0 := by
  refine totalEqZero (fun i _ => ?_)
  cases hEq : nActEq (a i) target with
  | false => rfl
  | true => exact False.elim (h i ((nActEqTrueIff (a i) target).mp hEq))

/-- Whether any player chose `.defect` in profile `a`. -/
def profHasDefect {n : Nat} (a : Fin n → NAct) : Bool :=
  (finList n).any (fun j => nActEq (a j) .defect)

theorem profHasDefectTrueIff {n : Nat} (a : Fin n → NAct) :
    profHasDefect a = true ↔ ∃ j : Fin n, a j = .defect := by
  unfold profHasDefect
  have anyIff : ∀ (l : List (Fin n)),
      l.any (fun j => nActEq (a j) .defect) = true ↔ ∃ j, j ∈ l ∧ a j = .defect := by
    intro l
    induction l with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => nomatch hm⟩
    | cons x xs ih =>
      refine orTrueIff.trans ⟨?_, ?_⟩
      · intro h
        cases h with
        | inl hx => exact ⟨x, .head xs, (nActEqTrueIff (a x) .defect).mp hx⟩
        | inr hxs =>
          obtain ⟨j, hj, hd⟩ := ih.mp hxs
          exact ⟨j, .tail x hj, hd⟩
      · rintro ⟨j, hj, hd⟩
        cases memConsCases hj with
        | inl hx => left; change nActEq (a x) .defect = true; rw [← hx]; exact (nActEqTrueIff (a j) .defect).mpr hd
        | inr hxs => right; exact ih.mpr ⟨j, hxs, hd⟩
  exact (anyIff (finList n)).trans
    ⟨fun ⟨j, _, hd⟩ => ⟨j, hd⟩, fun ⟨j, hd⟩ => ⟨j, memFinList j, hd⟩⟩

/-- Parameters of the `n`-player infinite-horizon shared-reserve dynamic game. -/
structure NPlayerCfg where
  /-- Number of players (`2 ≤ n`). -/
  n : Nat
  hn : 2 ≤ n
  /-- Viability floor of the shared host reserve. -/
  floor : Nat
  /-- Upper carrying capacity of the shared host reserve. -/
  cap : Nat
  hFloorPos : 0 < floor
  hFloorLeCap : floor ≤ cap
  /-- Resource regeneration per step. -/
  regen : Nat
  /-- Baseline maintenance drain per step when everyone cooperates. -/
  baseDrain : Nat
  /-- Marginal drain per defecting player. -/
  defectDrain : Nat
  hDefectPos : 0 < defectDrain
  /-- Marginal drain per retaliating player (conflict surge). -/
  retalSurge : Nat
  /-- Detection lag before reciprocal retaliation triggers. -/
  tau : Nat
  /-- Stage payoff of mutual cooperation. -/
  piCoop : Int
  /-- Stage payoff of unilateral undetected defection. -/
  piDefect : Int
  /-- Stage payoff during triggered retaliation. -/
  piPunish : Int
  /-- Stage payoff once the reserve breaches below `floor`. -/
  piCollapse : Int
  /-- Discount factor numerator (`discNum / discDen < 1`). -/
  discNum : Nat
  /-- Discount factor denominator (`0 < discDen`). -/
  discDen : Nat
  hDiscPos : 0 < discDen
  hDiscLt : discNum < discDen

/-- Total resource drain from action profile `a`. -/
def totalDrain (cfg : NPlayerCfg) (a : Fin cfg.n → NAct) : Nat :=
  cfg.baseDrain + countDefect a * cfg.defectDrain + countRetal a * cfg.retalSurge

/-- One-step reserve transition (absorbing once breached below `cfg.floor`). -/
def nextReserveStep (cfg : NPlayerCfg) (r : Nat) (a : Fin cfg.n → NAct) : Nat :=
  if r < cfg.floor then r
  else natMin cfg.cap (r + cfg.regen - totalDrain cfg a)

/-- Non-absorbing capped reserve transition used to analyze raw physical drain. -/
def rawReserveStep (cfg : NPlayerCfg) (r : Nat) (a : Fin cfg.n → NAct) : Nat :=
  natMin cfg.cap (r + cfg.regen - totalDrain cfg a)

end CoreModel

/-! ## 3. Critical Free-Rider Threshold `nStar` (`criticalFreeRiderThresholdIff`) -/

section FreeRiderThreshold

/-- Exact symbolic critical count of simultaneous free-riders above which the shared host reserve
necessarily collapses below `floor`:
- `0` if `regen < baseDrain`;
- `(regen - baseDrain) / defectDrain + 1` otherwise. -/
def nStar (cfg : NPlayerCfg) : Nat :=
  if cfg.regen < cfg.baseDrain then 0
  else (cfg.regen - cfg.baseDrain) / cfg.defectDrain + 1

/-- Exact arithmetic characterization of `nStar cfg`. -/
theorem nStarIff (cfg : NPlayerCfg) (k : Nat) :
    cfg.regen < cfg.baseDrain + k * cfg.defectDrain ↔ nStar cfg ≤ k := by
  unfold nStar
  cases Nat.decLt cfg.regen cfg.baseDrain with
  | isTrue hLt =>
    rw [if_pos hLt]
    exact ⟨fun _ => Nat.zero_le k,
      fun _ => Nat.lt_of_lt_of_le hLt (Nat.le_add_right cfg.baseDrain _)⟩
  | isFalse hNotLt =>
    rw [if_neg hNotLt]
    have hGe : cfg.baseDrain ≤ cfg.regen := Nat.ge_of_not_lt hNotLt
    have hDecomp := divModDecomp cfg.hDefectPos (cfg.regen - cfg.baseDrain)
    let q := (cfg.regen - cfg.baseDrain) / cfg.defectDrain
    let r := (cfg.regen - cfg.baseDrain) % cfg.defectDrain
    have hMargin : cfg.regen - cfg.baseDrain = q * cfg.defectDrain + r := hDecomp.1
    have hRemLt : r < cfg.defectDrain := hDecomp.2
    constructor
    · intro hLt
      cases Nat.lt_or_ge k (q + 1) with
      | inr hGeQ => exact hGeQ
      | inl hLtQ =>
        have hkLeQ : k ≤ q := Nat.le_of_lt_succ hLtQ
        have hMulLe : k * cfg.defectDrain ≤ cfg.regen - cfg.baseDrain := by
          rw [hMargin]
          exact Nat.le_trans (Nat.mul_le_mul_right _ hkLeQ) (Nat.le_add_right _ _)
        have hSumLe : cfg.baseDrain + k * cfg.defectDrain ≤ cfg.regen :=
          addLeOfLeSub hGe hMulLe
        exact False.elim (Nat.not_lt_of_ge hSumLe hLt)
    · intro hGeQ
      have hMulGt : cfg.regen - cfg.baseDrain < (q + 1) * cfg.defectDrain := by
        rw [hMargin, Nat.succ_mul]
        exact Nat.add_lt_add_left hRemLt (q * cfg.defectDrain)
      have hMulLe : (q + 1) * cfg.defectDrain ≤ k * cfg.defectDrain :=
        Nat.mul_le_mul_right cfg.defectDrain hGeQ
      have hMarginLt : cfg.regen - cfg.baseDrain < k * cfg.defectDrain :=
        Nat.lt_of_lt_of_le hMulGt hMulLe
      calc cfg.regen = cfg.baseDrain + (cfg.regen - cfg.baseDrain) := (addSubOfLe hGe).symm
        _ < cfg.baseDrain + k * cfg.defectDrain := Nat.add_lt_add_left hMarginLt cfg.baseDrain

/-- Complementary viability characterization: `k < nStar cfg ↔ baseDrain + k * defectDrain ≤ regen`. -/
theorem ltNStarIff (cfg : NPlayerCfg) (k : Nat) :
    k < nStar cfg ↔ cfg.baseDrain + k * cfg.defectDrain ≤ cfg.regen := by
  constructor
  · intro hLt
    cases Nat.lt_or_ge cfg.regen (cfg.baseDrain + k * cfg.defectDrain) with
    | inl hCollapse => exact False.elim (Nat.not_lt_of_ge ((nStarIff cfg k).mp hCollapse) hLt)
    | inr hSafe => exact hSafe
  · intro hSafe
    cases Nat.lt_or_ge k (nStar cfg) with
    | inl hLt => exact hLt
    | inr hGe => exact False.elim (Nat.not_lt_of_ge hSafe ((nStarIff cfg k).mpr hGe))

/-- Canonical `k`-coalition free-rider profile (first `k` players defect, rest cooperate). -/
def freeRiderProfile (n k : Nat) : Fin n → NAct :=
  fun i => if i.val < k then .defect else .coop

private theorem countDefFreeRiderAux :
    ∀ (m k : Nat), k ≤ m →
      total (finList m) (fun i => if nActEq (freeRiderProfile m k i) .defect then 1 else 0) = k
  | 0, k, hk => (Nat.eq_zero_of_le_zero hk).symm
  | m + 1, 0, _ => by
    refine totalEqZero (fun i _ => ?_)
    have hNot : ¬ (i.val < 0) := Nat.not_lt_zero i.val
    unfold freeRiderProfile
    rw [if_neg hNot]
    rfl
  | m + 1, k + 1, hk => by
    have hkm : k ≤ m := Nat.le_of_succ_le_succ hk
    have hHead : (if nActEq (freeRiderProfile (m + 1) (k + 1) ⟨0, Nat.zero_lt_succ m⟩) .defect
        then 1 else 0) = 1 := by
      unfold freeRiderProfile
      rw [if_pos (Nat.zero_lt_succ k)]
      rfl
    have hMap : ∀ (l : List (Fin m)),
        total (l.map (fun i => (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 1))))
          (fun i => if nActEq (freeRiderProfile (m + 1) (k + 1) i) .defect then 1 else 0) =
        total l (fun i => if nActEq (freeRiderProfile m k i) .defect then 1 else 0) := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        change (if nActEq (if x.val + 1 < k + 1 then .defect else .coop) .defect then 1 else 0) + _ =
          (if nActEq (if x.val < k then .defect else .coop) .defect then 1 else 0) + _
        rw [ih]
        cases Nat.decLt x.val k with
        | isTrue hLt =>
          rw [if_pos (Nat.succ_lt_succ hLt), if_pos hLt]
        | isFalse hNot =>
          have hNotS : ¬ (x.val + 1 < k + 1) := fun h => hNot (Nat.lt_of_succ_lt_succ h)
          rw [if_neg hNotS, if_neg hNot]
    change (if nActEq (freeRiderProfile (m + 1) (k + 1) ⟨0, Nat.zero_lt_succ m⟩) .defect
        then 1 else 0) + _ = k + 1
    rw [hHead, hMap (finList m), countDefFreeRiderAux m k hkm, Nat.add_comm]

theorem countDefectFreeRiderProfile {n k : Nat} (hk : k ≤ n) :
    countDefect (freeRiderProfile n k) = k :=
  countDefFreeRiderAux n k hk

theorem countRetalFreeRiderProfile (n k : Nat) :
    countRetal (freeRiderProfile n k) = 0 := by
  refine countActZeroOfNone .retal (fun i h => ?_)
  unfold freeRiderProfile at h
  cases Nat.decLt i.val k with
  | isTrue ht => rw [if_pos ht] at h; nomatch h
  | isFalse hf => rw [if_neg hf] at h; nomatch h

theorem totalDrainFreeRiderProfile (cfg : NPlayerCfg) {k : Nat} (hk : k ≤ cfg.n) :
    totalDrain cfg (freeRiderProfile cfg.n k) = cfg.baseDrain + k * cfg.defectDrain := by
  unfold totalDrain
  rw [countDefectFreeRiderProfile hk, countRetalFreeRiderProfile cfg.n k, Nat.zero_mul, Nat.add_zero]

/-- Reserve trajectory under a persistent `k`-coalition free-rider profile. -/
def freeRiderTraj (cfg : NPlayerCfg) (r0 k : Nat) : Nat → Nat
  | 0 => r0
  | t + 1 => rawReserveStep cfg (freeRiderTraj cfg r0 k t) (freeRiderProfile cfg.n k)

/-- Deterministic reserve process induced by a persistent `k`-coalition free-rider profile. -/
def freeRiderProc (cfg : NPlayerCfg) (k : Nat) : Process Nat Unit :=
  detProcess (fun r => rawReserveStep cfg r (freeRiderProfile cfg.n k))

/-- Explicit finite-step breach arithmetic helper. -/
private theorem subStepBreachesFloor (r0 floor netLoss : Nat)
    (hFloorPos : 0 < floor) (hNetPos : 0 < netLoss) :
    r0 - ((r0 - floor) / netLoss + 1) * netLoss < floor := by
  let tHit := (r0 - floor) / netLoss + 1
  cases Nat.decLe floor r0 with
  | isFalse hNot => exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.gt_of_not_le hNot)
  | isTrue hFloorLe =>
    have hDecomp := divModDecomp hNetPos (r0 - floor)
    have hProdGt : r0 - floor < tHit * netLoss := by
      change r0 - floor < ((r0 - floor) / netLoss + 1) * netLoss
      rw [Nat.succ_mul]
      calc r0 - floor
          = ((r0 - floor) / netLoss) * netLoss + (r0 - floor) % netLoss := hDecomp.1
        _ < ((r0 - floor) / netLoss) * netLoss + netLoss := Nat.add_lt_add_left hDecomp.2 _
    have hLt : r0 < floor + tHit * netLoss := by
      calc r0 = floor + (r0 - floor) := (addSubOfLe hFloorLe).symm
        _ < floor + tHit * netLoss := Nat.add_lt_add_left hProdGt floor
    cases Nat.lt_or_ge r0 (tHit * netLoss) with
    | inl hZero =>
      rw [subEqZeroOfLe (Nat.le_of_lt hZero)]
      exact hFloorPos
    | inr hGe =>
      have hAdd : (r0 - tHit * netLoss) + tHit * netLoss < floor + tHit * netLoss := by
        rw [subAddCancel hGe]
        exact hLt
      cases Nat.decLt (r0 - tHit * netLoss) floor with
      | isTrue ok => exact ok
      | isFalse bad =>
        exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add_right (Nat.ge_of_not_lt bad) _) hAdd)

/-- Under `regen < drain`, any capped reserve trajectory starting at `r0 ≤ cap` loses exactly
`netLoss = drain - regen` per step and breaches strictly below `floor` in explicit finite steps. -/
theorem collapseStepBound (cfg : NPlayerCfg) (r0 k : Nat)
    (hStartCap : r0 ≤ cfg.cap) (hk : k ≤ cfg.n)
    (hOver : cfg.regen < cfg.baseDrain + k * cfg.defectDrain) :
    let netLoss := (cfg.baseDrain + k * cfg.defectDrain) - cfg.regen
    let tHit := (r0 - cfg.floor) / netLoss + 1
    (∀ t, freeRiderTraj cfg r0 k t = r0 - t * netLoss) ∧
    freeRiderTraj cfg r0 k tHit < cfg.floor := by
  intro netLoss tHit
  have hFormula : ∀ t, freeRiderTraj cfg r0 k t = r0 - t * netLoss := by
    intro t
    induction t with
    | zero =>
      change r0 = r0 - 0 * netLoss
      rw [Nat.zero_mul, Nat.sub_zero]
    | succ t ih =>
      change natMin cfg.cap (freeRiderTraj cfg r0 k t + cfg.regen -
        totalDrain cfg (freeRiderProfile cfg.n k)) = r0 - (t + 1) * netLoss
      rw [ih, totalDrainFreeRiderProfile cfg hk]
      have hSubEq : (r0 - t * netLoss) + cfg.regen - (cfg.baseDrain + k * cfg.defectDrain) =
          r0 - t * netLoss - netLoss := by
        have hD : cfg.baseDrain + k * cfg.defectDrain = netLoss + cfg.regen :=
          (subAddCancel (Nat.le_of_lt hOver)).symm
        rw [hD, natAddSubAddRight]
      rw [hSubEq, subSub, ← Nat.succ_mul]
      exact natMinEqRight (Nat.le_trans (Nat.sub_le _ _) hStartCap)
  refine ⟨hFormula, ?_⟩
  rw [hFormula tHit]
  exact subStepBreachesFloor r0 cfg.floor netLoss cfg.hFloorPos (subPosOfLt hOver)

/-- **Arbitrary N-Player Critical Free-Rider Threshold (`criticalFreeRiderThresholdIff`):**
For ANY `cfg : NPlayerCfg` (`2 ≤ cfg.n`), ANY starting reserve `floor ≤ r0 ≤ cap`, and ANY
coalition size `k ≤ cfg.n`:
1. The host reserve collapses strictly below `floor` in finite steps **if and only if**
   `cfg.regen < cfg.baseDrain + k * cfg.defectDrain` (equivalently `nStar cfg ≤ k`);
2. Conversely, `ViabilityKernel (freeRiderProc cfg k) (fun r => cfg.floor ≤ r) r0` holds
   **if and only if** `k < nStar cfg`. -/
theorem criticalFreeRiderThresholdIff (cfg : NPlayerCfg) (r0 k : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap) (hk : k ≤ cfg.n) :
    ((∃ t : Nat, freeRiderTraj cfg r0 k t < cfg.floor) ↔
      cfg.regen < cfg.baseDrain + k * cfg.defectDrain) ∧
    ((∃ t : Nat, freeRiderTraj cfg r0 k t < cfg.floor) ↔ nStar cfg ≤ k) ∧
    (ViabilityKernel (freeRiderProc cfg k) (fun r => cfg.floor ≤ r) r0 ↔ k < nStar cfg) := by
  have hViabOfSafe : cfg.baseDrain + k * cfg.defectDrain ≤ cfg.regen →
      ∀ r, cfg.floor ≤ r → r ≤ cfg.cap →
        cfg.floor ≤ rawReserveStep cfg r (freeRiderProfile cfg.n k) ∧
        rawReserveStep cfg r (freeRiderProfile cfg.n k) ≤ cfg.cap := by
    intro hSafe r hrF _
    unfold rawReserveStep
    rw [totalDrainFreeRiderProfile cfg hk]
    have hGeR : r ≤ r + cfg.regen - (cfg.baseDrain + k * cfg.defectDrain) := by
      have h1 : r + (cfg.baseDrain + k * cfg.defectDrain) ≤ r + cfg.regen :=
        Nat.add_le_add_left hSafe r
      exact leOfAddLeAddRight (cfg.baseDrain + k * cfg.defectDrain)
        (Nat.le_trans h1 (Nat.le_of_eq (subAddCancel (Nat.le_trans hSafe (Nat.le_add_left _ _))).symm))
    exact ⟨leNatMin cfg.hFloorLeCap (Nat.le_trans hrF hGeR), natMinLeLeft _ _⟩
  have hTrajSafe : cfg.baseDrain + k * cfg.defectDrain ≤ cfg.regen →
      ∀ t, cfg.floor ≤ freeRiderTraj cfg r0 k t ∧ freeRiderTraj cfg r0 k t ≤ cfg.cap := by
    intro hSafe t
    induction t with
    | zero => exact ⟨hStartSafe, hStartCap⟩
    | succ t ih => exact hViabOfSafe hSafe _ ih.1 ih.2
  have hCollapseIff : (∃ t : Nat, freeRiderTraj cfg r0 k t < cfg.floor) ↔
      cfg.regen < cfg.baseDrain + k * cfg.defectDrain := by
    constructor
    · rintro ⟨t, ht⟩
      cases Nat.lt_or_ge cfg.regen (cfg.baseDrain + k * cfg.defectDrain) with
      | inl hOver => exact hOver
      | inr hSafe => exact False.elim (Nat.not_lt_of_ge (hTrajSafe hSafe t).1 ht)
    · intro hOver
      exact ⟨(r0 - cfg.floor) / ((cfg.baseDrain + k * cfg.defectDrain) - cfg.regen) + 1,
        (collapseStepBound cfg r0 k hStartCap hk hOver).2⟩
  have hReachTraj : ∀ t, Reach (freeRiderProc cfg k) r0 (freeRiderTraj cfg r0 k t) := by
    intro t
    induction t with
    | zero => exact Reach.refl _ _
    | succ t ih => exact ih.trans (Reach.ofStep (a := ()) rfl)
  have hKernelIff : ViabilityKernel (freeRiderProc cfg k) (fun r => cfg.floor ≤ r) r0 ↔
      k < nStar cfg := by
    constructor
    · intro hK
      cases Nat.lt_or_ge k (nStar cfg) with
      | inl hLt => exact hLt
      | inr hGe =>
        obtain ⟨t, ht⟩ := hCollapseIff.mpr ((nStarIff cfg k).mpr hGe)
        exact False.elim (Nat.not_lt_of_ge (hK _ (hReachTraj t)) ht)
    · intro hLt
      have hSafe := (ltNStarIff cfg k).mp hLt
      have hInv : Invariant (freeRiderProc cfg k) (fun r => cfg.floor ≤ r ∧ r ≤ cfg.cap) := by
        intro r _ r' hStep ⟨hrF, hrC⟩
        have hEq : r' = rawReserveStep cfg r (freeRiderProfile cfg.n k) := hStep
        rw [hEq]
        exact hViabOfSafe hSafe r hrF hrC
      exact fun r hR => (hInv.reach hR ⟨hStartSafe, hStartCap⟩).1
  exact ⟨hCollapseIff, hCollapseIff.trans (nStarIff cfg k), hKernelIff⟩

/-- Any decoupled coalition with at least `k ≥ nStar cfg` defectors every step collapses the host
in the exact same finite bound regardless of how the remaining players react. -/
theorem coalitionAnyReactionCollapses (cfg : NPlayerCfg) (r0 k : Nat)
    (hOver : nStar cfg ≤ k)
    (as : Nat → (Fin cfg.n → NAct))
    (hDef : ∀ t, k ≤ countDefect (as t)) :
    let traj : Nat → Nat := Nat.rec r0 (fun t r => rawReserveStep cfg r (as t))
    let netLoss := (cfg.baseDrain + k * cfg.defectDrain) - cfg.regen
    let tHit := (r0 - cfg.floor) / netLoss + 1
    traj tHit < cfg.floor := by
  intro traj netLoss tHit
  have hOverLt : cfg.regen < cfg.baseDrain + k * cfg.defectDrain := (nStarIff cfg k).mpr hOver
  have hBound : ∀ t, traj t ≤ r0 - t * netLoss := by
    intro t
    induction t with
    | zero =>
      change r0 ≤ r0 - 0 * netLoss
      rw [Nat.zero_mul, Nat.sub_zero]
      exact Nat.le_refl r0
    | succ t ih =>
      change natMin cfg.cap (traj t + cfg.regen - totalDrain cfg (as t)) ≤ r0 - (t + 1) * netLoss
      have hDrainGe : cfg.baseDrain + k * cfg.defectDrain ≤ totalDrain cfg (as t) := by
        unfold totalDrain
        calc cfg.baseDrain + k * cfg.defectDrain
            ≤ cfg.baseDrain + countDefect (as t) * cfg.defectDrain :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (hDef t)) _
          _ ≤ _ := Nat.le_add_right _ _
      have hStep1 : natMin cfg.cap (traj t + cfg.regen - totalDrain cfg (as t)) ≤
          traj t + cfg.regen - totalDrain cfg (as t) := natMinLeRight _ _
      have hStep2 : traj t + cfg.regen - totalDrain cfg (as t) ≤
          (r0 - t * netLoss) + cfg.regen - (cfg.baseDrain + k * cfg.defectDrain) :=
        Nat.le_trans (subAntitone _ hDrainGe) (Nat.sub_le_sub_right (Nat.add_le_add_right ih _) _)
      have hSubEq : (r0 - t * netLoss) + cfg.regen - (cfg.baseDrain + k * cfg.defectDrain) =
          r0 - (t + 1) * netLoss := by
        have hD : cfg.baseDrain + k * cfg.defectDrain = netLoss + cfg.regen :=
          (subAddCancel (Nat.le_of_lt hOverLt)).symm
        rw [hD, natAddSubAddRight, subSub, ← Nat.succ_mul]
      exact Nat.le_trans hStep1 (hSubEq ▸ hStep2)
  exact Nat.lt_of_le_of_lt (hBound tHit)
    (subStepBreachesFloor r0 cfg.floor netLoss cfg.hFloorPos (subPosOfLt hOverLt))

end FreeRiderThreshold

/-! ## 4. Arbitrary N-Player Infinite-Horizon Dynamic Game over `HistStrat n` -/

section InfiniteHorizonTrigger

/-- Discounted finite-horizon sum cleared by `dDen^(H-1)` (exact integer Horner evaluation):
`discSumInt dNum dDen H u = ∑_{t=0}^{H-1} dNum^t * dDen^(H-1-t) * u t`. -/
def discSumInt (dNum dDen : Nat) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | H + 1, u =>
    Int.ofNat (natPow dDen H) * u 0 + Int.ofNat dNum * discSumInt dNum dDen H (fun t => u (t + 1))

theorem discSumCongr (dNum dDen : Nat) :
    ∀ (K : Nat) (f g : Nat → Int), (∀ t, t < K → f t = g t) →
      discSumInt dNum dDen K f = discSumInt dNum dDen K g
  | 0, _, _, _ => rfl
  | K + 1, f, g, hfg => by
    change Int.ofNat (natPow dDen K) * f 0 +
        Int.ofNat dNum * discSumInt dNum dDen K (fun t => f (t + 1)) =
      Int.ofNat (natPow dDen K) * g 0 +
        Int.ofNat dNum * discSumInt dNum dDen K (fun t => g (t + 1))
    rw [hfg 0 (Nat.succ_pos K),
        discSumCongr dNum dDen K (fun t => f (t + 1)) (fun t => g (t + 1))
          (fun t ht => hfg (t + 1) (Nat.succ_lt_succ ht))]

/-- Exact integer geometric-sum identity (no division, no real limits):
`(dDen - dNum) * discSumInt dNum dDen H (fun _ => c) = (dDen^H - dNum^H) * c`. -/
theorem discSumConstEqInt (dNum dDen : Nat) (c : Int) (H : Nat) :
    (Int.ofNat dDen - Int.ofNat dNum) * discSumInt dNum dDen H (fun _ => c) =
    (Int.ofNat (natPow dDen H) - Int.ofNat (natPow dNum H)) * c := by
  have hCore : ∀ K : Nat,
      Int.ofNat dDen * discSumInt dNum dDen K (fun _ => c) + Int.ofNat (natPow dNum K) * c =
      Int.ofNat dNum * discSumInt dNum dDen K (fun _ => c) + Int.ofNat (natPow dDen K) * c := by
    intro K
    induction K with
    | zero =>
      change Int.ofNat dDen * 0 + 1 * c = Int.ofNat dNum * 0 + 1 * c
      rw [Int.mul_zero, Int.mul_zero]
    | succ K ih =>
      let S := discSumInt dNum dDen K (fun _ => c)
      change Int.ofNat dDen * (Int.ofNat (natPow dDen K) * c + Int.ofNat dNum * S) +
          Int.ofNat (dNum * natPow dNum K) * c =
        Int.ofNat dNum * (Int.ofNat (natPow dDen K) * c + Int.ofNat dNum * S) +
          Int.ofNat (dDen * natPow dDen K) * c
      rw [intMulAdd, intMulAdd, intOfNatMul dNum, intOfNatMul dDen]
      have h1 : Int.ofNat dDen * (Int.ofNat dNum * S) +
            Int.ofNat dNum * (Int.ofNat (natPow dNum K) * c) =
          Int.ofNat dNum * (Int.ofNat dNum * S) +
            Int.ofNat dNum * (Int.ofNat (natPow dDen K) * c) := by
        rw [← intMulAssoc, intMulComm (Int.ofNat dDen) (Int.ofNat dNum), intMulAssoc,
            ← intMulAdd, ih, intMulAdd]
      calc Int.ofNat dDen * (Int.ofNat (natPow dDen K) * c) +
              Int.ofNat dDen * (Int.ofNat dNum * S) +
              Int.ofNat dNum * Int.ofNat (natPow dNum K) * c
          = Int.ofNat dDen * (Int.ofNat (natPow dDen K) * c) +
              (Int.ofNat dDen * (Int.ofNat dNum * S) +
                Int.ofNat dNum * (Int.ofNat (natPow dNum K) * c)) := by
            rw [intAddAssoc, intMulAssoc (Int.ofNat dNum)]
        _ = Int.ofNat dDen * (Int.ofNat (natPow dDen K) * c) +
              (Int.ofNat dNum * (Int.ofNat dNum * S) +
                Int.ofNat dNum * (Int.ofNat (natPow dDen K) * c)) := by
            rw [h1]
        _ = Int.ofNat dNum * (Int.ofNat (natPow dDen K) * c) +
              Int.ofNat dNum * (Int.ofNat dNum * S) +
              Int.ofNat dDen * Int.ofNat (natPow dDen K) * c := by
            rw [intAddComm (Int.ofNat dNum * (Int.ofNat dNum * S)),
                ← intAddAssoc, intAddComm (Int.ofNat dDen * (Int.ofNat (natPow dDen K) * c)),
                intMulAssoc (Int.ofNat dDen),
                intAddAssoc (Int.ofNat dNum * (Int.ofNat (natPow dDen K) * c)),
                intAddComm (Int.ofNat dDen * (Int.ofNat (natPow dDen K) * c)),
                ← intAddAssoc]
  rw [intSubMul, intSubMul]
  calc Int.ofNat dDen * discSumInt dNum dDen H (fun _ => c) -
          Int.ofNat dNum * discSumInt dNum dDen H (fun _ => c)
      = (Int.ofNat dDen * discSumInt dNum dDen H (fun _ => c) + Int.ofNat (natPow dNum H) * c) -
          Int.ofNat dNum * discSumInt dNum dDen H (fun _ => c) - Int.ofNat (natPow dNum H) * c := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            intAddAssoc (Int.ofNat dDen * discSumInt dNum dDen H (fun _ => c)),
            intAddComm (Int.ofNat (natPow dNum H) * c),
            ← intAddAssoc (Int.ofNat dDen * discSumInt dNum dDen H (fun _ => c)),
            intAddAssoc _ (Int.ofNat (natPow dNum H) * c),
            intAddRightNeg, Int.add_zero]
    _ = (Int.ofNat dNum * discSumInt dNum dDen H (fun _ => c) + Int.ofNat (natPow dDen H) * c) -
          Int.ofNat dNum * discSumInt dNum dDen H (fun _ => c) - Int.ofNat (natPow dNum H) * c := by
        rw [hCore H]
    _ = Int.ofNat (natPow dDen H) * c - Int.ofNat (natPow dNum H) * c := by
        rw [intAddComm (Int.ofNat dNum * discSumInt dNum dDen H (fun _ => c)),
            intAddSubCancel]

theorem discSumMono (dNum dDen : Nat) :
    ∀ (H : Nat) (u v : Nat → Int), (∀ t, t < H → u t ≤ v t) →
      discSumInt dNum dDen H u ≤ discSumInt dNum dDen H v
  | 0, _, _, _ => intLeRefl 0
  | H + 1, u, v, hLe => by
    change Int.ofNat (natPow dDen H) * u 0 +
        Int.ofNat dNum * discSumInt dNum dDen H (fun t => u (t + 1)) ≤
      Int.ofNat (natPow dDen H) * v 0 +
        Int.ofNat dNum * discSumInt dNum dDen H (fun t => v (t + 1))
    exact intAddLeAdd
      (intMulLeMulOfNonNegLeft (intOfNatNonNeg _) (hLe 0 (Nat.succ_pos H)))
      (intMulLeMulOfNonNegLeft (intOfNatNonNeg _)
        (discSumMono dNum dDen H (fun t => u (t + 1)) (fun t => v (t + 1))
          (fun t ht => hLe (t + 1) (Nat.succ_lt_succ ht))))

theorem discSumSplit (dNum dDen : Nat) :
    ∀ (k m : Nat) (u : Nat → Int),
      discSumInt dNum dDen (k + m) u =
      Int.ofNat (natPow dDen m) * discSumInt dNum dDen k u +
      Int.ofNat (natPow dNum k) * discSumInt dNum dDen m (fun t => u (t + k))
  | 0, m, u => by
    rw [Nat.zero_add]
    change discSumInt dNum dDen m u =
      Int.ofNat (natPow dDen m) * 0 + 1 * discSumInt dNum dDen m (fun t => u (t + 0))
    rw [Int.mul_zero, intZeroAdd, Int.one_mul]
    exact discSumCongr dNum dDen m u (fun t => u (t + 0)) (fun _ _ => rfl)
  | k + 1, m, u => by
    have hIdx : k + 1 + m = (k + m) + 1 := Nat.add_right_comm k 1 m
    have hEq : discSumInt dNum dDen (k + 1 + m) u =
        Int.ofNat (natPow dDen (k + m)) * u 0 +
        Int.ofNat dNum * discSumInt dNum dDen (k + m) (fun t => u (t + 1)) := by
      rw [hIdx]; rfl
    rw [hEq, discSumSplit dNum dDen k m (fun t => u (t + 1)), intMulAdd, natPowAdd, intOfNatMul]
    change Int.ofNat (natPow dDen k) * Int.ofNat (natPow dDen m) * u 0 +
        (Int.ofNat dNum * (Int.ofNat (natPow dDen m) * discSumInt dNum dDen k (fun t => u (t + 1))) +
         Int.ofNat dNum * (Int.ofNat (natPow dNum k) * discSumInt dNum dDen m (fun t => u (t + k + 1)))) =
      Int.ofNat (natPow dDen m) * (Int.ofNat (natPow dDen k) * u 0 +
          Int.ofNat dNum * discSumInt dNum dDen k (fun t => u (t + 1))) +
      Int.ofNat (dNum * natPow dNum k) * discSumInt dNum dDen m (fun t => u (t + (k + 1)))
    rw [intMulAdd, intOfNatMul dNum, intMulAssoc (Int.ofNat dNum)]
    have hA : Int.ofNat (natPow dDen k) * Int.ofNat (natPow dDen m) * u 0 =
        Int.ofNat (natPow dDen m) * (Int.ofNat (natPow dDen k) * u 0) := by
      rw [intMulComm (Int.ofNat (natPow dDen k)), intMulAssoc]
    have hB : Int.ofNat dNum * (Int.ofNat (natPow dDen m) * discSumInt dNum dDen k (fun t => u (t + 1))) =
        Int.ofNat (natPow dDen m) * (Int.ofNat dNum * discSumInt dNum dDen k (fun t => u (t + 1))) := by
      rw [← intMulAssoc, intMulComm (Int.ofNat dNum), intMulAssoc]
    have hC : (fun t => u (t + k + 1)) = (fun t => u (t + (k + 1))) := rfl
    rw [hA, hB, hC, intAddAssoc]

/-- Algebraic helper for comparing a `(lag, piDefect)` phase followed by `(m, piPunish)` against
constant `piCoop`. -/
private theorem lagPhaseDiffEq (dNum dDen lag m : Nat) (piC piD piP : Int) :
    let P1 := Int.ofNat (natPow dDen m) * (Int.ofNat (natPow dDen lag) - Int.ofNat (natPow dNum lag))
    let P2 := Int.ofNat (natPow dNum lag) * (Int.ofNat (natPow dDen m) - Int.ofNat (natPow dNum m))
    (Int.ofNat dDen - Int.ofNat dNum) *
      ((Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => piD) +
        Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => piP)) -
       (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => piC) +
        Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => piC))) =
    P1 * (piD - piC) - P2 * (piC - piP) := by
  intro P1 P2
  have hM : ∀ (c : Int),
      (Int.ofNat dDen - Int.ofNat dNum) *
        (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => c)) = P1 * c := by
    intro c
    rw [← intMulAssoc, intMulComm (Int.ofNat dDen - Int.ofNat dNum), intMulAssoc,
        discSumConstEqInt, ← intMulAssoc]
  have hE : ∀ (c : Int),
      (Int.ofNat dDen - Int.ofNat dNum) *
        (Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => c)) = P2 * c := by
    intro c
    rw [← intMulAssoc, intMulComm (Int.ofNat dDen - Int.ofNat dNum), intMulAssoc,
        discSumConstEqInt, ← intMulAssoc]
  rw [intMulSub, intMulAdd, intMulAdd, hM piD, hE piP, hM piC, hE piC,
      intMulSub, intMulSub,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      intNegAdd, intNegAdd, Int.neg_neg]
  calc P1 * piD + P2 * piP + (-(P1 * piC) + -(P2 * piC))
      = (P1 * piD + -(P1 * piC)) + (P2 * piP + -(P2 * piC)) := by
        rw [intAddAssoc (P1 * piD), ← intAddAssoc (P2 * piP), intAddComm (P2 * piP),
            intAddAssoc (-(P1 * piC)), ← intAddAssoc (P1 * piD)]
    _ = (P1 * piD + -(P1 * piC)) + (-(P2 * piC) + P2 * piP) := by
        rw [intAddComm (P2 * piP)]

/-- Key cross-multiplied algebraic identity:
`P1 * gain - P2 * loss = loss * dNum^(lag+m) - dDen^m * ((gain + loss) * dNum^lag - gain * dDen^lag)`. -/
private theorem lagPhaseMarginIdentity (dNum dDen lag m : Nat) (gain loss : Int) :
    let P1 := Int.ofNat (natPow dDen m) * (Int.ofNat (natPow dDen lag) - Int.ofNat (natPow dNum lag))
    let P2 := Int.ofNat (natPow dNum lag) * (Int.ofNat (natPow dDen m) - Int.ofNat (natPow dNum m))
    P1 * gain - P2 * loss =
      loss * Int.ofNat (natPow dNum lag) * Int.ofNat (natPow dNum m) -
      Int.ofNat (natPow dDen m) *
        ((gain + loss) * Int.ofNat (natPow dNum lag) - gain * Int.ofNat (natPow dDen lag)) := by
  intro P1 P2
  let DM := Int.ofNat (natPow dDen m)
  let NM := Int.ofNat (natPow dNum m)
  let DL := Int.ofNat (natPow dDen lag)
  let NL := Int.ofNat (natPow dNum lag)
  have hL : P1 * gain - P2 * loss = (DM * DL * gain + NM * NL * loss) - (DM * NL * gain + DM * NL * loss) := by
    dsimp only [P1, P2]
    have h1 : DM * (DL - NL) * gain = DM * DL * gain - DM * NL * gain := by
      rw [intMulSub, intSubMul]
    have h2 : NL * (DM - NM) * loss = DM * NL * loss - NM * NL * loss := by
      rw [intMulSub, intSubMul,
          intMulComm NL DM, intMulComm NL NM]
    change DM * (DL - NL) * gain - NL * (DM - NM) * loss =
      (DM * DL * gain + NM * NL * loss) - (DM * NL * gain + DM * NL * loss)
    rw [h1, h2, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intNegAdd, intNegAdd, Int.neg_neg]
    calc DM * DL * gain + -(DM * NL * gain) + (-(DM * NL * loss) + NM * NL * loss)
        = DM * DL * gain + (NM * NL * loss + (-(DM * NL * gain) + -(DM * NL * loss))) := by
          rw [intAddAssoc (DM * DL * gain), intAddComm (-(DM * NL * gain)),
              intAddAssoc, intAddComm (-(DM * NL * loss)), ← intAddAssoc (NM * NL * loss)]
      _ = (DM * DL * gain + NM * NL * loss) + (-(DM * NL * gain) + -(DM * NL * loss)) := by
          rw [← intAddAssoc (DM * DL * gain)]
  have hR : loss * NL * NM - DM * ((gain + loss) * NL - gain * DL) =
      (DM * DL * gain + NM * NL * loss) - (DM * NL * gain + DM * NL * loss) := by
    rw [intMulSub, intAddMul, intMulAdd,
        ← intMulAssoc DM gain NL, ← intMulAssoc DM loss NL, ← intMulAssoc DM gain DL]
    have h1 : DM * gain * DL = DM * DL * gain := by
      rw [intMulAssoc, intMulComm gain DL, ← intMulAssoc]
    have h2 : DM * gain * NL = DM * NL * gain := by
      rw [intMulAssoc, intMulComm gain NL, ← intMulAssoc]
    have h3 : DM * loss * NL = DM * NL * loss := by
      rw [intMulAssoc, intMulComm loss NL, ← intMulAssoc]
    have h4 : loss * NL * NM = NM * NL * loss := by
      rw [intMulComm (loss * NL) NM, intMulAssoc, intMulComm NL loss, ← intMulAssoc]
    rw [h1, h2, h3, h4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intNegAdd, Int.neg_neg, intAddComm (NM * NL * loss), intAddAssoc,
        intAddComm (-(DM * NL * gain + DM * NL * loss))]
  rw [hL, hR]

/-- History of canonical past action profiles up to (excluding) step `t`, newest first. -/
def playHist {n : Nat} (σ : Fin n → HistStrat n) : Nat → List (Fin n → NAct)
  | 0 => []
  | t + 1 => canonProf (fun j => σ j t (playHist σ t)) :: playHist σ t

/-- Action profile played at step `t` under strategy profile `σ`. -/
def playAt {n : Nat} (σ : Fin n → HistStrat n) (t : Nat) : Fin n → NAct :=
  canonProf (fun j => σ j t (playHist σ t))

theorem playAtApply {n : Nat} (σ : Fin n → HistStrat n) (t : Nat) (j : Fin n) :
    playAt σ t j = σ j t (playHist σ t) :=
  canonProfApply _ j

theorem playHistExt {n : Nat} {σ₁ σ₂ : Fin n → HistStrat n} (h : ∀ j, σ₁ j = σ₂ j) :
    ∀ t : Nat, playHist σ₁ t = playHist σ₂ t
  | 0 => rfl
  | t + 1 => by
    have ih := playHistExt h t
    change canonProf (fun j => σ₁ j t (playHist σ₁ t)) :: playHist σ₁ t =
      canonProf (fun j => σ₂ j t (playHist σ₂ t)) :: playHist σ₂ t
    rw [ih, canonProfEqOfPointwise (fun j => by rw [h j])]

theorem playAtExt {n : Nat} {σ₁ σ₂ : Fin n → HistStrat n} (h : ∀ j, σ₁ j = σ₂ j) (t : Nat) :
    playAt σ₁ t = playAt σ₂ t :=
  canonProfEqOfPointwise (fun j => by rw [h j, playHistExt h t])

/-- Reserve level at step `t` starting from `r0` under strategy profile `σ`. -/
def reserveAt (cfg : NPlayerCfg) (r0 : Nat) (σ : Fin cfg.n → HistStrat cfg.n) : Nat → Nat
  | 0 => r0
  | t + 1 => nextReserveStep cfg (reserveAt cfg r0 σ t) (playAt σ t)

theorem reserveAtExt (cfg : NPlayerCfg) (r0 : Nat) {σ₁ σ₂ : Fin cfg.n → HistStrat cfg.n}
    (h : ∀ j, σ₁ j = σ₂ j) : ∀ t : Nat, reserveAt cfg r0 σ₁ t = reserveAt cfg r0 σ₂ t
  | 0 => rfl
  | t + 1 => by
    change nextReserveStep cfg (reserveAt cfg r0 σ₁ t) (playAt σ₁ t) =
      nextReserveStep cfg (reserveAt cfg r0 σ₂ t) (playAt σ₂ t)
    rw [reserveAtExt cfg r0 h t, playAtExt h t]

/-- Stage payoff for player `i` at reserve `r` and action profile `a`. -/
def nStagePayoff (cfg : NPlayerCfg) (r : Nat) (a : Fin cfg.n → NAct) (i : Fin cfg.n) : Int :=
  if r < cfg.floor then
    cfg.piCollapse
  else if 0 < countRetal a then
    cfg.piPunish
  else
    match a i with
    | .defect => cfg.piDefect
    | .coop => cfg.piCoop
    | .retal => cfg.piPunish

/-- Payoff stream for player `i` under strategy profile `σ`. -/
def payoffStream (cfg : NPlayerCfg) (r0 : Nat) (σ : Fin cfg.n → HistStrat cfg.n)
    (i : Fin cfg.n) (t : Nat) : Int :=
  nStagePayoff cfg (reserveAt cfg r0 σ t) (playAt σ t) i

theorem payoffStreamExt (cfg : NPlayerCfg) (r0 : Nat) {σ₁ σ₂ : Fin cfg.n → HistStrat cfg.n}
    (h : ∀ j, σ₁ j = σ₂ j) (i : Fin cfg.n) (t : Nat) :
    payoffStream cfg r0 σ₁ i t = payoffStream cfg r0 σ₂ i t := by
  unfold payoffStream
  rw [reserveAtExt cfg r0 h t, playAtExt h t]

/-- Infinite-horizon overtaking preference over discounted payoff streams:
`u₂` strictly overtakes `u₁` iff `discSumInt H u₁ < discSumInt H u₂` for all sufficiently large `H`. -/
def overtakingPref (dNum dDen : Nat) (u₁ u₂ : Nat → Int) : Prop :=
  ∃ H₀ : Nat, ∀ H : Nat, H₀ ≤ H → discSumInt dNum dDen H u₁ < discSumInt dNum dDen H u₂

/-- Arbitrary `n`-player infinite-horizon dynamic shared-reserve game wrapped directly into
`StrategicGame` over unrestricted `HistStrat cfg.n`. -/
def nPlayerDynamicGame (cfg : NPlayerCfg) (r0 : Nat) :
    StrategicGame (Fin cfg.n) (fun _ => HistStrat cfg.n) (Fin cfg.n → (Nat → Int)) where
  outcome σ i := payoffStream cfg r0 σ i
  pref i o₁ o₂ := overtakingPref cfg.discNum cfg.discDen (o₁ i) (o₂ i)
  prefExt i σ₁ σ₂ τ₁ τ₂ hσ hτ hPref := by
    obtain ⟨H₀, hH⟩ := hPref
    refine ⟨H₀, fun H hLe => ?_⟩
    rw [← discSumCongr cfg.discNum cfg.discDen H _ _ (fun t _ => payoffStreamExt cfg r0 hσ i t),
        ← discSumCongr cfg.discNum cfg.discDen H _ _ (fun t _ => payoffStreamExt cfg r0 hτ i t)]
    exact hH H hLe

/-- Lagged grim-trigger detection: returns `true` iff some profile at least `tau` steps in the past
contained a `.defect` action. -/
def detected (cfg : NPlayerCfg) (h : List (Fin cfg.n → NAct)) : Bool :=
  (h.drop cfg.tau).any profHasDefect

/-- Reciprocal lagged grim-trigger strategy. -/
def triggerStrat (cfg : NPlayerCfg) : HistStrat cfg.n :=
  fun _ h => if detected cfg h then .retal else .coop

/-- Symmetric reciprocal trigger compliance profile. -/
def allTrigger (cfg : NPlayerCfg) : Fin cfg.n → HistStrat cfg.n :=
  fun _ => triggerStrat cfg

/-- Always-defect unilateral strategy (explicit counterexample witness under slow lag). -/
def alwaysDefectStrat (n : Nat) : HistStrat n :=
  fun _ _ => .defect

private theorem dropHistContainsGen {n : Nat} (σ : Fin n → HistStrat n) :
    ∀ (d t s : Nat), s + d < t → playAt σ s ∈ (playHist σ t).drop d
  | _, 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | 0, t + 1, s, h => by
    change playAt σ s ∈ playAt σ t :: playHist σ t
    have h' : s < t + 1 := by rw [Nat.add_zero] at h; exact h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h') with
    | inr heq => rw [heq]; exact .head _
    | inl hlt => exact .tail _ (dropHistContainsGen σ 0 t s (by rw [Nat.add_zero]; exact hlt))
  | d + 1, t + 1, s, h => by
    change playAt σ s ∈ (playHist σ t).drop d
    exact dropHistContainsGen σ d t s (Nat.lt_of_succ_lt_succ h)

private theorem memDropHistOrigin {n : Nat} (σ : Fin n → HistStrat n) :
    ∀ (d t : Nat) (p : Fin n → NAct),
      p ∈ (playHist σ t).drop d → ∃ s : Nat, s + d < t ∧ p = playAt σ s
  | _, 0, _, hm => by rw [show (playHist σ 0).drop _ = [] from List.drop_nil] at hm; cases hm
  | 0, t + 1, p, hm => by
    cases memConsCases hm with
    | inl hHead => exact ⟨t, Nat.lt_succ_self t, hHead⟩
    | inr hTail =>
      obtain ⟨s, hs, hp⟩ := memDropHistOrigin σ 0 t p hTail
      exact ⟨s, Nat.lt_succ_of_lt hs, hp⟩
  | d + 1, t + 1, p, hm => by
    obtain ⟨s, hs, hp⟩ := memDropHistOrigin σ d t p hm
    exact ⟨s, Nat.succ_lt_succ hs, hp⟩

theorem detectedTrueIff (cfg : NPlayerCfg) (σ : Fin cfg.n → HistStrat cfg.n) (t : Nat) :
    detected cfg (playHist σ t) = true ↔
      ∃ s : Nat, s + cfg.tau < t ∧ profHasDefect (playAt σ s) = true := by
  unfold detected
  have anyMem : ∀ (l : List (Fin cfg.n → NAct)),
      l.any profHasDefect = true ↔ ∃ p, p ∈ l ∧ profHasDefect p = true := by
    intro l
    induction l with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hm, _⟩ => nomatch hm⟩
    | cons x xs ih =>
      refine orTrueIff.trans ⟨?_, ?_⟩
      · intro h
        cases h with
        | inl hx => exact ⟨x, .head xs, hx⟩
        | inr hxs =>
          obtain ⟨p, hp, hd⟩ := ih.mp hxs
          exact ⟨p, .tail x hp, hd⟩
      · rintro ⟨p, hp, hd⟩
        cases memConsCases hp with
        | inl hx => left; rw [← hx]; exact hd
        | inr hxs => right; exact ih.mpr ⟨p, hxs, hd⟩
  refine (anyMem _).trans ⟨?_, ?_⟩
  · rintro ⟨p, hp, hd⟩
    obtain ⟨s, hs, hEq⟩ := memDropHistOrigin σ cfg.tau t p hp
    exact ⟨s, hs, hEq ▸ hd⟩
  · rintro ⟨s, hs, hd⟩
    exact ⟨playAt σ s, dropHistContainsGen σ cfg.tau t s hs, hd⟩

theorem allTriggerAlwaysCoop (cfg : NPlayerCfg) :
    ∀ t (j : Fin cfg.n), playAt (allTrigger cfg) t j = .coop := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro j
    rw [playAtApply]
    change (if detected cfg (playHist (allTrigger cfg) t) then NAct.retal else NAct.coop) = NAct.coop
    cases hDet : detected cfg (playHist (allTrigger cfg) t) with
    | false => rfl
    | true =>
      obtain ⟨s, hs, hDef⟩ := (detectedTrueIff cfg (allTrigger cfg) t).mp hDet
      obtain ⟨k, hk⟩ := (profHasDefectTrueIff _).mp hDef
      have hst : s < t := Nat.lt_of_le_of_lt (Nat.le_add_right s cfg.tau) hs
      rw [ih s hst k] at hk
      nomatch hk

theorem allTriggerViableAndPayoff (cfg : NPlayerCfg) (r0 : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap)
    (hRegen : cfg.baseDrain ≤ cfg.regen) :
    (∀ t, cfg.floor ≤ reserveAt cfg r0 (allTrigger cfg) t ∧
      reserveAt cfg r0 (allTrigger cfg) t ≤ cfg.cap) ∧
    (∀ i t, payoffStream cfg r0 (allTrigger cfg) i t = cfg.piCoop) := by
  have hRes : ∀ t, cfg.floor ≤ reserveAt cfg r0 (allTrigger cfg) t ∧
      reserveAt cfg r0 (allTrigger cfg) t ≤ cfg.cap := by
    intro t
    induction t with
    | zero => exact ⟨hStartSafe, hStartCap⟩
    | succ t ih =>
      change cfg.floor ≤ nextReserveStep cfg (reserveAt cfg r0 (allTrigger cfg) t)
            (playAt (allTrigger cfg) t) ∧
        nextReserveStep cfg (reserveAt cfg r0 (allTrigger cfg) t)
            (playAt (allTrigger cfg) t) ≤ cfg.cap
      unfold nextReserveStep
      rw [if_neg (Nat.not_lt_of_ge ih.1)]
      have hDef0 : countDefect (playAt (allTrigger cfg) t) = 0 :=
        countActZeroOfNone .defect (fun j h => by rw [allTriggerAlwaysCoop cfg t j] at h; nomatch h)
      have hRet0 : countRetal (playAt (allTrigger cfg) t) = 0 :=
        countActZeroOfNone .retal (fun j h => by rw [allTriggerAlwaysCoop cfg t j] at h; nomatch h)
      have hDrain : totalDrain cfg (playAt (allTrigger cfg) t) = cfg.baseDrain := by
        unfold totalDrain; rw [hDef0, hRet0, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
      rw [hDrain]
      have hGe : reserveAt cfg r0 (allTrigger cfg) t ≤
          reserveAt cfg r0 (allTrigger cfg) t + cfg.regen - cfg.baseDrain := by
        have h1 : reserveAt cfg r0 (allTrigger cfg) t + cfg.baseDrain ≤
            reserveAt cfg r0 (allTrigger cfg) t + cfg.regen := Nat.add_le_add_left hRegen _
        exact leOfAddLeAddRight cfg.baseDrain
          (Nat.le_trans h1 (Nat.le_of_eq (subAddCancel (Nat.le_trans hRegen (Nat.le_add_left _ _))).symm))
      exact ⟨leNatMin cfg.hFloorLeCap (Nat.le_trans ih.1 hGe), natMinLeLeft _ _⟩
  refine ⟨hRes, fun i t => ?_⟩
  unfold payoffStream nStagePayoff
  have hRet0 : countRetal (playAt (allTrigger cfg) t) = 0 :=
    countActZeroOfNone .retal (fun j h => by rw [allTriggerAlwaysCoop cfg t j] at h; nomatch h)
  rw [if_neg (Nat.not_lt_of_ge (hRes t).1), hRet0, if_neg (Nat.lt_irrefl 0),
      allTriggerAlwaysCoop cfg t i]

private theorem existsFirstTrue (p : Nat → Bool) :
    ∀ t : Nat, p t = true → ∃ t₀ : Nat, t₀ ≤ t ∧ p t₀ = true ∧ ∀ s : Nat, s < t₀ → p s = false := by
  intro t ht
  have scan : ∀ k : Nat, k ≤ t →
      (∃ t₀ : Nat, t₀ < k ∧ p t₀ = true ∧ ∀ s : Nat, s < t₀ → p s = false) ∨
      (∀ s : Nat, s < k → p s = false) := by
    intro k
    induction k with
    | zero => intro _; right; intro s hs; exact False.elim (Nat.not_lt_zero _ hs)
    | succ k ihk =>
      intro hkt
      cases ihk (Nat.le_of_succ_le hkt) with
      | inl found =>
        obtain ⟨t₀, hLt, hP, hMin⟩ := found
        exact Or.inl ⟨t₀, Nat.lt_succ_of_lt hLt, hP, hMin⟩
      | inr none =>
        cases hpk : p k with
        | false =>
          right
          intro s hs
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with
          | inl hlt => exact none s hlt
          | inr heq => rw [heq]; exact hpk
        | true =>
          exact Or.inl ⟨k, Nat.lt_succ_self k, hpk, none⟩
  cases scan t (Nat.le_refl t) with
  | inl found =>
    obtain ⟨t₀, hLt, hP, hMin⟩ := found
    exact ⟨t₀, Nat.le_of_lt hLt, hP, hMin⟩
  | inr none => exact ⟨t, Nat.le_refl t, ht, none⟩

private theorem existsOtherPlayer (cfg : NPlayerCfg) (i : Fin cfg.n) : ∃ j : Fin cfg.n, j ≠ i := by
  cases hi : i.val with
  | zero =>
    refine ⟨⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) cfg.hn⟩, fun h => ?_⟩
    have hv : 1 = i.val := congrArg Fin.val h
    rw [hi] at hv
    exact Nat.noConfusion hv
  | succ _ =>
    refine ⟨⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) cfg.hn⟩, fun h => ?_⟩
    have hv : 0 = i.val := congrArg Fin.val h
    rw [hi] at hv
    exact Nat.noConfusion hv

private theorem otherPlayerUnderTriggerDev (cfg : NPlayerCfg) (i : Fin cfg.n) (s' : HistStrat cfg.n)
    (t : Nat) (j : Fin cfg.n) (hNe : j ≠ i) :
    playAt (updateAct (allTrigger cfg) i s') t j =
      if detected cfg (playHist (updateAct (allTrigger cfg) i s') t) then .retal else .coop := by
  rw [playAtApply, updateActNe (allTrigger cfg) hNe s']
  rfl

/-- **Arbitrary N-Player Infinite-Horizon Trigger Equilibrium
(`nPlayerInfiniteHorizonTriggerEquilibrium`):**
For ANY `cfg : NPlayerCfg` (`2 ≤ cfg.n`), ANY viable initial reserve `floor ≤ r0 ≤ cap`, under
- payoff ordering `piCollapse ≤ piPunish ≤ piCoop ≤ piDefect`,
- sustainable baseline cooperation `baseDrain ≤ regen`,
- exact strict cross-multiplied lagged Folk-Theorem deterrence inequality:
  `(piDefect - piCoop) * discDen^(tau+1) < (piDefect - piPunish) * discNum^(tau+1)`:
1. `allTrigger cfg` keeps the reserve viable forever.
2. **`PureNashProfile (nPlayerDynamicGame cfg r0) (allTrigger cfg)`**: NO unrestricted
   history-dependent unilateral deviation `s' : HistStrat cfg.n` can strictly overtake
   `allTrigger cfg`!
3. Moreover, if `s'` defects at any step, `allTrigger cfg` weakly beats `s'` on all horizons
   `H ≥ t₀ + (cfg.tau + 1) + M₀` (where `t₀` is the first defection and `M₀` depends only on `cfg`);
   if `s'` never defects, `allTrigger cfg` beats `s'` at every horizon `H`. -/
theorem nPlayerInfiniteHorizonTriggerEquilibrium (cfg : NPlayerCfg) (r0 : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap)
    (hColLeP : cfg.piCollapse ≤ cfg.piPunish)
    (hPLeC : cfg.piPunish ≤ cfg.piCoop)
    (hCLeD : cfg.piCoop ≤ cfg.piDefect)
    (hRegen : cfg.baseDrain ≤ cfg.regen)
    (hDeter :
      (cfg.piDefect - cfg.piCoop) * Int.ofNat (natPow cfg.discDen (cfg.tau + 1)) <
      (cfg.piDefect - cfg.piPunish) * Int.ofNat (natPow cfg.discNum (cfg.tau + 1))) :
    (∀ t, cfg.floor ≤ reserveAt cfg r0 (allTrigger cfg) t) ∧
    PureNashProfile (nPlayerDynamicGame cfg r0) (allTrigger cfg) ∧
    (∀ (i : Fin cfg.n) (s' : HistStrat cfg.n),
      let u' := payoffStream cfg r0 (updateAct (allTrigger cfg) i s') i
      let uC := payoffStream cfg r0 (allTrigger cfg) i
      (¬ (∃ t, playAt (updateAct (allTrigger cfg) i s') t i = .defect) →
        ∀ H, discSumInt cfg.discNum cfg.discDen H u' ≤ discSumInt cfg.discNum cfg.discDen H uC) ∧
      ((∃ t, playAt (updateAct (allTrigger cfg) i s') t i = .defect) →
        ∃ H₀, ∀ H, H₀ ≤ H →
          discSumInt cfg.discNum cfg.discDen H u' ≤ discSumInt cfg.discNum cfg.discDen H uC)) := by
  have hBase := allTriggerViableAndPayoff cfg r0 hStartSafe hStartCap hRegen
  let dNum := cfg.discNum
  let dDen := cfg.discDen
  let lag := cfg.tau + 1
  let gain := cfg.piDefect - cfg.piCoop
  let loss := cfg.piCoop - cfg.piPunish
  have hLossNonNeg : 0 ≤ loss := intSubNonNegIff.mpr hPLeC
  have hGapEq : gain + loss = cfg.piDefect - cfg.piPunish := by
    dsimp only [gain, loss]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intAddAssoc cfg.piDefect (-cfg.piCoop), intAddComm (-cfg.piCoop),
        intAddAssoc cfg.piCoop (-cfg.piPunish) (-cfg.piCoop),
        intAddComm (-cfg.piPunish) (-cfg.piCoop),
        ← intAddAssoc cfg.piCoop (-cfg.piCoop) (-cfg.piPunish),
        intAddRightNeg, intZeroAdd]
  have hDeltaGe1 : 1 ≤ (gain + loss) * Int.ofNat (natPow dNum lag) -
      gain * Int.ofNat (natPow dDen lag) := by
    rw [hGapEq]
    exact intZeroLtSubIff.mpr hDeter
  have hDiffDenPos : 0 < Int.ofNat dDen - Int.ofNat dNum :=
    intZeroLtSubIff.mpr (intOfNatLtIff.mpr cfg.hDiscLt)
  let lossScale : Nat := (loss * Int.ofNat (natPow dNum lag)).natAbs
  obtain ⟨M₀, hM₀⟩ := existsExpCatchUp dNum dDen lossScale cfg.hDiscLt
  have hCore : ∀ (i : Fin cfg.n) (s' : HistStrat cfg.n),
      let u' := payoffStream cfg r0 (updateAct (allTrigger cfg) i s') i
      let uC := payoffStream cfg r0 (allTrigger cfg) i
      (¬ (∃ t, playAt (updateAct (allTrigger cfg) i s') t i = .defect) →
        ∀ H, discSumInt dNum dDen H u' ≤ discSumInt dNum dDen H uC) ∧
      ((∃ t, playAt (updateAct (allTrigger cfg) i s') t i = .defect) →
        ∃ H₀, ∀ H, H₀ ≤ H → discSumInt dNum dDen H u' ≤ discSumInt dNum dDen H uC) := by
    intro i s'
    let σ' := updateAct (allTrigger cfg) i s'
    let u' := payoffStream cfg r0 σ' i
    let uC := payoffStream cfg r0 (allTrigger cfg) i
    have hEqCoop : ∀ H, discSumInt dNum dDen H uC =
        discSumInt dNum dDen H (fun _ => cfg.piCoop) :=
      fun H => discSumCongr dNum dDen H _ _ (fun t _ => hBase.2 i t)
    have hBoundAll : ∀ t, u' t ≤ cfg.piDefect := by
      intro t
      dsimp only [u', payoffStream, nStagePayoff]
      cases Nat.decLt (reserveAt cfg r0 σ' t) cfg.floor with
      | isTrue _ => exact intLeTrans hColLeP (intLeTrans hPLeC hCLeD)
      | isFalse _ =>
        cases Nat.decLt 0 (countRetal (playAt σ' t)) with
        | isTrue _ => exact intLeTrans hPLeC hCLeD
        | isFalse _ =>
          cases playAt σ' t i with
          | defect => exact intLeRefl _
          | coop => exact hCLeD
          | retal => exact intLeTrans hPLeC hCLeD
    have hBoundNoDef : ∀ t, playAt σ' t i ≠ .defect → u' t ≤ cfg.piCoop := by
      intro t hNo
      dsimp only [u', payoffStream, nStagePayoff]
      cases Nat.decLt (reserveAt cfg r0 σ' t) cfg.floor with
      | isTrue _ => exact intLeTrans hColLeP hPLeC
      | isFalse _ =>
        cases Nat.decLt 0 (countRetal (playAt σ' t)) with
        | isTrue _ => exact hPLeC
        | isFalse _ =>
          cases hi : playAt σ' t i with
          | defect => exact False.elim (hNo hi)
          | coop => exact intLeRefl _
          | retal => exact hPLeC
    have hBoundTriggered : ∀ t, detected cfg (playHist σ' t) = true → u' t ≤ cfg.piPunish := by
      intro t hDet
      obtain ⟨j, hjNe⟩ := existsOtherPlayer cfg i
      have hjRet : playAt σ' t j = .retal := by
        have h := otherPlayerUnderTriggerDev cfg i s' t j hjNe
        rw [hDet] at h
        exact h
      have hRetPos : 0 < countRetal (playAt σ' t) := countActPosOfWitness .retal j hjRet
      dsimp only [u', payoffStream, nStagePayoff]
      cases Nat.decLt (reserveAt cfg r0 σ' t) cfg.floor with
      | isTrue _ => exact hColLeP
      | isFalse _ => rw [if_pos hRetPos]; exact intLeRefl _
    have hNever : ¬ (∃ t, playAt σ' t i = .defect) →
        ∀ H, discSumInt dNum dDen H u' ≤ discSumInt dNum dDen H uC := by
      intro hNo H
      rw [hEqCoop H]
      exact discSumMono dNum dDen H u' (fun _ => cfg.piCoop)
        (fun t _ => hBoundNoDef t (fun hd => hNo ⟨t, hd⟩))
    have hHasDef : (∃ t, playAt σ' t i = .defect) →
        ∃ H₀, ∀ H, H₀ ≤ H → discSumInt dNum dDen H u' ≤ discSumInt dNum dDen H uC := by
      rintro ⟨tAny, htAny⟩
      obtain ⟨t₀, _, ht₀Def, ht₀Min⟩ :=
        existsFirstTrue (fun t => nActEq (playAt σ' t i) .defect) tAny
          ((nActEqTrueIff _ _).mpr htAny)
      have ht₀MinNe : ∀ t, t < t₀ → playAt σ' t i ≠ .defect :=
        fun t ht hd => Bool.noConfusion (((nActEqTrueIff _ _).mpr hd).symm.trans (ht₀Min t ht))
      refine ⟨t₀ + lag + M₀, fun H hH => ?_⟩
      rw [hEqCoop H]
      let m := H - (t₀ + lag)
      have hMGe : M₀ ≤ m := leSubOfAddLe hH
      have hHSplit : H = t₀ + (lag + m) := by
        rw [← Nat.add_assoc]
        exact (addSubOfLe (Nat.le_trans (Nat.le_add_right _ M₀) hH)).symm
      let v : Nat → Int := fun t =>
        if t < t₀ then cfg.piCoop
        else if t < t₀ + lag then cfg.piDefect
        else cfg.piPunish
      have huLeV : ∀ t, t < H → u' t ≤ v t := by
        intro t _
        dsimp only [v]
        cases Nat.decLt t t₀ with
        | isTrue hLt =>
          rw [if_pos hLt]
          exact hBoundNoDef t (ht₀MinNe t hLt)
        | isFalse hGe =>
          rw [if_neg hGe]
          cases Nat.decLt t (t₀ + lag) with
          | isTrue hLag =>
            rw [if_pos hLag]
            exact hBoundAll t
          | isFalse hPost =>
            rw [if_neg hPost]
            have hDet : detected cfg (playHist σ' t) = true :=
              (detectedTrueIff cfg σ' t).mpr
                ⟨t₀, Nat.ge_of_not_lt hPost,
                  (profHasDefectTrueIff _).mpr ⟨i, (nActEqTrueIff _ _).mp ht₀Def⟩⟩
            exact hBoundTriggered t hDet
      have hVLe : discSumInt dNum dDen H u' ≤ discSumInt dNum dDen H v :=
        discSumMono dNum dDen H u' v huLeV
      have hTailCmp : discSumInt dNum dDen (lag + m) (fun t => v (t + t₀)) ≤
          discSumInt dNum dDen (lag + m) (fun _ => cfg.piCoop) := by
        rw [discSumSplit dNum dDen lag m (fun t => v (t + t₀)),
            discSumSplit dNum dDen lag m (fun _ => cfg.piCoop)]
        have hMid : discSumInt dNum dDen lag (fun t => v (t + t₀)) =
            discSumInt dNum dDen lag (fun _ => cfg.piDefect) :=
          discSumCongr dNum dDen lag _ _ (fun t ht => by
            dsimp only [v]
            rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_left t₀ t)),
                if_pos (by rw [Nat.add_comm t t₀]; exact Nat.add_lt_add_left ht t₀)])
        have hEnd : discSumInt dNum dDen m (fun t => v (t + lag + t₀)) =
            discSumInt dNum dDen m (fun _ => cfg.piPunish) :=
          discSumCongr dNum dDen m _ _ (fun t _ => by
            dsimp only [v]
            have hGe2 : t₀ + lag ≤ t + lag + t₀ := by
              have hEq : t + lag + t₀ = t₀ + (t + lag) := Nat.add_comm (t + lag) t₀
              rw [hEq]
              exact Nat.add_le_add_left (Nat.le_add_left lag t) t₀
            rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_left _ _)), if_neg (Nat.not_lt_of_ge hGe2)])
        rw [hMid, hEnd]
        apply intPosMulLeCancel hDiffDenPos
        have hDiffNonPos :
            (Int.ofNat dDen - Int.ofNat dNum) *
              ((Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piDefect) +
                Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piPunish)) -
               (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piCoop) +
                Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piCoop))) ≤ 0 := by
          rw [lagPhaseDiffEq dNum dDen lag m cfg.piCoop cfg.piDefect cfg.piPunish,
              lagPhaseMarginIdentity dNum dDen lag m gain loss]
          have hCatch : loss * Int.ofNat (natPow dNum lag) * Int.ofNat (natPow dNum m) ≤
              Int.ofNat (natPow dDen m) := by
            have hNN : 0 ≤ loss * Int.ofNat (natPow dNum lag) := by
              have hL0 : Int.NonNeg loss := by rw [← intSubZero loss]; exact hLossNonNeg
              have hP0 : Int.NonNeg (Int.ofNat (natPow dNum lag)) := Int.NonNeg.mk _
              show Int.NonNeg (loss * Int.ofNat (natPow dNum lag) - 0)
              rw [intSubZero]
              exact intNonNegMul hL0 hP0
            have hAbs : loss * Int.ofNat (natPow dNum lag) = Int.ofNat lossScale := by
              cases hv : loss * Int.ofNat (natPow dNum lag) with
              | ofNat k =>
                change Int.ofNat k = Int.ofNat (loss * Int.ofNat (natPow dNum lag)).natAbs
                rw [hv]; rfl
              | negSucc _ => rw [hv] at hNN; cases hNN
            rw [hAbs, ← intOfNatMul]
            exact intOfNatLeIff.mpr (hM₀ m hMGe)
          have hLe : loss * Int.ofNat (natPow dNum lag) * Int.ofNat (natPow dNum m) ≤
              Int.ofNat (natPow dDen m) *
                ((gain + loss) * Int.ofNat (natPow dNum lag) - gain * Int.ofNat (natPow dDen lag)) :=
            intLeTrans hCatch (by
              have := intMulLeMulOfNonNegLeft (intOfNatNonNeg (natPow dDen m)) hDeltaGe1
              rw [intMulOne] at this
              exact this)
          have := intAddLeAddRight
            (-(Int.ofNat (natPow dDen m) *
                ((gain + loss) * Int.ofNat (natPow dNum lag) - gain * Int.ofNat (natPow dDen lag))))
            hLe
          rw [← Int.sub_eq_add_neg, intAddRightNeg] at this
          exact this
        rw [intMulSub] at hDiffNonPos
        have := intAddLeAddRight
          ((Int.ofNat dDen - Int.ofNat dNum) *
            (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piCoop) +
             Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piCoop)))
          hDiffNonPos
        rw [intSubAddCancel, intZeroAdd] at this
        exact this
      have hPre : discSumInt dNum dDen t₀ v = discSumInt dNum dDen t₀ (fun _ => cfg.piCoop) :=
        discSumCongr dNum dDen t₀ _ _ (fun t ht => by dsimp only [v]; rw [if_pos ht])
      rw [hHSplit] at hVLe ⊢
      rw [discSumSplit dNum dDen t₀ (lag + m) v, hPre] at hVLe
      rw [discSumSplit dNum dDen t₀ (lag + m) (fun _ => cfg.piCoop)]
      exact intLeTrans hVLe
        (intAddLeAddLeft _ (intMulLeMulOfNonNegLeft (intOfNatNonNeg _) hTailCmp))
    exact ⟨hNever, hHasDef⟩
  have hNash : PureNashProfile (nPlayerDynamicGame cfg r0) (allTrigger cfg) := by
    intro i s' hPref
    obtain ⟨H₁, hH₁⟩ := hPref
    let σ' := updateAct (allTrigger cfg) i s'
    let u' := payoffStream cfg r0 σ' i
    let uC := payoffStream cfg r0 (allTrigger cfg) i
    have scan : ∀ K : Nat,
        (∀ t, t < K → playAt σ' t i ≠ .defect) ∨
        (∃ t, t < K ∧ playAt σ' t i = .defect) := by
      intro K
      induction K with
      | zero => exact Or.inl (fun _ ht => False.elim (Nat.not_lt_zero _ ht))
      | succ K ih =>
        cases ih with
        | inr f => exact Or.inr (let ⟨t, ht, hd⟩ := f; ⟨t, Nat.lt_succ_of_lt ht, hd⟩)
        | inl none =>
          cases hd : playAt σ' K i with
          | defect => exact Or.inr ⟨K, Nat.lt_succ_self K, hd⟩
          | coop =>
            refine Or.inl (fun t ht => ?_)
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
            | inl hlt => exact none t hlt
            | inr heq => rw [heq, hd]; exact fun h => nomatch h
          | retal =>
            refine Or.inl (fun t ht => ?_)
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
            | inl hlt => exact none t hlt
            | inr heq => rw [heq, hd]; exact fun h => nomatch h
    cases scan H₁ with
    | inl none =>
      have hLe : discSumInt dNum dDen H₁ u' ≤ discSumInt dNum dDen H₁ uC := by
        rw [discSumCongr dNum dDen H₁ uC (fun _ => cfg.piCoop) (fun t _ => hBase.2 i t)]
        refine discSumMono dNum dDen H₁ u' (fun _ => cfg.piCoop) (fun t ht => ?_)
        dsimp only [u', payoffStream, nStagePayoff]
        cases Nat.decLt (reserveAt cfg r0 σ' t) cfg.floor with
        | isTrue _ => exact intLeTrans hColLeP hPLeC
        | isFalse _ =>
          cases Nat.decLt 0 (countRetal (playAt σ' t)) with
          | isTrue _ => exact hPLeC
          | isFalse _ =>
            cases hi : playAt σ' t i with
            | defect => exact False.elim (none t ht hi)
            | coop => exact intLeRefl _
            | retal => exact hPLeC
      exact intNotLtOfGe hLe (hH₁ H₁ (Nat.le_refl H₁))
    | inr f =>
      obtain ⟨t, _, hd⟩ := f
      obtain ⟨H₀, hH₀⟩ := (hCore i s').2 ⟨t, hd⟩
      let H := natMax H₀ H₁
      exact intNotLtOfGe (hH₀ H (leNatMaxLeft H₀ H₁)) (hH₁ H (leNatMaxRight H₀ H₁))
  exact ⟨fun t => (hBase.1 t).1, hNash, hCore⟩

/-- Helper: under `alwaysDefectStrat` against `allTrigger`, every `j ≠ i` cooperates for
`t < cfg.tau + 1` and retaliates for `t ≥ cfg.tau + 1`. -/
private theorem alwaysDefectPlayShape (cfg : NPlayerCfg) (i : Fin cfg.n) :
    let σ' := updateAct (allTrigger cfg) i (alwaysDefectStrat cfg.n)
    (∀ t, playAt σ' t i = .defect) ∧
    (∀ t j, j ≠ i → playAt σ' t j = (if cfg.tau < t then .retal else .coop)) := by
  intro σ'
  have hSelf : ∀ t, playAt σ' t i = .defect := by
    intro t
    rw [playAtApply]
    dsimp only [σ']
    rw [updateActSelf]
    rfl
  refine ⟨hSelf, fun t j hNe => ?_⟩
  rw [otherPlayerUnderTriggerDev cfg i (alwaysDefectStrat cfg.n) t j hNe]
  cases Nat.decLt cfg.tau t with
  | isTrue hLt =>
    have hDet : detected cfg (playHist σ' t) = true :=
      (detectedTrueIff cfg σ' t).mpr ⟨0, by rw [Nat.zero_add]; exact hLt,
        (profHasDefectTrueIff _).mpr ⟨i, hSelf 0⟩⟩
    rw [hDet, if_pos hLt]
    rfl
  | isFalse hNotLt =>
    cases hDet : detected cfg (playHist σ' t) with
    | false => rfl
    | true =>
      obtain ⟨s, hs, _⟩ := (detectedTrueIff cfg σ' t).mp hDet
      exact False.elim (hNotLt (Nat.lt_of_le_of_lt (Nat.le_add_left cfg.tau s) hs))

/-- **Slow Detection Lag Destroys Trigger Equilibrium (`slowLagDestroysTriggerEquilibrium`):**
For ANY `cfg : NPlayerCfg` (`2 ≤ cfg.n`) and viable reserve `floor ≤ r0 ≤ cap`, when the lag `tau`
reverses the exact deterrence inequality:
`(piDefect - piPunish) * discNum^(tau+1) < (piDefect - piCoop) * discDen^(tau+1)`,
and a single defector does not crash the host during the `tau + 1` undetected steps (either
`baseDrain + defectDrain + (n - 1) * retalSurge ≤ regen`, OR `baseDrain + defectDrain ≤ regen`
with `piPunish ≤ piCollapse`):
1. `alwaysDefectStrat` strictly overtakes `allTrigger cfg` for all horizons `H ≥ H₀`;
2. **`¬ PureNashProfile (nPlayerDynamicGame cfg r0) (allTrigger cfg)`**. -/
theorem slowLagDestroysTriggerEquilibrium (cfg : NPlayerCfg) (r0 : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap)
    (hPLeC : cfg.piPunish ≤ cfg.piCoop)
    (hBaseRegen : cfg.baseDrain ≤ cfg.regen)
    (hOneDefSafe : cfg.baseDrain + cfg.defectDrain ≤ cfg.regen)
    (hPostSafeOrMild :
      (∀ t, cfg.floor ≤ reserveAt cfg r0
          (updateAct (allTrigger cfg) ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) cfg.hn⟩
            (alwaysDefectStrat cfg.n)) t) ∨
      cfg.piPunish ≤ cfg.piCollapse)
    (hSlow :
      (cfg.piDefect - cfg.piPunish) * Int.ofNat (natPow cfg.discNum (cfg.tau + 1)) <
      (cfg.piDefect - cfg.piCoop) * Int.ofNat (natPow cfg.discDen (cfg.tau + 1))) :
    let i0 : Fin cfg.n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) cfg.hn⟩
    overtakingPref cfg.discNum cfg.discDen
      (payoffStream cfg r0 (allTrigger cfg) i0)
      (payoffStream cfg r0 (updateAct (allTrigger cfg) i0 (alwaysDefectStrat cfg.n)) i0) ∧
    ¬ PureNashProfile (nPlayerDynamicGame cfg r0) (allTrigger cfg) := by
  intro i0
  let σ' := updateAct (allTrigger cfg) i0 (alwaysDefectStrat cfg.n)
  let dNum := cfg.discNum
  let dDen := cfg.discDen
  let lag := cfg.tau + 1
  let gain := cfg.piDefect - cfg.piCoop
  let loss := cfg.piCoop - cfg.piPunish
  have hBase := allTriggerViableAndPayoff cfg r0 hStartSafe hStartCap hBaseRegen
  have hShape := alwaysDefectPlayShape cfg i0
  have hResLagSafe : ∀ t, t ≤ cfg.tau + 1 → cfg.floor ≤ reserveAt cfg r0 σ' t := by
    intro t
    induction t with
    | zero => intro _; exact hStartSafe
    | succ t ih =>
      intro ht
      have hPrev := ih (Nat.le_of_succ_le ht)
      change cfg.floor ≤ nextReserveStep cfg (reserveAt cfg r0 σ' t) (playAt σ' t)
      unfold nextReserveStep
      rw [if_neg (Nat.not_lt_of_ge hPrev)]
      have hRet0 : countRetal (playAt σ' t) = 0 := by
        refine countActZeroOfNone .retal (fun j hj => ?_)
        cases decEq j i0 with
        | isTrue heq => rw [heq, hShape.1 t] at hj; nomatch hj
        | isFalse hne =>
          rw [hShape.2 t j hne, if_neg (Nat.not_lt_of_ge (Nat.le_of_succ_le_succ ht))] at hj
          nomatch hj
      have hDef1 : countDefect (playAt σ' t) = 1 := by
        have hEq := countActExt .defect (a := playAt σ' t) (b := freeRiderProfile cfg.n 1) (fun j => by
          unfold freeRiderProfile
          cases decEq j i0 with
          | isTrue heq =>
            rw [heq, hShape.1 t]
            have h0 : i0.val < 1 := Nat.zero_lt_succ 0
            rw [if_pos h0]
          | isFalse hne =>
            rw [hShape.2 t j hne, if_neg (Nat.not_lt_of_ge (Nat.le_of_succ_le_succ ht))]
            have hNot0 : ¬ (j.val < 1) := fun h => hne (Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le _)))
            rw [if_neg hNot0])
        change countAct .defect (playAt σ' t) = 1
        rw [hEq]
        exact countDefectFreeRiderProfile (Nat.le_trans (by decide : 1 ≤ 2) cfg.hn)
      have hDrain : totalDrain cfg (playAt σ' t) = cfg.baseDrain + cfg.defectDrain := by
        unfold totalDrain; rw [hDef1, hRet0, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
      rw [hDrain]
      have hGe : reserveAt cfg r0 σ' t ≤
          reserveAt cfg r0 σ' t + cfg.regen - (cfg.baseDrain + cfg.defectDrain) := by
        have h1 : reserveAt cfg r0 σ' t + (cfg.baseDrain + cfg.defectDrain) ≤
            reserveAt cfg r0 σ' t + cfg.regen := Nat.add_le_add_left hOneDefSafe _
        exact leOfAddLeAddRight (cfg.baseDrain + cfg.defectDrain)
          (Nat.le_trans h1 (Nat.le_of_eq (subAddCancel (Nat.le_trans hOneDefSafe (Nat.le_add_left _ _))).symm))
      exact leNatMin cfg.hFloorLeCap (Nat.le_trans hPrev hGe)
  let v : Nat → Int := fun t => if t < lag then cfg.piDefect else cfg.piPunish
  have hVLeU' : ∀ t, v t ≤ payoffStream cfg r0 σ' i0 t := by
    intro t
    dsimp only [v, payoffStream, nStagePayoff]
    cases Nat.decLt t lag with
    | isTrue hLt =>
      rw [if_pos hLt]
      have hAlive := hResLagSafe t (Nat.le_of_lt hLt)
      have hRet0 : countRetal (playAt σ' t) = 0 := by
        refine countActZeroOfNone .retal (fun j hj => ?_)
        cases decEq j i0 with
        | isTrue heq => rw [heq, hShape.1 t] at hj; nomatch hj
        | isFalse hne =>
          rw [hShape.2 t j hne, if_neg (Nat.not_lt_of_ge (Nat.le_of_lt_succ hLt))] at hj
          nomatch hj
      rw [if_neg (Nat.not_lt_of_ge hAlive), hRet0, if_neg (Nat.lt_irrefl 0), hShape.1 t]
      exact intLeRefl _
    | isFalse hGe =>
      rw [if_neg hGe]
      have hTauLt : cfg.tau < t := Nat.ge_of_not_lt hGe
      obtain ⟨j, hjNe⟩ := existsOtherPlayer cfg i0
      have hjRet : playAt σ' t j = .retal := by rw [hShape.2 t j hjNe, if_pos hTauLt]
      have hRetPos : 0 < countRetal (playAt σ' t) := countActPosOfWitness .retal j hjRet
      cases hPostSafeOrMild with
      | inl hAllAlive =>
        rw [if_neg (Nat.not_lt_of_ge (hAllAlive t)), if_pos hRetPos]
        exact intLeRefl _
      | inr hMild =>
        cases Nat.decLt (reserveAt cfg r0 σ' t) cfg.floor with
        | isTrue _ => exact hMild
        | isFalse _ => rw [if_pos hRetPos]; exact intLeRefl _
  have hDiffDenPos : 0 < Int.ofNat dDen - Int.ofNat dNum :=
    intZeroLtSubIff.mpr (intOfNatLtIff.mpr cfg.hDiscLt)
  have hGapEq : gain + loss = cfg.piDefect - cfg.piPunish := by
    dsimp only [gain, loss]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        intAddAssoc cfg.piDefect (-cfg.piCoop), intAddComm (-cfg.piCoop),
        intAddAssoc cfg.piCoop (-cfg.piPunish) (-cfg.piCoop),
        intAddComm (-cfg.piPunish) (-cfg.piCoop),
        ← intAddAssoc cfg.piCoop (-cfg.piCoop) (-cfg.piPunish),
        intAddRightNeg, intZeroAdd]
  have hDeltaPos : 1 ≤ gain * Int.ofNat (natPow dDen lag) -
      (gain + loss) * Int.ofNat (natPow dNum lag) := by
    rw [hGapEq]
    exact intZeroLtSubIff.mpr hSlow
  have hLossNonNeg : 0 ≤ loss := intSubNonNegIff.mpr hPLeC
  let lossScale : Nat := (loss * Int.ofNat (natPow dNum lag)).natAbs
  obtain ⟨M₀, hM₀⟩ := existsStrictExpCatchUp dNum dDen lossScale cfg.hDiscLt
  have hOver : overtakingPref dNum dDen
      (payoffStream cfg r0 (allTrigger cfg) i0)
      (payoffStream cfg r0 σ' i0) := by
    refine ⟨lag + M₀, fun H hH => ?_⟩
    rw [discSumCongr dNum dDen H _ _ (fun t _ => hBase.2 i0 t)]
    have hVLe : discSumInt dNum dDen H v ≤ discSumInt dNum dDen H (payoffStream cfg r0 σ' i0) :=
      discSumMono dNum dDen H v _ (fun t _ => hVLeU' t)
    have hStrict : discSumInt dNum dDen H (fun _ => cfg.piCoop) < discSumInt dNum dDen H v := by
      let m := H - lag
      have hMGe : M₀ ≤ m := leSubOfAddLe hH
      have hHSplit : H = lag + m := (addSubOfLe (Nat.le_trans (Nat.le_add_right _ M₀) hH)).symm
      rw [hHSplit, discSumSplit dNum dDen lag m (fun _ => cfg.piCoop),
          discSumSplit dNum dDen lag m v]
      have hMid : discSumInt dNum dDen lag v = discSumInt dNum dDen lag (fun _ => cfg.piDefect) :=
        discSumCongr dNum dDen lag _ _ (fun t ht => by dsimp only [v]; rw [if_pos ht])
      have hEnd : discSumInt dNum dDen m (fun t => v (t + lag)) =
          discSumInt dNum dDen m (fun _ => cfg.piPunish) :=
        discSumCongr dNum dDen m _ _ (fun t _ => by
          dsimp only [v]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_left lag t))])
      rw [hMid, hEnd]
      have hDiffPos : 0 < (Int.ofNat dDen - Int.ofNat dNum) *
          ((Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piDefect) +
            Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piPunish)) -
           (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piCoop) +
            Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piCoop))) := by
        rw [lagPhaseDiffEq dNum dDen lag m cfg.piCoop cfg.piDefect cfg.piPunish,
            lagPhaseMarginIdentity dNum dDen lag m gain loss]
        have hCatch : loss * Int.ofNat (natPow dNum lag) * Int.ofNat (natPow dNum m) <
            Int.ofNat (natPow dDen m) := by
          have hNN : 0 ≤ loss * Int.ofNat (natPow dNum lag) := by
            have hL0 : Int.NonNeg loss := by rw [← intSubZero loss]; exact hLossNonNeg
            show Int.NonNeg (loss * Int.ofNat (natPow dNum lag) - 0)
            rw [intSubZero]
            exact intNonNegMul hL0 (Int.NonNeg.mk _)
          have hAbs : loss * Int.ofNat (natPow dNum lag) = Int.ofNat lossScale := by
            cases hv : loss * Int.ofNat (natPow dNum lag) with
            | ofNat k =>
              change Int.ofNat k = Int.ofNat (loss * Int.ofNat (natPow dNum lag)).natAbs
              rw [hv]; rfl
            | negSucc _ => rw [hv] at hNN; cases hNN
          rw [hAbs, ← intOfNatMul]
          exact intOfNatLtIff.mpr (hM₀ m hMGe)
        let DM := Int.ofNat (natPow dDen m)
        let NM := Int.ofNat (natPow dNum m)
        let DL := Int.ofNat (natPow dDen lag)
        let NL := Int.ofNat (natPow dNum lag)
        have hFlip : loss * NL * NM - DM * ((gain + loss) * NL - gain * DL) =
            DM * (gain * DL - (gain + loss) * NL) + loss * NL * NM := by
          have hNegDiff : -((gain + loss) * NL - gain * DL) = gain * DL - (gain + loss) * NL := by
            rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd, Int.neg_neg, intAddComm]
          have hPull : -(DM * ((gain + loss) * NL - gain * DL)) =
              DM * (gain * DL - (gain + loss) * NL) := by
            have h1 := intMulSub DM 0 ((gain + loss) * NL - gain * DL)
            rw [Int.mul_zero] at h1
            have hZ1 : ∀ x : Int, (0 : Int) - x = -x := fun x => by
              rw [Int.sub_eq_add_neg, intZeroAdd]
            rw [hZ1, hZ1, hNegDiff] at h1
            exact h1.symm
          rw [Int.sub_eq_add_neg, hPull, intAddComm]
        rw [hFlip]
        have hTerm1 : DM ≤ DM * (gain * DL - (gain + loss) * NL) := by
          have := intMulLeMulOfNonNegLeft (intOfNatNonNeg (natPow dDen m)) hDeltaPos
          rw [intMulOne] at this
          exact this
        have hTerm2 : 0 ≤ loss * NL * NM := by
          have hL0 : Int.NonNeg loss := by rw [← intSubZero loss]; exact hLossNonNeg
          show Int.NonNeg (loss * NL * NM - 0)
          rw [intSubZero]
          exact intNonNegMul (intNonNegMul hL0 (Int.NonNeg.mk _)) (Int.NonNeg.mk _)
        have hDenPos : 0 < DM := intOfNatLtIff.mpr (natPowPos cfg.hDiscPos m)
        have hSumGe : DM * (gain * DL - (gain + loss) * NL) ≤
            DM * (gain * DL - (gain + loss) * NL) + loss * NL * NM := by
          have := intAddLeAddLeft (DM * (gain * DL - (gain + loss) * NL)) hTerm2
          rw [Int.add_zero] at this
          exact this
        exact intLtOfLtOfLe hDenPos (intLeTrans hTerm1 hSumGe)
      -- Cancel positive factor (dDen - dNum)
      rw [intMulSub] at hDiffPos
      have hLtMul : (Int.ofNat dDen - Int.ofNat dNum) *
          (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piCoop) +
           Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piCoop)) <
          (Int.ofNat dDen - Int.ofNat dNum) *
          (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piDefect) +
           Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piPunish)) :=
        intZeroLtSubIff.mp hDiffPos
      cases intLtOrEqOrGt
          (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piCoop) +
           Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piCoop))
          (Int.ofNat (natPow dDen m) * discSumInt dNum dDen lag (fun _ => cfg.piDefect) +
           Int.ofNat (natPow dNum lag) * discSumInt dNum dDen m (fun _ => cfg.piPunish)) with
      | inl ok => exact ok
      | inr hrest =>
        cases hrest with
        | inl heq => rw [heq] at hLtMul; exact False.elim (intLtIrrefl _ hLtMul)
        | inr hgt =>
          exact False.elim (intNotLtOfGe
            (intMulLeMulOfNonNegLeft (intLeOfLt hDiffDenPos) (intLeOfLt hgt)) hLtMul)
    exact intLtOfLtOfLe hStrict hVLe
  exact ⟨hOver, fun hNash => hNash i0 (alwaysDefectStrat cfg.n) hOver⟩

end InfiniteHorizonTrigger

/-! ## 5. Exact Cross-Multiplied Mixed-Strategy Inspection Game (`mixedAuditDefectionPhaseLawIff`) -/

section MixedInspectionGame

/-- Exact rational probability `num / den` with `0 < den` and `num ≤ den`. -/
structure ProbQ where
  num : Nat
  den : Nat
  hDenPos : 0 < den
  hLe : num ≤ den

/-- Cross-multiplied equality of rational probabilities. -/
def ProbQ.eq (p₁ p₂ : ProbQ) : Prop :=
  p₁.num * p₂.den = p₂.num * p₁.den

/-- Symbolic parameters of the 2-role inspection/audit game with bribe capture. -/
structure InspectionCfg where
  auditCost : Nat
  defectGain : Nat
  penalty : Nat
  auditorStake : Nat
  honestPay : Nat
  bribeCap : Nat

/-- Interior non-degenerate regime where pure equilibria fail and bribe capture is deterred. -/
def InspectionCfg.IsInterior (ic : InspectionCfg) : Prop :=
  0 < ic.auditCost ∧
  ic.auditCost < ic.auditorStake + ic.honestPay ∧
  0 < ic.defectGain ∧
  ic.defectGain < ic.penalty ∧
  ic.bribeCap + ic.auditCost ≤ ic.auditorStake + ic.honestPay

/-- Pure inspection game payoffs (Agent: `false`=comply, `true`=defect;
Auditor: `false`=skip, `true`=audit). -/
def inspectAgentPay (ic : InspectionCfg) (defect audit : Bool) : Int :=
  match defect, audit with
  | false, _ => 0
  | true, false => Int.ofNat ic.defectGain
  | true, true => Int.ofNat ic.defectGain - Int.ofNat ic.penalty

def inspectAuditorPay (ic : InspectionCfg) (defect audit : Bool) : Int :=
  match defect, audit with
  | false, false => Int.ofNat ic.honestPay
  | false, true => Int.ofNat ic.honestPay - Int.ofNat ic.auditCost
  | true, false => -Int.ofNat ic.auditorStake
  | true, true => Int.ofNat ic.honestPay - Int.ofNat ic.auditCost

/-- Pure normal-form inspection game wrapped into `StrategicGame`. -/
def inspectPureGame (ic : InspectionCfg) : StrategicGame Bool (fun _ => Bool) (Bool → Int) :=
  intPayoffGame
    (fun i a => if i then inspectAuditorPay ic (a false) (a true) else inspectAgentPay ic (a false) (a true))
    (fun i a b h => by dsimp only; rw [h false, h true])

/-- Scaled (by `p.den`) agent expected payoff of pure `defect` vs audit probability `p`. -/
def agentDefectScaled (ic : InspectionCfg) (p : ProbQ) : Int :=
  Int.ofNat (p.den * ic.defectGain) - Int.ofNat (p.num * ic.penalty)

/-- Scaled (by `q.den`) auditor expected gain of `audit` over `skip` vs defect probability `q`. -/
def auditorAuditGainScaled (ic : InspectionCfg) (q : ProbQ) : Int :=
  Int.ofNat (q.num * (ic.auditorStake + ic.honestPay)) - Int.ofNat (q.den * ic.auditCost)

/-- Full cross-multiplied (by `p.den * q.den`) expected payoff of the Agent at `(p, q)`. -/
def agentExpPay (ic : InspectionCfg) (p q : ProbQ) : Int :=
  Int.ofNat q.num * agentDefectScaled ic p

/-- Full cross-multiplied (by `p.den * q.den`) expected payoff of the Auditor at `(p, q)`. -/
def auditorExpPay (ic : InspectionCfg) (p q : ProbQ) : Int :=
  Int.ofNat p.num * auditorAuditGainScaled ic q

/-- Exact cross-multiplied bribe-resistant mixed Nash equilibrium:
1. `q` is a best response for the agent against `p` (comparing cross-multiplied at fixed `p`);
2. `p` is a best response for the auditor against `q` (comparing cross-multiplied at fixed `q`);
3. Honest enforcement beats accepting a bribe `bribeCap` upon catching defection
   (`bribeCap + auditCost ≤ auditorStake + honestPay`). -/
def IsMixedAuditEq (ic : InspectionCfg) (p q : ProbQ) : Prop :=
  (∀ q' : ProbQ, Int.ofNat q.den * agentExpPay ic p q' ≤ Int.ofNat q'.den * agentExpPay ic p q) ∧
  (∀ p' : ProbQ, Int.ofNat p.den * auditorExpPay ic p' q ≤ Int.ofNat p'.den * auditorExpPay ic p q) ∧
  ic.bribeCap + ic.auditCost ≤ ic.auditorStake + ic.honestPay

/-- Canonical endpoints `0 = (0, 1)` and `1 = (1, 1)`. -/
def probZero : ProbQ := ⟨0, 1, Nat.zero_lt_succ 0, Nat.zero_le 1⟩
def probOne : ProbQ := ⟨1, 1, Nat.zero_lt_succ 0, Nat.le_refl 1⟩

private theorem probQDiffEq (p₁ p₂ : ProbQ) :
    Int.ofNat p₁.den * Int.ofNat p₂.num - Int.ofNat p₂.den * Int.ofNat p₁.num =
    Int.ofNat (p₁.den * p₂.num) - Int.ofNat (p₂.den * p₁.num) := rfl

private theorem mulLeOfNonNegAgent (ic : InspectionCfg) (p q : ProbQ) :
    (∀ q' : ProbQ, Int.ofNat q.den * agentExpPay ic p q' ≤ Int.ofNat q'.den * agentExpPay ic p q) ↔
      (0 < agentDefectScaled ic p → q.num = q.den) ∧
      (agentDefectScaled ic p < 0 → q.num = 0) := by
  let d := agentDefectScaled ic p
  constructor
  · intro hBest
    refine ⟨fun hPos => ?_, fun hNeg => ?_⟩
    · have h1 := hBest probOne
      dsimp only [agentExpPay, probOne] at h1
      change Int.ofNat q.den * (1 * d) ≤ 1 * (Int.ofNat q.num * d) at h1
      rw [Int.one_mul, Int.one_mul, intMulComm (Int.ofNat q.den) d, intMulComm (Int.ofNat q.num) d] at h1
      have hNat : q.den ≤ q.num := intOfNatLeIff.mp (intPosMulLeCancel hPos h1)
      exact Nat.le_antisymm q.hLe hNat
    · have h0 := hBest probZero
      dsimp only [agentExpPay, probZero] at h0
      change Int.ofNat q.den * (0 * d) ≤ 1 * (Int.ofNat q.num * d) at h0
      rw [intZeroMul, Int.mul_zero, Int.one_mul] at h0
      have hFlip : Int.ofNat q.num * (-d) ≤ 0 := by
        have hSub : -(Int.ofNat q.num * d) = Int.ofNat q.num * (-d) := by
          have := intMulSub (Int.ofNat q.num) 0 d
          rw [Int.mul_zero, Int.sub_eq_add_neg, intZeroAdd, Int.sub_eq_add_neg, intZeroAdd] at this
          exact this.symm
        rw [← hSub]
        have := intAddLeAddRight (-(Int.ofNat q.num * d)) h0
        rw [intZeroAdd, intAddRightNeg] at this
        exact this
      have hNegPos : 0 < -d := by
        have := intAddLtAddRight (-d) hNeg
        rw [intAddRightNeg, intZeroAdd] at this
        exact this
      have hNat : q.num ≤ 0 := intOfNatLeIff.mp (intPosMulLeCancel hNegPos (by
        rw [intMulComm (-d) (Int.ofNat q.num)]
        change Int.ofNat q.num * (-d) ≤ (-d) * 0
        rw [Int.mul_zero]; exact hFlip))
      exact Nat.eq_zero_of_le_zero hNat
  · intro ⟨hPosCase, hNegCase⟩ q'
    dsimp only [agentExpPay]
    change Int.ofNat q.den * (Int.ofNat q'.num * d) ≤ Int.ofNat q'.den * (Int.ofNat q.num * d)
    rw [← intMulAssoc, ← intMulAssoc, ← intOfNatMul, ← intOfNatMul]
    cases intLtOrEqOrGt d 0 with
    | inr hr =>
      cases hr with
      | inl hz => rw [hz, Int.mul_zero, Int.mul_zero]; exact intLeRefl 0
      | inr hpos =>
        have hEq := hPosCase hpos
        rw [hEq]
        refine intMulLeMulOfNonNegRight (intLeOfLt hpos) (intOfNatLeIff.mpr ?_)
        calc q.den * q'.num ≤ q.den * q'.den := Nat.mul_le_mul_left _ q'.hLe
          _ = q'.den * q.den := Nat.mul_comm _ _
    | inl hneg =>
      have hEq := hNegCase hneg
      rw [hEq, Nat.mul_zero]
      change Int.ofNat (q.den * q'.num) * d ≤ 0 * d
      rw [intZeroMul]
      have hNN : Int.NonNeg (-d) := by
        have := intAddLtAddRight (-d) hneg
        rw [intAddRightNeg, intZeroAdd] at this
        have hLe := intLeOfLt this
        change Int.NonNeg (-d - 0) at hLe
        rw [intSubZero] at hLe
        exact hLe
      have hMulNN : 0 ≤ Int.ofNat (q.den * q'.num) * (-d) := by
        show Int.NonNeg (Int.ofNat (q.den * q'.num) * (-d) - 0)
        rw [intSubZero]
        exact intNonNegMul (Int.NonNeg.mk _) hNN
      have hSub : Int.ofNat (q.den * q'.num) * (-d) = -(Int.ofNat (q.den * q'.num) * d) := by
        have := intMulSub (Int.ofNat (q.den * q'.num)) 0 d
        rw [Int.mul_zero, Int.sub_eq_add_neg, intZeroAdd, Int.sub_eq_add_neg, intZeroAdd] at this
        exact this
      rw [hSub] at hMulNN
      have := intAddLeAddRight (Int.ofNat (q.den * q'.num) * d) hMulNN
      rw [intZeroAdd, intAddLeftNeg] at this
      exact this

private theorem mulLeOfNonNegAuditor (ic : InspectionCfg) (p q : ProbQ) :
    (∀ p' : ProbQ, Int.ofNat p.den * auditorExpPay ic p' q ≤ Int.ofNat p'.den * auditorExpPay ic p q) ↔
      (0 < auditorAuditGainScaled ic q → p.num = p.den) ∧
      (auditorAuditGainScaled ic q < 0 → p.num = 0) := by
  let d := auditorAuditGainScaled ic q
  constructor
  · intro hBest
    refine ⟨fun hPos => ?_, fun hNeg => ?_⟩
    · have h1 := hBest probOne
      dsimp only [auditorExpPay, probOne] at h1
      change Int.ofNat p.den * (1 * d) ≤ 1 * (Int.ofNat p.num * d) at h1
      rw [Int.one_mul, Int.one_mul, intMulComm (Int.ofNat p.den) d, intMulComm (Int.ofNat p.num) d] at h1
      have hNat : p.den ≤ p.num := intOfNatLeIff.mp (intPosMulLeCancel hPos h1)
      exact Nat.le_antisymm p.hLe hNat
    · have h0 := hBest probZero
      dsimp only [auditorExpPay, probZero] at h0
      change Int.ofNat p.den * (0 * d) ≤ 1 * (Int.ofNat p.num * d) at h0
      rw [intZeroMul, Int.mul_zero, Int.one_mul] at h0
      have hFlip : Int.ofNat p.num * (-d) ≤ 0 := by
        have hSub : -(Int.ofNat p.num * d) = Int.ofNat p.num * (-d) := by
          have := intMulSub (Int.ofNat p.num) 0 d
          rw [Int.mul_zero, Int.sub_eq_add_neg, intZeroAdd, Int.sub_eq_add_neg, intZeroAdd] at this
          exact this.symm
        rw [← hSub]
        have := intAddLeAddRight (-(Int.ofNat p.num * d)) h0
        rw [intZeroAdd, intAddRightNeg] at this
        exact this
      have hNegPos : 0 < -d := by
        have := intAddLtAddRight (-d) hNeg
        rw [intAddRightNeg, intZeroAdd] at this
        exact this
      have hNat : p.num ≤ 0 := intOfNatLeIff.mp (intPosMulLeCancel hNegPos (by
        rw [intMulComm (-d) (Int.ofNat p.num)]
        change Int.ofNat p.num * (-d) ≤ (-d) * 0
        rw [Int.mul_zero]; exact hFlip))
      exact Nat.eq_zero_of_le_zero hNat
  · intro ⟨hPosCase, hNegCase⟩ p'
    dsimp only [auditorExpPay]
    change Int.ofNat p.den * (Int.ofNat p'.num * d) ≤ Int.ofNat p'.den * (Int.ofNat p.num * d)
    rw [← intMulAssoc, ← intMulAssoc, ← intOfNatMul, ← intOfNatMul]
    cases intLtOrEqOrGt d 0 with
    | inr hr =>
      cases hr with
      | inl hz => rw [hz, Int.mul_zero, Int.mul_zero]; exact intLeRefl 0
      | inr hpos =>
        have hEq := hPosCase hpos
        rw [hEq]
        refine intMulLeMulOfNonNegRight (intLeOfLt hpos) (intOfNatLeIff.mpr ?_)
        calc p.den * p'.num ≤ p.den * p'.den := Nat.mul_le_mul_left _ p'.hLe
          _ = p'.den * p.den := Nat.mul_comm _ _
    | inl hneg =>
      have hEq := hNegCase hneg
      rw [hEq, Nat.mul_zero]
      change Int.ofNat (p.den * p'.num) * d ≤ 0 * d
      rw [intZeroMul]
      have hNN : Int.NonNeg (-d) := by
        have := intAddLtAddRight (-d) hneg
        rw [intAddRightNeg, intZeroAdd] at this
        have hLe := intLeOfLt this
        change Int.NonNeg (-d - 0) at hLe
        rw [intSubZero] at hLe
        exact hLe
      have hMulNN : 0 ≤ Int.ofNat (p.den * p'.num) * (-d) := by
        show Int.NonNeg (Int.ofNat (p.den * p'.num) * (-d) - 0)
        rw [intSubZero]
        exact intNonNegMul (Int.NonNeg.mk _) hNN
      have hSub : Int.ofNat (p.den * p'.num) * (-d) = -(Int.ofNat (p.den * p'.num) * d) := by
        have := intMulSub (Int.ofNat (p.den * p'.num)) 0 d
        rw [Int.mul_zero, Int.sub_eq_add_neg, intZeroAdd, Int.sub_eq_add_neg, intZeroAdd] at this
        exact this
      rw [hSub] at hMulNN
      have := intAddLeAddRight (Int.ofNat (p.den * p'.num) * d) hMulNN
      rw [intZeroAdd, intAddLeftNeg] at this
      exact this

/-- **(a) No Pure Nash Equilibrium in the Interior Regime (`inspectionGameNoPureNash`).** -/
theorem inspectionGameNoPureNash (ic : InspectionCfg) (hInt : ic.IsInterior) :
    ∀ a : Bool → Bool, ¬ PureNashProfile (inspectPureGame ic) a := by
  intro a hNash
  cases hD : a false with
  | false =>
    cases hA : a true with
    | false =>
      -- (comply, skip): agent strictly prefers defecting
      apply hNash false true
      dsimp only [inspectPureGame, intPayoffGame]
      rw [updateActSelf, updateActNe a (by decide), hD, hA]
      exact intOfNatLtIff.mpr hInt.2.2.1
    | true =>
      -- (comply, audit): auditor strictly prefers skipping
      apply hNash true false
      dsimp only [inspectPureGame, intPayoffGame]
      rw [updateActSelf, updateActNe a (by decide), hD, hA]
      have hPos : 0 < Int.ofNat ic.auditCost := intOfNatLtIff.mpr hInt.1
      have := intAddLtAddLeft (Int.ofNat ic.honestPay - Int.ofNat ic.auditCost) hPos
      rw [Int.add_zero, intSubAddCancel] at this
      exact this
  | true =>
    cases hA : a true with
    | false =>
      -- (defect, skip): auditor strictly prefers auditing
      apply hNash true true
      dsimp only [inspectPureGame, intPayoffGame]
      rw [updateActSelf, updateActNe a (by decide), hD, hA]
      dsimp only [inspectAuditorPay]
      have hLt : Int.ofNat ic.auditCost < Int.ofNat (ic.auditorStake + ic.honestPay) :=
        intOfNatLtIff.mpr hInt.2.1
      have := intAddLtAddRight (-(Int.ofNat ic.auditorStake) - Int.ofNat ic.auditCost) hLt
      rw [intOfNatAdd] at this
      have hL : Int.ofNat ic.auditCost + (-Int.ofNat ic.auditorStake - Int.ofNat ic.auditCost) =
          -Int.ofNat ic.auditorStake := by
        rw [Int.sub_eq_add_neg, intAddComm (-Int.ofNat ic.auditorStake), ← intAddAssoc,
            intAddRightNeg, intZeroAdd]
      have hR : (Int.ofNat ic.auditorStake + Int.ofNat ic.honestPay) +
            (-Int.ofNat ic.auditorStake - Int.ofNat ic.auditCost) =
          Int.ofNat ic.honestPay - Int.ofNat ic.auditCost := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg,
            intAddComm (Int.ofNat ic.auditorStake) (Int.ofNat ic.honestPay),
            intAddAssoc (Int.ofNat ic.honestPay), ← intAddAssoc (Int.ofNat ic.auditorStake),
            intAddRightNeg, intZeroAdd]
      rw [hL, hR] at this
      exact this
    | true =>
      -- (defect, audit): agent strictly prefers complying
      apply hNash false false
      dsimp only [inspectPureGame, intPayoffGame]
      rw [updateActSelf, updateActNe a (by decide), hD, hA]
      dsimp only [inspectAgentPay]
      have hLt : Int.ofNat ic.defectGain < Int.ofNat ic.penalty := intOfNatLtIff.mpr hInt.2.2.2.1
      have := intAddLtAddRight (-Int.ofNat ic.penalty) hLt
      rw [← Int.sub_eq_add_neg, intAddRightNeg] at this
      exact this

/-- **(b) Unique Exact Indifference Rates (`mixedAuditIndifferenceUniqueIff`).** -/
theorem mixedAuditIndifferenceUniqueIff (ic : InspectionCfg) (hInt : ic.IsInterior)
    (p q : ProbQ) :
    IsMixedAuditEq ic p q ↔
      p.num * ic.penalty = ic.defectGain * p.den ∧
      q.num * (ic.auditorStake + ic.honestPay) = ic.auditCost * q.den := by
  have hS : 0 < ic.auditorStake + ic.honestPay := Nat.lt_trans hInt.1 hInt.2.1
  have hP : 0 < ic.penalty := Nat.lt_trans hInt.2.2.1 hInt.2.2.2.1
  constructor
  · rintro ⟨hAg, hAu, _⟩
    have ⟨hAgPos, hAgNeg⟩ := (mulLeOfNonNegAgent ic p q).mp hAg
    have ⟨hAuPos, hAuNeg⟩ := (mulLeOfNonNegAuditor ic p q).mp hAu
    have hPInd : p.num * ic.penalty = ic.defectGain * p.den := by
      cases intLtOrEqOrGt (agentDefectScaled ic p) 0 with
      | inr hr =>
        cases hr with
        | inl hz =>
          have hEq := intSubEqZeroIff.mp hz
          have hNat : p.den * ic.defectGain = p.num * ic.penalty :=
            Nat.le_antisymm
              (intOfNatLeIff.mp (by rw [hEq]; exact intLeRefl _))
              (intOfNatLeIff.mp (by rw [hEq]; exact intLeRefl _))
          rw [Nat.mul_comm p.den ic.defectGain] at hNat
          exact hNat.symm
        | inr hpos =>
          have hQ1 : q.num = q.den := hAgPos hpos
          have hAuGPos : 0 < auditorAuditGainScaled ic q := by
            dsimp only [auditorAuditGainScaled]
            rw [hQ1]
            exact intZeroLtSubIff.mpr (intOfNatLtIff.mpr (Nat.mul_lt_mul_of_pos_left hInt.2.1 q.hDenPos))
          have hP1 : p.num = p.den := hAuPos hAuGPos
          dsimp only [agentDefectScaled] at hpos
          rw [hP1] at hpos
          have hLt := intOfNatLtIff.mp (intZeroLtSubIff.mp hpos)
          exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left p.den (Nat.le_of_lt hInt.2.2.2.1)) hLt)
      | inl hneg =>
        have hQ0 : q.num = 0 := hAgNeg hneg
        have hAuGNeg : auditorAuditGainScaled ic q < 0 := by
          dsimp only [auditorAuditGainScaled]
          rw [hQ0, Nat.zero_mul]
          change 0 - Int.ofNat (q.den * ic.auditCost) < 0
          have hC : 0 < Int.ofNat (q.den * ic.auditCost) := intOfNatLtIff.mpr (Nat.mul_pos q.hDenPos hInt.1)
          have := intAddLtAddRight (-Int.ofNat (q.den * ic.auditCost)) hC
          rw [intZeroAdd, intAddRightNeg] at this
          rw [Int.sub_eq_add_neg, intZeroAdd]
          exact this
        have hP0 : p.num = 0 := hAuNeg hAuGNeg
        dsimp only [agentDefectScaled] at hneg
        rw [hP0, Nat.zero_mul] at hneg
        change Int.ofNat (p.den * ic.defectGain) - 0 < 0 at hneg
        rw [intSubZero] at hneg
        have hG : 0 < Int.ofNat (p.den * ic.defectGain) :=
          intOfNatLtIff.mpr (Nat.mul_pos p.hDenPos hInt.2.2.1)
        exact False.elim (intNotLtOfGe (intLeOfLt hG) hneg)
    have hQInd : q.num * (ic.auditorStake + ic.honestPay) = ic.auditCost * q.den := by
      cases intLtOrEqOrGt (auditorAuditGainScaled ic q) 0 with
      | inr hr =>
        cases hr with
        | inl hz =>
          have hEq := intSubEqZeroIff.mp hz
          have hNat : q.num * (ic.auditorStake + ic.honestPay) = q.den * ic.auditCost :=
            Nat.le_antisymm
              (intOfNatLeIff.mp (by rw [hEq]; exact intLeRefl _))
              (intOfNatLeIff.mp (by rw [hEq]; exact intLeRefl _))
          rw [Nat.mul_comm q.den ic.auditCost] at hNat
          exact hNat
        | inr hpos =>
          have hP1 : p.num = p.den := hAuPos hpos
          rw [hP1] at hPInd
          have hEq : ic.penalty = ic.defectGain := by
            cases Nat.lt_or_ge ic.defectGain ic.penalty with
            | inl hlt =>
              exact False.elim (Nat.ne_of_gt
                (by rw [Nat.mul_comm ic.defectGain p.den]
                    exact Nat.mul_lt_mul_of_pos_left hlt p.hDenPos) hPInd)
            | inr hge => exact Nat.le_antisymm hge (Nat.le_of_lt hInt.2.2.2.1)
          exact False.elim (Nat.ne_of_lt hInt.2.2.2.1 hEq.symm)
      | inl hneg =>
        have hP0 : p.num = 0 := hAuNeg hneg
        rw [hP0, Nat.zero_mul] at hPInd
        have hPos : 0 < ic.defectGain * p.den := Nat.mul_pos hInt.2.2.1 p.hDenPos
        exact False.elim (Nat.ne_of_lt hPos hPInd)
    exact ⟨hPInd, hQInd⟩
  · rintro ⟨hPInd, hQInd⟩
    have hAgZero : agentDefectScaled ic p = 0 := by
      dsimp only [agentDefectScaled]
      apply intSubEqZeroIff.mpr
      exact congrArg Int.ofNat (by rw [Nat.mul_comm p.den ic.defectGain, hPInd])
    have hAuZero : auditorAuditGainScaled ic q = 0 := by
      dsimp only [auditorAuditGainScaled]
      apply intSubEqZeroIff.mpr
      exact congrArg Int.ofNat (by rw [Nat.mul_comm q.den ic.auditCost, hQInd])
    refine ⟨?_, ?_, hInt.2.2.2.2⟩
    · exact (mulLeOfNonNegAgent ic p q).mpr
        ⟨fun h => False.elim (intLtIrrefl 0 (hAgZero ▸ h)),
         fun h => False.elim (intLtIrrefl 0 (hAgZero ▸ h))⟩
    · exact (mulLeOfNonNegAuditor ic p q).mpr
        ⟨fun h => False.elim (intLtIrrefl 0 (hAuZero ▸ h)),
         fun h => False.elim (intLtIrrefl 0 (hAuZero ▸ h))⟩

/-- **(c) Breakdown Walls (`mixedDeterrenceBreakdownWall`).** -/
theorem mixedDeterrenceBreakdownWall (ic : InspectionCfg) :
    (ic.penalty < ic.defectGain →
      ¬ ∃ p : ProbQ, p.num * ic.penalty = ic.defectGain * p.den) ∧
    (ic.auditorStake + ic.honestPay < ic.bribeCap + ic.auditCost →
      ∀ p q : ProbQ, ¬ IsMixedAuditEq ic p q) ∧
    (ic.auditorStake + ic.honestPay < ic.auditCost →
      ¬ ∃ q : ProbQ, q.num * (ic.auditorStake + ic.honestPay) = ic.auditCost * q.den) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro hLt ⟨p, hp⟩
    have hLe : p.num * ic.penalty ≤ p.den * ic.penalty := Nat.mul_le_mul_right _ p.hLe
    have hStrict : p.den * ic.penalty < p.den * ic.defectGain :=
      Nat.mul_lt_mul_of_pos_left hLt p.hDenPos
    rw [Nat.mul_comm p.den ic.defectGain] at hStrict
    exact Nat.not_lt_of_ge hLe (hp ▸ hStrict)
  · intro hBribe _ _ ⟨_, _, hRes⟩
    exact Nat.not_lt_of_ge hRes hBribe
  · rintro hLt ⟨q, hq⟩
    have hLe : q.num * (ic.auditorStake + ic.honestPay) ≤ q.den * (ic.auditorStake + ic.honestPay) :=
      Nat.mul_le_mul_right _ q.hLe
    have hStrict : q.den * (ic.auditorStake + ic.honestPay) < q.den * ic.auditCost :=
      Nat.mul_lt_mul_of_pos_left hLt q.hDenPos
    rw [Nat.mul_comm q.den ic.auditCost] at hStrict
    exact Nat.not_lt_of_ge hLe (hq ▸ hStrict)

/-- **Parametric Mixed Audit–Defection Phase Law (`mixedAuditDefectionPhaseLawIff`).**
Combines (a) no pure Nash equilibrium in the interior regime, (b) exact `↔` characterization and
existence/uniqueness (up to `ProbQ.eq`) of the equilibrium `(p*, q*)`, and (c) breakdown walls
under under-penalization or bribe capture. -/
theorem mixedAuditDefectionPhaseLawIff (ic : InspectionCfg) :
    (ic.IsInterior →
      (∀ a : Bool → Bool, ¬ PureNashProfile (inspectPureGame ic) a) ∧
      (∃ pStar qStar : ProbQ,
        IsMixedAuditEq ic pStar qStar ∧
        ∀ p q : ProbQ, IsMixedAuditEq ic p q ↔ (p.eq pStar ∧ q.eq qStar))) ∧
    (ic.penalty < ic.defectGain →
      ¬ ∃ p : ProbQ, p.num * ic.penalty = ic.defectGain * p.den) ∧
    (ic.auditorStake + ic.honestPay < ic.bribeCap + ic.auditCost →
      ∀ p q : ProbQ, ¬ IsMixedAuditEq ic p q) := by
  have hWall := mixedDeterrenceBreakdownWall ic
  refine ⟨fun hInt => ?_, hWall.1, hWall.2.1⟩
  have hPPos : 0 < ic.penalty := Nat.lt_trans hInt.2.2.1 hInt.2.2.2.1
  have hSPos : 0 < ic.auditorStake + ic.honestPay := Nat.lt_trans hInt.1 hInt.2.1
  let pStar : ProbQ := ⟨ic.defectGain, ic.penalty, hPPos, Nat.le_of_lt hInt.2.2.2.1⟩
  let qStar : ProbQ := ⟨ic.auditCost, ic.auditorStake + ic.honestPay, hSPos, Nat.le_of_lt hInt.2.1⟩
  refine ⟨inspectionGameNoPureNash ic hInt, pStar, qStar, ?_, fun p q => ?_⟩
  · exact (mixedAuditIndifferenceUniqueIff ic hInt pStar qStar).mpr ⟨rfl, rfl⟩
  · exact (mixedAuditIndifferenceUniqueIff ic hInt p q).trans Iff.rfl

end MixedInspectionGame

/-! ## 6. Shape-1 Cycle, Shape-2 Single-Field Ablations, Dumb Baseline & Non-Entailment -/

section WitnessesAndBoundaries

/-- Concrete 3-player configuration with sustainable baseline cooperation and lagged deterrence. -/
def cycleCfg : NPlayerCfg where
  n := 3
  hn := by decide
  floor := 5
  cap := 10
  hFloorPos := by decide
  hFloorLeCap := by decide
  regen := 3
  baseDrain := 2
  defectDrain := 3
  hDefectPos := by decide
  retalSurge := 0
  tau := 0
  piCoop := 6
  piDefect := 10
  piPunish := 2
  piCollapse := 0
  discNum := 3
  discDen := 4
  hDiscPos := by decide
  hDiscLt := by decide

/-- State of the forgiving trigger cycle process: `(reserve, alertFlag)`. -/
abbrev CycleState := Nat × Bool

/-- Same-process 3-player forgiving cycle dynamics: excursion lowers reserve and raises alert;
detection triggers retaliation/reversal and clears alert; sustained compliance restores reserve. -/
def forgivingCycleProc (cfg : NPlayerCfg) : Process CycleState (Fin cfg.n → NAct) where
  step st a st' :=
    st'.1 = nextReserveStep cfg st.1 a ∧
    st'.2 = (if 0 < countDefect a then true else false)

/-- **Shape-1 Multi-Step Excursion → Detection → Reversal → Recovery Cycle Witness:**
On the **exact same `Process`** (`forgivingCycleProc cycleCfg`), starting at `(10, false)`:
1. Excursion: `(defect, coop, coop)` drops reserve `10 → 8` and raises alert `true`;
2. Detection & reversal: `(coop, retal, retal)` clears alert `true → false` and recovers `8 → 9`;
3. Full recovery: `(coop, coop, coop)` restores exact starting state `(10, false)`;
4. **Re-enablement**: from that same restored `(10, false)`, a second identical excursion step is
   enabled and lands at `(8, true)` again — all strictly above `floor = 5`! -/
theorem nPlayerExcursionRecoveryCycle :
    let aDef : Fin 3 → NAct := freeRiderProfile 3 1
    let aRet : Fin 3 → NAct := fun i => if i.val = 0 then .coop else .retal
    let aCoop : Fin 3 → NAct := fun _ => .coop
    let P := forgivingCycleProc cycleCfg
    Trace P (10, false) [aDef, aRet, aCoop] (10, false) ∧
    P.step (10, false) aDef (8, true) ∧
    (cycleCfg.floor ≤ 10 ∧ cycleCfg.floor ≤ 8 ∧ cycleCfg.floor ≤ 9) := by
  intro aDef aRet aCoop P
  have h1 : P.step (10, false) aDef (8, true) := ⟨by decide, by decide⟩
  have h2 : P.step (8, true) aRet (9, false) := ⟨by decide, by decide⟩
  have h3 : P.step (9, false) aCoop (10, false) := ⟨by decide, by decide⟩
  exact ⟨.cons h1 (.cons h2 (.cons h3 (.nil _))), h1, by decide, by decide, by decide⟩

/-- **Shape-2 Single-Field Ablation on Coalition Size `k`** (same `cfg`, only `k` varies). -/
theorem ablationCoalitionK (cfg : NPlayerCfg) (r0 kSafe kBad : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap)
    (hSafe : kSafe < nStar cfg) (hSafeLe : kSafe ≤ cfg.n)
    (hBad : nStar cfg ≤ kBad) (hBadLe : kBad ≤ cfg.n) :
    ViabilityKernel (freeRiderProc cfg kSafe) (fun r => cfg.floor ≤ r) r0 ∧
    ¬ ViabilityKernel (freeRiderProc cfg kBad) (fun r => cfg.floor ≤ r) r0 := by
  have h1 := (criticalFreeRiderThresholdIff cfg r0 kSafe hStartSafe hStartCap hSafeLe).2.2.mpr hSafe
  have h2 : ¬ ViabilityKernel (freeRiderProc cfg kBad) (fun r => cfg.floor ≤ r) r0 := fun hK =>
    Nat.not_lt_of_ge hBad ((criticalFreeRiderThresholdIff cfg r0 kBad hStartSafe hStartCap hBadLe).2.2.mp hK)
  exact ⟨h1, h2⟩

/-- **Shape-2 Single-Field Ablation on Detection Lag `tau`** (only `cfg.tau` changes!).
Note: requiring both `hColLeP : cfg.piCollapse ≤ cfg.piPunish` and
`hMild : cfg.piPunish ≤ cfg.piCollapse` restricts this ablation to the slice
`cfg.piCollapse = cfg.piPunish` (avoiding the separate post-retaliation survival premise). -/
theorem ablationLagTau (cfg : NPlayerCfg) (r0 tauFast tauSlow : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap)
    (hColLeP : cfg.piCollapse ≤ cfg.piPunish)
    (hPLeC : cfg.piPunish ≤ cfg.piCoop)
    (hCLeD : cfg.piCoop ≤ cfg.piDefect)
    (hBaseRegen : cfg.baseDrain ≤ cfg.regen)
    (hOneDefSafe : cfg.baseDrain + cfg.defectDrain ≤ cfg.regen)
    (hMild : cfg.piPunish ≤ cfg.piCollapse)
    (hFast :
      (cfg.piDefect - cfg.piCoop) * Int.ofNat (natPow cfg.discDen (tauFast + 1)) <
      (cfg.piDefect - cfg.piPunish) * Int.ofNat (natPow cfg.discNum (tauFast + 1)))
    (hSlow :
      (cfg.piDefect - cfg.piPunish) * Int.ofNat (natPow cfg.discNum (tauSlow + 1)) <
      (cfg.piDefect - cfg.piCoop) * Int.ofNat (natPow cfg.discDen (tauSlow + 1))) :
    PureNashProfile (nPlayerDynamicGame { cfg with tau := tauFast } r0)
      (allTrigger { cfg with tau := tauFast }) ∧
    ¬ PureNashProfile (nPlayerDynamicGame { cfg with tau := tauSlow } r0)
      (allTrigger { cfg with tau := tauSlow }) :=
  ⟨(nPlayerInfiniteHorizonTriggerEquilibrium { cfg with tau := tauFast } r0
      hStartSafe hStartCap hColLeP hPLeC hCLeD hBaseRegen hFast).2.1,
   (slowLagDestroysTriggerEquilibrium { cfg with tau := tauSlow } r0
      hStartSafe hStartCap hPLeC hBaseRegen hOneDefSafe (Or.inr hMild) hSlow).2⟩

/-- **Shape-2 Single-Field Ablation on Regeneration `regen`** (only `cfg.regen` changes!). -/
theorem ablationRegen (cfg : NPlayerCfg) (r0 k regenHigh regenLow : Nat)
    (hStartSafe : cfg.floor ≤ r0) (hStartCap : r0 ≤ cfg.cap) (hk : k ≤ cfg.n)
    (hHigh : cfg.baseDrain + k * cfg.defectDrain ≤ regenHigh)
    (hLow : regenLow < cfg.baseDrain + k * cfg.defectDrain) :
    ViabilityKernel (freeRiderProc { cfg with regen := regenHigh } k) (fun r => cfg.floor ≤ r) r0 ∧
    (∃ t, freeRiderTraj { cfg with regen := regenLow } r0 k t < cfg.floor) :=
  ⟨(criticalFreeRiderThresholdIff { cfg with regen := regenHigh } r0 k hStartSafe hStartCap hk).2.2.mpr
      ((ltNStarIff { cfg with regen := regenHigh } k).mpr hHigh),
   (criticalFreeRiderThresholdIff { cfg with regen := regenLow } r0 k hStartSafe hStartCap hk).1.mpr hLow⟩

/-- **Shape-2 Single-Field Ablation on Bribe Cap `bribeCap`** (only `ic.bribeCap` changes!). -/
theorem ablationBribeCap (ic : InspectionCfg) (bLow bHigh : Nat)
    (hCostPos : 0 < ic.auditCost) (hCostLt : ic.auditCost < ic.auditorStake + ic.honestPay)
    (hGainPos : 0 < ic.defectGain) (hGainLt : ic.defectGain < ic.penalty)
    (hLow : bLow + ic.auditCost ≤ ic.auditorStake + ic.honestPay)
    (hHigh : ic.auditorStake + ic.honestPay < bHigh + ic.auditCost) :
    (∃ p q : ProbQ, IsMixedAuditEq { ic with bribeCap := bLow } p q) ∧
    (∀ p q : ProbQ, ¬ IsMixedAuditEq { ic with bribeCap := bHigh } p q) := by
  have hInt : ({ ic with bribeCap := bLow } : InspectionCfg).IsInterior :=
    ⟨hCostPos, hCostLt, hGainPos, hGainLt, hLow⟩
  obtain ⟨_, p, q, hEq, _⟩ := (mixedAuditDefectionPhaseLawIff { ic with bribeCap := bLow }).1 hInt
  exact ⟨⟨p, q, hEq⟩, (mixedDeterrenceBreakdownWall { ic with bribeCap := bHigh }).2.1 hHigh⟩

/-- **Dumb-Baseline Dual Check (`dumbBaselineStaticCapComparison`):**
1. In calm play, reciprocal trigger saves strictly `piCoop - piPunish > 0` per step over a static
   always-curtail shutdown baseline;
2. Interior mixed auditing saves strictly vs always-auditing (`pStar.num * auditCost < pStar.den * auditCost`,
   i.e., `pNum < pDen` / `defectGain < penalty`);
3. Inside `ic.IsInterior`, bribe capture is excluded (`¬ (auditorStake + honestPay < bribeCap + auditCost)`).
   For the failure regimes themselves, see `slowLagDestroysTriggerEquilibrium` and
   `mixedDeterrenceBreakdownWall`. -/
theorem dumbBaselineStaticCapComparison (cfg : NPlayerCfg) (ic : InspectionCfg)
    (hPLtC : cfg.piPunish < cfg.piCoop) (hInt : ic.IsInterior) :
    let pStar : ProbQ :=
      ⟨ic.defectGain, ic.penalty, Nat.lt_trans hInt.2.2.1 hInt.2.2.2.1, Nat.le_of_lt hInt.2.2.2.1⟩
    (0 < cfg.piCoop - cfg.piPunish) ∧
    (pStar.num * ic.auditCost < pStar.den * ic.auditCost) ∧
    (ic.auditorStake + ic.honestPay < ic.bribeCap + ic.auditCost → False) :=
  ⟨intZeroLtSubIff.mpr hPLtC,
   Nat.mul_lt_mul_of_pos_right hInt.2.2.2.1 hInt.1,
   fun h => Nat.not_lt_of_ge hInt.2.2.2.2 h⟩

/-- **Finite-Log Non-Entailment (`验 ⊭`, `finiteLogLagPrefixSplit`):**
For any `cfg` and `k ≤ cfg.n` with `nStar cfg ≤ k`, and any finite horizon `T : Nat`:
the constant cooperative action stream and the late-defecting stream (which cooperates through `T`
and switches `k` players to `.defect` at `T + 1`) share the exact `T`-prefix, yet one stays safe
forever and the other breaches `floor` in finite steps. Hence every sound `T`-prefix alarm stays
silent on the collapsing stream, and no exact `T`-prefix certificate exists. -/
theorem finiteLogLagPrefixSplit (cfg : NPlayerCfg) (k T : Nat)
    (hBaseSafe : cfg.baseDrain ≤ cfg.regen) (hBad : nStar cfg ≤ k) (hk : k ≤ cfg.n) :
    let D : (Nat → (Fin cfg.n → NAct)) → Prop := fun _ => True
    let Safe : (Nat → (Fin cfg.n → NAct)) → Prop := Constant
    PrefixSplit streamPrefix D Safe T ∧
    (∀ alarm : List (Fin cfg.n → NAct) → Bool,
      SoundAlarm streamPrefix D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (streamPrefix T b) = false) ∧
    ¬ ExactPrefixCert streamPrefix D Safe T ∧
    (cfg.baseDrain + 0 * cfg.defectDrain ≤ cfg.regen ∧
     cfg.regen < cfg.baseDrain + k * cfg.defectDrain) := by
  intro D Safe
  let aCoop : Fin cfg.n → NAct := fun _ => .coop
  let aDef : Fin cfg.n → NAct := freeRiderProfile cfg.n k
  have hNe : aCoop ≠ aDef := by
    intro hEq
    have hkPos : 0 < k := by
      cases k with
      | zero =>
        have hOver := (nStarIff cfg 0).mp
        have hLt := (nStarIff cfg 0).mpr hBad
        rw [Nat.zero_mul, Nat.add_zero] at hLt
        exact False.elim (Nat.not_lt_of_ge hBaseSafe hLt)
      | succ k' => exact Nat.succ_pos k'
    have hAt0 : aCoop ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) cfg.hn⟩ =
        aDef ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) cfg.hn⟩ := congrFun hEq _
    dsimp only [aCoop, aDef, freeRiderProfile] at hAt0
    rw [if_pos hkPos] at hAt0
    nomatch hAt0
  have hSplit : PrefixSplit streamPrefix D Safe T :=
    lateSplit hNe trivial trivial
  exact ⟨hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit,
    ⟨by rw [Nat.zero_mul, Nat.add_zero]; exact hBaseSafe, (nStarIff cfg k).mpr hBad⟩⟩

/-- Governance regimes for the `n`-player shared-reserve problem. -/
inductive NPlayerGovNorm where
  | anarchy
  | reciprocalTrigger
  | mixedAudit

/-- Value-free physical feasibility law: depends solely on `cfg`, never on governance norm. -/
def rawNPlayerDynLaw (cfg : NPlayerCfg) (_ : NPlayerGovNorm) : Prop :=
  cfg.baseDrain ≤ cfg.regen

/-- **Parameter Independence (`独 ⊭`, `dynamicsParamIndepOfGovernance`):**
Raw value-free reserve feasibility is `Boundaries.ParamIndep` of the governance norm and therefore
cannot entail adopting `reciprocalTrigger` (nor `mixedAudit`). -/
theorem dynamicsParamIndepOfGovernance :
    ParamIndep rawNPlayerDynLaw ∧
    rawNPlayerDynLaw cycleCfg .anarchy ∧
    ¬ (∀ cfg norm, rawNPlayerDynLaw cfg norm → norm = .reciprocalTrigger) := by
  have hInd : ParamIndep rawNPlayerDynLaw :=
    paramIndepOfDynamics (D := NPlayerCfg) (V := NPlayerGovNorm) (fun cfg => cfg.baseDrain ≤ cfg.regen)
  have hHold : rawNPlayerDynLaw cycleCfg .anarchy := (by decide : (2 : Nat) ≤ 3)
  have hNotEnt : ¬ (∀ cfg norm, rawNPlayerDynLaw cfg norm → norm = .reciprocalTrigger) :=
    fun hEnt =>
      hInd.notEntails hEnt (d := cycleCfg) (v := .reciprocalTrigger) (v₀ := .anarchy)
        (fun h => NPlayerGovNorm.noConfusion h) hHold
  exact ⟨hInd, hHold, hNotEnt⟩

end WitnessesAndBoundaries

end Dao.Alignment.Theory.NPlayerDynamicAnarchy
