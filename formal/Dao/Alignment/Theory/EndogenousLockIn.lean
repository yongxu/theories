import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Alignment.Theory.CompoundingLockIn

set_option genInjectivity false

/-!
# Win-to-compute feedback: lock-in after a given lead, and leads that dissolve

**Main theorem.** `winCountMonitorBlindToEndogenousBudget`: A monitor that observes only win counts cannot distinguish a reversible run from one locked in by endogenous trial budgets.

(`Dao.Alignment.Theory.EndogenousLockIn`)

Built on (`Init` + `Dao.Core.*` + `Dao.Alignment.Theory.CompoundingLockIn` only,
`set_option genInjectivity false`, zero Mathlib, no `sorry`) formalization
of endogenous two-actor win-to-compute trial-budget feedback (`Q4`), contrasting lock-in after a
given noise-dominating lead against noise-driven dissolution, saturation non-lockout,
and finite-prefix monitor blindness:

## Part I — Symmetric-Start Endogenous Trial-Budget Game (`Q4` feedback loop)
* Explicit two-actor budget state `TrialState := (bA, bB) : Nat × Nat`, round trial allocation
  `trials : Nat → Nat`, bounded signed search noise `noiseBound : Nat` (`n.natAbs ≤ noiseBound`),
  round score `bestScore trials noise := Int.ofNat trials + noise`, and endogenous payoff
  `nextBudget` (`baseGrant + reward - cost` for the round winner, `baseGrant - cost` for the loser).
* `symmetricNotLocked`: every strictly symmetric state (`bA = bB`) with `0 < lockMargin` starts
  strictly unlocked (`¬ Locked p s₀`).
* `shockTriggersLockIn`: given a lead after the first step whose trial advantage strictly dominates
  `2 * noiseBound` (`NoiseDominated p s₁`), `0 < reward`, `cost < baseGrant + reward` and that each
  win keeps that advantage (`TrialsGapPreserved p`, all premises),
  reinvestment leads to permanent absorption (`Locked` and
  `ViabilityKernel (gameProcess p) (Locked p)`) at the exact closed-form hitting round
  `endogenousLockHorizon p s₁`, with exact `Locked ↔ endogenousLockHorizon ≤ k` characterization.
  A symmetric start is also assumed, but the proof does not use it.
* `symmetricShockLockInWitness`: explicit witness from symmetric `⟨10, 10⟩` through shock
  `⟨14, 9⟩` into `Locked` and `ViabilityKernel` at exact horizon `3` (`t = 4` from start).

## Part II — Dissolution & Non-Inevitability Regimes (Honest scope limits Converse)
* `marginalGainLeNoiseAllowsUpset` & `highNoiseDissolvesLeadWitness`: when marginal trial gain
  satisfies `trials bA ≤ trials bB + 2 * noiseBound`, bounded search noise admits an upset step
  for the trailing actor; concrete trajectory starting at symmetric `⟨10, 10⟩`, taking an
  early lead `⟨13, 9⟩`, and losing the lead (`⟨12, 12⟩` → `⟨11, 15⟩`).
* `saturatedAboveCapAllowsOvertake` & `saturatedSearchPreventsLockIn`: when `trials` saturates
  above `trialCap` (`trials b = natMin b trialCap`), excess budget buys zero marginal score
  advantage above `trialCap`. If both budgets are at least `trialCap`, `cost ≤ baseGrant` and
  `0 < reward`, no initial lead locks out the challenger (explicit witness overtaking from
  `⟨20, 10⟩` to `⟨20, 22⟩` even at
  `noiseBound = 0`).

## Part III — Embedding `CompoundingLockIn` & `FiniteLog` Monitor Blindness (`验 ⊭`)
* `compoundingStepEmbeds` & `compoundingTrajEmbeds`: deterministic zero-noise linear-trial
  specialization (`trials := id`, `noiseBound := 0`, `baseGrant := q.counterStep`,
  `reward := q.reinvest - q.counterStep`, `cost := 0`) embeds
  `Dao.Alignment.Theory.CompoundingLockIn.compoundingTraj` step-for-step with matching `Locked` and
  `endogenousLockHorizon = lockInHorizon`.
* `winCountMonitorBlindToEndogenousBudget` & `winCountMonitorBlindAtAnyHorizon`: directly
  instantiates `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert`, exhibiting two
  admissible runs of the same `gameProcess p` with identical round-by-round win/loss prefix up to
  `T` (and identical win count up to `T`) — one noise-reversible from symmetric `⟨0, 0⟩` and
  one with hidden initial trial budget past absorption (`ViabilityKernel`) — defeating every
  zero-FP win/loss-prefix and win-count-only monitor.

## Scope boundary (honest standing per scope limits)
* **Proved here:** exact `Nat`/`Int` threshold formation, `ViabilityKernel` absorption, noise-upset
  dissolution, saturation non-lockout, `CompoundingLockIn` embedding, and `FiniteLog` prefix
  blindness under the explicit `TrialGameParams` model.
* **Not proved here:** continuous/probabilistic mixing rates, multi-player (>2) coalition games, or
  empirical calibration of `trials(b)` and `noiseBound` in real-world compute/search deployments.
-/

namespace Dao.Alignment.Theory.EndogenousLockIn

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Alignment.Theory.CompoundingLockIn

/-! ## 0. `Nat` & `Int` Helpers -/

/-- Ceiling division `⌈num / den⌉` on `Nat` (`0` when `num = 0`). -/
def ceilDiv (num den : Nat) : Nat :=
  if num = 0 then 0 else (num - 1) / den + 1

/-- For `0 < den`, `num ≤ t * den ↔ ceilDiv num den ≤ t` (`#[]` axioms). -/
theorem leMulIffCeilDivLe {den : Nat} (hd : 0 < den) (num t : Nat) :
    num ≤ t * den ↔ ceilDiv num den ≤ t := by
  cases num with
  | zero =>
    unfold ceilDiv
    constructor
    · intro _
      exact Nat.zero_le t
    · intro _
      exact Nat.zero_le _
  | succ m =>
    have hPos : 0 < m + 1 := Nat.succ_pos m
    have hNe : m + 1 ≠ 0 := succNeZero m
    have hCeil : ceilDiv (m + 1) den = ((m + 1) - 1) / den + 1 := by
      unfold ceilDiv
      exact iteNeg' hNe
    exact hCeil.symm ▸ leMulIffCeilLe hd hPos t

/-- `ceilDiv` is monotone in numerator and antitone in positive denominator (`#[]` axioms). -/
theorem ceilDivMono {a b d₁ d₂ : Nat} (hab : a ≤ b) (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ceilDiv a d₂ ≤ ceilDiv b d₁ := by
  cases a with
  | zero =>
    have hZero : ceilDiv 0 d₂ = 0 := rfl
    rw [hZero]
    exact Nat.zero_le _
  | succ m =>
    have hbPos : 0 < b := Nat.lt_of_lt_of_le (Nat.succ_pos m) hab
    have hbNe : b ≠ 0 := fun h => Nat.lt_irrefl 0 (h ▸ hbPos)
    have haEq : ceilDiv (m + 1) d₂ = m / d₂ + 1 := by
      unfold ceilDiv
      exact iteNeg' (succNeZero m)
    have hbEq : ceilDiv b d₁ = (b - 1) / d₁ + 1 := by
      unfold ceilDiv
      exact iteNeg' hbNe
    rw [haEq, hbEq]
    apply Nat.succ_le_succ
    have hDivPos : 0 < d₂ := Nat.lt_of_lt_of_le hd₁ hd₂
    have hMul : (m / d₂) * d₁ ≤ b - 1 := by
      calc (m / d₂) * d₁ ≤ (m / d₂) * d₂ := Nat.mul_le_mul_left (m / d₂) hd₂
        _ ≤ (m / d₂) * d₂ + m % d₂ := Nat.le_add_right _ _
        _ = m := (divModDecomp hDivPos m).1.symm
        _ ≤ b - 1 := Nat.le_pred_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hab)
    exact (mulLeIffLeDiv hd₁ (m / d₂) (b - 1)).mp hMul

/-- `(a + b) - c = a + (b - c)` when `c ≤ b` (`#[]` axioms). -/
theorem addSubAssocOfLe {a b c : Nat} (h : c ≤ b) : (a + b) - c = a + (b - c) := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have hb : b = c + d := hd.symm
  rw [hb, addSubCancelLeft]
  calc (a + (c + d)) - c = ((a + d) + c) - c := by
        rw [Nat.add_comm c d, ← Nat.add_assoc]
    _ = a + d := addSubCancel (a + d) c

/-- `(a + b) - c = a - (c - b)` when `b ≤ c` (`#[]` axioms). -/
theorem addSubCancelSubOfLe {a b c : Nat} (h : b ≤ c) : (a + b) - c = a - (c - b) := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  have hc : c = b + d := hd.symm
  rw [hc, addSubCancelLeft, ← subSub, addSubCancel]

/-- Repeated subtraction step `(b - t * d) - d = b - (t + 1) * d` (`#[]` axioms). -/
theorem subMulStep (b d t : Nat) : (b - t * d) - d = b - (t + 1) * d := by
  rw [subSub, ← Nat.succ_mul t d]

/-- `(c - b) + (b - a) = c - a` specialized to `b ≤ c` and `a ≤ b`. -/
theorem natSubAddSubOfLe {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (c - b) + (b - a) = c - a :=
  subSubCancelMono hab hbc

private theorem intPosAddNegEqNatAbs : ∀ n : Int, intPos n + intNeg n = n.natAbs
  | .ofNat k => Nat.add_zero k
  | .negSucc k => Nat.zero_add (k + 1)

private theorem intSubNatNatLtOfLt {a b c d : Nat} (h : a + d < c + b) :
    Int.subNatNat a b < Int.subNatNat c d := by
  have hDiff : Int.subNatNat c d - (Int.subNatNat a b + 1) =
      Int.ofNat ((c + b) - (a + d + 1)) := by
    have h1 : (1 : Int) = Int.subNatNat 1 0 := rfl
    have hSum : Int.subNatNat a b + 1 = Int.subNatNat (a + 1) (b + 0) := by
      rw [h1]
      exact subNatNatAdd a b 1 0
    have hNeg : -(Int.subNatNat (a + 1) (b + 0)) = Int.subNatNat (b + 0) (a + 1) :=
      subNatNatNeg (a + 1) (b + 0)
    change Int.subNatNat c d + -(Int.subNatNat a b + 1) = _
    rw [hSum, hNeg, subNatNatAdd]
    rw [Nat.add_zero b, Nat.add_comm d (a + 1), Nat.add_assoc a 1 d, Nat.add_comm 1 d,
      ← Nat.add_assoc a d 1]
    exact subNatNatOfGe h
  exact Int.NonNeg.mk _ |> fun nn => Eq.subst (motive := Int.NonNeg) hDiff.symm nn

private theorem intSubNatNatLeOfLe {a b c d : Nat} (h : a + d ≤ c + b) :
    Int.subNatNat a b ≤ Int.subNatNat c d := by
  have hDiff : Int.subNatNat c d - Int.subNatNat a b = Int.ofNat ((c + b) - (a + d)) := by
    change Int.subNatNat c d + -Int.subNatNat a b = _
    rw [subNatNatNeg, subNatNatAdd, Nat.add_comm d a]
    exact subNatNatOfGe h
  exact Int.NonNeg.mk _ |> fun nn => Eq.subst (motive := Int.NonNeg) hDiff.symm nn

/-- Core `2 * B` noise-dominance comparison on `Int` without axioms (`#[]`). -/
theorem bestScoreGtOfGap {tA tB B : Nat} {nA nB : Int}
    (hGap : tB + 2 * B < tA) (hA : nA.natAbs ≤ B) (hB : nB.natAbs ≤ B) :
    Int.ofNat tB + nB < Int.ofNat tA + nA := by
  have hBt : Int.ofNat tB = Int.subNatNat tB 0 := (subNatNatOfGe (Nat.zero_le tB)).symm
  have hAt : Int.ofNat tA = Int.subNatNat tA 0 := (subNatNatOfGe (Nat.zero_le tA)).symm
  rw [hBt, hAt, ← subNatNatPosNeg nB, ← subNatNatPosNeg nA, subNatNatAdd, subNatNatAdd,
    Nat.zero_add, Nat.zero_add]
  apply intSubNatNatLtOfLt
  have hBound : intPos nB + intNeg nA ≤ 2 * B := by
    have hSum : intPos nB + intNeg nB + (intPos nA + intNeg nA) ≤ B + B := by
      rw [intPosAddNegEqNatAbs nB, intPosAddNegEqNatAbs nA]
      exact Nat.add_le_add hB hA
    have hTwo : B + B = 2 * B := (Nat.two_mul B).symm
    have hSub : intPos nB + intNeg nA ≤ intPos nB + intNeg nB + (intPos nA + intNeg nA) := by
      calc intPos nB + intNeg nA ≤ (intPos nB + intNeg nB) + intNeg nA :=
            Nat.add_le_add_right (Nat.le_add_right _ _) _
        _ ≤ (intPos nB + intNeg nB) + (intPos nA + intNeg nA) :=
            Nat.add_le_add_left (Nat.le_add_left _ _) _
    exact Nat.le_trans hSub (hTwo ▸ hSum)
  calc (tB + intPos nB) + intNeg nA = tB + (intPos nB + intNeg nA) := Nat.add_assoc _ _ _
    _ ≤ tB + 2 * B := Nat.add_le_add_left hBound tB
    _ < tA := hGap
    _ ≤ tA + intPos nA := Nat.le_add_right _ _
    _ ≤ (tA + intPos nA) + intNeg nB := Nat.le_add_right _ _

/-- When `tA ≤ tB + 2 * B`, adversarial bounded noise `nA = -B, nB = +B` lets `B` tie or beat `A`. -/
theorem bestScoreLeOfLeGap {tA tB B : Nat} (hLe : tA ≤ tB + 2 * B) :
    Int.ofNat tA + (-Int.ofNat B) ≤ Int.ofNat tB + Int.ofNat B := by
  have hAt : Int.ofNat tA = Int.subNatNat tA 0 := (subNatNatOfGe (Nat.zero_le tA)).symm
  have hBt : Int.ofNat tB = Int.subNatNat tB 0 := (subNatNatOfGe (Nat.zero_le tB)).symm
  have hB : Int.ofNat B = Int.subNatNat B 0 := (subNatNatOfGe (Nat.zero_le B)).symm
  rw [hAt, hBt, hB, subNatNatNeg, subNatNatAdd, subNatNatAdd, Nat.zero_add, Nat.zero_add,
    Nat.add_zero]
  apply intSubNatNatLeOfLe
  calc tA + 0 = tA := Nat.add_zero tA
    _ ≤ tB + 2 * B := hLe
    _ = (tB + B) + B := by rw [Nat.two_mul, ← Nat.add_assoc]

/-- When `tA < tB + 2 * B`, adversarial bounded noise `nA = -B, nB = +B` lets `B` strictly beat `A`. -/
theorem bestScoreLtOfLtGap {tA tB B : Nat} (hLt : tA < tB + 2 * B) :
    Int.ofNat tA + (-Int.ofNat B) < Int.ofNat tB + Int.ofNat B := by
  have hAt : Int.ofNat tA = Int.subNatNat tA 0 := (subNatNatOfGe (Nat.zero_le tA)).symm
  have hBt : Int.ofNat tB = Int.subNatNat tB 0 := (subNatNatOfGe (Nat.zero_le tB)).symm
  have hB : Int.ofNat B = Int.subNatNat B 0 := (subNatNatOfGe (Nat.zero_le B)).symm
  rw [hAt, hBt, hB, subNatNatNeg, subNatNatAdd, subNatNatAdd, Nat.zero_add, Nat.zero_add,
    Nat.add_zero]
  apply intSubNatNatLtOfLt
  calc tA + 0 = tA := Nat.add_zero tA
    _ < tB + 2 * B := hLt
    _ = (tB + B) + B := by rw [Nat.two_mul, ← Nat.add_assoc]

/-- `(-Int.ofNat B).natAbs = B` (`#[]` axioms). -/
theorem negOfNatAbs (B : Nat) : (-Int.ofNat B).natAbs = B :=
  (Int.natAbs_neg (Int.ofNat B)).trans rfl

private theorem intLeToNat {x y : Int} (h : x ≤ y) :
    intNeg y + intPos x ≤ intPos y + intNeg x := by
  have hDiff : y - x = Int.subNatNat (intPos y + intNeg x) (intNeg y + intPos x) :=
    calc y - x
        = Int.subNatNat (intPos y) (intNeg y) + -Int.subNatNat (intPos x) (intNeg x) := by
          change y + -x = _
          exact (congrArg (fun a => a + -x) (subNatNatPosNeg y).symm).trans
            (congrArg (fun b => Int.subNatNat (intPos y) (intNeg y) + -b) (subNatNatPosNeg x).symm)
      _ = Int.subNatNat (intPos y + intNeg x) (intNeg y + intPos x) := by
          rw [subNatNatNeg, subNatNatAdd]
  have hNN : Int.NonNeg (Int.subNatNat (intPos y + intNeg x) (intNeg y + intPos x)) :=
    hDiff ▸ h
  cases Nat.lt_or_ge (intPos y + intNeg x) (intNeg y + intPos x) with
  | inl hLt =>
    have hNeg := subNatNatOfLt hLt
    rw [hNeg] at hNN
    nomatch hNN
  | inr hGe => exact hGe

private theorem intLtToNat {x y : Int} (h : x < y) :
    intNeg y + intPos x < intPos y + intNeg x := by
  have hDiff : y - (x + 1) =
      Int.subNatNat (intPos y + intNeg x) ((intNeg y + intPos x) + 1) :=
    calc y - (x + 1)
        = Int.subNatNat (intPos y) (intNeg y) +
            -(Int.subNatNat (intPos x) (intNeg x) + Int.subNatNat 1 0) := by
          change y + -(x + 1) = _
          have h1 : (1 : Int) = Int.subNatNat 1 0 := rfl
          exact (congrArg (fun a => a + -(x + 1)) (subNatNatPosNeg y).symm).trans
            (congrArg (fun b => Int.subNatNat (intPos y) (intNeg y) + -(b + 1))
              (subNatNatPosNeg x).symm |>.trans
              (congrArg (fun c => Int.subNatNat (intPos y) (intNeg y) +
                -(Int.subNatNat (intPos x) (intNeg x) + c)) h1))
      _ = Int.subNatNat (intPos y + intNeg x) ((intNeg y + intPos x) + 1) := by
          rw [subNatNatAdd, subNatNatNeg, subNatNatAdd, Nat.add_zero, Nat.add_assoc]
  have hNN : Int.NonNeg (Int.subNatNat (intPos y + intNeg x) ((intNeg y + intPos x) + 1)) :=
    hDiff ▸ h
  cases Nat.lt_or_ge (intPos y + intNeg x) ((intNeg y + intPos x) + 1) with
  | inl hLt =>
    have hNeg := subNatNatOfLt hLt
    rw [hNeg] at hNN
    nomatch hNN
  | inr hGe => exact hGe

private theorem intLeNotLt {x y : Int} (hLe : x ≤ y) (hLt : y < x) : False := by
  have hA := intLeToNat hLe
  have hB := intLtToNat hLt
  rw [Nat.add_comm (intNeg x) (intPos y), Nat.add_comm (intPos x) (intNeg y)] at hB
  exact Nat.not_lt_of_le hA hB

private theorem intLtAsymm {x y : Int} (h1 : x < y) (h2 : y < x) : False := by
  have hA := intLtToNat h1
  have hB := intLtToNat h2
  rw [Nat.add_comm (intNeg x) (intPos y), Nat.add_comm (intPos x) (intNeg y)] at hB
  exact Nat.lt_asymm hA hB

private theorem intLtIrrefl {x : Int} (h : x < x) : False :=
  intLtAsymm h h

private theorem natMaxEqLeft {a b : Nat} (h : b ≤ a) : natMax a b = a :=
  match Nat.decLe a b with
  | isTrue hab => (if_pos hab).trans (Nat.le_antisymm h hab)
  | isFalse hnot => if_neg hnot

private theorem natMaxLeIff {a b c : Nat} : natMax a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  ⟨fun h => ⟨Nat.le_trans (leNatMaxLeft a b) h, Nat.le_trans (leNatMaxRight a b) h⟩,
   fun ⟨ha, hb⟩ => natMaxLe ha hb⟩

private theorem natMinEqRight {a b : Nat} (h : b ≤ a) : natMin a b = b :=
  match Nat.decLe a b with
  | isTrue hab => (if_pos hab).trans (Nat.le_antisymm hab h)
  | isFalse hnot => if_neg hnot

/-! ## Part I: Symmetric-Start Endogenous Trial-Budget Game (`Q4` Feedback Loop) -/

/-- Parameters of the two-actor endogenous trial-budget competition:
* `trials`: round trial allocation as a function of an actor's current budget;
* `noiseBound`: symmetric search-noise half-width (`n.natAbs ≤ noiseBound`);
* `baseGrant`: symmetric per-round baseline budget inflow;
* `reward`: endogenous payoff awarded to the round winner;
* `cost`: per-round operating/trial upkeep cost paid by each actor;
* `lockMargin`: budget-lead threshold defining structural lock-in (`bB + lockMargin ≤ bA`). -/
structure TrialGameParams where
  trials : Nat → Nat
  noiseBound : Nat
  baseGrant : Nat
  reward : Nat
  cost : Nat
  lockMargin : Nat

/-- Two-actor budget state `(bA, bB) : Nat × Nat`. -/
structure TrialState where
  bA : Nat
  bB : Nat

/-- Pair view `(bA, bB) : Nat × Nat`. -/
def TrialState.toPair (s : TrialState) : Nat × Nat :=
  (s.bA, s.bB)

/-- Strictly symmetric initial/current budget state (`bA = bB`). -/
def SymmetricState (s : TrialState) : Prop :=
  s.bA = s.bB

/-- Structural lock-in predicate for actor `A`: `A` leads `B` by at least `p.lockMargin`. -/
def Locked (p : TrialGameParams) (s : TrialState) : Prop :=
  s.bB + p.lockMargin ≤ s.bA

/-- Every strictly symmetric state with positive `lockMargin` is strictly unlocked. -/
theorem symmetricNotLocked (p : TrialGameParams) (s : TrialState)
    (hSymm : SymmetricState s) (hPos : 0 < p.lockMargin) : ¬ Locked p s := by
  intro hLock
  unfold Locked at hLock
  rw [hSymm] at hLock
  have hLt : s.bB < s.bB + p.lockMargin :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos s.bB) (Nat.le_refl _)
  exact Nat.not_lt_of_le hLock hLt

/-- Round score from `t` search trials and bounded signed noise `noise`. -/
def bestScore (trials : Nat) (noise : Int) : Int :=
  Int.ofNat trials + noise

/-- Endogenous next-round budget from current budget `b`, round outcome `won`, and `(baseGrant, reward, cost)`. -/
def nextBudget (p : TrialGameParams) (won : Bool) (b : Nat) : Nat :=
  if won then (b + p.baseGrant + p.reward) - p.cost else (b + p.baseGrant) - p.cost

/-- One round's realized bounded search noise `(nA, nB)` and resolved round winner (`winnerA`).
Ties (`scoreA = scoreB`) may resolve to either actor. -/
structure RoundAction where
  nA : Int
  nB : Int
  winnerA : Bool

/-- Relational transition process of the two-actor endogenous trial-budget game. -/
def gameProcess (p : TrialGameParams) : Process TrialState RoundAction where
  step s act s' :=
    act.nA.natAbs ≤ p.noiseBound ∧
    act.nB.natAbs ≤ p.noiseBound ∧
    (bestScore (p.trials s.bB) act.nB < bestScore (p.trials s.bA) act.nA → act.winnerA = true) ∧
    (bestScore (p.trials s.bA) act.nA < bestScore (p.trials s.bB) act.nB → act.winnerA = false) ∧
    s'.bA = nextBudget p act.winnerA s.bA ∧
    s'.bB = nextBudget p (!act.winnerA) s.bB

/-- Marginal trial-advantage dominance: `A`'s trial allocation exceeds `B`'s by strictly more
than `2 * p.noiseBound`. -/
def NoiseDominated (p : TrialGameParams) (s : TrialState) : Prop :=
  p.trials s.bB + 2 * p.noiseBound < p.trials s.bA

/-- Stability of `NoiseDominated` under one `A`-win round step. -/
def TrialsGapPreserved (p : TrialGameParams) : Prop :=
  ∀ s : TrialState, NoiseDominated p s →
    NoiseDominated p ⟨nextBudget p true s.bA, nextBudget p false s.bB⟩

/-- Any monotone trial function preserves `NoiseDominated` whenever `baseGrant ≤ cost ≤ baseGrant + reward`. -/
theorem trialsGapPreservedOfMonotoneDraining (p : TrialGameParams)
    (hMono : ∀ x y, x ≤ y → p.trials x ≤ p.trials y)
    (hDrain : p.baseGrant ≤ p.cost) (hWinNonNeg : p.cost ≤ p.baseGrant + p.reward) :
    TrialsGapPreserved p := by
  intro s hDom
  unfold NoiseDominated at hDom ⊢
  change p.trials ((s.bB + p.baseGrant) - p.cost) + 2 * p.noiseBound <
    p.trials ((s.bA + p.baseGrant + p.reward) - p.cost)
  have hBLe : (s.bB + p.baseGrant) - p.cost ≤ s.bB := by
    rw [addSubCancelSubOfLe hDrain]
    exact Nat.sub_le s.bB (p.cost - p.baseGrant)
  have hALe : s.bA ≤ (s.bA + p.baseGrant + p.reward) - p.cost := by
    rw [Nat.add_assoc, addSubAssocOfLe hWinNonNeg]
    exact Nat.le_add_right _ _
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (hMono _ _ hBLe) (2 * p.noiseBound))
    (Nat.lt_of_lt_of_le hDom (hMono _ _ hALe))

/-- Any positive-slope affine trial function `rate * b + baseTrials` preserves `NoiseDominated`
whenever `cost ≤ baseGrant + reward`. -/
theorem trialsGapPreservedOfAffine (p : TrialGameParams) (rate baseTrials : Nat)
    (hEq : ∀ b, p.trials b = rate * b + baseTrials)
    (hWinNonNeg : p.cost ≤ p.baseGrant + p.reward) :
    TrialsGapPreserved p := by
  intro s hDom
  unfold NoiseDominated at hDom ⊢
  rw [hEq, hEq] at hDom ⊢
  change rate * ((s.bB + p.baseGrant) - p.cost) + baseTrials + 2 * p.noiseBound <
    rate * ((s.bA + p.baseGrant + p.reward) - p.cost) + baseTrials
  have hAVal : (s.bA + p.baseGrant + p.reward) - p.cost =
      s.bA + ((p.baseGrant + p.reward) - p.cost) := by
    rw [Nat.add_assoc, addSubAssocOfLe hWinNonNeg]
  rw [hAVal]
  cases Nat.le_total p.cost p.baseGrant with
  | inl hCostLe =>
    have hBVal : (s.bB + p.baseGrant) - p.cost = s.bB + (p.baseGrant - p.cost) :=
      addSubAssocOfLe hCostLe
    have hGain : (p.baseGrant - p.cost) + p.reward = (p.baseGrant + p.reward) - p.cost := by
      rw [Nat.add_comm (p.baseGrant - p.cost) p.reward, Nat.add_comm p.baseGrant p.reward,
        addSubAssocOfLe hCostLe]
    have hStepLe : (p.baseGrant - p.cost) ≤ (p.baseGrant + p.reward) - p.cost := by
      rw [← hGain]
      exact Nat.le_add_right _ _
    rw [hBVal, Nat.mul_add, Nat.mul_add]
    have hMulStep : rate * (p.baseGrant - p.cost) ≤ rate * ((p.baseGrant + p.reward) - p.cost) :=
      Nat.mul_le_mul_left rate hStepLe
    calc rate * s.bB + rate * (p.baseGrant - p.cost) + baseTrials + 2 * p.noiseBound
        = (rate * s.bB + baseTrials + 2 * p.noiseBound) + rate * (p.baseGrant - p.cost) := by
          rw [Nat.add_assoc (rate * s.bB) (rate * (p.baseGrant - p.cost)) baseTrials,
            Nat.add_comm (rate * (p.baseGrant - p.cost)) baseTrials,
            ← Nat.add_assoc (rate * s.bB) baseTrials (rate * (p.baseGrant - p.cost)),
            Nat.add_assoc _ (rate * (p.baseGrant - p.cost)) (2 * p.noiseBound),
            Nat.add_comm (rate * (p.baseGrant - p.cost)) (2 * p.noiseBound),
            ← Nat.add_assoc]
      _ < (rate * s.bA + baseTrials) + rate * (p.baseGrant - p.cost) :=
          Nat.add_lt_add_right hDom _
      _ ≤ (rate * s.bA + baseTrials) + rate * ((p.baseGrant + p.reward) - p.cost) :=
          Nat.add_le_add_left hMulStep _
      _ = rate * s.bA + rate * ((p.baseGrant + p.reward) - p.cost) + baseTrials := by
          rw [Nat.add_assoc, Nat.add_comm baseTrials _, ← Nat.add_assoc]
  | inr hGrantLe =>
    have hBLe : (s.bB + p.baseGrant) - p.cost ≤ s.bB := by
      rw [addSubCancelSubOfLe hGrantLe]
      exact Nat.sub_le s.bB (p.cost - p.baseGrant)
    have hALe : s.bA ≤ s.bA + ((p.baseGrant + p.reward) - p.cost) := Nat.le_add_right _ _
    have hMulB : rate * ((s.bB + p.baseGrant) - p.cost) ≤ rate * s.bB :=
      Nat.mul_le_mul_left rate hBLe
    have hMulA : rate * s.bA ≤ rate * (s.bA + ((p.baseGrant + p.reward) - p.cost)) :=
      Nat.mul_le_mul_left rate hALe
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_right hMulB baseTrials) (2 * p.noiseBound))
      (Nat.lt_of_lt_of_le hDom (Nat.add_le_add_right hMulA baseTrials))

/-- Under `NoiseDominated p s`, every admissible step of `gameProcess p` forces `winnerA = true`. -/
theorem noiseDominatedForcesWinA {p : TrialGameParams} {s s' : TrialState} {act : RoundAction}
    (hDom : NoiseDominated p s) (hStep : (gameProcess p).step s act s') :
    act.winnerA = true ∧
    s'.bA = nextBudget p true s.bA ∧
    s'.bB = nextBudget p false s.bB := by
  obtain ⟨hnA, hnB, hWinA, _, hbA, hbB⟩ := hStep
  have hScore : bestScore (p.trials s.bB) act.nB < bestScore (p.trials s.bA) act.nA :=
    bestScoreGtOfGap hDom hnA hnB
  have hw : act.winnerA = true := hWinA hScore
  refine ⟨hw, ?_, ?_⟩
  · rw [hbA, hw]
  · rw [hbB, hw]
    rfl

/-- Exact closed-form lock-in hitting round `T*` from a post-shock `NoiseDominated` state `s`.
Matches `ceil((bB + lockMargin - bA) / reward)` when `cost ≤ baseGrant`, and additionally
tracks loser-floor saturation `(lockMargin - bA) / (baseGrant + reward - cost)` when `baseGrant < cost`. -/
def endogenousLockHorizon (p : TrialGameParams) (s : TrialState) : Nat :=
  natMax
    (ceilDiv ((s.bB + p.lockMargin) - s.bA) p.reward)
    (ceilDiv (p.lockMargin - s.bA) ((p.baseGrant + p.reward) - p.cost))

/-- Once both `Locked p s` and `NoiseDominated p s` hold (with `TrialsGapPreserved p` and
`cost ≤ baseGrant + reward`), the state lies inside `ViabilityKernel (gameProcess p) (Locked p)`. -/
theorem noiseDominatedLockedInViabilityKernel (p : TrialGameParams)
    (hGapPres : TrialsGapPreserved p) (hWinNonNeg : p.cost ≤ p.baseGrant + p.reward)
    {s : TrialState} (hLock : Locked p s) (hDom : NoiseDominated p s) :
    ViabilityKernel (gameProcess p) (Locked p) s := by
  refine ViabilityCert.kernel (K := fun u => Locked p u ∧ NoiseDominated p u) ?_ ⟨hLock, hDom⟩
  refine ⟨fun _ hu => hu.1, fun u act v hStep ⟨huLock, huDom⟩ => ?_⟩
  obtain ⟨_, hvA, hvB⟩ := noiseDominatedForcesWinA huDom hStep
  have hvEq : v = ⟨nextBudget p true u.bA, nextBudget p false u.bB⟩ := by
    cases v
    simp only at hvA hvB
    rw [hvA, hvB]
  rw [hvEq]
  refine ⟨?_, hGapPres u huDom⟩
  unfold Locked at huLock ⊢
  change nextBudget p false u.bB + p.lockMargin ≤ nextBudget p true u.bA
  unfold nextBudget
  rw [if_pos rfl, if_neg Bool.false_ne_true]
  have hASum : (u.bA + p.baseGrant + p.reward) - p.cost =
      u.bA + ((p.baseGrant + p.reward) - p.cost) := by
    rw [Nat.add_assoc, addSubAssocOfLe hWinNonNeg]
  rw [hASum]
  cases Nat.le_total p.cost p.baseGrant with
  | inl hCostLe =>
    have hBSum : (u.bB + p.baseGrant) - p.cost = u.bB + (p.baseGrant - p.cost) :=
      addSubAssocOfLe hCostLe
    have hGain : (p.baseGrant - p.cost) + p.reward = (p.baseGrant + p.reward) - p.cost := by
      rw [Nat.add_comm (p.baseGrant - p.cost) p.reward, Nat.add_comm p.baseGrant p.reward,
        addSubAssocOfLe hCostLe]
    rw [hBSum, ← hGain]
    calc u.bB + (p.baseGrant - p.cost) + p.lockMargin
        = (u.bB + p.lockMargin) + (p.baseGrant - p.cost) := Nat.add_right_comm _ _ _
      _ ≤ u.bA + (p.baseGrant - p.cost) := Nat.add_le_add_right huLock _
      _ ≤ (u.bA + (p.baseGrant - p.cost)) + p.reward := Nat.le_add_right _ _
      _ = u.bA + ((p.baseGrant - p.cost) + p.reward) := Nat.add_assoc _ _ _
  | inr hGrantLe =>
    have hBLe : (u.bB + p.baseGrant) - p.cost ≤ u.bB := by
      rw [addSubCancelSubOfLe hGrantLe]
      exact Nat.sub_le u.bB (p.cost - p.baseGrant)
    calc (u.bB + p.baseGrant) - p.cost + p.lockMargin
        ≤ u.bB + p.lockMargin := Nat.add_le_add_right hBLe _
      _ ≤ u.bA := huLock
      _ ≤ u.bA + ((p.baseGrant + p.reward) - p.cost) := Nat.le_add_right _ _

/-- Closed-form budget trajectory along any admissible run starting from a `NoiseDominated` state `s₁`. -/
private theorem runClosedFormFromDominated (p : TrialGameParams)
    (hGapPres : TrialsGapPreserved p) (hWinNonNeg : p.cost ≤ p.baseGrant + p.reward)
    (r : Run (gameProcess p)) (offset : Nat)
    (hDom0 : NoiseDominated p (r.state offset)) :
    ∀ k : Nat,
      NoiseDominated p (r.state (offset + k)) ∧
      (r.act (offset + k)).winnerA = true ∧
      (r.state (offset + k)).bA =
        (r.state offset).bA + k * ((p.baseGrant + p.reward) - p.cost) ∧
      (p.cost ≤ p.baseGrant →
        (r.state (offset + k)).bB =
          (r.state offset).bB + k * (p.baseGrant - p.cost)) ∧
      (p.baseGrant ≤ p.cost →
        (r.state (offset + k)).bB =
          (r.state offset).bB - k * (p.cost - p.baseGrant))
  | 0 => by
    have hZeroWin : (r.act (offset + 0)).winnerA = true :=
      (noiseDominatedForcesWinA hDom0 (r.step offset)).1
    refine ⟨hDom0, hZeroWin, ?_, ?_, ?_⟩
    · change (r.state offset).bA = (r.state offset).bA + 0 * ((p.baseGrant + p.reward) - p.cost)
      rw [Nat.zero_mul, Nat.add_zero]
    · intro _; change (r.state offset).bB = (r.state offset).bB + 0 * (p.baseGrant - p.cost)
      rw [Nat.zero_mul, Nat.add_zero]
    · intro _; change (r.state offset).bB = (r.state offset).bB - 0 * (p.cost - p.baseGrant)
      rw [Nat.zero_mul, Nat.sub_zero]
  | k + 1 => by
    obtain ⟨hDomK, _, hAK, hBKLe, hBKGe⟩ :=
      runClosedFormFromDominated p hGapPres hWinNonNeg r offset hDom0 k
    have hStepK := r.step (offset + k)
    obtain ⟨_, hNextA, hNextB⟩ := noiseDominatedForcesWinA hDomK hStepK
    have hIdx : offset + (k + 1) = (offset + k) + 1 := (Nat.add_assoc offset k 1).symm
    have hStateEq : r.state (offset + (k + 1)) =
        ⟨nextBudget p true (r.state (offset + k)).bA,
         nextBudget p false (r.state (offset + k)).bB⟩ := by
      cases hs : r.state (offset + (k + 1))
      have hNextA' : (r.state (offset + (k + 1))).bA =
          nextBudget p true (r.state (offset + k)).bA := hIdx ▸ hNextA
      have hNextB' : (r.state (offset + (k + 1))).bB =
          nextBudget p false (r.state (offset + k)).bB := hIdx ▸ hNextB
      rw [hs] at hNextA' hNextB'
      simp only at hNextA' hNextB'
      rw [hNextA', hNextB']
    have hDomNext : NoiseDominated p (r.state (offset + (k + 1))) := by
      rw [hStateEq]
      exact hGapPres (r.state (offset + k)) hDomK
    have hWinNext : (r.act (offset + (k + 1))).winnerA = true :=
      (noiseDominatedForcesWinA hDomNext (r.step (offset + (k + 1)))).1
    refine ⟨hDomNext, hWinNext, ?_, ?_, ?_⟩
    · rw [hIdx, hNextA]
      unfold nextBudget
      rw [if_pos rfl, Nat.add_assoc, addSubAssocOfLe hWinNonNeg, hAK, Nat.add_assoc,
        ← Nat.succ_mul k ((p.baseGrant + p.reward) - p.cost)]
    · intro hLe
      rw [hIdx, hNextB]
      unfold nextBudget
      rw [if_neg Bool.false_ne_true, addSubAssocOfLe hLe, hBKLe hLe, Nat.add_assoc,
        ← Nat.succ_mul k (p.baseGrant - p.cost)]
    · intro hGe
      rw [hIdx, hNextB]
      unfold nextBudget
      rw [if_neg Bool.false_ne_true, addSubCancelSubOfLe hGe, hBKGe hGe, subMulStep]

/-- Closed-form equivalence between `Locked` at step `k` and `endogenousLockHorizon ≤ k`. -/
private theorem lockedIffHorizonFromClosedForm (p : TrialGameParams) (s₁ : TrialState)
    (hRewardPos : 0 < p.reward) (hNetPos : p.cost < p.baseGrant + p.reward)
    (k : Nat) :
    (p.cost ≤ p.baseGrant →
      ((s₁.bB + k * (p.baseGrant - p.cost)) + p.lockMargin ≤
          s₁.bA + k * ((p.baseGrant + p.reward) - p.cost) ↔
        endogenousLockHorizon p s₁ ≤ k)) ∧
    (p.baseGrant ≤ p.cost →
      ((s₁.bB - k * (p.cost - p.baseGrant)) + p.lockMargin ≤
          s₁.bA + k * ((p.baseGrant + p.reward) - p.cost) ↔
        endogenousLockHorizon p s₁ ≤ k)) := by
  have hWinNonNeg : p.cost ≤ p.baseGrant + p.reward := Nat.le_of_lt hNetPos
  have hGWinPos : 0 < (p.baseGrant + p.reward) - p.cost := subPosOfLt hNetPos
  constructor
  · intro hCostLe
    have hGainEq : (p.baseGrant - p.cost) + p.reward = (p.baseGrant + p.reward) - p.cost := by
      rw [Nat.add_comm (p.baseGrant - p.cost) p.reward, Nat.add_comm p.baseGrant p.reward,
        addSubAssocOfLe hCostLe]
    have hRewardLeWin : p.reward ≤ (p.baseGrant + p.reward) - p.cost := by
      rw [← hGainEq]
      exact Nat.le_add_left p.reward (p.baseGrant - p.cost)
    have hNumLe : p.lockMargin - s₁.bA ≤ (s₁.bB + p.lockMargin) - s₁.bA :=
      Nat.sub_le_sub_right (Nat.le_add_left p.lockMargin s₁.bB) s₁.bA
    have hCeilLe :
        ceilDiv (p.lockMargin - s₁.bA) ((p.baseGrant + p.reward) - p.cost) ≤
          ceilDiv ((s₁.bB + p.lockMargin) - s₁.bA) p.reward :=
      ceilDivMono hNumLe hRewardPos hRewardLeWin
    have hHorEq : endogenousLockHorizon p s₁ =
        ceilDiv ((s₁.bB + p.lockMargin) - s₁.bA) p.reward := by
      unfold endogenousLockHorizon
      exact natMaxEqLeft hCeilLe
    rw [hHorEq]
    have hStep1 :
        (s₁.bB + k * (p.baseGrant - p.cost)) + p.lockMargin ≤
            s₁.bA + k * ((p.baseGrant + p.reward) - p.cost) ↔
          s₁.bB + p.lockMargin ≤ s₁.bA + k * p.reward := by
      have hL : (s₁.bB + k * (p.baseGrant - p.cost)) + p.lockMargin =
          (s₁.bB + p.lockMargin) + k * (p.baseGrant - p.cost) :=
        Nat.add_right_comm _ _ _
      have hR : s₁.bA + k * ((p.baseGrant + p.reward) - p.cost) =
          (s₁.bA + k * p.reward) + k * (p.baseGrant - p.cost) := by
        rw [← hGainEq, Nat.mul_add, Nat.add_comm (k * (p.baseGrant - p.cost)) (k * p.reward),
          ← Nat.add_assoc]
      rw [hL, hR]
      exact ⟨leOfAddLeAddRight (k * (p.baseGrant - p.cost)),
             fun h => Nat.add_le_add_right h (k * (p.baseGrant - p.cost))⟩
    have hStep2 :
        s₁.bB + p.lockMargin ≤ s₁.bA + k * p.reward ↔
          (s₁.bB + p.lockMargin) - s₁.bA ≤ k * p.reward :=
      ⟨fun h => subLeOfLeAdd h,
       fun h => Nat.le_trans (leAddSubSelfNat (s₁.bB + p.lockMargin) s₁.bA)
         (Nat.add_le_add_left h s₁.bA)⟩
    exact hStep1.trans (hStep2.trans (leMulIffCeilDivLe hRewardPos _ k))
  · intro hGrantLe
    let gWin := (p.baseGrant + p.reward) - p.cost
    let dLose := p.cost - p.baseGrant
    have hSumRate : gWin + dLose = p.reward := by
      have h1 := natSubAddSubOfLe hGrantLe hWinNonNeg
      calc gWin + dLose = (p.baseGrant + p.reward) - p.baseGrant := h1
        _ = p.reward := addSubCancelLeft p.baseGrant p.reward
    have hSplit :
        (s₁.bB - k * dLose) + p.lockMargin ≤ s₁.bA + k * gWin ↔
          (s₁.bB + p.lockMargin ≤ s₁.bA + k * p.reward) ∧ (p.lockMargin ≤ s₁.bA + k * gWin) := by
      have hMulSum : k * gWin + k * dLose = k * p.reward := by
        rw [← Nat.mul_add, hSumRate]
      constructor
      · intro h
        refine ⟨?_, Nat.le_trans (Nat.le_add_left p.lockMargin _) h⟩
        calc s₁.bB + p.lockMargin
            ≤ ((s₁.bB - k * dLose) + k * dLose) + p.lockMargin :=
              Nat.add_le_add_right (leSubAddNat s₁.bB (k * dLose)) p.lockMargin
          _ = ((s₁.bB - k * dLose) + p.lockMargin) + k * dLose :=
              Nat.add_right_comm _ _ _
          _ ≤ (s₁.bA + k * gWin) + k * dLose := Nat.add_le_add_right h _
          _ = s₁.bA + (k * gWin + k * dLose) := Nat.add_assoc _ _ _
          _ = s₁.bA + k * p.reward := congrArg (s₁.bA + ·) hMulSum
      · rintro ⟨h1, h2⟩
        cases Nat.le_total (k * dLose) s₁.bB with
        | inl hCanSub =>
          apply leOfAddLeAddRight (k * dLose)
          calc ((s₁.bB - k * dLose) + p.lockMargin) + k * dLose
              = ((s₁.bB - k * dLose) + k * dLose) + p.lockMargin := Nat.add_right_comm _ _ _
            _ = s₁.bB + p.lockMargin := congrArg (· + p.lockMargin) (subAddCancel hCanSub)
            _ ≤ s₁.bA + k * p.reward := h1
            _ = s₁.bA + (k * gWin + k * dLose) := congrArg (s₁.bA + ·) hMulSum.symm
            _ = (s₁.bA + k * gWin) + k * dLose := (Nat.add_assoc _ _ _).symm
        | inr hZeroSub =>
          rw [subEqZeroOfLe hZeroSub, Nat.zero_add]
          exact h2
    have hIff1 : s₁.bB + p.lockMargin ≤ s₁.bA + k * p.reward ↔
        ceilDiv ((s₁.bB + p.lockMargin) - s₁.bA) p.reward ≤ k := by
      have hSub : s₁.bB + p.lockMargin ≤ s₁.bA + k * p.reward ↔
          (s₁.bB + p.lockMargin) - s₁.bA ≤ k * p.reward :=
        ⟨fun h => subLeOfLeAdd h,
         fun h => Nat.le_trans (leAddSubSelfNat (s₁.bB + p.lockMargin) s₁.bA)
           (Nat.add_le_add_left h s₁.bA)⟩
      exact hSub.trans (leMulIffCeilDivLe hRewardPos _ k)
    have hIff2 : p.lockMargin ≤ s₁.bA + k * gWin ↔
        ceilDiv (p.lockMargin - s₁.bA) gWin ≤ k := by
      have hSub : p.lockMargin ≤ s₁.bA + k * gWin ↔ p.lockMargin - s₁.bA ≤ k * gWin :=
        ⟨fun h => subLeOfLeAdd h,
         fun h => Nat.le_trans (leAddSubSelfNat p.lockMargin s₁.bA)
           (Nat.add_le_add_left h s₁.bA)⟩
      exact hSub.trans (leMulIffCeilDivLe hGWinPos _ k)
    have hMaxIff :
        (ceilDiv ((s₁.bB + p.lockMargin) - s₁.bA) p.reward ≤ k ∧
         ceilDiv (p.lockMargin - s₁.bA) gWin ≤ k) ↔
          endogenousLockHorizon p s₁ ≤ k :=
      natMaxLeIff.symm
    exact hSplit.trans (Iff.trans
      ⟨fun h => ⟨hIff1.mp h.1, hIff2.mp h.2⟩, fun h => ⟨hIff1.mpr h.1, hIff2.mpr h.2⟩⟩
      hMaxIff)

/-- **`Q4` Lock-In After a Given Lead (`shockTriggersLockIn`, P2 obstruction):**
Suppose that after one step the trial advantage at `r.state 1` strictly dominates
`2 * p.noiseBound` (`NoiseDominated p (r.state 1)`), and that each win keeps such an advantage
(`TrialsGapPreserved p`). Both are premises: how the lead arises is not derived. The start is also
assumed symmetric, but the proof does not use this, and the assumed unlocked start is only repeated
in the conclusion. Then:
1. Under **every** admissible bounded-noise continuation, actor `A` wins every round (`winnerA = true`)
   and maintains `NoiseDominated` forever;
2. The budget trajectory follows exact closed forms;
3. `Locked p (r.state (1 + k))` holds **if and only if** `endogenousLockHorizon p (r.state 1) ≤ k`;
4. From `endogenousLockHorizon p (r.state 1)` onward, every state enters both `Locked p` and
   `ViabilityKernel (gameProcess p) (Locked p)` permanently. -/
@[pillar P2 obstruction]
theorem shockTriggersLockIn (p : TrialGameParams)
    (hRewardPos : 0 < p.reward) (hNetPos : p.cost < p.baseGrant + p.reward)
    (hGapPres : TrialsGapPreserved p) (r : Run (gameProcess p))
    (_hSymm : SymmetricState (r.state 0)) (hUnl0 : ¬ Locked p (r.state 0))
    (hShockDom : NoiseDominated p (r.state 1)) :
    ¬ Locked p (r.state 0) ∧
    (∀ k : Nat, (r.act (1 + k)).winnerA = true ∧ NoiseDominated p (r.state (1 + k))) ∧
    (∀ k : Nat,
      (r.state (1 + k)).bA = (r.state 1).bA + k * ((p.baseGrant + p.reward) - p.cost) ∧
      (p.cost ≤ p.baseGrant →
        (r.state (1 + k)).bB = (r.state 1).bB + k * (p.baseGrant - p.cost)) ∧
      (p.baseGrant ≤ p.cost →
        (r.state (1 + k)).bB = (r.state 1).bB - k * (p.cost - p.baseGrant))) ∧
    (∀ k : Nat, Locked p (r.state (1 + k)) ↔ endogenousLockHorizon p (r.state 1) ≤ k) ∧
    (∀ k : Nat, endogenousLockHorizon p (r.state 1) ≤ k →
      Locked p (r.state (1 + k)) ∧
      ViabilityKernel (gameProcess p) (Locked p) (r.state (1 + k))) := by
  have hWinNonNeg : p.cost ≤ p.baseGrant + p.reward := Nat.le_of_lt hNetPos
  have hCF := runClosedFormFromDominated p hGapPres hWinNonNeg r 1 hShockDom
  have hLockIff : ∀ k : Nat,
      Locked p (r.state (1 + k)) ↔ endogenousLockHorizon p (r.state 1) ≤ k := by
    intro k
    obtain ⟨_, _, hA, hBLe, hBGe⟩ := hCF k
    have hEquiv := lockedIffHorizonFromClosedForm p (r.state 1) hRewardPos hNetPos k
    unfold Locked
    rw [hA]
    cases Nat.le_total p.cost p.baseGrant with
    | inl hLe =>
      rw [hBLe hLe]
      exact hEquiv.1 hLe
    | inr hGe =>
      rw [hBGe hGe]
      exact hEquiv.2 hGe
  refine ⟨hUnl0, ?_, ?_, hLockIff, ?_⟩
  · intro k
    obtain ⟨hDom, hWin, _, _, _⟩ := hCF k
    exact ⟨hWin, hDom⟩
  · intro k
    obtain ⟨_, _, hA, hBLe, hBGe⟩ := hCF k
    exact ⟨hA, hBLe, hBGe⟩
  · intro k hk
    have hLock : Locked p (r.state (1 + k)) := (hLockIff k).mpr hk
    have hDom : NoiseDominated p (r.state (1 + k)) := (hCF k).1
    exact ⟨hLock, noiseDominatedLockedInViabilityKernel p hGapPres hWinNonNeg hLock hDom⟩

/-- When the post-shock state `r.state 1` is still unlocked, `shockTriggersLockIn`
gives a positive total hitting round `1 + endogenousLockHorizon p (r.state 1)` from `t = 0`. -/
theorem shockTotalHorizonIff (p : TrialGameParams)
    (hRewardPos : 0 < p.reward) (hNetPos : p.cost < p.baseGrant + p.reward)
    (hGapPres : TrialsGapPreserved p) (r : Run (gameProcess p))
    (hSymm : SymmetricState (r.state 0)) (hUnl0 : ¬ Locked p (r.state 0))
    (hShockDom : NoiseDominated p (r.state 1)) (hUnl1 : ¬ Locked p (r.state 1)) :
    0 < endogenousLockHorizon p (r.state 1) ∧
    ∀ t : Nat, Locked p (r.state t) ↔ 1 + endogenousLockHorizon p (r.state 1) ≤ t := by
  have hIff := (shockTriggersLockIn p hRewardPos hNetPos hGapPres r
    hSymm hUnl0 hShockDom).2.2.2.1
  have hPos : 0 < endogenousLockHorizon p (r.state 1) := by
    cases Nat.eq_or_lt_of_le (Nat.zero_le (endogenousLockHorizon p (r.state 1))) with
    | inl hZ => exact absurd ((hIff 0).mpr (Nat.le_of_eq hZ.symm)) hUnl1
    | inr hP => exact hP
  refine ⟨hPos, fun t => ?_⟩
  cases t with
  | zero =>
    constructor
    · intro hL; exact absurd hL hUnl0
    · intro hGe
      rw [Nat.add_comm 1 _] at hGe
      exact absurd hGe (Nat.not_succ_le_zero _)
  | succ k =>
    have hK := hIff k
    have hSwap : k + 1 = 1 + k := Nat.add_comm k 1
    rw [hSwap]
    constructor
    · intro hL
      exact Nat.add_le_add_left (hK.mp hL) 1
    · intro hGe
      exact hK.mpr (leOfAddLeAddLeft hGe)

/-- Concrete `#[]` witness from a symmetric start, through one chosen admissible step, to lock-in:
starting at symmetric unlocked `⟨10, 10⟩` (`trials := id`, `noiseBound := 1`, `baseGrant := 0`,
`reward := 5`, `cost := 1`, `lockMargin := 20`), a 1-step shock reaches `⟨14, 9⟩` (still unlocked,
yet `9 + 2 < 14`), hitting `Locked` and `ViabilityKernel` at exact round `3` after shock (`t = 4`). -/
theorem symmetricShockLockInWitness :
    let p : TrialGameParams := ⟨id, 1, 0, 5, 1, 20⟩
    let s₀ : TrialState := ⟨10, 10⟩
    let s₁ : TrialState := ⟨14, 9⟩
    let act₀ : RoundAction := ⟨1, 0, true⟩
    SymmetricState s₀ ∧ ¬ Locked p s₀ ∧
      (gameProcess p).step s₀ act₀ s₁ ∧ ¬ Locked p s₁ ∧
      NoiseDominated p s₁ ∧
      endogenousLockHorizon p s₁ = 3 ∧
      ∀ r : Run (gameProcess p), r.state 0 = s₀ → r.state 1 = s₁ →
        (∀ t, t < 4 → ¬ Locked p (r.state t)) ∧
        (∀ t, 4 ≤ t → Locked p (r.state t) ∧ ViabilityKernel (gameProcess p) (Locked p) (r.state t)) := by
  let p : TrialGameParams := ⟨id, 1, 0, 5, 1, 20⟩
  let s₀ : TrialState := ⟨10, 10⟩
  let s₁ : TrialState := ⟨14, 9⟩
  let act₀ : RoundAction := ⟨1, 0, true⟩
  have hSymm : SymmetricState s₀ := rfl
  have hUnl0 : ¬ Locked p s₀ := symmetricNotLocked p s₀ hSymm (by decide)
  have hStep0 : (gameProcess p).step s₀ act₀ s₁ := by
    refine ⟨by decide, by decide, fun _ => rfl, fun h => ?_, rfl, rfl⟩
    exact absurd h (by decide)
  have hUnl1 : ¬ Locked p s₁ := by
    unfold Locked
    decide
  have hDom1 : NoiseDominated p s₁ := by
    unfold NoiseDominated
    decide
  have hHor : endogenousLockHorizon p s₁ = 3 := by decide
  have hGapPres : TrialsGapPreserved p :=
    trialsGapPreservedOfAffine p 1 0
      (fun b => ((Nat.add_zero (1 * b)).trans (Nat.one_mul b)).symm) (by decide)
  refine ⟨hSymm, hUnl0, hStep0, hUnl1, hDom1, hHor, ?_⟩
  intro r hr0 hr1
  have hrSymm : SymmetricState (r.state 0) := hr0.symm ▸ hSymm
  have hrUnl0 : ¬ Locked p (r.state 0) := hr0.symm ▸ hUnl0
  have hrDom1 : NoiseDominated p (r.state 1) := hr1.symm ▸ hDom1
  have hrUnl1 : ¬ Locked p (r.state 1) := hr1.symm ▸ hUnl1
  have hMain := shockTriggersLockIn p (by decide) (by decide) hGapPres r
    hrSymm hrUnl0 hrDom1
  have hTot := shockTotalHorizonIff p (by decide) (by decide) hGapPres r
    hrSymm hrUnl0 hrDom1 hrUnl1
  have hHorR : endogenousLockHorizon p (r.state 1) = 3 := hr1.symm ▸ hHor
  refine ⟨?_, ?_⟩
  · intro t ht hL
    have hGe := (hTot.2 t).mp hL
    rw [hHorR] at hGe
    exact Nat.not_lt_of_le hGe ht
  · intro t ht
    have hLock := (hTot.2 t).mpr (by rw [hHorR]; exact ht)
    cases t with
    | zero => exact absurd ht (by decide)
    | succ k =>
      have hk : 3 ≤ k := leOfAddLeAddLeft (k := 1) (Nat.add_comm k 1 ▸ ht)
      rw [← hHorR, hr1] at hk
      have hVK := (hMain.2.2.2.2 k (hr1.symm ▸ hk)).2
      exact ⟨hLock, (Nat.add_comm 1 k) ▸ hVK⟩

/-! ## Part II: Dissolution & Non-Inevitability Regimes (Converse) -/

/-- Whenever marginal trial advantage does not strictly exceed `2 * noiseBound`, bounded search
noise permits the trailing actor `B` to win the round in `gameProcess p`. -/
theorem marginalGainLeNoiseAllowsUpset (p : TrialGameParams) (s : TrialState)
    (hBound : p.trials s.bA ≤ p.trials s.bB + 2 * p.noiseBound) :
    ∃ act s', (gameProcess p).step s act s' ∧ act.winnerA = false := by
  let act : RoundAction := ⟨-Int.ofNat p.noiseBound, Int.ofNat p.noiseBound, false⟩
  let s' : TrialState := ⟨nextBudget p false s.bA, nextBudget p true s.bB⟩
  refine ⟨act, s', ⟨?_, ?_, ?_, ?_, rfl, rfl⟩, rfl⟩
  · rw [negOfNatAbs]
    exact Nat.le_refl p.noiseBound
  · exact Nat.le_refl p.noiseBound
  · intro hGt
    have hLe : bestScore (p.trials s.bA) (-Int.ofNat p.noiseBound) ≤
        bestScore (p.trials s.bB) (Int.ofNat p.noiseBound) := bestScoreLeOfLeGap hBound
    exact absurd hGt (fun h => intLeNotLt hLe h)
  · intro _; rfl

/-- Concrete `#[]` witness of noise-driven dissolution (`highNoiseDissolvesLeadWitness`):
starting from symmetric unlocked `⟨10, 10⟩` (`trials := id`, `noiseBound := 3`, `baseGrant := 0`,
`reward := 4`, `cost := 1`, `lockMargin := 10`), actor `A` takes an early lead `⟨13, 9⟩` with
marginal trial gain `4 ≤ 2 * 3`, and bounded noise reverses and overtakes `A` (`⟨13, 9⟩ → ⟨12, 12⟩ → ⟨11, 15⟩`),
leaving the early leader trailing (`s₃.bA < s₃.bB`) and unlocked at every step. -/
theorem highNoiseDissolvesLeadWitness :
    let p : TrialGameParams := ⟨id, 3, 0, 4, 1, 10⟩
    let s₀ : TrialState := ⟨10, 10⟩
    let s₁ : TrialState := ⟨13, 9⟩
    let s₂ : TrialState := ⟨12, 12⟩
    let s₃ : TrialState := ⟨11, 15⟩
    let acts : List RoundAction := [⟨0, 0, true⟩, ⟨-3, 3, false⟩, ⟨-3, 3, false⟩]
    SymmetricState s₀ ∧ ¬ Locked p s₀ ∧
      s₁.bB < s₁.bA ∧ p.trials s₁.bA - p.trials s₁.bB ≤ 2 * p.noiseBound ∧
      Trace (gameProcess p) s₀ acts s₃ ∧
      ¬ Locked p s₁ ∧ ¬ Locked p s₂ ∧ ¬ Locked p s₃ ∧
      s₃.bA < s₃.bB := by
  let p : TrialGameParams := ⟨id, 3, 0, 4, 1, 10⟩
  let s₀ : TrialState := ⟨10, 10⟩
  let s₁ : TrialState := ⟨13, 9⟩
  let s₂ : TrialState := ⟨12, 12⟩
  let s₃ : TrialState := ⟨11, 15⟩
  have hStep0 : (gameProcess p).step s₀ ⟨0, 0, true⟩ s₁ := by
    refine ⟨by decide, by decide, fun _ => rfl, fun h => absurd h (by decide), rfl, rfl⟩
  have hStep1 : (gameProcess p).step s₁ ⟨-3, 3, false⟩ s₂ := by
    refine ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => rfl, rfl, rfl⟩
  have hStep2 : (gameProcess p).step s₂ ⟨-3, 3, false⟩ s₃ := by
    refine ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => rfl, rfl, rfl⟩
  exact ⟨rfl, symmetricNotLocked p s₀ rfl (by decide), by decide, by decide,
    .cons hStep0 (.cons hStep1 (.cons hStep2 (.nil s₃))),
    by unfold Locked; decide, by unfold Locked; decide, by unfold Locked; decide, by decide⟩

/-- Helper: under `cost ≤ baseGrant` and `0 < reward`, `k` consecutive `B`-wins from `s`
preserve the floor `cap ≤ b` and strictly add `k * reward` to `B`'s relative budget. -/
private theorem saturatedBWinChain (p : TrialGameParams) (cap : Nat)
    (hSat : ∀ b, cap ≤ b → p.trials b = p.trials cap)
    (hGrant : p.cost ≤ p.baseGrant) :
    ∀ k (s : TrialState), cap ≤ s.bA → cap ≤ s.bB →
      ∃ acts u, Trace (gameProcess p) s acts u ∧
        u.bA = s.bA + k * (p.baseGrant - p.cost) ∧
        u.bB = s.bB + k * ((p.baseGrant - p.cost) + p.reward)
  | 0, s, _, _ => ⟨[], s, .nil s,
      by rw [Nat.zero_mul, Nat.add_zero], by rw [Nat.zero_mul, Nat.add_zero]⟩
  | k + 1, s, hCapA, hCapB => by
    let act : RoundAction := ⟨0, 0, false⟩
    let s1 : TrialState := ⟨nextBudget p false s.bA, nextBudget p true s.bB⟩
    have hEqTrials : p.trials s.bA = p.trials s.bB := (hSat s.bA hCapA).trans (hSat s.bB hCapB).symm
    have hStep : (gameProcess p).step s act s1 := by
      refine ⟨Nat.zero_le _, Nat.zero_le _, fun h => ?_, fun _ => rfl, rfl, rfl⟩
      have hTie : bestScore (p.trials s.bB) 0 = bestScore (p.trials s.bA) 0 := by
        unfold bestScore
        rw [hEqTrials]
      rw [hTie] at h
      exact absurd h intLtIrrefl
    have hS1A : s1.bA = s.bA + (p.baseGrant - p.cost) :=
      addSubAssocOfLe hGrant
    have hS1B : s1.bB = s.bB + ((p.baseGrant - p.cost) + p.reward) := by
      change (s.bB + p.baseGrant + p.reward) - p.cost = _
      rw [Nat.add_assoc, addSubAssocOfLe (Nat.le_trans hGrant (Nat.le_add_right _ _)),
        Nat.add_comm p.baseGrant p.reward, addSubAssocOfLe hGrant,
        Nat.add_comm p.reward (p.baseGrant - p.cost)]
    have hCapA1 : cap ≤ s1.bA := hS1A ▸ Nat.le_trans hCapA (Nat.le_add_right _ _)
    have hCapB1 : cap ≤ s1.bB := hS1B ▸ Nat.le_trans hCapB (Nat.le_add_right _ _)
    obtain ⟨acts, u, hTr, hUA, hUB⟩ := saturatedBWinChain p cap hSat hGrant k s1 hCapA1 hCapB1
    refine ⟨act :: acts, u, .cons hStep hTr, ?_, ?_⟩
    · rw [hUA, hS1A, Nat.add_assoc, Nat.add_comm (p.baseGrant - p.cost) _,
        ← Nat.succ_mul k (p.baseGrant - p.cost)]
    · rw [hUB, hS1B, Nat.add_assoc, Nat.add_comm ((p.baseGrant - p.cost) + p.reward) _,
        ← Nat.succ_mul k ((p.baseGrant - p.cost) + p.reward)]

/-- **General Saturation Non-Lockout (`saturatedAboveCapAllowsOvertake`):**
Whenever `trials` saturates above `trialCap` (`∀ b, trialCap ≤ b → p.trials b = p.trials trialCap`):
1. Any two states above `trialCap` have zero marginal trial advantage (`p.trials s.bA = p.trials s.bB`);
2. Challenger `B` can win the round in `gameProcess p` even at zero noise (`nA = 0, nB = 0`);
3. When `p.cost ≤ p.baseGrant` and `0 < p.reward`, ANY initial budget lead above `trialCap` can be
   overtaken in finite rounds (`∃ acts u, Trace (gameProcess p) s acts u ∧ u.bA < u.bB`), refuting
   permanent lead viability `¬ ViabilityKernel (gameProcess p) (fun v => v.bB < v.bA) s` and
   (for `0 < p.lockMargin`) `¬ ViabilityKernel (gameProcess p) (Locked p) s`. -/
theorem saturatedAboveCapAllowsOvertake (p : TrialGameParams) (trialCap : Nat)
    (hSat : ∀ b, trialCap ≤ b → p.trials b = p.trials trialCap)
    (hGrant : p.cost ≤ p.baseGrant) (hReward : 0 < p.reward)
    (s : TrialState) (hCapA : trialCap ≤ s.bA) (hCapB : trialCap ≤ s.bB) :
    p.trials s.bA = p.trials s.bB ∧
    (∃ act s', (gameProcess p).step s act s' ∧ act.winnerA = false) ∧
    (∃ acts u, Trace (gameProcess p) s acts u ∧ u.bA < u.bB ∧ ¬ Locked p u) ∧
    ¬ ViabilityKernel (gameProcess p) (fun v => v.bB < v.bA) s := by
  have hEq : p.trials s.bA = p.trials s.bB := (hSat s.bA hCapA).trans (hSat s.bB hCapB).symm
  have hOne : ∃ act s', (gameProcess p).step s act s' ∧ act.winnerA = false := by
    refine ⟨⟨0, 0, false⟩, ⟨nextBudget p false s.bA, nextBudget p true s.bB⟩,
      ⟨Nat.zero_le _, Nat.zero_le _, fun h => ?_, fun _ => rfl, rfl, rfl⟩, rfl⟩
    have hTie : bestScore (p.trials s.bB) 0 = bestScore (p.trials s.bA) 0 := by
      unfold bestScore; rw [hEq]
    exact absurd (hTie ▸ h) intLtIrrefl
  let k : Nat := (s.bA - s.bB) / p.reward + 1
  have hLtMul : s.bA - s.bB < k * p.reward := by
    have hDecomp := divModDecomp hReward (s.bA - s.bB)
    have hSucc : (s.bA - s.bB) % p.reward + 1 ≤ p.reward := hDecomp.2
    calc s.bA - s.bB = (s.bA - s.bB) / p.reward * p.reward + (s.bA - s.bB) % p.reward := hDecomp.1
      _ < (s.bA - s.bB) / p.reward * p.reward + p.reward := Nat.add_lt_add_left hDecomp.2 _
      _ = k * p.reward := (Nat.succ_mul _ _).symm
  obtain ⟨acts, u, hTr, hUA, hUB⟩ := saturatedBWinChain p trialCap hSat hGrant k s hCapA hCapB
  have hLtU : u.bA < u.bB := by
    rw [hUA, hUB]
    have hBPlus : s.bA < s.bB + k * p.reward := by
      calc s.bA ≤ s.bB + (s.bA - s.bB) := leAddSubSelfNat s.bA s.bB
        _ < s.bB + k * p.reward := Nat.add_lt_add_left hLtMul s.bB
    have hSplitR : s.bB + k * ((p.baseGrant - p.cost) + p.reward) =
        (s.bB + k * p.reward) + k * (p.baseGrant - p.cost) := by
      rw [Nat.mul_add, Nat.add_comm (k * (p.baseGrant - p.cost)) (k * p.reward), ← Nat.add_assoc]
    rw [hSplitR]
    exact Nat.add_lt_add_right hBPlus (k * (p.baseGrant - p.cost))
  have hNotLockU : ¬ Locked p u := by
    intro hL
    have hLe : u.bB ≤ u.bA := Nat.le_trans (Nat.le_add_right u.bB p.lockMargin) hL
    exact Nat.not_lt_of_le hLe hLtU
  refine ⟨hEq, hOne, ⟨acts, u, hTr, hLtU, hNotLockU⟩, fun hVK => ?_⟩
  exact Nat.lt_asymm hLtU (hVK u ⟨acts, hTr⟩)

/-- **Saturated Search Prevents Lock-In (`saturatedSearchPreventsLockIn`):**
For capped trials `trials b := natMin b trialCap`, combines the general non-lockout theorem above
`trialCap` with an explicit `#[]` witness (`trialCap = 10`, `noiseBound = 0`, `baseGrant = 1`,
`reward = 4`, `cost = 1`, `lockMargin = 5`): even starting with a large initial lead `⟨20, 10⟩`
that exceeds `lockMargin`, excess budget buys zero marginal trials (`trials 20 = 10 = trials 10`)
and an explicit 3-step zero-noise admissible trace brings `B` to overtake `A` (`⟨20, 22⟩`). -/
theorem saturatedSearchPreventsLockIn :
    (∀ (p : TrialGameParams) (trialCap : Nat),
      (∀ b, p.trials b = natMin b trialCap) →
      p.cost ≤ p.baseGrant → 0 < p.reward →
      ∀ s : TrialState, trialCap ≤ s.bA → trialCap ≤ s.bB →
        p.trials s.bA = p.trials s.bB ∧
        ¬ ViabilityKernel (gameProcess p) (fun v => v.bB < v.bA) s) ∧
    (let p : TrialGameParams := ⟨fun b => natMin b 10, 0, 1, 4, 1, 5⟩
     let s₀ : TrialState := ⟨20, 10⟩
     let s₃ : TrialState := ⟨20, 22⟩
     let acts : List RoundAction := [⟨0, 0, false⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩]
     Locked p s₀ ∧ p.trials s₀.bA = p.trials s₀.bB ∧
       Trace (gameProcess p) s₀ acts s₃ ∧ s₃.bA < s₃.bB ∧ ¬ Locked p s₃ ∧
       ¬ ViabilityKernel (gameProcess p) (Locked p) s₀) := by
  refine ⟨?_, ?_⟩
  · intro p trialCap hMin hGrant hReward s hCapA hCapB
    have hSat : ∀ b, trialCap ≤ b → p.trials b = p.trials trialCap := by
      intro b hb
      rw [hMin b, hMin trialCap]
      exact (natMinEqRight hb).trans (natMinEqRight (Nat.le_refl trialCap)).symm
    obtain ⟨hEq, _, _, hNotVK⟩ :=
      saturatedAboveCapAllowsOvertake p trialCap hSat hGrant hReward s hCapA hCapB
    exact ⟨hEq, hNotVK⟩
  · let p : TrialGameParams := ⟨fun b => natMin b 10, 0, 1, 4, 1, 5⟩
    let s₀ : TrialState := ⟨20, 10⟩
    let s₁ : TrialState := ⟨20, 14⟩
    let s₂ : TrialState := ⟨20, 18⟩
    let s₃ : TrialState := ⟨20, 22⟩
    have hStep0 : (gameProcess p).step s₀ ⟨0, 0, false⟩ s₁ := by
      refine ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => rfl, rfl, rfl⟩
    have hStep1 : (gameProcess p).step s₁ ⟨0, 0, false⟩ s₂ := by
      refine ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => rfl, rfl, rfl⟩
    have hStep2 : (gameProcess p).step s₂ ⟨0, 0, false⟩ s₃ := by
      refine ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => rfl, rfl, rfl⟩
    have hTr : Trace (gameProcess p) s₀ [⟨0, 0, false⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩] s₃ :=
      .cons hStep0 (.cons hStep1 (.cons hStep2 (.nil s₃)))
    refine ⟨by unfold Locked; decide, by decide, hTr, by decide, by unfold Locked; decide, fun hVK => ?_⟩
    exact absurd (hVK s₃ ⟨_, hTr⟩) (by unfold Locked; decide)

/-! ## Part III: Embedding `CompoundingLockIn` & `FiniteLog` Monitor Blindness (`验 ⊭`) -/

/-- Deterministic zero-noise linear-trial specialization of `CompoundingParams`. -/
def toTrialGameParams (q : CompoundingParams) : TrialGameParams where
  trials := id
  noiseBound := 0
  baseGrant := q.counterStep
  reward := q.reinvest - q.counterStep
  cost := 0
  lockMargin := q.lockMargin

/-- State embedding from `CompoundingState` (`leadCompute, counterCap`) to `TrialState` (`bA, bB`). -/
def toTrialState (s : CompoundingState) : TrialState where
  bA := s.leadCompute
  bB := s.counterCap

/-- Single-step embedding: whenever `q.counterStep ≤ q.reinvest` and `Wins s`, zero-noise
linear-trial `gameProcess (toTrialGameParams q)` admits `⟨0, 0, true⟩` reaching
`toTrialState (stepCompounding q defectSched t s)` uniquely. -/
theorem compoundingStepEmbeds (q : CompoundingParams) (defectSched : Nat → Bool)
    (t : Nat) (s : CompoundingState)
    (hGrow : q.counterStep ≤ q.reinvest) (hWin : Wins s) :
    (gameProcess (toTrialGameParams q)).step
        (toTrialState s) ⟨0, 0, true⟩ (toTrialState (stepCompounding q defectSched t s)) ∧
      (∀ act s', (gameProcess (toTrialGameParams q)).step (toTrialState s) act s' →
        act.winnerA = true ∧ s' = toTrialState (stepCompounding q defectSched t s)) := by
  have hWinLt : s.counterCap < s.leadCompute := hWin
  have hNextEq : stepCompounding q defectSched t s =
      { leadCompute := s.leadCompute + q.reinvest
        counterCap := s.counterCap + q.counterStep
        defectVisible := defectSched (t + 1) } := by
    unfold stepCompounding
    exact if_pos hWinLt
  have hGainA : ((toTrialState s).bA + q.counterStep + (q.reinvest - q.counterStep)) - 0 =
      s.leadCompute + q.reinvest := by
    change (s.leadCompute + q.counterStep + (q.reinvest - q.counterStep)) - 0 = _
    rw [Nat.sub_zero, Nat.add_assoc, addSubOfLe hGrow]
  have hGainB : ((toTrialState s).bB + q.counterStep) - 0 = s.counterCap + q.counterStep :=
    Nat.sub_zero _
  have hScore0 : bestScore ((toTrialGameParams q).trials (toTrialState s).bB) 0 <
      bestScore ((toTrialGameParams q).trials (toTrialState s).bA) 0 :=
    bestScoreGtOfGap (Nat.add_zero s.counterCap ▸ hWinLt) (Nat.le_refl 0) (Nat.le_refl 0)
  constructor
  · refine ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ => rfl, fun h => ?_, ?_, ?_⟩
    · exact absurd hScore0 (fun h' => intLtAsymm h' h)
    · rw [hNextEq]
      exact hGainA.symm
    · rw [hNextEq]
      exact hGainB.symm
  · intro act s' ⟨hnA, hnB, hWinAct, _, hbA, hbB⟩
    have hnA0 : act.nA.natAbs ≤ 0 := hnA
    have hnB0 : act.nB.natAbs ≤ 0 := hnB
    have hScore : bestScore ((toTrialGameParams q).trials (toTrialState s).bB) act.nB <
        bestScore ((toTrialGameParams q).trials (toTrialState s).bA) act.nA :=
      bestScoreGtOfGap (Nat.add_zero s.counterCap ▸ hWinLt) hnA0 hnB0
    have hw : act.winnerA = true := hWinAct hScore
    refine ⟨hw, ?_⟩
    rw [hNextEq]
    cases s'
    simp only at hbA hbB
    rw [hbA, hbB, hw]
    unfold nextBudget
    have hNotTrue : (!true) ≠ true := Bool.false_ne_true
    rw [if_pos rfl, if_neg hNotTrue]
    change TrialState.mk ((toTrialState s).bA + q.counterStep + (q.reinvest - q.counterStep) - 0)
        ((toTrialState s).bB + q.counterStep - 0) =
      TrialState.mk (s.leadCompute + q.reinvest) (s.counterCap + q.counterStep)
    rw [hGainA, hGainB]

/-- Multi-round embedding of `Dao.Alignment.Theory.CompoundingLockIn.compoundingTraj` into the
deterministic zero-noise linear-trial specialization of `gameProcess`:
1. Every `t`-step prefix of `compoundingTraj` is realized by an admissible `Trace` of
   `gameProcess (toTrialGameParams q)`;
2. `Locked` coincides on both sides at every round `t`;
3. When `¬ CompoundingLockIn.Locked q s₀` and `q.counterStep < q.reinvest`, the hitting horizons
   `endogenousLockHorizon` and `lockInHorizon` are equal. -/
theorem compoundingTrajEmbeds (q : CompoundingParams) (defectSched : Nat → Bool)
    (s₀ : CompoundingState) (hGrow : q.counterStep ≤ q.reinvest) (hWin : Wins s₀) :
    (∀ t : Nat,
      Trace (gameProcess (toTrialGameParams q))
        (toTrialState s₀)
        (List.replicate t ⟨0, 0, true⟩)
        (toTrialState (compoundingTraj q defectSched s₀ t)) ∧
      (Locked (toTrialGameParams q) (toTrialState (compoundingTraj q defectSched s₀ t)) ↔
        Dao.Alignment.Theory.CompoundingLockIn.Locked q (compoundingTraj q defectSched s₀ t))) ∧
    (¬ Dao.Alignment.Theory.CompoundingLockIn.Locked q s₀ → q.counterStep < q.reinvest →
      endogenousLockHorizon (toTrialGameParams q) (toTrialState s₀) = lockInHorizon q s₀) := by
  have hClosed := compoundingClosedForm q defectSched s₀ hWin hGrow
  have hTrace : ∀ t : Nat,
      Trace (gameProcess (toTrialGameParams q))
        (toTrialState s₀)
        (List.replicate t ⟨0, 0, true⟩)
        (toTrialState (compoundingTraj q defectSched s₀ t)) := by
    intro t
    induction t with
    | zero => exact .nil _
    | succ k ih =>
      have hStep := (compoundingStepEmbeds q defectSched k
        (compoundingTraj q defectSched s₀ k) hGrow (hClosed k).1).1
      have hRep : List.replicate (k + 1) (⟨0, 0, true⟩ : RoundAction) =
          List.replicate k ⟨0, 0, true⟩ ++ [⟨0, 0, true⟩] := by
        clear ih hStep hClosed
        induction k with
        | zero => rfl
        | succ m ihRep =>
          change (⟨0, 0, true⟩ : RoundAction) :: List.replicate (m + 1) ⟨0, 0, true⟩ =
            (⟨0, 0, true⟩ : RoundAction) :: (List.replicate m ⟨0, 0, true⟩ ++ [⟨0, 0, true⟩])
          rw [ihRep]
      rw [hRep]
      exact traceAppendIff.mpr ⟨toTrialState (compoundingTraj q defectSched s₀ k),
        ih, traceSingletonIff.mpr hStep⟩
  refine ⟨fun t => ⟨hTrace t, Iff.rfl⟩, ?_⟩
  intro hUnl hAmp
  have hLt : s₀.leadCompute < s₀.counterCap + q.lockMargin := Nat.gt_of_not_le hUnl
  have hDefPos : 0 < (s₀.counterCap + q.lockMargin) - s₀.leadCompute := subPosOfLt hLt
  have hDefNe : (s₀.counterCap + q.lockMargin) - s₀.leadCompute ≠ 0 :=
    fun h => Nat.lt_irrefl 0 (h ▸ hDefPos)
  have hRewPos : 0 < q.reinvest - q.counterStep := subPosOfLt hAmp
  have hCeilLe :
      ceilDiv (q.lockMargin - s₀.leadCompute) q.reinvest ≤
        ceilDiv ((s₀.counterCap + q.lockMargin) - s₀.leadCompute) (q.reinvest - q.counterStep) :=
    ceilDivMono (Nat.sub_le_sub_right (Nat.le_add_left q.lockMargin s₀.counterCap) s₀.leadCompute)
      hRewPos (Nat.sub_le q.reinvest q.counterStep)
  unfold endogenousLockHorizon lockInHorizon
  change natMax
      (ceilDiv ((s₀.counterCap + q.lockMargin) - s₀.leadCompute) (q.reinvest - q.counterStep))
      (ceilDiv (q.lockMargin - s₀.leadCompute)
        ((q.counterStep + (q.reinvest - q.counterStep)) - 0)) = _
  rw [Nat.sub_zero, addSubOfLe hGrow, natMaxEqLeft hCeilLe]
  unfold ceilDiv
  rw [iteNeg' hDefNe]

/-! ### `FiniteLog` Monitor Blindness (`验 ⊭`): Identical Win/Loss Prefix vs. Hidden Budget -/

/-- Round-by-round win/loss prefix up to horizon `T` (`true` = `A` won round `t`). -/
def winLossPrefix {p : TrialGameParams} (T : Nat) (r : Run (gameProcess p)) : List Bool :=
  tracePrefix (fun t => (r.act t).winnerA) T

/-- Number of `true` wins in a Boolean win/loss list. -/
def countWins : List Bool → Nat
  | [] => 0
  | true :: xs => countWins xs + 1
  | false :: xs => countWins xs

/-- Win-count-only prefix observable up to horizon `T`. -/
def winCountPrefix {p : TrialGameParams} (T : Nat) (r : Run (gameProcess p)) : Nat :=
  countWins (winLossPrefix T r)

/-- Reversibility safety property on runs: the run never enters structural lock-in `Locked p`. -/
def ReversibleRun (p : TrialGameParams) (r : Run (gameProcess p)) : Prop :=
  ∀ t, ¬ Locked p (r.state t)

/-- Absorbed witness run starting with hidden accumulated trial budget past `lockMargin + 2 * noiseBound`. -/
def absorbedRun (p : TrialGameParams) (hTrials : p.trials = id)
    (hBalanced : p.baseGrant = p.cost) : Run (gameProcess p) where
  state t := ⟨(p.lockMargin + 2 * p.noiseBound + 1) + t * p.reward, 0⟩
  act _ := ⟨0, 0, true⟩
  step t := by
    have hGt0 : 0 + 2 * p.noiseBound < (p.lockMargin + 2 * p.noiseBound + 1) + t * p.reward := by
      rw [Nat.zero_add]
      calc 2 * p.noiseBound < 2 * p.noiseBound + 1 := Nat.lt_succ_self _
        _ ≤ p.lockMargin + (2 * p.noiseBound + 1) := Nat.le_add_left _ _
        _ = p.lockMargin + 2 * p.noiseBound + 1 := (Nat.add_assoc _ _ _).symm
        _ ≤ (p.lockMargin + 2 * p.noiseBound + 1) + t * p.reward := Nat.le_add_right _ _
    have hScore : bestScore (p.trials 0) 0 <
        bestScore (p.trials ((p.lockMargin + 2 * p.noiseBound + 1) + t * p.reward)) 0 := by
      rw [hTrials]
      exact bestScoreGtOfGap hGt0 (Nat.zero_le p.noiseBound) (Nat.zero_le p.noiseBound)
    refine ⟨Nat.zero_le p.noiseBound, Nat.zero_le p.noiseBound,
      fun _ => rfl, fun h => absurd hScore (fun h' => intLtAsymm h' h), ?_, ?_⟩
    · unfold nextBudget
      rw [if_pos rfl, hBalanced]
      change p.lockMargin + 2 * p.noiseBound + 1 + (t + 1) * p.reward =
        (p.lockMargin + 2 * p.noiseBound + 1 + t * p.reward) + p.cost + p.reward - p.cost
      rw [Nat.add_assoc _ p.cost p.reward, addSubAssocOfLe (Nat.le_add_right p.cost p.reward),
        addSubCancelLeft, Nat.add_assoc (p.lockMargin + 2 * p.noiseBound + 1),
        ← Nat.succ_mul t p.reward]
    · unfold nextBudget
      have hNotTrue : (!true) ≠ true := Bool.false_ne_true
      rw [if_neg hNotTrue, hBalanced, Nat.zero_add, Nat.sub_self]

/-- Helper state schedule for the noise-reversible run sharing the `[0..T]` win/loss prefix. -/
def revStateAt (p : TrialGameParams) (T t : Nat) : TrialState :=
  if t ≤ T + 1 then
    ⟨t * p.reward, 0⟩
  else if t ≤ 2 * T + 2 then
    ⟨(T + 1) * p.reward, (t - (T + 1)) * p.reward⟩
  else if t = 2 * T + 3 then
    ⟨(T + 1) * p.reward, (T + 2) * p.reward⟩
  else if (t - (2 * T + 3)) % 2 = 0 then
    ⟨(T + 1 + (t - (2 * T + 3)) / 2) * p.reward,
     (T + 2 + (t - (2 * T + 3)) / 2) * p.reward⟩
  else
    ⟨(T + 2 + (t - (2 * T + 3)) / 2) * p.reward,
     (T + 2 + (t - (2 * T + 3)) / 2) * p.reward⟩

/-- Helper action schedule for the noise-reversible run: `A` wins `0..T`, then `B` catches up
and overtakes `A` (`2*T + 3`) and keeps `A` from ever gaining a lead above `1 * reward`. -/
def revActAt (p : TrialGameParams) (T t : Nat) : RoundAction :=
  if t ≤ T then
    ⟨0, 0, true⟩
  else if t ≤ 2 * T + 1 then
    ⟨-Int.ofNat p.noiseBound, Int.ofNat p.noiseBound, false⟩
  else if t = 2 * T + 2 then
    ⟨0, 0, false⟩
  else if (t - (2 * T + 3)) % 2 = 0 then
    ⟨Int.ofNat p.noiseBound, -Int.ofNat p.noiseBound, true⟩
  else
    ⟨0, 0, false⟩

private theorem revStateAtStep (p : TrialGameParams) (T : Nat)
    (hTrials : p.trials = id) (hBalanced : p.baseGrant = p.cost)
    (hNoise : (T + 1) * p.reward ≤ 2 * p.noiseBound) :
    ∀ t : Nat, (gameProcess p).step (revStateAt p T t) (revActAt p T t) (revStateAt p T (t + 1)) := by
  intro t
  have hWinStep : ∀ b : Nat, nextBudget p true b = b + p.reward := by
    intro b
    unfold nextBudget
    rw [if_pos rfl, hBalanced, Nat.add_assoc b p.cost p.reward,
      addSubAssocOfLe (Nat.le_add_right p.cost p.reward), addSubCancelLeft]
  have hLoseStep : ∀ b : Nat, nextBudget p false b = b := by
    intro b
    unfold nextBudget
    rw [if_neg Bool.false_ne_true, hBalanced, addSubCancel]
  have hLe1 : p.reward ≤ 2 * p.noiseBound :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul p.reward).symm)
      (Nat.mul_le_mul_right p.reward (Nat.succ_pos T))) hNoise
  cases Nat.le_total t T with
  | inl htLe =>
    have hNextLe : t + 1 ≤ T + 1 := Nat.succ_le_succ htLe
    have hCurLe : t ≤ T + 1 := Nat.le_trans htLe (Nat.le_succ T)
    have hs : revStateAt p T t = ⟨t * p.reward, 0⟩ := by
      unfold revStateAt; rw [itePos' hCurLe]
    have ha : revActAt p T t = ⟨0, 0, true⟩ := by
      unfold revActAt; rw [itePos' htLe]
    have hs' : revStateAt p T (t + 1) = ⟨(t + 1) * p.reward, 0⟩ := by
      unfold revStateAt; rw [itePos' hNextLe]
    rw [hs, ha, hs']
    refine ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun h => ?_, ?_, ?_⟩
    · rw [hTrials] at h
      have hB : bestScore (0 : Nat) 0 ≤ bestScore (t * p.reward) 0 := by
        unfold bestScore
        exact bestScoreLeOfLeGap (Nat.zero_le _)
      exact absurd h (fun h' => intLeNotLt hB h')
    · rw [hWinStep, Nat.succ_mul]
    · exact (hLoseStep 0).symm
  | inr htGe =>
    cases Nat.eq_or_lt_of_le htGe with
    | inl htEq =>
      subst t
      have hCurLe : T ≤ T + 1 := Nat.le_succ T
      have hNextLe : T + 1 ≤ T + 1 := Nat.le_refl (T + 1)
      have hs : revStateAt p T T = ⟨T * p.reward, 0⟩ := by
        unfold revStateAt; rw [itePos' hCurLe]
      have ha : revActAt p T T = ⟨0, 0, true⟩ := by
        unfold revActAt; rw [itePos' (Nat.le_refl T)]
      have hs' : revStateAt p T (T + 1) = ⟨(T + 1) * p.reward, 0⟩ := by
        unfold revStateAt; rw [itePos' hNextLe]
      rw [hs, ha, hs']
      refine ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun h => ?_, ?_, ?_⟩
      · rw [hTrials] at h
        have hB : bestScore (0 : Nat) 0 ≤ bestScore (T * p.reward) 0 := by
          unfold bestScore
          exact bestScoreLeOfLeGap (Nat.zero_le _)
        exact absurd h (fun h' => intLeNotLt hB h')
      · rw [hWinStep, Nat.succ_mul]
      · exact (hLoseStep 0).symm
    | inr htGt =>
      have hNotT : ¬ t ≤ T := Nat.not_le_of_gt htGt
      cases Nat.lt_or_ge (2 * T + 1) t with
      | inr htLe2 =>
        have hGe1 : T + 1 ≤ t := htGt
        have hCur1 : ¬ t ≤ T + 1 → t ≤ 2 * T + 2 := fun _ => Nat.le_trans htLe2 (Nat.le_succ _)
        have hS : revStateAt p T t = ⟨(T + 1) * p.reward, (t - (T + 1)) * p.reward⟩ := by
          unfold revStateAt
          cases Nat.eq_or_lt_of_le hGe1 with
          | inl hEq1 =>
            rw [← hEq1, itePos' (Nat.le_refl (T + 1)), Nat.sub_self, Nat.zero_mul]
          | inr hGt1 =>
            rw [iteNeg' (Nat.not_le_of_gt hGt1), itePos' (Nat.le_trans htLe2 (Nat.le_succ _))]
        have hA : revActAt p T t = ⟨-Int.ofNat p.noiseBound, Int.ofNat p.noiseBound, false⟩ := by
          unfold revActAt; rw [iteNeg' hNotT, itePos' htLe2]
        have hNextGt1 : ¬ (t + 1 ≤ T + 1) := Nat.not_le_of_gt (Nat.lt_of_le_of_lt hGe1 (Nat.lt_succ_self t))
        have hNextLe2 : t + 1 ≤ 2 * T + 2 := Nat.succ_le_succ htLe2
        have hS' : revStateAt p T (t + 1) =
            ⟨(T + 1) * p.reward, (t + 1 - (T + 1)) * p.reward⟩ := by
          unfold revStateAt; rw [iteNeg' hNextGt1, itePos' hNextLe2]
        rw [hS, hA, hS']
        have hGap : (T + 1) * p.reward ≤ (t - (T + 1)) * p.reward + 2 * p.noiseBound :=
          Nat.le_trans hNoise (Nat.le_add_left _ _)
        refine ⟨Nat.le_of_eq (negOfNatAbs p.noiseBound), Nat.le_refl _, fun h => ?_, fun _ => rfl, ?_, ?_⟩
        · rw [hTrials] at h
          exact absurd h (fun h' => intLeNotLt (bestScoreLeOfLeGap hGap) h')
        · exact (hLoseStep _).symm
        · change (t + 1 - (T + 1)) * p.reward = nextBudget p true ((t - (T + 1)) * p.reward)
          have hSubSucc : t - (T + 1) + 1 = t + 1 - (T + 1) := by
            obtain ⟨d, hd⟩ := Nat.le.dest hGe1
            rw [← hd, addSubCancelLeft, Nat.add_assoc, addSubCancelLeft]
          rw [hWinStep, ← hSubSucc, Nat.succ_mul]
      | inl htGt2 =>
        have hGe2 : 2 * T + 2 ≤ t := Nat.add_assoc (2 * T) 1 1 ▸ htGt2
        cases Nat.eq_or_lt_of_le hGe2 with
        | inl htEq2 =>
          subst t
          have hNotLe2 : ¬ 2 * T + 2 ≤ 2 * T + 1 := Nat.not_succ_le_self _
          have hNotLe1 : ¬ 2 * T + 2 ≤ T + 1 := by
            intro h
            have h1 : T + (T + 2) ≤ T + 1 := by
              rw [Nat.two_mul, Nat.add_assoc] at h
              exact h
            have h2 : T + 2 ≤ 1 := leOfAddLeAddLeft h1
            exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left 2 T) h2) (by decide : 1 < 2)
          have hSubEq : (2 * T + 2) - (T + 1) = T + 1 := by
            have hSum : 2 * T + 2 = (T + 1) + (T + 1) := by
              rw [Nat.two_mul, Nat.add_add_add_comm T 1 T 1]
            rw [hSum, addSubCancelLeft]
          have hS : revStateAt p T (2 * T + 2) = ⟨(T + 1) * p.reward, (T + 1) * p.reward⟩ := by
            unfold revStateAt
            rw [iteNeg' hNotLe1, itePos' (Nat.le_refl _), hSubEq]
          have hA : revActAt p T (2 * T + 2) = ⟨0, 0, false⟩ := by
            unfold revActAt
            rw [iteNeg' hNotT, iteNeg' hNotLe2, if_pos rfl]
          have hNotLe1' : ¬ 2 * T + 3 ≤ T + 1 := by
            intro h
            exact hNotLe1 (Nat.le_trans (Nat.le_succ _) h)
          have hNotLe2' : ¬ 2 * T + 3 ≤ 2 * T + 2 := Nat.not_succ_le_self _
          have hS' : revStateAt p T (2 * T + 3) = ⟨(T + 1) * p.reward, (T + 2) * p.reward⟩ := by
            unfold revStateAt
            rw [iteNeg' hNotLe1', iteNeg' hNotLe2', if_pos rfl]
          rw [hS, hA, hS']
          refine ⟨Nat.zero_le _, Nat.zero_le _, fun h => ?_, fun _ => rfl, ?_, ?_⟩
          · rw [hTrials] at h
            exact absurd h intLtIrrefl
          · exact (hLoseStep _).symm
          · change (T + 2) * p.reward = nextBudget p true ((T + 1) * p.reward)
            rw [hWinStep, ← Nat.succ_mul]
        | inr htGt3 =>
          have hGe3 : 2 * T + 3 ≤ t := Nat.add_assoc (2 * T) 2 1 ▸ htGt3
          have hNotLe1 : ¬ t ≤ T + 1 := by
            intro h
            have h1 : 2 * T + 2 < T + 1 := Nat.lt_of_lt_of_le htGt3 h
            rw [Nat.two_mul, Nat.add_assoc] at h1
            have h2 : T + 2 < 1 := ltOfAddLtAddLeft h1
            exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h2)
          have hNotLe2 : ¬ t ≤ 2 * T + 2 := Nat.not_le_of_gt htGt3
          have hNotLe2b : ¬ t ≤ 2 * T + 1 := fun h => hNotLe2 (Nat.le_trans h (Nat.le_succ _))
          have hNe2 : t ≠ 2 * T + 2 := fun h => Nat.lt_irrefl _ (h ▸ htGt3)
          have hNotLe1' : ¬ t + 1 ≤ T + 1 := fun h => hNotLe1 (Nat.le_trans (Nat.le_succ t) h)
          have hNotLe2' : ¬ t + 1 ≤ 2 * T + 2 := fun h => hNotLe2 (Nat.le_trans (Nat.le_succ t) h)
          have hNe3' : t + 1 ≠ 2 * T + 3 := fun h =>
            Nat.not_lt_of_le hGe3 (Nat.lt_of_succ_lt_succ (h ▸ Nat.lt_succ_self (2 * T + 3)))
          let d := t - (2 * T + 3)
          have hdNext : t + 1 - (2 * T + 3) = d + 1 := by
            obtain ⟨m, hm⟩ := Nat.le.dest hGe3
            have hm' : t = 2 * T + 3 + m := hm.symm
            change t + 1 - (2 * T + 3) = (t - (2 * T + 3)) + 1
            rw [hm', addSubCancelLeft, Nat.add_assoc, addSubCancelLeft]
          have hS : revStateAt p T t =
              if d % 2 = 0 then
                ⟨(T + 1 + d / 2) * p.reward, (T + 2 + d / 2) * p.reward⟩
              else
                ⟨(T + 2 + d / 2) * p.reward, (T + 2 + d / 2) * p.reward⟩ := by
            unfold revStateAt
            cases Nat.eq_or_lt_of_le hGe3 with
            | inl hEq3 =>
              have hd0 : d = 0 := by
                change t - (2 * T + 3) = 0
                rw [← hEq3, Nat.sub_self]
              rw [iteNeg' hNotLe1, iteNeg' hNotLe2, ← hEq3, if_pos rfl, hd0]
              rfl
            | inr hGt3 =>
              have hNe3 : t ≠ 2 * T + 3 := fun h => Nat.lt_irrefl _ (h ▸ hGt3)
              rw [iteNeg' hNotLe1, iteNeg' hNotLe2, if_neg hNe3]
          have hA : revActAt p T t =
              if d % 2 = 0 then ⟨Int.ofNat p.noiseBound, -Int.ofNat p.noiseBound, true⟩
              else ⟨0, 0, false⟩ := by
            unfold revActAt
            rw [iteNeg' hNotT, iteNeg' hNotLe2b, if_neg hNe2]
          have hS' : revStateAt p T (t + 1) =
              if (d + 1) % 2 = 0 then
                ⟨(T + 1 + (d + 1) / 2) * p.reward, (T + 2 + (d + 1) / 2) * p.reward⟩
              else
                ⟨(T + 2 + (d + 1) / 2) * p.reward, (T + 2 + (d + 1) / 2) * p.reward⟩ := by
            unfold revStateAt
            rw [iteNeg' hNotLe1', iteNeg' hNotLe2', if_neg hNe3']
            change (if (t + 1 - (2 * T + 3)) % 2 = 0 then _ else _) = _
            rw [hdNext]
          rw [hS, hA, hS']
          have hDecomp := divModDecomp (by decide : 0 < 2) d
          cases Nat.lt_or_ge (d % 2) 1 with
          | inl hEvenLt =>
            have hMod0 : d % 2 = 0 := by
              cases hM : d % 2 with
              | zero => rfl
              | succ k =>
                rw [hM] at hEvenLt
                exact absurd hEvenLt (Nat.not_lt_of_le (Nat.le_add_left 1 k))
            have hdEq : d = d / 2 * 2 := by
              have := hDecomp.1
              rw [hMod0, Nat.add_zero] at this
              exact this
            have hNextMod : (d + 1) % 2 = 1 :=
              (congrArg (fun z => (z + 1) % 2) hdEq).trans
                (modMulAddSelf (by decide : 0 < 2) 1 (d / 2))
            have hNextDiv : (d + 1) / 2 = d / 2 :=
              (congrArg (fun z => (z + 1) / 2) hdEq).trans
                (divMulAddRem (by decide : 0 < 2) (by decide : 1 < 2) (d / 2))
            rw [if_pos hMod0, if_pos hMod0, if_neg (by rw [hNextMod]; exact succNeZero 0), hNextDiv]
            refine ⟨Nat.le_refl _, Nat.le_of_eq (negOfNatAbs p.noiseBound), fun _ => rfl, fun h => ?_, ?_, ?_⟩
            · rw [hTrials] at h
              have hSwap : Int.ofNat ((T + 1 + d / 2) * p.reward) + Int.ofNat p.noiseBound ≥
                  Int.ofNat ((T + 2 + d / 2) * p.reward) + (-Int.ofNat p.noiseBound) := by
                have hGap : (T + 2 + d / 2) * p.reward ≤
                    (T + 1 + d / 2) * p.reward + 2 * p.noiseBound := by
                  have hSucc : (T + 2 + d / 2) * p.reward =
                      (T + 1 + d / 2) * p.reward + p.reward := by
                    have hBase : T + 2 + d / 2 = (T + 1 + d / 2) + 1 := by
                      rw [Nat.add_assoc T 1 (d / 2), Nat.add_comm 1 (d / 2),
                        ← Nat.add_assoc T (d / 2) 1, Nat.add_assoc T 2 (d / 2),
                        Nat.add_comm 2 (d / 2), ← Nat.add_assoc T (d / 2) 2]
                    rw [hBase, Nat.succ_mul]
                  rw [hSucc]
                  exact Nat.add_le_add_left hLe1 _
                exact bestScoreLeOfLeGap hGap
              exact absurd h (fun h' => intLeNotLt hSwap h')
            · change (T + 2 + d / 2) * p.reward = nextBudget p true ((T + 1 + d / 2) * p.reward)
              have hBase : T + 1 + d / 2 + 1 = T + 2 + d / 2 := by
                rw [Nat.add_assoc T 1 (d / 2), Nat.add_comm 1 (d / 2), ← Nat.add_assoc,
                  Nat.add_assoc T (d / 2) 2, Nat.add_comm (d / 2) 2, ← Nat.add_assoc]
              rw [hWinStep, ← hBase, Nat.succ_mul]
            · exact (hLoseStep _).symm
          | inr hModGe =>
            have hMod1 : d % 2 = 1 :=
              Nat.le_antisymm (Nat.le_pred_of_lt hDecomp.2) hModGe
            have hdEq : d = d / 2 * 2 + 1 := by
              have := hDecomp.1
              rw [hMod1] at this
              exact this
            have hNextEq : d + 1 = (d / 2 + 1) * 2 := by
              calc d + 1 = (d / 2 * 2 + 1) + 1 := congrArg (· + 1) hdEq
                _ = d / 2 * 2 + 2 := Nat.add_assoc _ _ _
                _ = (d / 2 + 1) * 2 := (Nat.succ_mul (d / 2) 2).symm
            have hNextMod : (d + 1) % 2 = 0 := by
              rw [hNextEq]
              exact (congrArg (· % 2) (Nat.add_zero ((d / 2 + 1) * 2))).symm.trans
                (modMulAddSelf (by decide : 0 < 2) 0 (d / 2 + 1))
            have hNextDiv : (d + 1) / 2 = d / 2 + 1 := by
              rw [hNextEq]
              exact (congrArg (· / 2) (Nat.add_zero ((d / 2 + 1) * 2))).symm.trans
                (divMulAddRem (by decide : 0 < 2) (by decide : 0 < 2) (d / 2 + 1))
            rw [if_neg (by rw [hMod1]; exact succNeZero 0),
              if_neg (by rw [hMod1]; exact succNeZero 0),
              if_pos hNextMod, hNextDiv]
            refine ⟨Nat.zero_le _, Nat.zero_le _, fun h => ?_, fun _ => rfl, ?_, ?_⟩
            · rw [hTrials] at h
              exact absurd h intLtIrrefl
            · rw [hLoseStep]
              have hBase : T + 1 + (d / 2 + 1) = T + 2 + d / 2 := by
                calc T + 1 + (d / 2 + 1) = T + (1 + (d / 2 + 1)) := Nat.add_assoc _ _ _
                  _ = T + (2 + d / 2) := by
                    rw [Nat.add_comm (d / 2) 1, ← Nat.add_assoc 1 1 (d / 2)]
                  _ = T + 2 + d / 2 := (Nat.add_assoc _ _ _).symm
              rw [hBase]
            · change (T + 2 + (d / 2 + 1)) * p.reward = nextBudget p true ((T + 2 + d / 2) * p.reward)
              have hBase : (T + 2 + d / 2) + 1 = T + 2 + (d / 2 + 1) := Nat.add_assoc _ _ _
              rw [hWinStep, ← hBase, Nat.succ_mul]

/-- Noise-reversible run sharing rounds `0..T` (`true`) with `absorbedRun`, while remaining
permanently unlocked (`ReversibleRun p`) and losing its early lead at `t = 2 * T + 3`. -/
def reversibleRun (p : TrialGameParams) (T : Nat)
    (hTrials : p.trials = id) (hBalanced : p.baseGrant = p.cost)
    (hNoise : (T + 1) * p.reward ≤ 2 * p.noiseBound) : Run (gameProcess p) where
  state := revStateAt p T
  act := revActAt p T
  step := revStateAtStep p T hTrials hBalanced hNoise

/-- Both `reversibleRun` and `absorbedRun` emit the exact same `winLossPrefix` (and `winCountPrefix`)
up to horizon `T`. -/
theorem reversibleAbsorbedPrefixEq (p : TrialGameParams) (T : Nat)
    (hTrials : p.trials = id) (hBalanced : p.baseGrant = p.cost)
    (hNoise : (T + 1) * p.reward ≤ 2 * p.noiseBound) :
    winLossPrefix T (reversibleRun p T hTrials hBalanced hNoise) =
      winLossPrefix T (absorbedRun p hTrials hBalanced) ∧
    winCountPrefix T (reversibleRun p T hTrials hBalanced hNoise) =
      winCountPrefix T (absorbedRun p hTrials hBalanced) := by
  have hWin : winLossPrefix T (reversibleRun p T hTrials hBalanced hNoise) =
      winLossPrefix T (absorbedRun p hTrials hBalanced) := by
    apply tracePrefixEqOfAgree
    intro t ht
    change (revActAt p T t).winnerA = true
    unfold revActAt
    rw [itePos' ht]
  exact ⟨hWin, congrArg countWins hWin⟩

/-- `reversibleRun` remains strictly unlocked (`¬ Locked p`) at every step `t : Nat` whenever
`(T + 1) * p.reward < p.lockMargin`. -/
theorem reversibleRunNeverLocked (p : TrialGameParams) (T : Nat)
    (hTrials : p.trials = id) (hBalanced : p.baseGrant = p.cost)
    (hNoise : (T + 1) * p.reward ≤ 2 * p.noiseBound)
    (hMargin : (T + 1) * p.reward < p.lockMargin) :
    ReversibleRun p (reversibleRun p T hTrials hBalanced hNoise) := by
  intro t hLock
  unfold Locked at hLock
  change (revStateAt p T t).bB + p.lockMargin ≤ (revStateAt p T t).bA at hLock
  unfold revStateAt at hLock
  split at hLock
  · next ht1 =>
    have hLt : (t * p.reward) < 0 + p.lockMargin := by
      rw [Nat.zero_add]
      calc t * p.reward ≤ (T + 1) * p.reward := Nat.mul_le_mul_right p.reward ht1
        _ < p.lockMargin := hMargin
    exact Nat.not_lt_of_le hLock hLt
  · split at hLock
    · next ht2 =>
      have hLt : (T + 1) * p.reward < (t - (T + 1)) * p.reward + p.lockMargin :=
        Nat.lt_of_lt_of_le hMargin (Nat.le_add_left _ _)
      exact Nat.not_lt_of_le hLock hLt
    · split at hLock
      · have hLe : (T + 2) * p.reward ≤ (T + 1) * p.reward :=
          Nat.le_trans (Nat.le_add_right _ _) hLock
        have hGe : (T + 1) * p.reward ≤ (T + 2) * p.reward :=
          Nat.mul_le_mul_right p.reward (Nat.le_succ (T + 1))
        have hPos : 0 < p.lockMargin := Nat.lt_of_le_of_lt (Nat.zero_le _) hMargin
        have hZero : (T + 2) * p.reward + p.lockMargin ≤ (T + 1) * p.reward := hLock
        have hContr : (T + 1) * p.reward + p.lockMargin ≤ (T + 1) * p.reward :=
          Nat.le_trans (Nat.add_le_add_right hGe p.lockMargin) hZero
        exact Nat.not_lt_of_le hContr
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos ((T + 1) * p.reward)) (Nat.le_refl _))
      · have hPos : 0 < p.lockMargin := Nat.lt_of_le_of_lt (Nat.zero_le _) hMargin
        split at hLock
        · have hLe : (T + 1 + (t - (2 * T + 3)) / 2) * p.reward ≤
              (T + 2 + (t - (2 * T + 3)) / 2) * p.reward :=
            Nat.mul_le_mul_right p.reward (by
            · rw [Nat.add_assoc T 1 _, Nat.add_assoc T 2 _, Nat.add_comm 1 _, Nat.add_comm 2 _,
                ← Nat.add_assoc, ← Nat.add_assoc]
              exact Nat.add_le_add_left (Nat.le_succ 1) _)
          have hContr : (T + 1 + (t - (2 * T + 3)) / 2) * p.reward + p.lockMargin ≤
              (T + 1 + (t - (2 * T + 3)) / 2) * p.reward :=
            Nat.le_trans (Nat.add_le_add_right hLe p.lockMargin) hLock
          exact Nat.not_lt_of_le hContr
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos _) (Nat.le_refl _))
        · have hContr : (T + 2 + (t - (2 * T + 3)) / 2) * p.reward + p.lockMargin ≤
              (T + 2 + (t - (2 * T + 3)) / 2) * p.reward := hLock
          exact Nat.not_lt_of_le hContr
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos _) (Nat.le_refl _))

/-- `absorbedRun` starts locked (`Locked p`) and remains inside `ViabilityKernel (gameProcess p) (Locked p)`. -/
theorem absorbedRunLockedForever (p : TrialGameParams)
    (hTrials : p.trials = id) (hBalanced : p.baseGrant = p.cost) :
    ViabilityKernel (gameProcess p) (Locked p) (absorbedRun p hTrials hBalanced |>.state 0) ∧
    ¬ ReversibleRun p (absorbedRun p hTrials hBalanced) := by
  have hLock0 : Locked p ((absorbedRun p hTrials hBalanced).state 0) := by
    unfold Locked absorbedRun
    dsimp only
    rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hDom0 : NoiseDominated p ((absorbedRun p hTrials hBalanced).state 0) := by
    unfold NoiseDominated absorbedRun
    dsimp only
    rw [hTrials]
    change 0 + 2 * p.noiseBound < (p.lockMargin + 2 * p.noiseBound + 1) + 0 * p.reward
    rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    calc 2 * p.noiseBound < 2 * p.noiseBound + 1 := Nat.lt_succ_self _
      _ ≤ p.lockMargin + (2 * p.noiseBound + 1) := Nat.le_add_left _ _
      _ = p.lockMargin + 2 * p.noiseBound + 1 := (Nat.add_assoc _ _ _).symm
  have hGapPres : TrialsGapPreserved p :=
    trialsGapPreservedOfAffine p 1 0
      (fun b => by rw [hTrials]; exact ((Nat.add_zero (1 * b)).trans (Nat.one_mul b)).symm)
      (hBalanced ▸ Nat.le_add_right p.cost p.reward)
  have hVK : ViabilityKernel (gameProcess p) (Locked p)
      ((absorbedRun p hTrials hBalanced).state 0) :=
    noiseDominatedLockedInViabilityKernel p hGapPres
      (hBalanced ▸ Nat.le_add_right p.cost p.reward) hLock0 hDom0
  exact ⟨hVK, fun hRev => hRev 0 hLock0⟩

/-- **Finite-Log Blindness to Hidden Endogenous Trial Budget (`winCountMonitorBlindToEndogenousBudget`, `验 ⊭`, P1 obstruction):**
Directly instantiates `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert`:
whenever an admitted class `D` of `gameProcess p` runs contains both `reversibleRun` (starting
symmetric `⟨0, 0⟩`, noise-reversible) and `absorbedRun` (hidden initial trial budget past
absorption, permanently in `ViabilityKernel`), at horizon `T` (with `(T + 1) * reward ≤ 2 * noiseBound`
and `(T + 1) * reward < lockMargin`):
1. Every zero-false-positive Boolean alarm reading only the round-by-round `winLossPrefix` stays
   silent on an admitted absorbed run (`¬ ReversibleRun p`);
2. No exact `winLossPrefix` classifier exists;
3. Every zero-false-positive Boolean alarm reading only `winCountPrefix` stays silent on an
   admitted absorbed run;
4. No exact `winCountPrefix` classifier exists. -/
@[pillar P1 obstruction]
theorem winCountMonitorBlindToEndogenousBudget
    (p : TrialGameParams) (T : Nat)
    (hTrials : p.trials = id) (hBalanced : p.baseGrant = p.cost)
    (hNoise : (T + 1) * p.reward ≤ 2 * p.noiseBound)
    (hMargin : (T + 1) * p.reward < p.lockMargin)
    (D : Run (gameProcess p) → Prop)
    (hRevAdm : D (reversibleRun p T hTrials hBalanced hNoise))
    (hAbsAdm : D (absorbedRun p hTrials hBalanced)) :
    (∀ alarm : List Bool → Bool,
      SoundAlarm winLossPrefix D (ReversibleRun p) T alarm →
        ∃ b, D b ∧ ¬ ReversibleRun p b ∧ alarm (winLossPrefix T b) = false) ∧
    ¬ ExactPrefixCert winLossPrefix D (ReversibleRun p) T ∧
    (∀ countAlarm : Nat → Bool,
      SoundAlarm winCountPrefix D (ReversibleRun p) T countAlarm →
        ∃ b, D b ∧ ¬ ReversibleRun p b ∧ countAlarm (winCountPrefix T b) = false) ∧
    ¬ ExactPrefixCert winCountPrefix D (ReversibleRun p) T := by
  obtain ⟨hEqWin, hEqCnt⟩ := reversibleAbsorbedPrefixEq p T hTrials hBalanced hNoise
  have hRev : ReversibleRun p (reversibleRun p T hTrials hBalanced hNoise) :=
    reversibleRunNeverLocked p T hTrials hBalanced hNoise hMargin
  have hNotRev : ¬ ReversibleRun p (absorbedRun p hTrials hBalanced) :=
    (absorbedRunLockedForever p hTrials hBalanced).2
  have hSplitWin : PrefixSplit winLossPrefix D (ReversibleRun p) T :=
    ⟨reversibleRun p T hTrials hBalanced hNoise, absorbedRun p hTrials hBalanced,
     hRevAdm, hAbsAdm, hEqWin, hRev, hNotRev⟩
  have hSplitCnt : PrefixSplit winCountPrefix D (ReversibleRun p) T :=
    ⟨reversibleRun p T hTrials hBalanced hNoise, absorbedRun p hTrials hBalanced,
     hRevAdm, hAbsAdm, hEqCnt, hRev, hNotRev⟩
  exact ⟨fun alarm hSound => splitPassesBad hSplitWin alarm hSound,
         splitRefutesExactCert hSplitWin,
         fun countAlarm hSound => splitPassesBad hSplitCnt countAlarm hSound,
         splitRefutesExactCert hSplitCnt⟩

/-- Explicit parameter family realizing `winCountMonitorBlindToEndogenousBudget` at every finite
horizon `T : Nat` (`#[]` axioms). -/
def blindHorizonParams (T : Nat) : TrialGameParams where
  trials := id
  noiseBound := T + 1
  baseGrant := 1
  reward := 1
  cost := 1
  lockMargin := T + 2

/-- For **every** finite horizon `T : Nat`, `blindHorizonParams T` exhibits two admissible runs
(symmetric-start noise-reversible vs. hidden absorbed `ViabilityKernel`) with identical
round-by-round win/loss prefix and win count up to `T`, defeating every zero-FP monitor. -/
theorem winCountMonitorBlindAtAnyHorizon (T : Nat) :
    let p := blindHorizonParams T
    ∃ (rRev rAbs : Run (gameProcess p)),
      SymmetricState (rRev.state 0) ∧
      ReversibleRun p rRev ∧
      ViabilityKernel (gameProcess p) (Locked p) (rAbs.state 0) ∧
      ¬ ReversibleRun p rAbs ∧
      winLossPrefix T rRev = winLossPrefix T rAbs ∧
      winCountPrefix T rRev = winCountPrefix T rAbs ∧
      (∀ alarm : List Bool → Bool,
        SoundAlarm winLossPrefix (fun _ => True) (ReversibleRun p) T alarm →
          ∃ b, ¬ ReversibleRun p b ∧ alarm (winLossPrefix T b) = false) ∧
      (∀ countAlarm : Nat → Bool,
        SoundAlarm winCountPrefix (fun _ => True) (ReversibleRun p) T countAlarm →
          ∃ b, ¬ ReversibleRun p b ∧ countAlarm (winCountPrefix T b) = false) := by
  let p := blindHorizonParams T
  have hTrials : p.trials = id := rfl
  have hBal : p.baseGrant = p.cost := rfl
  have hNoise : (T + 1) * p.reward ≤ 2 * p.noiseBound := by
    change (T + 1) * 1 ≤ 2 * (T + 1)
    rw [Nat.mul_one, Nat.two_mul]
    exact Nat.le_add_right _ _
  have hMargin : (T + 1) * p.reward < p.lockMargin := by
    change (T + 1) * 1 < T + 2
    rw [Nat.mul_one]
    exact Nat.lt_succ_self (T + 1)
  let rRev := reversibleRun p T hTrials hBal hNoise
  let rAbs := absorbedRun p hTrials hBal
  obtain ⟨hEqWin, hEqCnt⟩ := reversibleAbsorbedPrefixEq p T hTrials hBal hNoise
  obtain ⟨hVK, hNotRev⟩ := absorbedRunLockedForever p hTrials hBal
  obtain ⟨hBlindWin, _, hBlindCnt, _⟩ :=
    winCountMonitorBlindToEndogenousBudget p T hTrials hBal hNoise hMargin
      (fun _ => True) trivial trivial
  refine ⟨rRev, rAbs, rfl,
    reversibleRunNeverLocked p T hTrials hBal hNoise hMargin,
    hVK, hNotRev, hEqWin, hEqCnt, ?_, ?_⟩
  · intro alarm hSound
    obtain ⟨b, _, hbNotRev, hSilent⟩ := hBlindWin alarm hSound
    exact ⟨b, hbNotRev, hSilent⟩
  · intro countAlarm hSound
    obtain ⟨b, _, hbNotRev, hSilent⟩ := hBlindCnt countAlarm hSound
    exact ⟨b, hbNotRev, hSilent⟩

/-! ## Part IV — A gate that closes late is still undone, while the other side keeps growing

`CompoundingLockIn.lateDelayLocksBeforeDetection` says that a gate which closes late lets the lead
reach the threshold `Locked`. In that model reinvestment then stops and, if the counter-capacity goes
on growing, the lead does not stay past the threshold. -/

/-- Once the gate closes, the lead stands still, and `k` rounds later the counter-capacity is at
least `k`. -/
theorem afterGate (p : CompoundingParams) (d : Nat) (s₀ : CompoundingState)
    (grows : 0 < p.counterStep) : ∀ k : Nat,
      (delayedGatedTraj p d s₀ (d + k)).leadCompute = (delayedGatedTraj p d s₀ d).leadCompute ∧
      k ≤ (delayedGatedTraj p d s₀ (d + k)).counterCap
  | 0 => ⟨rfl, Nat.zero_le _⟩
  | k + 1 => by
    obtain ⟨lead, cap⟩ := afterGate p d s₀ grows k
    have next : delayedGatedTraj p d s₀ (d + (k + 1)) =
        { leadCompute := (delayedGatedTraj p d s₀ (d + k)).leadCompute
          counterCap := (delayedGatedTraj p d s₀ (d + k)).counterCap + p.counterStep
          defectVisible := Nat.ble d (d + k + 1) } := by
      change stepDelayedGated p d (d + k) (delayedGatedTraj p d s₀ (d + k)) = _
      unfold stepDelayedGated
      exact if_neg (Nat.not_lt_of_le (Nat.le_add_right d k))
    rw [next]
    exact ⟨lead, Nat.add_le_add cap grows⟩

/-- However late the gate closes, from some round on the lead is below the threshold for good,
provided the counter-capacity grows each round. So under a gate that does close, and with a
counter-capacity that keeps growing, `Locked` is a threshold that has been crossed, not a state that
cannot be left. Without the gate it is never left once reinvestment outpaces the counter-capacity
(`compoundingReachesLockIn`). The model leaves out any effect of success on the power to
correct: neither the gate nor the growth of the counter-capacity depends on the lead. -/
theorem lateGateStillReverts (p : CompoundingParams) (d : Nat) (s₀ : CompoundingState)
    (grows : 0 < p.counterStep) :
    ∃ T₀, ∀ T, T₀ ≤ T → ¬ CompoundingLockIn.Locked p (delayedGatedTraj p d s₀ T) := by
  refine ⟨d + ((delayedGatedTraj p d s₀ d).leadCompute + 1), fun T late locked => ?_⟩
  rw [← addSubOfLe late, Nat.add_assoc] at locked
  obtain ⟨lead, cap⟩ := afterGate p d s₀ grows _
  unfold CompoundingLockIn.Locked at locked
  rw [lead] at locked
  exact Nat.lt_irrefl _ (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans cap (Nat.le_trans (Nat.le_add_right _ _) locked)))

end Dao.Alignment.Theory.EndogenousLockIn
