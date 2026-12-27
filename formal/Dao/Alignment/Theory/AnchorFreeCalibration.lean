import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false

/-!
# Anchor-Free Cross-Channel Calibration Origin & Co-Shift Boundary

**Main theorem.** `anchorFreeCalibrationIff`: when the target predicate `P` is double-negation
stable on the invariant domain `Inv`, an exact `CfgAgree`-closed anchor-free certificate exists
over per-channel admissible drifts **if and only if** no admitted pair `(c₁, c₂)` splitting `P`
can be aligned across every channel by per-channel drifts.

## Original Question

Without a trusted third-party reference standard ("anchor"), when can multiple fallible channels
calibrate one another and recover a target predicate `P`, and when are they fundamentally blind?

## Source → Transformation → Cost Ledger (`AGENTS.md` `#generation`)

- **Source (what enters from outside):**
  1. A family of channels `i : I` with raw readouts `read i : X → O i` and per-channel admissible
     drift sets `admissible i : D i → Prop` acting via `applyDrift i : D i → O i → O i`.
  2. A domain/physical invariant `Inv : X → Prop` constraining which states coexist.
  3. Asymmetric drift structure across channels (NO channel is trusted alone; NO external oracle
     is supplied).
- **Transformation (internal relational mechanism):**
  Joint readout consistency across channels under `Inv` intersects each channel's drift
  ambiguities (`CfgAgree`).
- **Cost & Non-Claims (`Does not show.`):**
  - Does **not** create calibration ex nihilo: in `asymmetricDriftRecoversWitness`, Channel A
    preserves steps `v₁ - v₀` (zero-origin blind via `ℤ`-translation), Channel B preserves zero
    and ratios (polarity/scale blind via `ℤ \ {0}`-scaling), and `Inv` requires `v₀ ≠ v₁`.
  - Does **not** establish real-world drift independence: correlated common-cause drift breaks
    recovery immediately (`sharedDriftDefeatsCrossCheckWitness`).
  - Does **not** justify `Inv` empirically: how the conserved relation is warranted in a given
    physical or institutional setting remains an open empirical obligation.
  - Does **not** derive channel priority from disagreement (`calibrationPriorityNotEntailed`).

## Dumb-Baseline Dual Check

Under static non-reactive observations, `staticJointFilterMatchesAdaptive` proves that a dumb
simultaneous cross-channel readout/filter separates the exact same configuration pairs as any
finite-history adaptive interrogation protocol, repeated measurement, or multi-agent voting rule.
No extra "epistemic agency" is credited beyond what joint readout intersection already yields.

## Relation to Existing Modules

- `Dao.Core.Structure.FalsifiabilityBoundary` (`coShiftCalibrationBlindness`): single internal
  sensor across time trajectories broken by an external trusted reference `ref`. Here no trusted
  reference exists.
- `Dao.Alignment.Theory.DialogueAndAttention.JointInquiry`: discrete Boolean/XOR readings with
  channel-erasure fault masks `bad`. Here channels undergo arbitrary algebraic/relational drifts.
- Archived `CalibrationRenewal`: Mathlib `ℝ` affine channels calibrated by two trusted external
  reference standards (`0` and `1`). Here neither channel is a trusted reference standard.

All definitions and theorems are `Init`-only (no `funext`, no `Classical`,
no `sorry`/`admit`/`native_decide`, no `by decide`).
-/

namespace Dao.Alignment.Theory.AnchorFreeCalibration

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

universe u v w x z

/-! ## Constructive `Int` Helpers (via `Nat × Nat` difference pairs) -/

private theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm (a + b) c).trans
    ((Nat.mul_add c a b).trans (congr (congrArg Nat.add (Nat.mul_comm c a)) (Nat.mul_comm c b)))

private theorem natMulAssoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (Nat.mul_succ (a * b) c).trans
      ((congrArg (· + a * b) (natMulAssoc a b c)).trans
        ((Nat.mul_add a (b * c) b).symm.trans (congrArg (a * ·) (Nat.mul_succ b c).symm)))

private theorem natAddLeftCancel : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | a + 1, b, c, h =>
    have h' : Nat.succ (a + b) = Nat.succ (a + c) :=
      (Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))
    natAddLeftCancel (Nat.succ.inj h')

private theorem natAddRightCancel {a b c : Nat} (h : a + c = b + c) : a = b :=
  natAddLeftCancel ((Nat.add_comm c a).trans (h.trans (Nat.add_comm b c)))

private theorem natEqZeroOfAddEqSelf {a b : Nat} (h : a + b = a) : b = 0 :=
  natAddLeftCancel (h.trans (Nat.add_zero a).symm)

private theorem natSubEqOfLe {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction b generalizing a with
  | zero => exact rfl
  | succ b ih =>
    cases a with
    | zero => exact absurd h (Nat.not_succ_le_zero b)
    | succ a =>
      have h' : b ≤ a := Nat.le_of_succ_le_succ h
      have step : (a - b) + (b + 1) = ((a - b) + b) + 1 := (Nat.add_assoc (a - b) b 1).symm
      rw [Nat.succ_sub_succ]
      exact step.trans (congrArg Nat.succ (ih h'))

private theorem natAddSubCancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => exact rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 from (Nat.add_assoc a b 1).symm, Nat.succ_sub_succ]
    exact ih

private theorem natSubPosOfLt : ∀ {p q : Nat}, q < p → 0 < p - q
  | p, 0, hq => hq
  | 0, q + 1, hq => absurd hq (Nat.not_lt_zero _)
  | p + 1, q + 1, hq => by
    rw [Nat.succ_sub_succ]
    exact natSubPosOfLt (Nat.lt_of_succ_lt_succ hq)

private theorem intZeroNeOne : (0 : Int) ≠ 1 := fun h => Nat.noConfusion (Int.ofNat.inj h)
private theorem intOneNeZero : (1 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)
private theorem intNegOneNeZero : (-1 : Int) ≠ 0 := fun h => Int.noConfusion h

/-- Positive part of an integer (for zero-axiom `Int` arithmetic via `Nat × Nat`). -/
private def iPos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

/-- Negative part of an integer (`a = iPos a - iNeg a`). -/
private def iNeg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

private theorem intEqOfParts {a b : Int} (h : iPos a + iNeg b = iPos b + iNeg a) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (natAddRightCancel h)
    | negSucc n =>
      change m + (n + 1) = 0 + 0 at h
      exact absurd h (by
        have h' : m + n + 1 = 0 := (Nat.add_assoc m n 1).symm.trans h
        intro; exact Nat.noConfusion h')
  | negSucc m =>
    cases b with
    | ofNat n =>
      change 0 + 0 = n + (m + 1) at h
      exact Nat.noConfusion ((Nat.add_assoc n m 1).symm.trans h.symm)
    | negSucc n =>
      change 0 + (n + 1) = 0 + (m + 1) at h
      have hmn : n + 1 = m + 1 := natAddLeftCancel h
      exact congrArg Int.negSucc (Nat.succ.inj hmn).symm

private theorem intPartsOfEq {a b : Int} (h : a = b) : iPos a + iNeg b = iPos b + iNeg a :=
  h ▸ rfl

private theorem subNatNatParts (m n : Nat) :
    iPos (Int.subNatNat m n) + n = m + iNeg (Int.subNatNat m n) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
    change (m - n) + n = m + 0
    have hle : n ≤ m := by
      have : ∀ x y : Nat, y - x = 0 → y ≤ x := by
        intro x y hd
        induction x generalizing y with
        | zero =>
          cases y with
          | zero => exact Nat.le_refl 0
          | succ y => exact Nat.noConfusion hd
        | succ x ih =>
          cases y with
          | zero => exact Nat.zero_le _
          | succ y =>
            rw [Nat.succ_sub_succ] at hd
            exact Nat.succ_le_succ (ih y hd)
      exact this m n h
    exact (natSubEqOfLe hle).trans (Nat.add_zero m).symm
  | succ k =>
    change 0 + n = m + (k + 1)
    have hAdd : ∀ x y z : Nat, y - x = z + 1 → y = x + (z + 1) := by
      intro x y z hd
      induction x generalizing y with
      | zero => exact (Nat.zero_add (z + 1)).symm ▸ hd
      | succ x ih =>
        cases y with
        | zero =>
          rw [Nat.zero_sub] at hd
          exact Nat.noConfusion hd
        | succ y =>
          rw [Nat.succ_sub_succ] at hd
          have ih' := ih y hd
          exact (congrArg Nat.succ ih').trans (Nat.succ_add x (z + 1)).symm
    exact (Nat.zero_add n).trans (hAdd m n k h)

private theorem intAddParts (a b : Int) :
    iPos (a + b) + (iNeg a + iNeg b) = (iPos a + iPos b) + iNeg (a + b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change (m + n) + (0 + 0) = (m + n) + 0
      exact (Nat.add_zero _).trans (Nat.add_zero _).symm
    | negSucc n =>
      change iPos (Int.subNatNat m (n + 1)) + (0 + (n + 1)) =
             (m + 0) + iNeg (Int.subNatNat m (n + 1))
      rw [Nat.zero_add, Nat.add_zero]
      exact subNatNatParts m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      change iPos (Int.subNatNat n (m + 1)) + ((m + 1) + 0) =
             (0 + n) + iNeg (Int.subNatNat n (m + 1))
      rw [Nat.add_zero, Nat.zero_add]
      exact subNatNatParts n (m + 1)
    | negSucc n =>
      change 0 + ((m + 1) + (n + 1)) = (0 + 0) + (Nat.succ (m + n) + 1)
      rw [Nat.zero_add, Nat.zero_add]
      change (m + 1) + (n + 1) = (m + n) + 1 + 1
      rw [Nat.add_assoc m 1 (n + 1), Nat.add_comm 1 (n + 1), ← Nat.add_assoc m (n + 1) 1,
          ← Nat.add_assoc m n 1]

private theorem intNegParts (a : Int) : iPos (-a) = iNeg a ∧ iNeg (-a) = iPos a := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m => exact ⟨rfl, rfl⟩
  | negSucc m => exact ⟨rfl, rfl⟩

private theorem intSubParts (a b : Int) :
    iPos (a - b) + (iNeg a + iPos b) = (iPos a + iNeg b) + iNeg (a - b) := by
  have h1 := intAddParts a (-b)
  have ⟨hn1, hn2⟩ := intNegParts b
  change iPos (a + -b) + (iNeg a + iPos b) = (iPos a + iNeg b) + iNeg (a + -b)
  rw [← hn1, ← hn2]
  exact h1

private theorem intMulParts (a b : Int) :
    iPos (a * b) + (iPos a * iNeg b + iNeg a * iPos b) =
    (iPos a * iPos b + iNeg a * iNeg b) + iNeg (a * b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change m * n + (m * 0 + 0 * n) = (m * n + 0 * 0) + 0
      rw [Nat.mul_zero, Nat.zero_mul]
    | negSucc n =>
      change iPos (Int.negOfNat (m * (n + 1))) + (m * (n + 1) + 0 * 0) =
             (m * 0 + 0 * (n + 1)) + iNeg (Int.negOfNat (m * (n + 1)))
      rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      cases m * (n + 1) with
      | zero => rfl
      | succ k => rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      change iPos (Int.negOfNat ((m + 1) * n)) + (0 * 0 + (m + 1) * n) =
             (0 * n + (m + 1) * 0) + iNeg (Int.negOfNat ((m + 1) * n))
      rw [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.zero_add]
      cases (m + 1) * n with
      | zero => rfl
      | succ k => rfl
    | negSucc n =>
      change ((m + 1) * (n + 1)) + (0 * (n + 1) + (m + 1) * 0) =
             (0 * 0 + (m + 1) * (n + 1)) + 0
      rw [Nat.mul_zero, Nat.zero_mul]
      exact (Nat.add_zero _).trans (Nat.zero_add _).symm

private theorem natAddRightComm (a b c : Nat) : (a + b) + c = (a + c) + b :=
  (Nat.add_assoc a b c).trans ((congrArg (a + ·) (Nat.add_comm b c)).trans (Nat.add_assoc a c b).symm)

private theorem natAddFour (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  (Nat.add_assoc a b (c + d)).trans
    ((congrArg (a + ·) ((Nat.add_assoc b c d).symm.trans
      ((congrArg (· + d) (Nat.add_comm b c)).trans (Nat.add_assoc c b d)))).trans
      (Nat.add_assoc a c (b + d)).symm)

private theorem natMulSubOfLe (k : Nat) : ∀ {a b : Nat}, b ≤ a → k * (a - b) = k * a - k * b
  | a, b, hle => by
    have ha : (a - b) + b = a := natSubEqOfLe hle
    have hmul : k * (a - b) + k * b = k * a :=
      (Nat.mul_add k (a - b) b).symm.trans (congrArg (k * ·) ha)
    exact (natAddSubCancel (k * (a - b)) (k * b)).symm.trans (congrArg (· - k * b) hmul)

/-- Difference-pair representation of `Int`: `(p, n)` denotes `p - n`. -/
private abbrev NP := Nat × Nat

private def toNP (a : Int) : NP := (iPos a, iNeg a)
private def pEq (a b : NP) : Prop := a.1 + b.2 = b.1 + a.2
private def pAdd (a b : NP) : NP := (a.1 + b.1, a.2 + b.2)
private def pSub (a b : NP) : NP := (a.1 + b.2, a.2 + b.1)
private def pMul (a b : NP) : NP := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def pPos (a : NP) : Prop := a.2 < a.1

private theorem pEqRefl (a : NP) : pEq a a := rfl
private theorem pEqSymm {a b : NP} (h : pEq a b) : pEq b a := h.symm
private theorem pEqTrans {a b c : NP} (hab : pEq a b) (hbc : pEq b c) : pEq a c := by
  have h1 : (a.1 + c.2) + (b.1 + b.2) = (c.1 + a.2) + (b.1 + b.2) := by
    calc (a.1 + c.2) + (b.1 + b.2)
        = (a.1 + b.1) + (c.2 + b.2) := natAddFour a.1 c.2 b.1 b.2
      _ = (a.1 + b.2) + (c.2 + b.1) := by
            rw [Nat.add_comm c.2 b.2, natAddFour a.1 b.1 b.2 c.2, Nat.add_comm b.1 c.2]
      _ = (b.1 + a.2) + (c.1 + b.2) :=
            congr (congrArg Nat.add hab) ((Nat.add_comm c.2 b.1).trans hbc)
      _ = (c.1 + a.2) + (b.1 + b.2) := by
            rw [natAddFour b.1 a.2 c.1 b.2, Nat.add_comm b.1 c.1,
                natAddFour c.1 b.1 a.2 b.2]
  exact natAddRightCancel h1

private theorem pAddCongr {a a' b b' : NP} (ha : pEq a a') (hb : pEq b b') :
    pEq (pAdd a b) (pAdd a' b') := by
  change (a.1 + b.1) + (a'.2 + b'.2) = (a'.1 + b'.1) + (a.2 + b.2)
  rw [natAddFour a.1 b.1 a'.2 b'.2, natAddFour a'.1 b'.1 a.2 b.2]
  exact congr (congrArg Nat.add ha) hb

private theorem pSubCongr {a a' b b' : NP} (ha : pEq a a') (hb : pEq b b') :
    pEq (pSub a b) (pSub a' b') := by
  change (a.1 + b.2) + (a'.2 + b'.1) = (a'.1 + b'.2) + (a.2 + b.1)
  rw [natAddFour a.1 b.2 a'.2 b'.1, natAddFour a'.1 b'.2 a.2 b.1]
  exact congr (congrArg Nat.add ha) (by
    rw [Nat.add_comm b.2 b'.1, Nat.add_comm b'.2 b.1]
    exact hb.symm)

private theorem pMulCongrLeft {a a' : NP} (b : NP) (ha : pEq a a') :
    pEq (pMul a b) (pMul a' b) := by
  change (a.1 * b.1 + a.2 * b.2) + (a'.1 * b.2 + a'.2 * b.1) =
         (a'.1 * b.1 + a'.2 * b.2) + (a.1 * b.2 + a.2 * b.1)
  have hL : (a.1 * b.1 + a.2 * b.2) + (a'.1 * b.2 + a'.2 * b.1) =
            (a.1 + a'.2) * b.1 + (a'.1 + a.2) * b.2 := by
    rw [natAddFour, Nat.add_comm (a.2 * b.2) (a'.2 * b.1),
        natAddFour, Nat.add_comm (a'.1 * b.2) (a.2 * b.2), ← natAddMul, ← natAddMul,
        Nat.add_comm a.2 a'.1]
  have hR : (a'.1 * b.1 + a'.2 * b.2) + (a.1 * b.2 + a.2 * b.1) =
            (a'.1 + a.2) * b.1 + (a.1 + a'.2) * b.2 := by
    rw [natAddFour, Nat.add_comm (a'.2 * b.2) (a.2 * b.1),
        natAddFour, Nat.add_comm (a.1 * b.2) (a'.2 * b.2), ← natAddMul, ← natAddMul,
        Nat.add_comm a'.2 a.1]
  rw [hL, hR, ha]

private theorem pMulComm (a b : NP) : pMul a b = pMul b a := by
  change (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1) =
         (b.1 * a.1 + b.2 * a.2, b.1 * a.2 + b.2 * a.1)
  rw [Nat.mul_comm a.1 b.1, Nat.mul_comm a.2 b.2, Nat.mul_comm a.1 b.2, Nat.mul_comm a.2 b.1,
      Nat.add_comm (b.2 * a.1) (b.1 * a.2)]

private theorem pMulCongrRight (a : NP) {b b' : NP} (hb : pEq b b') :
    pEq (pMul a b) (pMul a b') := by
  rw [pMulComm a b, pMulComm a b']
  exact pMulCongrLeft a hb

private theorem pEqToNPAdd (a b : Int) : pEq (toNP (a + b)) (pAdd (toNP a) (toNP b)) :=
  intAddParts a b

private theorem pEqToNPSub (a b : Int) : pEq (toNP (a - b)) (pSub (toNP a) (toNP b)) :=
  intSubParts a b

private theorem pEqToNPMul (a b : Int) : pEq (toNP (a * b)) (pMul (toNP a) (toNP b)) :=
  intMulParts a b

private theorem pEqOfIntEq {a b : Int} (h : a = b) : pEq (toNP a) (toNP b) :=
  intPartsOfEq h

private theorem intEqOfPEq {a b : Int} (h : pEq (toNP a) (toNP b)) : a = b :=
  intEqOfParts h

private theorem pEqSubOfAddEq {a b a' b' c d : NP}
    (h1 : pEq (pAdd a c) (pAdd b d)) (h2 : pEq (pAdd a' c) (pAdd b' d)) :
    pEq (pSub a' a) (pSub b' b) := by
  change (a'.1 + a.2) + (b'.2 + b.1) = (b'.1 + b.2) + (a'.2 + a.1)
  have h1' : (a.1 + b.2) + (c.1 + d.2) = (b.1 + a.2) + (d.1 + c.2) := by
    change (a.1 + c.1) + (b.2 + d.2) = (b.1 + d.1) + (a.2 + c.2) at h1
    rw [natAddFour a.1 c.1 b.2 d.2, natAddFour b.1 d.1 a.2 c.2] at h1
    exact h1
  have h2' : (a'.1 + b'.2) + (c.1 + d.2) = (b'.1 + a'.2) + (d.1 + c.2) := by
    change (a'.1 + c.1) + (b'.2 + d.2) = (b'.1 + d.1) + (a'.2 + c.2) at h2
    rw [natAddFour a'.1 c.1 b'.2 d.2, natAddFour b'.1 d.1 a'.2 c.2] at h2
    exact h2
  have hCross :
      ((a'.1 + b'.2) + (b.1 + a.2)) + ((c.1 + d.2) + (d.1 + c.2)) =
      ((b'.1 + a'.2) + (a.1 + b.2)) + ((c.1 + d.2) + (d.1 + c.2)) := by
    calc ((a'.1 + b'.2) + (b.1 + a.2)) + ((c.1 + d.2) + (d.1 + c.2))
        = ((a'.1 + b'.2) + (c.1 + d.2)) + ((b.1 + a.2) + (d.1 + c.2)) := natAddFour _ _ _ _
      _ = ((b'.1 + a'.2) + (d.1 + c.2)) + ((a.1 + b.2) + (c.1 + d.2)) := by rw [h2', ← h1']
      _ = ((b'.1 + a'.2) + (a.1 + b.2)) + ((c.1 + d.2) + (d.1 + c.2)) := by
          rw [natAddFour, Nat.add_comm (d.1 + c.2) (c.1 + d.2)]
  have hRes := natAddRightCancel hCross
  rw [natAddFour a'.1 a.2 b'.2 b.1, natAddFour b'.1 b.2 a'.2 a.1,
      Nat.add_comm a.2 b.1, Nat.add_comm b.2 a.1]
  exact hRes

private theorem pEqMulSub (k a b : NP) : pEq (pMul k (pSub a b)) (pSub (pMul k a) (pMul k b)) := by
  change (k.1 * (a.1 + b.2) + k.2 * (a.2 + b.1)) +
         ((k.1 * a.2 + k.2 * a.1) + (k.1 * b.1 + k.2 * b.2)) =
         ((k.1 * a.1 + k.2 * a.2) + (k.1 * b.2 + k.2 * b.1)) +
         (k.1 * (a.2 + b.1) + k.2 * (a.1 + b.2))
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have L : (k.1 * a.1 + k.1 * b.2) + (k.2 * a.2 + k.2 * b.1) =
           (k.1 * a.1 + k.2 * a.2) + (k.1 * b.2 + k.2 * b.1) := natAddFour _ _ _ _
  have R : (k.1 * a.2 + k.2 * a.1) + (k.1 * b.1 + k.2 * b.2) =
           (k.1 * a.2 + k.1 * b.1) + (k.2 * a.1 + k.2 * b.2) := natAddFour _ _ _ _
  exact congr (congrArg Nat.add L) R

private theorem pEqAddSubAddRight (a b c : NP) :
    pEq (pSub (pAdd a c) (pAdd b c)) (pSub a b) := by
  change ((a.1 + c.1) + (b.2 + c.2)) + (a.2 + b.1) =
         (a.1 + b.2) + ((a.2 + c.2) + (b.1 + c.1))
  rw [natAddFour a.1 c.1 b.2 c.2, natAddFour a.2 c.2 b.1 c.1,
      Nat.add_assoc (a.1 + b.2) (c.1 + c.2) (a.2 + b.1),
      Nat.add_comm (c.1 + c.2) (a.2 + b.1),
      Nat.add_comm c.1 c.2]

private theorem pEqMulCancelRight {a b d : NP} (hd : d.1 ≠ d.2)
    (h : pEq (pMul a d) (pMul b d)) : pEq a b := by
  have hScaled : (a.1 + b.2) * d.1 + (b.1 + a.2) * d.2 =
                 (b.1 + a.2) * d.1 + (a.1 + b.2) * d.2 := by
    change (a.1 * d.1 + a.2 * d.2) + (b.1 * d.2 + b.2 * d.1) =
           (b.1 * d.1 + b.2 * d.2) + (a.1 * d.2 + a.2 * d.1) at h
    rw [natAddFour (a.1 * d.1) (a.2 * d.2) (b.1 * d.2) (b.2 * d.1),
        natAddFour (b.1 * d.1) (b.2 * d.2) (a.1 * d.2) (a.2 * d.1)] at h
    rw [Nat.add_comm (a.2 * d.2) (b.2 * d.1),
        Nat.add_comm (b.2 * d.2) (a.2 * d.1)] at h
    rw [natAddFour (a.1 * d.1) (b.1 * d.2) (b.2 * d.1) (a.2 * d.2),
        natAddFour (b.1 * d.1) (a.1 * d.2) (a.2 * d.1) (b.2 * d.2)] at h
    rw [← natAddMul, ← natAddMul, ← natAddMul, ← natAddMul] at h
    exact h
  have cancel (x y m n : Nat) (hLt : n < m) (hE : x * m + y * n = y * m + x * n) : x = y := by
    let k := m - n
    have hkPos : 0 < k := natSubPosOfLt hLt
    have hm : k + n = m := natSubEqOfLe (Nat.le_of_lt hLt)
    rw [← hm, Nat.mul_add, Nat.mul_add,
        natAddRightComm (x * k) (x * n) (y * n),
        natAddRightComm (y * k) (y * n) (x * n),
        Nat.add_assoc (x * k) (y * n) (x * n),
        Nat.add_assoc (y * k) (x * n) (y * n),
        Nat.add_comm (y * n) (x * n)] at hE
    exact Nat.eq_of_mul_eq_mul_right hkPos (natAddRightCancel hE)
  match Nat.lt_or_gt_of_ne hd with
  | .inl hLt => exact (cancel (a.1 + b.2) (b.1 + a.2) d.2 d.1 hLt (by
      rw [Nat.add_comm ((a.1 + b.2) * d.1), Nat.add_comm ((b.1 + a.2) * d.1)] at hScaled
      exact hScaled.symm))
  | .inr hGt => exact cancel (a.1 + b.2) (b.1 + a.2) d.1 d.2 hGt hScaled

private theorem pEqMulCancelLeft {d a b : NP} (hd : d.1 ≠ d.2)
    (h : pEq (pMul d a) (pMul d b)) : pEq a b := by
  rw [pMulComm d a, pMulComm d b] at h
  exact pEqMulCancelRight hd h

private theorem intPosOfSucc (m : Nat) : (0 : Int) < Int.ofNat (m + 1) := by
  change Int.NonNeg (Int.subNatNat (m + 1) 1)
  have hSub : Int.subNatNat (m + 1) 1 = Int.ofNat m := by
    unfold Int.subNatNat
    rw [show 1 - (m + 1) = 0 by rw [Nat.succ_sub_succ, Nat.zero_sub]]
    change Int.ofNat ((m + 1) - 1) = Int.ofNat m
    rw [Nat.succ_sub_succ, Nat.sub_zero]
  rw [hSub]
  exact Int.NonNeg.mk m

private theorem intPosIffPPos {a : Int} : (0 : Int) < a ↔ pPos (toNP a) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      refine ⟨fun h => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
      change Int.NonNeg ((0 : Int) - (0 + 1)) at h
      cases h
    | succ m =>
      exact ⟨fun _ => Nat.zero_lt_succ m, fun _ => intPosOfSucc m⟩
  | negSucc m =>
    refine ⟨fun h => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
    change Int.NonNeg (Int.negSucc m - (0 + 1)) at h
    cases h

private theorem pPosSqMulIff {k d v : NP} (hk : k.1 ≠ k.2) (hd : d.1 ≠ d.2) :
    pPos v ↔ pPos (pMul (pMul (pMul k d) (pMul k d)) v) := by
  let kd := pMul k d
  have hkd : kd.1 ≠ kd.2 := by
    intro hEq
    have hZ : pEq (pMul k d) (0, 0) := by
      change kd.1 + 0 = 0 + kd.2
      rw [Nat.add_zero, Nat.zero_add]
      exact hEq
    have hK0 : pEq k (0, 0) := pEqMulCancelRight hd (by
      have h0 : pMul (0, 0) d = (0, 0) := by
        change (0 * d.1 + 0 * d.2, 0 * d.2 + 0 * d.1) = (0, 0)
        rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
      rw [h0]; exact hZ)
    change k.1 + 0 = 0 + k.2 at hK0
    rw [Nat.add_zero, Nat.zero_add] at hK0
    exact hk hK0
  have hSqPos : pPos (pMul kd kd) := by
    change kd.1 * kd.2 + kd.2 * kd.1 < kd.1 * kd.1 + kd.2 * kd.2
    have hSqLt (x y : Nat) (hLt : y < x) : x * y + y * x < x * x + y * y := by
      let δ := x - y
      have hx : δ + y = x := natSubEqOfLe (Nat.le_of_lt hLt)
      have hδPos : 0 < δ := natSubPosOfLt hLt
      have hδSq : 0 < δ * δ := Nat.mul_pos hδPos hδPos
      have hExpand : x * x + y * y = (x * y + y * x) + δ * δ := by
        rw [← hx, natAddMul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y δ]
        rw [Nat.add_assoc (δ * δ + δ * y) (δ * y + y * y) (y * y)]
        have hMid : δ * y + (δ * y + y * y + y * y) = (δ * y + y * y) + (δ * y + y * y) := by
          rw [Nat.add_assoc (δ * y) (y * y) (y * y),
              natAddFour (δ * y) (y * y) (δ * y) (y * y)]
          exact (Nat.add_assoc (δ * y) (δ * y) (y * y + y * y)).symm
        rw [Nat.add_assoc (δ * δ), hMid, Nat.add_comm (δ * δ)]
        rw [natAddMul δ y y]
      rw [hExpand]
      exact Nat.lt_add_of_pos_right hδSq
    match Nat.lt_or_gt_of_ne hkd with
    | .inl hLt =>
      rw [Nat.add_comm (kd.1 * kd.1), Nat.add_comm (kd.1 * kd.2)]
      exact hSqLt kd.2 kd.1 hLt
    | .inr hGt => exact hSqLt kd.1 kd.2 hGt
  let s := pMul kd kd
  have hS : s.2 < s.1 := hSqPos
  let δ := s.1 - s.2
  have hsEq : δ + s.2 = s.1 := natSubEqOfLe (Nat.le_of_lt hS)
  have hδPos : 0 < δ := natSubPosOfLt hS
  have hDiff : s.1 * v.2 + s.2 * v.1 + δ * v.1 = s.1 * v.1 + s.2 * v.2 + δ * v.2 := by
    rw [← hsEq, natAddMul, natAddMul]
    calc (δ * v.2 + s.2 * v.2 + s.2 * v.1) + δ * v.1
        = (δ * v.2 + s.2 * v.2) + (δ * v.1 + s.2 * v.1) := by
            rw [Nat.add_assoc, Nat.add_comm (s.2 * v.1) (δ * v.1)]
      _ = (δ * v.2 + δ * v.1) + (s.2 * v.2 + s.2 * v.1) := natAddFour _ _ _ _
      _ = (δ * v.1 + δ * v.2) + (s.2 * v.1 + s.2 * v.2) := by
            rw [Nat.add_comm (δ * v.2), Nat.add_comm (s.2 * v.2)]
      _ = (δ * v.1 + s.2 * v.1) + (δ * v.2 + s.2 * v.2) := natAddFour _ _ _ _
      _ = (δ * v.1 + s.2 * v.1 + s.2 * v.2) + δ * v.2 := by
            rw [Nat.add_comm (δ * v.2) (s.2 * v.2), ← Nat.add_assoc]
  change v.2 < v.1 ↔ s.1 * v.2 + s.2 * v.1 < s.1 * v.1 + s.2 * v.2
  constructor
  · intro hV
    have hLt : δ * v.2 < δ * v.1 := Nat.mul_lt_mul_of_pos_left hV hδPos
    have hSum : (s.1 * v.2 + s.2 * v.1) + δ * v.2 < (s.1 * v.1 + s.2 * v.2) + δ * v.2 := by
      rw [← hDiff]
      exact Nat.add_lt_add_left hLt _
    exact Nat.lt_of_add_lt_add_right hSum
  · intro hP
    match Nat.lt_trichotomy v.2 v.1 with
    | .inl hLt => exact hLt
    | .inr (.inl hEq) =>
      rw [hEq] at hP
      exact absurd hP (Nat.lt_irrefl _)
    | .inr (.inr hGt) =>
      have hLt : δ * v.1 < δ * v.2 := Nat.mul_lt_mul_of_pos_left hGt hδPos
      have hSum : (s.1 * v.1 + s.2 * v.2) + δ * v.1 < (s.1 * v.2 + s.2 * v.1) + δ * v.1 := by
        rw [hDiff]
        exact Nat.add_lt_add_left hLt _
      exact absurd (Nat.lt_trans hP (Nat.lt_of_add_lt_add_right hSum)) (Nat.lt_irrefl _)

private theorem pPosCongr {a b : NP} (h : pEq a b) : pPos a ↔ pPos b := by
  change a.2 < a.1 ↔ b.2 < b.1
  constructor
  · intro ha
    have h1 : a.2 + (b.1 + b.2) < a.1 + (b.1 + b.2) := Nat.add_lt_add_right ha _
    have hL : a.2 + (b.1 + b.2) = b.2 + (a.1 + b.2) := by
      rw [Nat.add_comm b.1 b.2, ← Nat.add_assoc a.2 b.2 b.1, Nat.add_comm a.2 b.2,
          Nat.add_assoc b.2 a.2 b.1, Nat.add_comm a.2 b.1, ← h]
    have hR : a.1 + (b.1 + b.2) = b.1 + (a.1 + b.2) :=
      (Nat.add_assoc a.1 b.1 b.2).symm.trans
        ((congrArg (· + b.2) (Nat.add_comm a.1 b.1)).trans (Nat.add_assoc b.1 a.1 b.2))
    rw [hL, hR] at h1
    exact Nat.lt_of_add_lt_add_right h1
  · intro hb
    have h1 : b.2 + (a.1 + a.2) < b.1 + (a.1 + a.2) := Nat.add_lt_add_right hb _
    have hL : b.2 + (a.1 + a.2) = a.2 + (b.1 + a.2) := by
      rw [Nat.add_comm a.1 a.2, ← Nat.add_assoc b.2 a.2 a.1, Nat.add_comm b.2 a.2,
          Nat.add_assoc a.2 b.2 a.1, Nat.add_comm b.2 a.1, h]
    have hR : b.1 + (a.1 + a.2) = a.1 + (b.1 + a.2) :=
      (Nat.add_assoc b.1 a.1 a.2).symm.trans
        ((congrArg (· + a.2) (Nat.add_comm b.1 a.1)).trans (Nat.add_assoc a.1 b.1 a.2))
    rw [hL, hR] at h1
    exact Nat.lt_of_add_lt_add_right h1
/-! ## Part 1: Co-Shift Gauge Blindness Wall (`验 ⊭`) -/

/-- Pointwise agreement across every channel readout (avoids `funext`). -/
def SameJointObs {X : Type u} {I : Type v} {O : I → Type w}
    (read : (i : I) → X → O i) (x y : X) : Prop :=
  ∀ i, read i x = read i y

theorem sameJointObsRefl {X : Type u} {I : Type v} {O : I → Type w}
    (read : (i : I) → X → O i) (x : X) : SameJointObs read x x :=
  fun _ => rfl

theorem sameJointObsSymm {X : Type u} {I : Type v} {O : I → Type w}
    {read : (i : I) → X → O i} {x y : X} (h : SameJointObs read x y) :
    SameJointObs read y x :=
  fun i => (h i).symm

theorem sameJointObsTrans {X : Type u} {I : Type v} {O : I → Type w}
    {read : (i : I) → X → O i} {x y z : X}
    (hxy : SameJointObs read x y) (hyz : SameJointObs read y z) :
    SameJointObs read x z :=
  fun i => (hxy i).trans (hyz i)

/-- A finite-history adaptive protocol over channels `I` returning `R`.
Captures sequential interrogation (next channel chosen from all past answers),
repeated measurement of the same channel, and arbitrary multi-agent voting
or aggregation over collected raw readouts. -/
inductive Protocol (I : Type v) (O : I → Type w) (R : Type z) where
  | decide (verdict : R)
  | query (i : I) (next : O i → Protocol I O R)

/-- Execute a protocol against static raw channel readouts of state `x`. -/
def Protocol.run {X : Type u} {I : Type v} {O : I → Type w} {R : Type z}
    (read : (i : I) → X → O i) : Protocol I O R → X → R
  | .decide v, _ => v
  | .query i next, x => (next (read i x)).run read x

/-- Any adaptive protocol produces identical output on states agreeing on every channel. -/
theorem protocolRunEqOfSameJointObs {X : Type u} {I : Type v} {O : I → Type w} {R : Type z}
    {read : (i : I) → X → O i} {x y : X} (hSame : SameJointObs read x y)
    (p : Protocol I O R) :
    p.run read x = p.run read y := by
  induction p with
  | decide _ => rfl
  | query i next ih =>
    change (next (read i x)).run read x = (next (read i y)).run read y
    rw [hSame i]
    exact ih (read i y)

/-- **Co-shift gauge blindness (`验 ⊭`, closed-certificate and finite-log forms).**
Whenever a joint transformation `act g` preserves every channel readout at `x` while flipping
target `P`, no `SameJointObs`-closed certificate is both complete and sound, and any trajectory
prefix reading only pointwise channel agreement splits and blinds every sound alarm. -/
theorem coShiftGaugeBlindness {X : Type u} {I : Type v} {O : I → Type w} {G : Type x}
    (read : (i : I) → X → O i) (act : G → X → X)
    (P : X → Prop) {g : G} {x : X}
    (hPreserves : ∀ i, read i (act g x) = read i x)
    (hYes : P x) (hNo : ¬ P (act g x)) :
    SameJointObs read x (act g x) ∧
    (∀ cert : X → Prop, Closed (SameJointObs read) cert →
      ((∀ y, cert y → P y) → ¬ cert x) ∧
      ((∀ y, P y → cert y) → cert (act g x)) ∧
      ¬ ((∀ y, P y → cert y) ∧ (∀ y, cert y → P y))) :=
  have hAgree : SameJointObs read x (act g x) := fun i => (hPreserves i).symm
  ⟨hAgree, fun cert hClosed =>
    agreeRefutesClosedCert hAgree hYes hNo cert hClosed⟩

/-- **Finite-log co-shift blindness (`FiniteLog.splitPassesBad`).**
Over trajectories `Nat → X`, if a prefix summary `prefixOf` factors through pointwise channel
agreement up to horizon `T`, and a co-shift `act g` yields an admitted failing trajectory `u'`
matching `u` on every channel at every time `t ≤ T`, then every sound alarm on `prefixOf T`
misses some admitted failing trajectory (in particular `u'`), and no exact prefix decoder exists. -/
theorem coShiftFiniteLogBlind {X : Type u} {I : Type v} {O : I → Type w} {Q : Type x}
    (read : (i : I) → X → O i) (prefixOf : Nat → (Nat → X) → Q)
    (D Safe : (Nat → X) → Prop) {T : Nat}
    (hPrefix : ∀ u v, (∀ t, t ≤ T → SameJointObs read (u t) (v t)) →
      prefixOf T u = prefixOf T v)
    {u v : Nat → X} (hu : D u) (hv : D v)
    (hSafe : Safe u) (hBad : ¬ Safe v)
    (hCoShift : ∀ t, t ≤ T → ∀ i, read i (v t) = read i (u t)) :
    PrefixSplit prefixOf D Safe T ∧
    (∀ alarm : Q → Bool, SoundAlarm prefixOf D Safe T alarm →
      alarm (prefixOf T v) = false ∧
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false) ∧
    ¬ ExactPrefixCert prefixOf D Safe T :=
  have hEq : prefixOf T u = prefixOf T v :=
    hPrefix u v (fun t ht i => (hCoShift t ht i).symm)
  have hSplit : PrefixSplit prefixOf D Safe T := ⟨u, v, hu, hv, hEq, hSafe, hBad⟩
  ⟨hSplit,
   fun alarm hSound =>
     ⟨soundAlarmPassesMate hu hSafe hEq alarm hSound,
      splitPassesBad hSplit alarm hSound⟩,
   splitRefutesExactCert hSplit⟩

/-- **Adaptive protocol / voting blindness under co-shift.**
If `act g` preserves every channel readout at `x` while flipping `P`, then NO finite-history
adaptive protocol, repeated measurement, or multi-agent voting rule over raw readouts can
distinguish `x` from `act g x`. -/
theorem coShiftAdaptiveProtocolBlind {X : Type u} {I : Type v} {O : I → Type w} {G : Type x}
    (read : (i : I) → X → O i) (act : G → X → X)
    (P : X → Prop) {g : G} {x : X}
    (hPreserves : ∀ i, read i (act g x) = read i x)
    (hYes : P x) (hNo : ¬ P (act g x))
    (p : Protocol I O Bool) :
    p.run read x = p.run read (act g x) ∧
    ¬ (∀ y, p.run read y = true ↔ P y) ∧
    ((∀ y, P y → p.run read y = false) → p.run read (act g x) = false) :=
  have hEq : p.run read x = p.run read (act g x) :=
    protocolRunEqOfSameJointObs (fun i => (hPreserves i).symm) p
  ⟨hEq,
   fun hExact => hNo ((hExact (act g x)).mp (hEq.symm.trans ((hExact x).mpr hYes))),
   fun hSound => hEq.symm.trans (hSound x hYes)⟩

/-- Constructive algebraic witness for Part 1: two difference channels `(a - b)` and `(b - a)`
are invariant under joint translation `(a, b) ↦ (a + g, b + g)`, which flips `P (a, b) := (a = 0)`. -/
theorem coShiftTranslationWitness :
    let read : Bool → Int × Int → Int := fun i s => if i then s.2 - s.1 else s.1 - s.2
    let act : Int → Int × Int → Int × Int := fun g s => (s.1 + g, s.2 + g)
    let P : Int × Int → Prop := fun s => s.1 = 0
    (∀ i, read i (act 1 (0, 0)) = read i (0, 0)) ∧
    P (0, 0) ∧
    ¬ P (act 1 (0, 0)) ∧
    (∀ p : Protocol Bool (fun _ => Int) Bool,
      p.run read (0, 0) = p.run read (act 1 (0, 0)) ∧
      ¬ (∀ y, p.run read y = true ↔ P y)) :=
  let read : Bool → Int × Int → Int := fun i s => if i then s.2 - s.1 else s.1 - s.2
  let act : Int → Int × Int → Int × Int := fun g s => (s.1 + g, s.2 + g)
  let P : Int × Int → Prop := fun s => s.1 = 0
  have hPres : ∀ i, read i (act 1 (0, 0)) = read i (0, 0) := by
    intro i; cases i <;> rfl
  have hNo : ¬ P (act 1 (0, 0)) := fun h => intOneNeZero h
  ⟨hPres, rfl, hNo, fun p =>
    have hBlind := coShiftAdaptiveProtocolBlind read act P hPres rfl hNo p
    ⟨hBlind.1, hBlind.2.1⟩⟩

/-! ## Part 2: Exact Necessary & Sufficient Condition for Anchor-Free Calibration -/

/-- A multi-channel system where every channel `i : I` may suffer its own admissible drift
`d ∈ admissible i`, with NO designated trusted anchor channel. -/
structure DriftChannelSystem (X : Type u) (I : Type v) (O : I → Type w) (D : I → Type x) where
  read : (i : I) → X → O i
  applyDrift : (i : I) → D i → O i → O i
  admissible : (i : I) → D i → Prop

/-- A world state paired with an unknown per-channel drift realization. -/
abbrev DriftObs (X : Type u) (I : Type v) (D : I → Type x) :=
  X × ((i : I) → D i)

/-- Drifted readout observed on channel `i` under configuration `cfg`. -/
def driftedRead {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (cfg : DriftObs X I D) (i : I) : O i :=
  sys.applyDrift i (cfg.2 i) (sys.read i cfg.1)

/-- Configuration admissibility: the state satisfies `Inv` and every channel drift is admissible. -/
def AdmittedCfg {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv : X → Prop) (cfg : DriftObs X I D) : Prop :=
  Inv cfg.1 ∧ ∀ i, sys.admissible i (cfg.2 i)

/-- Two configurations produce identical drifted readouts on every channel. -/
def CfgAgree {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (c₁ c₂ : DriftObs X I D) : Prop :=
  ∀ i, driftedRead sys c₁ i = driftedRead sys c₂ i

theorem cfgAgreeRefl {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (c : DriftObs X I D) : CfgAgree sys c c :=
  fun _ => rfl

theorem cfgAgreeSymm {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    {sys : DriftChannelSystem X I O D} {c₁ c₂ : DriftObs X I D} (h : CfgAgree sys c₁ c₂) :
    CfgAgree sys c₂ c₁ :=
  fun i => (h i).symm

theorem cfgAgreeTrans {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    {sys : DriftChannelSystem X I O D} {c₁ c₂ c₃ : DriftObs X I D}
    (h₁₂ : CfgAgree sys c₁ c₂) (h₂₃ : CfgAgree sys c₂ c₃) :
    CfgAgree sys c₁ c₃ :=
  fun i => (h₁₂ i).trans (h₂₃ i)

/-- An undetectable drift split for target `P`: two admitted configurations satisfying `Inv`
whose per-channel drifts align every channel readout while flipping `P`. -/
def DriftSplit {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop) : Prop :=
  ∃ c₁ c₂, AdmittedCfg sys Inv c₁ ∧ AdmittedCfg sys Inv c₂ ∧
    CfgAgree sys c₁ c₂ ∧ P c₁.1 ∧ ¬ P c₂.1

/-- Existence of an exact anchor-free certificate reading only the drifted joint readout
(represented constructively as `Closed (CfgAgree sys)` to avoid `funext`). -/
def ExactAnchorFreeCert {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop) : Prop :=
  ∃ cert : DriftObs X I D → Prop,
    Closed (CfgAgree sys) cert ∧
    ∀ cfg, AdmittedCfg sys Inv cfg → (P cfg.1 ↔ cert cfg)

/-- Canonical dumb cross-channel consistency filter (simultaneous readout closure of `P`). -/
def staticJointFilter {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop) (cfg : DriftObs X I D) : Prop :=
  ∃ c₀, AdmittedCfg sys Inv c₀ ∧ CfgAgree sys c₀ cfg ∧ P c₀.1

theorem staticJointFilterClosed {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop) :
    Closed (CfgAgree sys) (staticJointFilter sys Inv P) :=
  fun _ ⟨c₀, hAdm, hEq₀, hP₀⟩ _ hEq =>
    ⟨c₀, hAdm, cfgAgreeTrans hEq₀ hEq, hP₀⟩

/-- Choice-free fiber characterization of exact anchor-free calibration (no stability premise). -/
theorem anchorFreeFiberIff {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop) :
    ExactAnchorFreeCert sys Inv P ↔
      ∀ c₁ c₂, AdmittedCfg sys Inv c₁ → AdmittedCfg sys Inv c₂ →
        CfgAgree sys c₁ c₂ → (P c₁.1 ↔ P c₂.1) :=
  ⟨fun ⟨_, hClosed, hExact⟩ c₁ c₂ h₁ h₂ hEq =>
     ⟨fun hP₁ => (hExact c₂ h₂).mpr (hClosed c₁ ((hExact c₁ h₁).mp hP₁) c₂ hEq),
      fun hP₂ => (hExact c₁ h₁).mpr (hClosed c₂ ((hExact c₂ h₂).mp hP₂) c₁ (cfgAgreeSymm hEq))⟩,
   fun hFib =>
     ⟨staticJointFilter sys Inv P,
      staticJointFilterClosed sys Inv P,
      fun cfg hAdm =>
        ⟨fun hP => ⟨cfg, hAdm, cfgAgreeRefl sys cfg, hP⟩,
         fun ⟨c₀, hAdm₀, hEq, hP₀⟩ => (hFib c₀ cfg hAdm₀ hAdm hEq).mp hP₀⟩⟩⟩

/-- **Exact necessary & sufficient condition for anchor-free cross-channel calibration.**
When `P` is double-negation stable on `Inv`, cross-channel consistency uniquely identifies `P`
without any trusted third-party oracle **if and only if** no admitted pair `(c₁, c₂)` satisfying
`Inv c₁.1 ∧ Inv c₂.1 ∧ P c₁.1 ∧ ¬ P c₂.1` can be aligned across every channel by admissible
per-channel drifts. -/
theorem anchorFreeCalibrationIff {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop)
    (hStable : ∀ x, Inv x → ¬ ¬ P x → P x) :
    ExactAnchorFreeCert sys Inv P ↔ ¬ DriftSplit sys Inv P :=
  (anchorFreeFiberIff sys Inv P).trans
    ⟨fun hFib ⟨c₁, c₂, h₁, h₂, hEq, hP₁, hNo₂⟩ =>
       hNo₂ ((hFib c₁ c₂ h₁ h₂ hEq).mp hP₁),
     fun hNoSplit c₁ c₂ h₁ h₂ hEq =>
       ⟨fun hP₁ => hStable c₂.1 h₂.1 fun hNo₂ => hNoSplit ⟨c₁, c₂, h₁, h₂, hEq, hP₁, hNo₂⟩,
        fun hP₂ => hStable c₁.1 h₁.1 fun hNo₁ =>
          hNoSplit ⟨c₂, c₁, h₂, h₁, cfgAgreeSymm hEq, hP₂, hNo₁⟩⟩⟩

/-- Bridge to `FiniteLog.exactRange`: when an explicit finite/tuple observation `obs` represents
`CfgAgree sys` faithfully (`obs c₁ = obs c₂ ↔ CfgAgree sys c₁ c₂`), decoder existence reduces
directly to `FiniteLog.exactRange` at horizon `0`. -/
theorem anchorFreeCalibrationViaObsIff {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    {Q : Type z} (sys : DriftChannelSystem X I O D) (Inv P : X → Prop)
    (obs : DriftObs X I D → Q)
    (hObs : ∀ c₁ c₂, obs c₁ = obs c₂ ↔ CfgAgree sys c₁ c₂)
    (hStable : ∀ x, Inv x → ¬ ¬ P x → P x) :
    (∃ dec : Q → Prop, ∀ cfg, AdmittedCfg sys Inv cfg → (P cfg.1 ↔ dec (obs cfg))) ↔
      ¬ DriftSplit sys Inv P :=
  have hRange := exactRange (prefixOf := fun _ cfg => obs cfg)
    (D := AdmittedCfg sys Inv) (Safe := fun cfg => P cfg.1) (T := 0)
    (fun cfg hAdm hnn => hStable cfg.1 hAdm.1 hnn)
  hRange.trans
    ⟨fun hNo ⟨c₁, c₂, h₁, h₂, hEq, hP₁, hNo₂⟩ =>
       hNo ⟨c₁, c₂, h₁, h₂, (hObs c₁ c₂).mpr hEq, hP₁, hNo₂⟩,
     fun hNo ⟨c₁, c₂, h₁, h₂, hEq, hP₁, hNo₂⟩ =>
       hNo ⟨c₁, c₂, h₁, h₂, (hObs c₁ c₂).mp hEq, hP₁, hNo₂⟩⟩

/-! ### Sharp Two-Sided Non-Vacuous Algebraic Witnesses -/

/-- Two-channel asymmetric drift system over pairs `Int × Int`:
- Channel `false` (A): **arbitrary additive offset** `c ∈ Int` (zero-origin blind).
- Channel `true` (B): **arbitrary nonzero multiplicative scale/sign** `k ∈ Int, k ≠ 0`
  (scale and polarity blind).
Neither channel is trusted alone; no external anchor exists. -/
def asymmetricSys : DriftChannelSystem (Int × Int) Bool (fun _ => Int × Int) (fun _ => Int) where
  read _ s := s
  applyDrift i d o :=
    match i with
    | false => (o.1 + d, o.2 + d)
    | true => (d * o.1, d * o.2)
  admissible i d :=
    match i with
    | false => True
    | true => d ≠ 0

/-- Single-channel restriction of `asymmetricSys` to prove each channel is blind alone. -/
def singleChannelSys (i₀ : Bool) :
    DriftChannelSystem (Int × Int) Unit (fun _ => Int × Int) (fun _ => Int) where
  read _ s := asymmetricSys.read i₀ s
  applyDrift _ d o := asymmetricSys.applyDrift i₀ d o
  admissible _ d := asymmetricSys.admissible i₀ d

/-- Conserved non-degeneracy invariant: both channels measure the same distinct pair `s.1 ≠ s.2`. -/
def NonDegenerate (s : Int × Int) : Prop := s.1 ≠ s.2

/-- Target predicate: polarity of the first coordinate (`0 < s.1`). -/
def FirstPositive (s : Int × Int) : Prop := 0 < s.1

/-- **Sharp positive witness (`asymmetricDriftRecoversWitness`).**
1. Channel A alone (additive offset drift) admits a `DriftSplit` flipping `FirstPositive`.
2. Channel B alone (nonzero scale/sign drift) admits a `DriftSplit` flipping `FirstPositive`.
3. Yet jointly under `NonDegenerate`, NO `DriftSplit` exists, AND cross-channel consistency
   uniquely recovers `FirstPositive` (in fact the entire state `s`) without any external oracle!
   Note: `NonDegenerate` is essential — `(1, 1)` and `(-1, -1)` split both channels simultaneously. -/
theorem asymmetricDriftRecoversWitness :
    DriftSplit (singleChannelSys false) NonDegenerate FirstPositive ∧
    DriftSplit (singleChannelSys true) NonDegenerate FirstPositive ∧
    ¬ DriftSplit asymmetricSys NonDegenerate FirstPositive ∧
    ExactAnchorFreeCert asymmetricSys NonDegenerate FirstPositive ∧
    (∃ dec : (Int × Int) × (Int × Int) → Prop,
      ∀ cfg, AdmittedCfg asymmetricSys NonDegenerate cfg →
        (FirstPositive cfg.1 ↔ dec (driftedRead asymmetricSys cfg false,
                                    driftedRead asymmetricSys cfg true))) ∧
    DriftSplit asymmetricSys (fun _ => True) FirstPositive := by
  have h1ne2 : (1 : Int) ≠ 2 := fun h => Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h))
  have hm1ne0 : (-1 : Int) ≠ 0 := intNegOneNeZero
  have hm1nem2 : (-1 : Int) ≠ -2 := fun h => Nat.noConfusion (Int.negSucc.inj h)
  have hPos1 : FirstPositive (1, 2) := Int.zero_lt_one
  have hNotPosM1 : ¬ FirstPositive (-1, 0) := by
    intro h
    change Int.NonNeg ((-1 : Int) - (0 + 1)) at h
    cases h
  have hNotPosM1' : ¬ FirstPositive (-1, -2) := hNotPosM1
  have hNotPosM1'' : ¬ FirstPositive (-1, -1) := hNotPosM1
  -- (1) Channel A alone is blind to FirstPositive: (1,2)+0 = (-1,0)+2 = (1,2)
  have hBlindA : DriftSplit (singleChannelSys false) NonDegenerate FirstPositive :=
    ⟨((1, 2), fun _ => 0), ((-1, 0), fun _ => 2),
     ⟨h1ne2, fun _ => trivial⟩, ⟨hm1ne0, fun _ => trivial⟩,
     fun _ => rfl, hPos1, hNotPosM1⟩
  -- (2) Channel B alone is blind to FirstPositive: 1*(1,2) = (-1)*(-1,-2) = (1,2)
  have hBlindB : DriftSplit (singleChannelSys true) NonDegenerate FirstPositive :=
    ⟨((1, 2), fun _ => 1), ((-1, -2), fun _ => -1),
     ⟨h1ne2, fun _ => intOneNeZero⟩, ⟨hm1nem2, fun _ => hm1ne0⟩,
     fun _ => rfl, hPos1, hNotPosM1'⟩
  -- (3) Jointly under NonDegenerate, no DriftSplit exists (pure zero-axiom NP algebra)
  have hNoSplit : ¬ DriftSplit asymmetricSys NonDegenerate FirstPositive := by
    rintro ⟨⟨⟨v₀, v₁⟩, d₁⟩, ⟨⟨w₀, w₁⟩, d₂⟩, ⟨hInv₁, hAdm₁⟩, ⟨_, hAdm₂⟩, hAgree, hP₁, hNoP₂⟩
    have hA : (v₀ + d₁ false, v₁ + d₁ false) = (w₀ + d₂ false, w₁ + d₂ false) := hAgree false
    have hB : (d₁ true * v₀, d₁ true * v₁) = (d₂ true * w₀, d₂ true * w₁) := hAgree true
    have hA0 : pEq (pAdd (toNP v₀) (toNP (d₁ false))) (pAdd (toNP w₀) (toNP (d₂ false))) :=
      pEqTrans (pEqSymm (pEqToNPAdd v₀ (d₁ false)))
        (pEqTrans (pEqOfIntEq (congrArg Prod.fst hA)) (pEqToNPAdd w₀ (d₂ false)))
    have hA1 : pEq (pAdd (toNP v₁) (toNP (d₁ false))) (pAdd (toNP w₁) (toNP (d₂ false))) :=
      pEqTrans (pEqSymm (pEqToNPAdd v₁ (d₁ false)))
        (pEqTrans (pEqOfIntEq (congrArg Prod.snd hA)) (pEqToNPAdd w₁ (d₂ false)))
    have hB0 : pEq (pMul (toNP (d₁ true)) (toNP v₀)) (pMul (toNP (d₂ true)) (toNP w₀)) :=
      pEqTrans (pEqSymm (pEqToNPMul (d₁ true) v₀))
        (pEqTrans (pEqOfIntEq (congrArg Prod.fst hB)) (pEqToNPMul (d₂ true) w₀))
    have hB1 : pEq (pMul (toNP (d₁ true)) (toNP v₁)) (pMul (toNP (d₂ true)) (toNP w₁)) :=
      pEqTrans (pEqSymm (pEqToNPMul (d₁ true) v₁))
        (pEqTrans (pEqOfIntEq (congrArg Prod.snd hB)) (pEqToNPMul (d₂ true) w₁))
    have hDiff : pEq (pSub (toNP v₁) (toNP v₀)) (pSub (toNP w₁) (toNP w₀)) :=
      pEqSubOfAddEq hA0 hA1
    have hDne : (pSub (toNP v₁) (toNP v₀)).1 ≠ (pSub (toNP v₁) (toNP v₀)).2 := by
      intro hEq
      apply hInv₁
      apply intEqOfPEq
      change iPos v₀ + iNeg v₁ = iPos v₁ + iNeg v₀
      change iPos v₁ + iNeg v₀ = iNeg v₁ + iPos v₀ at hEq
      exact (Nat.add_comm (iPos v₀) (iNeg v₁)).trans hEq.symm
    have hK1ne : (toNP (d₁ true)).1 ≠ (toNP (d₁ true)).2 := by
      intro hEq
      exact hAdm₁ true (intEqOfPEq (by
        change iPos (d₁ true) + 0 = 0 + iNeg (d₁ true)
        rw [Nat.add_zero, Nat.zero_add]; exact hEq))
    have hScaled : pEq (pMul (toNP (d₁ true)) (pSub (toNP v₁) (toNP v₀)))
                       (pMul (toNP (d₂ true)) (pSub (toNP v₁) (toNP v₀))) :=
      pEqTrans (pEqMulSub _ _ _)
        (pEqTrans (pSubCongr hB1 hB0)
          (pEqTrans (pEqSymm (pEqMulSub _ _ _))
            (pMulCongrRight _ (pEqSymm hDiff))))
    have hKeq : pEq (toNP (d₁ true)) (toNP (d₂ true)) :=
      pEqMulCancelRight hDne hScaled
    have hV0pEq : pEq (toNP v₀) (toNP w₀) :=
      pEqMulCancelLeft hK1ne (pEqTrans hB0 (pMulCongrLeft _ (pEqSymm hKeq)))
    exact hNoP₂ ((intEqOfPEq hV0pEq) ▸ hP₁)
  -- Stability of FirstPositive (direct case split on Int)
  have hStab : ∀ x, NonDegenerate x → ¬ ¬ FirstPositive x → FirstPositive x := by
    rintro ⟨v₀, v₁⟩ _ hnn
    cases v₀ with
    | ofNat m =>
      cases m with
      | zero =>
        exact False.elim (hnn (fun h => by
          change Int.NonNeg ((0 : Int) - (0 + 1)) at h; cases h))
      | succ m => exact intPosOfSucc m
    | negSucc m =>
      exact False.elim (hnn (fun h => by
        change Int.NonNeg (Int.negSucc m - (0 + 1)) at h; cases h))
  have hCert : ExactAnchorFreeCert asymmetricSys NonDegenerate FirstPositive :=
    (anchorFreeCalibrationIff asymmetricSys NonDegenerate FirstPositive hStab).mpr hNoSplit
  -- Explicit division-free constructive decoder: (a₁ - a₀) * (b₁ - b₀) * b₀ = (k*(v₁-v₀))² * v₀
  let decExplicit : (Int × Int) × (Int × Int) → Prop :=
    fun p => 0 < (p.1.2 - p.1.1) * (p.2.2 - p.2.1) * p.2.1
  have hDecExplicit :
      ∀ cfg, AdmittedCfg asymmetricSys NonDegenerate cfg →
        (FirstPositive cfg.1 ↔ decExplicit (driftedRead asymmetricSys cfg false,
                                            driftedRead asymmetricSys cfg true)) := by
    rintro ⟨⟨v₀, v₁⟩, d⟩ ⟨hInv, hAdm⟩
    let nc := toNP (d false)
    let nk := toNP (d true)
    let nv₀ := toNP v₀
    let nv₁ := toNP v₁
    have hk : nk.1 ≠ nk.2 := fun hEq => hAdm true (intEqOfPEq (by
      change iPos (d true) + 0 = 0 + iNeg (d true)
      rw [Nat.add_zero, Nat.zero_add]; exact hEq))
    have hd : (pSub nv₁ nv₀).1 ≠ (pSub nv₁ nv₀).2 := fun hEq => hInv (intEqOfPEq (by
      change iPos v₀ + iNeg v₁ = iPos v₁ + iNeg v₀
      change iPos v₁ + iNeg v₀ = iNeg v₁ + iPos v₀ at hEq
      exact (Nat.add_comm (iPos v₀) (iNeg v₁)).trans hEq.symm))
    have hA : pEq (toNP ((v₁ + d false) - (v₀ + d false))) (pSub nv₁ nv₀) :=
      pEqTrans (pEqToNPSub _ _)
        (pEqTrans (pSubCongr (pEqToNPAdd _ _) (pEqToNPAdd _ _))
          (pEqAddSubAddRight nv₁ nv₀ nc))
    have hB : pEq (toNP (d true * v₁ - d true * v₀)) (pMul nk (pSub nv₁ nv₀)) :=
      pEqTrans (pEqToNPSub _ _)
        (pEqTrans (pSubCongr (pEqToNPMul _ _) (pEqToNPMul _ _))
          (pEqSymm (pEqMulSub _ _ _)))
    have hAB : pEq (toNP (((v₁ + d false) - (v₀ + d false)) * (d true * v₁ - d true * v₀)))
                   (pMul (pSub nv₁ nv₀) (pMul nk (pSub nv₁ nv₀))) :=
      pEqTrans (pEqToNPMul _ _)
        (pEqTrans (pMulCongrLeft _ hA) (pMulCongrRight _ hB))
    have hFull : pEq (toNP ((((v₁ + d false) - (v₀ + d false)) * (d true * v₁ - d true * v₀)) *
                            (d true * v₀)))
                     (pMul (pMul (pMul nk (pSub nv₁ nv₀)) (pMul nk (pSub nv₁ nv₀))) nv₀) := by
      have pAssoc (x y z : NP) : pEq (pMul (pMul x y) z) (pMul x (pMul y z)) := by
        change ((x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2) +
               (x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2)) =
               (x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1)) +
               ((x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1)
        have hLHS : (x.1 * y.1 + x.2 * y.2) * z.1 + (x.1 * y.2 + x.2 * y.1) * z.2 =
                    x.1 * (y.1 * z.1 + y.2 * z.2) + x.2 * (y.1 * z.2 + y.2 * z.1) := by
          rw [natAddMul, natAddMul, Nat.mul_add, Nat.mul_add,
              natAddFour, Nat.add_comm (x.2 * y.2 * z.1) (x.2 * y.1 * z.2),
              natMulAssoc, natMulAssoc, natMulAssoc, natMulAssoc]
        have hRHS : (x.1 * y.1 + x.2 * y.2) * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1 =
                    x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1 + y.2 * z.2) := by
          rw [natAddMul, natAddMul, Nat.mul_add, Nat.mul_add,
              natAddFour, Nat.add_comm (x.2 * y.2 * z.2) (x.2 * y.1 * z.1),
              natMulAssoc, natMulAssoc, natMulAssoc, natMulAssoc]
        rw [hLHS, hRHS, Nat.add_comm]
      refine pEqTrans (pEqToNPMul _ _) ?_
      refine pEqTrans (pMulCongrLeft _ hAB) ?_
      refine pEqTrans (pMulCongrRight _ (pEqToNPMul _ _)) ?_
      refine pEqTrans (pEqSymm (pAssoc _ nk nv₀)) ?_
      refine pMulCongrLeft nv₀ ?_
      rw [pMulComm (pSub nv₁ nv₀) (pMul nk (pSub nv₁ nv₀))]
      rw [pMulComm (pMul (pMul nk (pSub nv₁ nv₀)) (pSub nv₁ nv₀)) nk]
      rw [pMulComm (pMul nk (pSub nv₁ nv₀)) (pSub nv₁ nv₀)]
      exact pEqSymm (pAssoc nk (pSub nv₁ nv₀) (pMul nk (pSub nv₁ nv₀)))
    change (0 : Int) < v₀ ↔
           (0 : Int) < (((v₁ + d false) - (v₀ + d false)) * (d true * v₁ - d true * v₀)) *
                       (d true * v₀)
    exact intPosIffPPos.trans ((pPosSqMulIff hk hd).trans
      ((pPosCongr (pEqSymm hFull)).trans intPosIffPPos.symm))
  have hDec : ∃ dec : (Int × Int) × (Int × Int) → Prop,
      ∀ cfg, AdmittedCfg asymmetricSys NonDegenerate cfg →
        (FirstPositive cfg.1 ↔ dec (driftedRead asymmetricSys cfg false,
                                    driftedRead asymmetricSys cfg true)) :=
    ⟨decExplicit, hDecExplicit⟩
  -- NonDegenerate is load-bearing: (1, 1) and (-1, -1) align under both channels simultaneously
  have hAdmA1 : AdmittedCfg asymmetricSys (fun _ => True)
      ((1, 1), fun i => if i then 1 else 0) :=
    ⟨trivial, fun i => by cases i; exact trivial; exact intOneNeZero⟩
  have hAdmB1 : AdmittedCfg asymmetricSys (fun _ => True)
      ((-1, -1), fun i => if i then -1 else 2) :=
    ⟨trivial, fun i => by cases i; exact trivial; exact hm1ne0⟩
  have hInvNeeded : DriftSplit asymmetricSys (fun _ => True) FirstPositive :=
    ⟨((1, 1), fun i => if i then 1 else 0),
     ((-1, -1), fun i => if i then -1 else 2),
     hAdmA1, hAdmB1,
     fun i => by cases i <;> rfl,
     hPos1, hNotPosM1''⟩
  exact ⟨hBlindA, hBlindB, hNoSplit, hCert, hDec, hInvNeeded⟩

/-- Dual channel system where **both** channels share a common sign-flip drift (`d = -1` or `1`). -/
def sharedSignDriftSys : DriftChannelSystem (Int × Int) Bool (fun _ => Int × Int) (fun _ => Int) where
  read _ s := s
  applyDrift _ d o := (d * o.1, d * o.2)
  admissible _ d := d = 1 ∨ d = -1

/-- **Sharp negative witness (`sharedDriftDefeatsCrossCheckWitness`).**
When both channels share even a single common drift symmetry flipping `P` (here sign flip `d = -1`),
`DriftSplit` holds even under `NonDegenerate`, every sound cross-channel detector stays silent on
an admitted failing configuration (`FiniteLog.splitPassesBad`), and no exact anchor-free decoder
exists. -/
theorem sharedDriftDefeatsCrossCheckWitness :
    let obs : DriftObs (Int × Int) Bool (fun _ => Int) → (Int × Int) × (Int × Int) :=
      fun cfg => (driftedRead sharedSignDriftSys cfg false,
                  driftedRead sharedSignDriftSys cfg true)
    DriftSplit sharedSignDriftSys NonDegenerate FirstPositive ∧
    (∀ alarm : (Int × Int) × (Int × Int) → Bool,
      SoundAlarm (fun _ cfg => obs cfg)
        (AdmittedCfg sharedSignDriftSys NonDegenerate) (fun cfg => FirstPositive cfg.1) 0 alarm →
      ∃ b, AdmittedCfg sharedSignDriftSys NonDegenerate b ∧
        ¬ FirstPositive b.1 ∧ alarm (obs b) = false) ∧
    ¬ ExactAnchorFreeCert sharedSignDriftSys NonDegenerate FirstPositive := by
  let obs : DriftObs (Int × Int) Bool (fun _ => Int) → (Int × Int) × (Int × Int) :=
    fun cfg => (driftedRead sharedSignDriftSys cfg false,
                driftedRead sharedSignDriftSys cfg true)
  have h1ne2 : (1 : Int) ≠ 2 := fun h => Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h))
  have hm1nem2 : (-1 : Int) ≠ -2 := fun h => Nat.noConfusion (Int.negSucc.inj h)
  have hNotPosM1 : ¬ FirstPositive (-1, -2) := by
    intro h
    change Int.NonNeg ((-1 : Int) - (0 + 1)) at h
    cases h
  let c₁ : DriftObs (Int × Int) Bool (fun _ => Int) := ((1, 2), fun _ => 1)
  let c₂ : DriftObs (Int × Int) Bool (fun _ => Int) := ((-1, -2), fun _ => -1)
  have hAdm₁ : AdmittedCfg sharedSignDriftSys NonDegenerate c₁ :=
    ⟨h1ne2, fun _ => Or.inl rfl⟩
  have hAdm₂ : AdmittedCfg sharedSignDriftSys NonDegenerate c₂ :=
    ⟨hm1nem2, fun _ => Or.inr rfl⟩
  have hAgree : CfgAgree sharedSignDriftSys c₁ c₂ := fun _ => rfl
  have hSplit : DriftSplit sharedSignDriftSys NonDegenerate FirstPositive :=
    ⟨c₁, c₂, hAdm₁, hAdm₂, hAgree, Int.zero_lt_one, hNotPosM1⟩
  have hPSplit : PrefixSplit (fun _ cfg => obs cfg)
      (AdmittedCfg sharedSignDriftSys NonDegenerate) (fun cfg => FirstPositive cfg.1) 0 :=
    ⟨c₁, c₂, hAdm₁, hAdm₂, rfl, Int.zero_lt_one, hNotPosM1⟩
  have hNoCert : ¬ ExactAnchorFreeCert sharedSignDriftSys NonDegenerate FirstPositive :=
    fun hCert =>
      hNotPosM1 (((anchorFreeFiberIff sharedSignDriftSys NonDegenerate FirstPositive).mp
        hCert c₁ c₂ hAdm₁ hAdm₂ hAgree).mp Int.zero_lt_one)
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hPSplit alarm hSound, hNoCert⟩

/-! ## Part 3: Dumb-Baseline Dual Check & Normative Boundary (`独 ⊭`) -/

private def mapCons {I : Type v} {O : Type w} (v : O) :
    Protocol I (fun _ => O) (List O) → Protocol I (fun _ => O) (List O)
  | .decide vs => .decide (v :: vs)
  | .query j next => .query j (fun w => mapCons v (next w))

/-- Dumb simultaneous batch reader over a finite list of channels (uniform readout type `O`). -/
def batchRead {I : Type v} {O : Type w} : List I → Protocol I (fun _ => O) (List O)
  | [] => .decide []
  | i :: rest => .query i (fun v => mapCons v (batchRead rest))

private theorem runMapCons {X : Type u} {I : Type v} {O : Type w}
    (read : I → X → O) (v : O) (p : Protocol I (fun _ => O) (List O)) (x : X) :
    (mapCons v p).run read x = v :: p.run read x := by
  induction p with
  | decide _ => rfl
  | query j next ih => exact ih (read j x)

theorem batchReadRun {X : Type u} {I : Type v} {O : Type w}
    (read : I → X → O) (channels : List I) (x : X) :
    (batchRead channels).run read x = channels.map (fun i => read i x) := by
  induction channels with
  | nil => rfl
  | cons i rest ih =>
    change _ = read i x :: rest.map (fun j => read j x)
    exact (runMapCons read (read i x) (batchRead rest) x).trans (congrArg (List.cons (read i x)) ih)

/-- **Dumb-baseline dual check (`staticJointFilterMatchesAdaptive`).**
Under static non-reactive drifted observations:
1. Any configuration pair agreeing across channels (`CfgAgree`) is indistinguishable to **every**
   adaptive protocol `p : Protocol I O R` (no multi-round questioning or voting beats `CfgAgree`).
2. Whenever a finite list `channels` covers `I` (uniform output type `O`), the dumb simultaneous
   `batchRead` reader separates a pair `(c₁, c₂)` iff `¬ CfgAgree`, matching the full adaptive class.
3. Whenever `P` is `CfgAgree`-closed on `AdmittedCfg` (i.e. `¬ DriftSplit` with stability), the dumb
   `staticJointFilter` matches `P` exactly on every admitted configuration — leaving zero residual
   separation gap for adaptive "epistemic agency" to claim. -/
theorem staticJointFilterMatchesAdaptive {X : Type u} {I : Type v} {O : I → Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I O D) (Inv P : X → Prop) :
    (∀ {R : Type z} (p : Protocol I O R) (c₁ c₂ : DriftObs X I D),
      CfgAgree sys c₁ c₂ →
      p.run (fun i c => driftedRead sys c i) c₁ =
      p.run (fun i c => driftedRead sys c i) c₂) ∧
    ((∀ c₁ c₂, AdmittedCfg sys Inv c₁ → AdmittedCfg sys Inv c₂ →
        CfgAgree sys c₁ c₂ → (P c₁.1 ↔ P c₂.1)) →
      ∀ cfg, AdmittedCfg sys Inv cfg → (staticJointFilter sys Inv P cfg ↔ P cfg.1)) :=
  ⟨fun p _ _ hAgree =>
     protocolRunEqOfSameJointObs (read := fun i cfg => driftedRead sys cfg i) hAgree p,
   fun hFib cfg hAdm =>
     ⟨fun ⟨c₀, hAdm₀, hEq, hP₀⟩ => (hFib c₀ cfg hAdm₀ hAdm hEq).mp hP₀,
      fun hP => ⟨cfg, hAdm, cfgAgreeRefl sys cfg, hP⟩⟩⟩

private theorem mapEqOfEqOnMemU {α : Type v} {β : Type w} {f g : α → β} :
    ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, al =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (al a (.head l))) (mapEqOfEqOnMemU fun x m => al x (.tail a m))

private theorem mapEqOnMemU {α : Type v} {β : Type w} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ a, a ∈ l → f a = g a
  | _ :: _, h, _, .head _ => (List.cons.inj h).1
  | _ :: _, h, a, .tail _ m => mapEqOnMemU (List.cons.inj h).2 a m

/-- Uniform-output corollary: on a complete finite channel list, dumb `batchRead` separates the
exact same pairs as `CfgAgree` (and hence the exact same pairs as all adaptive protocols). -/
theorem batchReadMatchesCfgAgree {X : Type u} {I : Type v} {O : Type w} {D : I → Type x}
    (sys : DriftChannelSystem X I (fun _ => O) D) (channels : List I) (hCover : ∀ i, i ∈ channels)
    (c₁ c₂ : DriftObs X I D) :
    (batchRead channels).run (fun i c => driftedRead sys c i) c₁ =
    (batchRead channels).run (fun i c => driftedRead sys c i) c₂ ↔
    CfgAgree sys c₁ c₂ := by
  rw [batchReadRun, batchReadRun]
  constructor
  · intro h i
    exact mapEqOnMemU h i (hCover i)
  · intro h
    exact mapEqOfEqOnMemU (fun i _ => h i)

/-- **Normative boundary (`独 ⊭`, via `Boundaries.ParamIndep`).**
Observing channel disagreement between two fallible channels is independent of the evaluative
priority parameter `v : V` (which channel or stakeholder invariant ought to prevail).
By `Boundaries.ParamIndep.cannotEntail` (and `cannotEntailDep`), no satisfiable priority-independent
disagreement law entails a target priority judgment `Target` whenever a rival priority fails it. -/
theorem calibrationPriorityNotEntailed {Disagree : Type u} {Priority : Type v}
    (law : Disagree → Priority → Prop) (hInd : ParamIndep law)
    {Target : Priority → Prop} {TargetDep : Disagree → Priority → Prop}
    {d : Disagree} {v v₀ : Priority}
    (hHolds : law d v) (hFails : ¬ Target v₀) (hFailsDep : ¬ TargetDep d v₀) :
    ¬ (∀ d' v', law d' v' → Target v') ∧
    ¬ (∀ d' v', law d' v' → TargetDep d' v') ∧
    (law d v₀ ∧ ¬ Target v₀) :=
  ⟨hInd.cannotEntail hHolds hFails,
   hInd.cannotEntailDep hHolds hFailsDep,
   hInd.admitsRival hHolds hFails⟩

/-- Concrete instance: observing two channels produce unequal readings (`rA ≠ rB`) does not
entail prioritizing Channel A (`v = false`) over Channel B (`v = true`). -/
theorem disagreementDoesNotEntailPriority {O : Type u} :
    let law : (O × O) → Bool → Prop := fun p _ => p.1 ≠ p.2
    let Target : Bool → Prop := fun v => v = false
    ∀ (rA rB : O), rA ≠ rB →
      ParamIndep law ∧
      ¬ (∀ p v, law p v → Target v) ∧
      (law (rA, rB) true ∧ ¬ Target true) := by
  intro law Target rA rB hNe
  have hInd : ParamIndep law := paramIndepOfDynamics (fun p : O × O => p.1 ≠ p.2)
  exact ⟨hInd,
    hInd.cannotEntail (d := (rA, rB)) (v := false) (v₀ := true) hNe Bool.noConfusion,
    hInd.admitsRival (d := (rA, rB)) (v := false) (v₀ := true) hNe Bool.noConfusion⟩

end Dao.Alignment.Theory.AnchorFreeCalibration
