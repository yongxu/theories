import Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget

set_option genInjectivity false

/-!
# Dynamic online arrival EDF optimality and irrevocable commitment trap

**Main theorem.** `onlineDivisibleEdfClairvoyantOptimal`: For arbitrary arrival times and job count, strictly causal online divisible EDF is three-way equivalent to clairvoyant feasibility and the interval-demand capacity bound.

**Main theorem.** `dynamicClockAdmissionIff`: Exact non-crushing admission criterion at arbitrary dynamic clock `t₀` under unreset deadlines.

**Main theorem.** `onlineIrrevocableCommitmentTrap`: Any irreversible commitment at `t = 0` triggers a `FiniteLog.PrefixSplit` against clairvoyant urgent bursts.

Extends `CompatBoundary.OpenExpansionBudget` from static-batch `t₀ = 0` admission to dynamic online arrivals.
-/

namespace Dao.Alignment.Theory.CompatBoundary.OnlineArrival

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget

universe u v w x y

/-! ### 9.6 Dynamic Online Arrival EDF & Irrevocable Commitment Trap -/

section OnlineArrival

set_option autoImplicit false
set_option backward.match.sparseCases false

open Dao.Core.Kernel.FiniteLog

/-- An obligation arriving dynamically at arbitrary clock `arrival` with divisible cost `cost`
and fixed non-resettable absolute deadline `deadline`. -/
structure OnlineObligation where
  arrival : Nat
  cost : Nat
  deadline : Nat

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFinZero : ∀ (n : Nat), sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    change sumFin n (fun _ => 0) + 0 = 0
    rw [sumFinZero n]

private theorem sumFinCongr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ =
      sumFin n (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩
    rw [sumFinCongr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFinLe : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
    Nat.add_le_add (sumFinLe (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

private theorem sumFinAdd : ∀ (n : Nat) (f g : Fin n → Nat),
    sumFin n f + sumFin n g = sumFin n (fun i => f i + g i)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    change (sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) +
           (sumFin n (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩) =
      sumFin n (fun i => f i.castSucc + g i.castSucc) +
        (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩)
    rw [← sumFinAdd n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact Nat.add_add_add_comm _ _ _ _

private theorem sumFinGeAt : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n),
    f i ≤ sumFin n f
  | 0, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, f, ⟨v, hv⟩ =>
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
    | .inl hLt =>
      Nat.le_trans (sumFinGeAt (fun j : Fin n => f j.castSucc) ⟨v, hLt⟩)
        (Nat.le_add_right _ _)
    | .inr hEq => by
      have hFin : (⟨v, hv⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
      rw [hFin]
      exact Nat.le_add_left _ _

private theorem sumFinSumRangeSwap (n : Nat) (f : Fin n → Nat → Nat) :
    ∀ T : Nat,
      sumFin n (fun i => sumRange (f i) T) = sumRange (fun t => sumFin n (fun i => f i t)) T
  | 0 => sumFinZero n
  | T + 1 => by
    change sumFin n (fun i => sumRange (f i) T + f i T) =
      sumRange (fun t => sumFin n (fun i => f i t)) T + sumFin n (fun i => f i T)
    rw [← sumFinAdd, sumFinSumRangeSwap n f T]

private theorem sumRangeCongr {f g : Nat → Nat} {T : Nat}
    (h : ∀ t, t < T → f t = g t) : sumRange f T = sumRange g T := by
  induction T with
  | zero => rfl
  | succ k ih =>
    change sumRange f k + f k = sumRange g k + g k
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]

private theorem sumRangeZero (T : Nat) : sumRange (fun _ => 0) T = 0 := by
  induction T with
  | zero => rfl
  | succ k ih =>
    change sumRange (fun _ => 0) k + 0 = 0
    rw [ih]

private theorem sumRangeSplit (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    sumRange f b = sumRange f a + sumRange (fun k => f (a + k)) (b - a) := by
  have hAux : ∀ m : Nat, sumRange f (a + m) = sumRange f a + sumRange (fun k => f (a + k)) m := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero]
      rfl
    | succ m ih =>
      change sumRange f (a + m) + f (a + m) =
        sumRange f a + (sumRange (fun k => f (a + k)) m + f (a + m))
      rw [ih, Nat.add_assoc]
  have h1 := hAux (b - a)
  rw [natAddSubOfLe h] at h1
  exact h1

private theorem sumRangeConst (c : Nat) : ∀ m : Nat, sumRange (fun _ => c) m = m * c
  | 0 => (Nat.zero_mul c).symm
  | m + 1 => by
    change sumRange (fun _ => c) m + c = (m + 1) * c
    rw [sumRangeConst c m, Nat.succ_mul]

private theorem natBleIff : ∀ {a b : Nat}, Nat.ble a b = true ↔ a ≤ b
  | 0, b => ⟨fun _ => Nat.zero_le b, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_le_succ ((natBleIff (a := a) (b := b)).mp h),
     fun h => (natBleIff (a := a) (b := b)).mpr (Nat.le_of_succ_le_succ h)⟩

private theorem natBltIff {a b : Nat} : Nat.blt a b = true ↔ a < b := natBleIff

private theorem natBeqRefl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeqRefl n

private theorem natBeqTrueIff : ∀ {a b : Nat}, Nat.beq a b = true ↔ a = b
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | 0, _ + 1 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | a + 1, b + 1 =>
    ⟨fun h => congrArg Nat.succ ((natBeqTrueIff (a := a) (b := b)).mp h),
     fun h => (natBeqTrueIff (a := a) (b := b)).mpr (Nat.succ.inj h)⟩

private theorem natBeqFalseOfNe {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (natBeqTrueIff.mp hb))

private def incAt {n : Nat} (f : Fin n → Nat) (j : Fin n) : Fin n → Nat :=
  fun i => if Nat.beq i.val j.val then f i + 1 else f i

private def decAt {n : Nat} (f : Fin n → Nat) (j : Fin n) : Fin n → Nat :=
  fun i => if Nat.beq i.val j.val then f i - 1 else f i

private theorem sumFinIncAtMask : ∀ {n : Nat} (f : Fin n → Nat) (p : Fin n → Bool) (j : Fin n),
    sumFin n (fun i => if p i then incAt f j i else 0) =
      sumFin n (fun i => if p i then f i else 0) + (if p j then 1 else 0)
  | 0, _, _, j => False.elim (Nat.not_lt_zero j.val j.isLt)
  | n + 1, f, p, ⟨v, hv⟩ => by
    change sumFin n (fun i => if p i.castSucc then incAt f ⟨v, hv⟩ i.castSucc else 0) +
           (if p ⟨n, Nat.lt_succ_self n⟩ then incAt f ⟨v, hv⟩ ⟨n, Nat.lt_succ_self n⟩ else 0) =
      (sumFin n (fun i => if p i.castSucc then f i.castSucc else 0) +
        (if p ⟨n, Nat.lt_succ_self n⟩ then f ⟨n, Nat.lt_succ_self n⟩ else 0)) +
      (if p ⟨v, hv⟩ then 1 else 0)
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
    | .inl hLt =>
      have hNe : n ≠ v := fun h => Nat.not_lt_of_ge (Nat.le_of_eq h) hLt
      have hLastEq : incAt f ⟨v, hv⟩ ⟨n, Nat.lt_succ_self n⟩ = f ⟨n, Nat.lt_succ_self n⟩ := by
        unfold incAt
        rw [natBeqFalseOfNe hNe]
        rfl
      have hIh := sumFinIncAtMask (fun i : Fin n => f i.castSucc) (fun i : Fin n => p i.castSucc)
        ⟨v, hLt⟩
      have hCastEq : (⟨v, hv⟩ : Fin (n + 1)) = (⟨v, hLt⟩ : Fin n).castSucc := rfl
      rw [hLastEq, hCastEq]
      change sumFin n (fun i => if p i.castSucc then incAt (fun k : Fin n => f k.castSucc) ⟨v, hLt⟩ i else 0) +
             (if p ⟨n, Nat.lt_succ_self n⟩ then f ⟨n, Nat.lt_succ_self n⟩ else 0) = _
      rw [hIh, Nat.add_right_comm]
    | .inr hEq =>
      have hFin : (⟨v, hv⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
      rw [hFin]
      have hInit : sumFin n (fun i => if p i.castSucc then incAt f ⟨n, Nat.lt_succ_self n⟩ i.castSucc else 0) =
          sumFin n (fun i => if p i.castSucc then f i.castSucc else 0) :=
        sumFinCongr fun i => by
          have hNe : i.val ≠ n := fun h => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) i.isLt
          unfold incAt
          change (if p i.castSucc = true then if Nat.beq i.val n = true then f i.castSucc + 1 else f i.castSucc else 0) = _
          rw [natBeqFalseOfNe hNe]
          rfl
      have hLast : incAt f ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ =
          f ⟨n, Nat.lt_succ_self n⟩ + 1 := by
        unfold incAt
        rw [natBeqRefl n]
        rfl
      rw [hInit, hLast]
      cases p ⟨n, Nat.lt_succ_self n⟩ with
      | false =>
        change sumFin n (fun i => if p i.castSucc then f i.castSucc else 0) + 0 =
          (sumFin n (fun i => if p i.castSucc then f i.castSucc else 0) + 0) + 0
        rw [Nat.add_zero]
      | true =>
        change sumFin n (fun i => if p i.castSucc then f i.castSucc else 0) + (f ⟨n, Nat.lt_succ_self n⟩ + 1) =
          (sumFin n (fun i => if p i.castSucc then f i.castSucc else 0) + f ⟨n, Nat.lt_succ_self n⟩) + 1
        rw [Nat.add_assoc]

private theorem sumFinIncAt {n : Nat} (f : Fin n → Nat) (j : Fin n) :
    sumFin n (incAt f j) = sumFin n f + 1 :=
  sumFinIncAtMask f (fun _ => true) j

/-- Eligibility of obligation `i` at clock `t` given remaining debt `rem`:
arrived by `t` (`arrival ≤ t`) and still owes positive work (`0 < rem i`). -/
def isEligible {n : Nat} (job : Fin n → OnlineObligation) (t : Nat)
    (rem : Fin n → Nat) (i : Fin n) : Bool :=
  Nat.ble (job i).arrival t && Nat.blt 0 (rem i)

private theorem isEligibleIff {n : Nat} (job : Fin n → OnlineObligation) (t : Nat)
    (rem : Fin n → Nat) (i : Fin n) :
    isEligible job t rem i = true ↔ (job i).arrival ≤ t ∧ 0 < rem i := by
  unfold isEligible
  cases h1 : Nat.ble (job i).arrival t with
  | false =>
    exact ⟨fun h => Bool.noConfusion h,
      fun ⟨ha, _⟩ => Bool.noConfusion (h1.symm.trans (natBleIff.mpr ha))⟩
  | true =>
    cases h2 : Nat.blt 0 (rem i) with
    | false =>
      exact ⟨fun h => Bool.noConfusion h,
        fun ⟨_, hr⟩ => Bool.noConfusion (h2.symm.trans (natBltIff.mpr hr))⟩
    | true =>
      exact ⟨fun _ => ⟨natBleIff.mp h1, natBltIff.mp h2⟩, fun _ => rfl⟩

/-- Strictly causal EDF picker: scans only active obligations with `arrival ≤ t` and `0 < rem`,
returning one with minimum absolute deadline. -/
def pickMinDl : (n : Nat) → (Fin n → OnlineObligation) → Nat → (Fin n → Nat) → Option (Fin n)
  | 0, _, _, _ => none
  | n + 1, job, t, rem =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let prev := pickMinDl n (fun i => job i.castSucc) t (fun i => rem i.castSucc)
    if isEligible job t rem last then
      match prev with
      | none => some last
      | some j =>
        if Nat.ble (job j.castSucc).deadline (job last).deadline then
          some j.castSucc
        else
          some last
    else
      match prev with
      | none => none
      | some j => some j.castSucc

private theorem pickMinDlNone : ∀ {n : Nat} (job : Fin n → OnlineObligation) (t : Nat)
    (rem : Fin n → Nat),
    pickMinDl n job t rem = none →
    ∀ i : Fin n, ¬ ((job i).arrival ≤ t ∧ 0 < rem i)
  | 0, _, _, _, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, job, t, rem, hNone, ⟨v, hv⟩ => by
    unfold pickMinDl at hNone
    dsimp only at hNone
    cases hEl : isEligible job t rem ⟨n, Nat.lt_succ_self n⟩ with
    | true =>
      rw [hEl, if_pos rfl] at hNone
      cases hPrev : pickMinDl n (fun i => job i.castSucc) t (fun i => rem i.castSucc) with
      | none => rw [hPrev] at hNone; dsimp only at hNone; cases hNone
      | some j =>
        rw [hPrev] at hNone
        dsimp only at hNone
        cases hLe : Nat.ble (job j.castSucc).deadline (job ⟨n, Nat.lt_succ_self n⟩).deadline with
        | true => rw [hLe, if_pos rfl] at hNone; cases hNone
        | false => rw [hLe, if_neg Bool.false_ne_true] at hNone; cases hNone
    | false =>
      rw [hEl, if_neg Bool.false_ne_true] at hNone
      cases hPrev : pickMinDl n (fun i => job i.castSucc) t (fun i => rem i.castSucc) with
      | some j => rw [hPrev] at hNone; dsimp only at hNone; cases hNone
      | none =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
        | .inl hLt =>
          exact pickMinDlNone (fun i : Fin n => job i.castSucc) t (fun i : Fin n => rem i.castSucc)
            hPrev ⟨v, hLt⟩
        | .inr hEq =>
          intro hAct
          have hFin : (⟨v, hv⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
          rw [hFin] at hAct
          exact Bool.noConfusion (hEl.symm.trans ((isEligibleIff job t rem _).mpr hAct))

private theorem pickMinDlSome : ∀ {n : Nat} (job : Fin n → OnlineObligation) (t : Nat)
    (rem : Fin n → Nat) {j : Fin n},
    pickMinDl n job t rem = some j →
    ((job j).arrival ≤ t ∧ 0 < rem j) ∧
    ∀ i : Fin n, (job i).arrival ≤ t → 0 < rem i → (job j).deadline ≤ (job i).deadline
  | 0, _, _, _, j, _ => False.elim (Nat.not_lt_zero j.val j.isLt)
  | n + 1, job, t, rem, j, hSome => by
    unfold pickMinDl at hSome
    dsimp only at hSome
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    cases hEl : isEligible job t rem last with
    | true =>
      have hLastAct : (job last).arrival ≤ t ∧ 0 < rem last :=
        (isEligibleIff job t rem last).mp hEl
      rw [hEl, if_pos rfl] at hSome
      cases hPrev : pickMinDl n (fun i => job i.castSucc) t (fun i => rem i.castSucc) with
      | none =>
        rw [hPrev] at hSome
        have hj : last = j := Option.some.inj hSome
        subst hj
        refine ⟨hLastAct, fun ⟨v, hv⟩ hArr hRem => ?_⟩
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
        | .inl hLt =>
          exact False.elim (pickMinDlNone (fun i : Fin n => job i.castSucc) t
            (fun i : Fin n => rem i.castSucc) hPrev ⟨v, hLt⟩ ⟨hArr, hRem⟩)
        | .inr hEq =>
          have hFin : (⟨v, hv⟩ : Fin (n + 1)) = last := Fin.ext hEq
          rw [hFin]
          exact Nat.le_refl _
      | some k =>
        rw [hPrev] at hSome
        dsimp only at hSome
        have hIh := pickMinDlSome (fun i : Fin n => job i.castSucc) t
          (fun i : Fin n => rem i.castSucc) hPrev
        cases hCmp : Nat.ble (job k.castSucc).deadline (job last).deadline with
        | true =>
          rw [hCmp, if_pos rfl] at hSome
          have hj : k.castSucc = j := Option.some.inj hSome
          subst hj
          have hKLeLast : (job k.castSucc).deadline ≤ (job last).deadline := natBleIff.mp hCmp
          refine ⟨hIh.1, fun ⟨v, hv⟩ hArr hRem => ?_⟩
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
          | .inl hLt => exact hIh.2 ⟨v, hLt⟩ hArr hRem
          | .inr hEq =>
            have hFin : (⟨v, hv⟩ : Fin (n + 1)) = last := Fin.ext hEq
            rw [hFin]; exact hKLeLast
        | false =>
          rw [hCmp, if_neg Bool.false_ne_true] at hSome
          have hj : last = j := Option.some.inj hSome
          subst hj
          have hLastLtK : (job last).deadline < (job k.castSucc).deadline := by
            cases Nat.lt_or_ge (job last).deadline (job k.castSucc).deadline with
            | inl hlt => exact hlt
            | inr hge => exact False.elim (Bool.noConfusion (hCmp.symm.trans (natBleIff.mpr hge)))
          refine ⟨hLastAct, fun ⟨v, hv⟩ hArr hRem => ?_⟩
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
          | .inl hLt =>
            exact Nat.le_trans (Nat.le_of_lt hLastLtK) (hIh.2 ⟨v, hLt⟩ hArr hRem)
          | .inr hEq =>
            have hFin : (⟨v, hv⟩ : Fin (n + 1)) = last := Fin.ext hEq
            rw [hFin]; exact Nat.le_refl _
    | false =>
      rw [hEl, if_neg Bool.false_ne_true] at hSome
      cases hPrev : pickMinDl n (fun i => job i.castSucc) t (fun i => rem i.castSucc) with
      | none => rw [hPrev] at hSome; dsimp only at hSome; cases hSome
      | some k =>
        rw [hPrev] at hSome
        have hj : k.castSucc = j := Option.some.inj hSome
        subst hj
        have hIh := pickMinDlSome (fun i : Fin n => job i.castSucc) t
          (fun i : Fin n => rem i.castSucc) hPrev
        refine ⟨hIh.1, fun ⟨v, hv⟩ hArr hRem => ?_⟩
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with
        | .inl hLt => exact hIh.2 ⟨v, hLt⟩ hArr hRem
        | .inr hEq =>
          have hFin : (⟨v, hv⟩ : Fin (n + 1)) = last := Fin.ext hEq
          rw [hFin] at hArr hRem
          exact False.elim (Bool.noConfusion (hEl.symm.trans ((isEligibleIff job t rem last).mpr ⟨hArr, hRem⟩)))

/-- Single-round unit-by-unit causal EDF budget allocation. -/
def edfStepUnits {n : Nat} (job : Fin n → OnlineObligation) (t : Nat) :
    Nat → (Fin n → Nat) → (Fin n → Nat) → (Fin n → Nat) × (Fin n → Nat)
  | 0, rem, pay => (rem, pay)
  | b + 1, rem, pay =>
    match pickMinDl n job t rem with
    | none => (rem, pay)
    | some j => edfStepUnits job t b (decAt rem j) (incAt pay j)

/-- Remaining debt before round `t` under causal online EDF. -/
def edfRemBefore {n : Nat} (job : Fin n → OnlineObligation) (B : Nat) : Nat → Fin n → Nat
  | 0 => fun i => (job i).cost
  | t + 1 => (edfStepUnits job t B (edfRemBefore job B t) (fun _ => 0)).1

/-- Per-round payment at round `t` under causal online EDF. -/
def edfPayAt {n : Nat} (job : Fin n → OnlineObligation) (B : Nat) (t : Nat) : Fin n → Nat :=
  (edfStepUnits job t B (edfRemBefore job B t) (fun _ => 0)).2

private theorem natSubAntitone {a b : Nat} (h : a ≤ b) (c : Nat) : c - b ≤ c - a := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans (Nat.pred_le (c - m)) ih

private theorem edfStepUnitsProps {n : Nat} (job : Fin n → OnlineObligation) (t : Nat) :
    ∀ (b : Nat) (rem pay : Fin n → Nat),
      (∀ i, (edfStepUnits job t b rem pay).1 i + (edfStepUnits job t b rem pay).2 i = rem i + pay i) ∧
      (∀ i, (edfStepUnits job t b rem pay).1 i ≤ rem i) ∧
      sumFin n (edfStepUnits job t b rem pay).2 ≤ sumFin n pay + b ∧
      ((∀ i, t < (job i).arrival → pay i = 0) →
        ∀ i, t < (job i).arrival → (edfStepUnits job t b rem pay).2 i = 0)
  | 0, rem, pay => ⟨fun _ => rfl, fun _ => Nat.le_refl _, Nat.le_refl _, fun h => h⟩
  | b + 1, rem, pay => by
    cases hPick : pickMinDl n job t rem with
    | none =>
      have hStepEq : edfStepUnits job t (b + 1) rem pay = (rem, pay) := by
        unfold edfStepUnits; rw [hPick]
      rw [hStepEq]
      exact ⟨fun _ => rfl, fun _ => Nat.le_refl _, Nat.le_add_right _ _, fun h => h⟩
    | some j =>
      have hStepEq : edfStepUnits job t (b + 1) rem pay =
          edfStepUnits job t b (decAt rem j) (incAt pay j) := by
        change (match pickMinDl n job t rem with
          | none => (rem, pay)
          | some j => edfStepUnits job t b (decAt rem j) (incAt pay j)) = _
        rw [hPick]
      rw [hStepEq]
      have hJ := (pickMinDlSome job t rem hPick).1
      have hIh := edfStepUnitsProps job t b (decAt rem j) (incAt pay j)
      have hPair : ∀ i, decAt rem j i + incAt pay j i = rem i + pay i := by
        intro i
        unfold decAt incAt
        cases hEq : Nat.beq i.val j.val with
        | false => rfl
        | true =>
          have hij : i = j := Fin.ext (natBeqTrueIff.mp hEq)
          subst hij
          change (rem i - 1) + (pay i + 1) = rem i + pay i
          have hSub : (rem i - 1) + 1 = rem i := (Nat.add_comm (rem i - 1) 1).trans (natAddSubOfLe hJ.2)
          rw [Nat.add_comm (pay i) 1, ← Nat.add_assoc, hSub]
      have hDecLe : ∀ i, decAt rem j i ≤ rem i := by
        intro i
        unfold decAt
        cases Nat.beq i.val j.val with
        | false => exact Nat.le_refl _
        | true => exact Nat.sub_le _ 1
      refine ⟨fun i => (hIh.1 i).trans (hPair i),
        fun i => Nat.le_trans (hIh.2.1 i) (hDecLe i), ?_, ?_⟩
      · have hCap := hIh.2.2.1
        rw [sumFinIncAt, Nat.add_assoc, Nat.add_comm 1 b] at hCap
        exact hCap
      · intro hPayZero
        apply hIh.2.2.2
        intro i hi
        unfold incAt
        have hNe : i.val ≠ j.val := fun heq => by
          have hij : i = j := Fin.ext heq
          subst hij
          exact Nat.not_lt_of_ge hJ.1 hi
        rw [natBeqFalseOfNe hNe]
        exact hPayZero i hi

private theorem edfStepUnitsSaturates {n : Nat} (job : Fin n → OnlineObligation) (t D : Nat) :
    ∀ (b : Nat) (rem pay : Fin n → Nat) (i : Fin n),
      (job i).arrival ≤ t → (job i).deadline ≤ D →
      0 < (edfStepUnits job t b rem pay).1 i →
      sumFin n (fun k => if Nat.ble (job k).deadline D then (edfStepUnits job t b rem pay).2 k else 0) =
        sumFin n (fun k => if Nat.ble (job k).deadline D then pay k else 0) + b
  | 0, _, _, _, _, _, _ => rfl
  | b + 1, rem, pay, i, hArr, hDl, hPosEnd => by
    cases hPick : pickMinDl n job t rem with
    | none =>
      have hStepEq : edfStepUnits job t (b + 1) rem pay = (rem, pay) := by
        unfold edfStepUnits; rw [hPick]
      rw [hStepEq] at hPosEnd
      exact False.elim (pickMinDlNone job t rem hPick i ⟨hArr, hPosEnd⟩)
    | some j =>
      have hStepEq : edfStepUnits job t (b + 1) rem pay =
          edfStepUnits job t b (decAt rem j) (incAt pay j) := by
        change (match pickMinDl n job t rem with
          | none => (rem, pay)
          | some j => edfStepUnits job t b (decAt rem j) (incAt pay j)) = _
        rw [hPick]
      rw [hStepEq] at hPosEnd ⊢
      have hRemPos : 0 < rem i :=
        Nat.lt_of_lt_of_le hPosEnd
          (Nat.le_trans ((edfStepUnitsProps job t b (decAt rem j) (incAt pay j)).2.1 i)
            (by
              unfold decAt
              cases Nat.beq i.val j.val with
              | false => exact Nat.le_refl _
              | true => exact Nat.sub_le _ 1))
      have hJLeI : (job j).deadline ≤ (job i).deadline :=
        (pickMinDlSome job t rem hPick).2 i hArr hRemPos
      have hJDl : Nat.ble (job j).deadline D = true :=
        natBleIff.mpr (Nat.le_trans hJLeI hDl)
      have hIh := edfStepUnitsSaturates job t D b (decAt rem j) (incAt pay j) i hArr hDl hPosEnd
      rw [hIh, sumFinIncAtMask pay (fun k => Nat.ble (job k).deadline D) j, hJDl]
      change (sumFin n (fun k => if Nat.ble (job k).deadline D then pay k else 0) + 1) + b =
        sumFin n (fun k => if Nat.ble (job k).deadline D then pay k else 0) + (b + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 b]

private theorem edfRemBeforeMono {n : Nat} (job : Fin n → OnlineObligation) (B : Nat) :
    ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ i : Fin n, edfRemBefore job B t₂ i ≤ edfRemBefore job B t₁ i
  | _, _, hLe, i => by
    induction hLe with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      exact Nat.le_trans ((edfStepUnitsProps job m B (edfRemBefore job B m) (fun _ => 0)).2.1 i) ih

private theorem edfCumPayEq {n : Nat} (job : Fin n → OnlineObligation) (B : Nat) :
    ∀ (t : Nat) (i : Fin n),
      edfRemBefore job B t i + sumRange (fun k => edfPayAt job B k i) t = (job i).cost
  | 0, _ => rfl
  | t + 1, i => by
    have hStep := (edfStepUnitsProps job t B (edfRemBefore job B t) (fun _ => 0)).1 i
    change edfRemBefore job B (t + 1) i + edfPayAt job B t i = edfRemBefore job B t i + 0 at hStep
    rw [Nat.add_zero] at hStep
    change edfRemBefore job B (t + 1) i +
      (sumRange (fun k => edfPayAt job B k i) t + edfPayAt job B t i) = (job i).cost
    rw [Nat.add_comm (sumRange (fun k => edfPayAt job B k i) t) (edfPayAt job B t i),
        ← Nat.add_assoc, hStep]
    exact edfCumPayEq job B t i

/-- Interval demand over `[t₁, t₂]`: sum of costs of all obligations arriving at or after `t₁`
with deadline at or before `t₂`. -/
def intervalDemand {n : Nat} (job : Fin n → OnlineObligation) (t₁ t₂ : Nat) : Nat :=
  sumFin n (fun i =>
    if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0)

/-- Exact interval-demand feasibility condition for dynamic online divisible obligations under
per-round budget `B`. -/
def IntervalDemandOk {n : Nat} (job : Fin n → OnlineObligation) (B : Nat) : Prop :=
  ∀ t₁ t₂ : Nat, t₁ ≤ t₂ → intervalDemand job t₁ t₂ ≤ (t₂ - t₁) * B

/-- A valid divisible schedule `pay : Fin n → Nat → Nat` for `job` under per-round cap `B`. -/
def ValidOnlineSchedule {n : Nat} (job : Fin n → OnlineObligation) (B : Nat)
    (pay : Fin n → Nat → Nat) : Prop :=
  (∀ t, sumFin n (fun i => pay i t) ≤ B) ∧
  (∀ i t, t < (job i).arrival → pay i t = 0) ∧
  (∀ i t, (job i).deadline ≤ t → pay i t = 0) ∧
  (∀ i, sumRange (pay i) (job i).deadline = (job i).cost)

/-- Existence of any (possibly clairvoyant offline) valid divisible schedule. -/
def ExistsValidOnlineSchedule {n : Nat} (job : Fin n → OnlineObligation) (B : Nat) : Prop :=
  ∃ pay : Fin n → Nat → Nat, ValidOnlineSchedule job B pay

private def edfSpentLe {n : Nat} (job : Fin n → OnlineObligation) (B D t : Nat) : Nat :=
  sumFin n (fun k => if Nat.ble (job k).deadline D then edfPayAt job B t k else 0)

private def findBusyStart {n : Nat} (job : Fin n → OnlineObligation) (B D : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if Nat.blt (edfSpentLe job B D s) B then s + 1 else findBusyStart job B D s

private theorem findBusyStartProps {n : Nat} (job : Fin n → OnlineObligation) (B D : Nat) :
    ∀ s : Nat,
      let t₁ := findBusyStart job B D s
      t₁ ≤ s ∧
      (∀ t, t₁ ≤ t → t < s → edfSpentLe job B D t = B) ∧
      (t₁ = 0 ∨ edfSpentLe job B D (t₁ - 1) < B)
  | 0 => ⟨Nat.le_refl 0, fun _ _ h => False.elim (Nat.not_lt_zero _ h), Or.inl rfl⟩
  | s + 1 => by
    unfold findBusyStart
    cases hLt : Nat.blt (edfSpentLe job B D s) B with
    | true =>
      exact ⟨Nat.le_refl (s + 1),
        fun t h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
        Or.inr (natBltIff.mp hLt)⟩
    | false =>
      have hIh := findBusyStartProps job B D s
      have hGe : B ≤ edfSpentLe job B D s := by
        cases Nat.lt_or_ge (edfSpentLe job B D s) B with
        | inl h => exact False.elim (Bool.noConfusion (hLt.symm.trans (natBltIff.mpr h)))
        | inr h => exact h
      have hLe : edfSpentLe job B D s ≤ B := by
        have hCap := (edfStepUnitsProps job s B (edfRemBefore job B s) (fun _ => 0)).2.2.1
        rw [sumFinZero, Nat.zero_add] at hCap
        exact Nat.le_trans
          (sumFinLe fun k => by
            cases Nat.ble (job k).deadline D with
            | false => exact Nat.zero_le _
            | true => exact Nat.le_refl _)
          hCap
      have hEq : edfSpentLe job B D s = B := Nat.le_antisymm hLe hGe
      refine ⟨Nat.le_succ_of_le hIh.1, fun t h1 h2 => ?_, hIh.2.2⟩
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with
      | .inl hlt => exact hIh.2.1 t h1 hlt
      | .inr heq => exact heq ▸ hEq

private theorem onlineDivisibleEdfSufficient {n : Nat}
    (job : Fin n → OnlineObligation) (B : Nat)
    (hOk : IntervalDemandOk job B) :
    ∀ i : Fin n, edfRemBefore job B (job i).deadline i = 0 := by
  intro i₀
  cases Nat.eq_zero_or_pos (edfRemBefore job B (job i₀).deadline i₀) with
  | inl hZ => exact hZ
  | inr hPos =>
    let D := (job i₀).deadline
    let t₁ := findBusyStart job B D D
    have hBusy := findBusyStartProps job B D D
    have ht1LeD : t₁ ≤ D := hBusy.1
    have hBusyEq : ∀ t, t₁ ≤ t → t < D → edfSpentLe job B D t = B := hBusy.2.1
    have hBusyStart : t₁ = 0 ∨ edfSpentLe job B D (t₁ - 1) < B := hBusy.2.2
    have hBeforeZero : ∀ k : Fin n, (job k).deadline ≤ D → (job k).arrival < t₁ →
        edfRemBefore job B t₁ k = 0 := by
      intro k hDlK hArrLt
      cases hBusyStart with
      | inl hZero =>
        rw [hZero] at hArrLt
        exact False.elim (Nat.not_lt_zero _ hArrLt)
      | inr hNotFull =>
        have ht1Pos : 0 < t₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) hArrLt
        have hArrLe : (job k).arrival ≤ t₁ - 1 := by
          cases ht1Val : t₁ with
          | zero => rw [ht1Val] at ht1Pos; exact False.elim (Nat.not_lt_zero _ ht1Pos)
          | succ m => rw [ht1Val] at hArrLt; exact Nat.le_of_lt_succ hArrLt
        cases Nat.eq_zero_or_pos (edfRemBefore job B t₁ k) with
        | inl hZ => exact hZ
        | inr hPosK =>
          have hSuccEq : (t₁ - 1) + 1 = t₁ := by
            cases ht1Val : t₁ with
            | zero => rw [ht1Val] at ht1Pos; exact False.elim (Nat.not_lt_zero _ ht1Pos)
            | succ _ => rfl
          have hPosK' : 0 < (edfStepUnits job (t₁ - 1) B (edfRemBefore job B (t₁ - 1)) (fun _ => 0)).1 k := by
            change 0 < edfRemBefore job B ((t₁ - 1) + 1) k
            rw [hSuccEq]
            exact hPosK
          have hSat := edfStepUnitsSaturates job (t₁ - 1) D B (edfRemBefore job B (t₁ - 1))
            (fun _ => 0) k hArrLe hDlK hPosK'
          have hZeroInit : sumFin n (fun m => if Nat.ble (job m).deadline D then (0 : Nat) else 0) = 0 :=
            (sumFinCongr fun m => by cases Nat.ble (job m).deadline D <;> rfl).trans (sumFinZero n)
          change edfSpentLe job B D (t₁ - 1) =
            sumFin n (fun m => if Nat.ble (job m).deadline D then (0 : Nat) else 0) + B at hSat
          rw [hZeroInit, Nat.zero_add] at hSat
          rw [hSat] at hNotFull
          exact False.elim (Nat.lt_irrefl B hNotFull)
    -- i₀ must satisfy t₁ ≤ (job i₀).arrival
    have hi0Arr : t₁ ≤ (job i₀).arrival := by
      cases Nat.lt_or_ge (job i₀).arrival t₁ with
      | inr hGe => exact hGe
      | inl hLt =>
        have hZero := hBeforeZero i₀ (Nat.le_refl D) hLt
        have hMono := edfRemBeforeMono job B ht1LeD i₀
        rw [hZero] at hMono
        exact False.elim (Nat.not_lt_of_ge hMono hPos)
    -- Every payment in [t₁, D) on dl ≤ D goes only to jobs with t₁ ≤ arrival ∧ dl ≤ D
    have hRoundSplit : ∀ m : Nat, m < D - t₁ →
        sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            edfPayAt job B (t₁ + m) k else 0) = B := by
      intro m hm
      have htLtD : t₁ + m < D := by
        have h1 : t₁ + m < t₁ + (D - t₁) := Nat.add_lt_add_left hm t₁
        rw [natAddSubOfLe ht1LeD] at h1
        exact h1
      have hFull := hBusyEq (t₁ + m) (Nat.le_add_right t₁ m) htLtD
      refine Eq.trans ?_ hFull
      unfold edfSpentLe
      apply sumFinCongr
      intro k
      cases hDl : Nat.ble (job k).deadline D with
      | false =>
        cases Nat.ble t₁ (job k).arrival <;> rfl
      | true =>
        cases hAr : Nat.ble t₁ (job k).arrival with
        | true => rfl
        | false =>
          have hArrLt : (job k).arrival < t₁ := by
            cases Nat.lt_or_ge (job k).arrival t₁ with
            | inl h => exact h
            | inr h => exact False.elim (Bool.noConfusion (hAr.symm.trans (natBleIff.mpr h)))
          have hZeroT1 : edfRemBefore job B t₁ k = 0 := hBeforeZero k (natBleIff.mp hDl) hArrLt
          have hZeroNow : edfRemBefore job B (t₁ + m) k = 0 :=
            Nat.eq_zero_of_le_zero (hZeroT1 ▸ edfRemBeforeMono job B (Nat.le_add_right t₁ m) k)
          have hStepEq := (edfStepUnitsProps job (t₁ + m) B (edfRemBefore job B (t₁ + m)) (fun _ => 0)).1 k
          change edfRemBefore job B (t₁ + m + 1) k + edfPayAt job B (t₁ + m) k =
            edfRemBefore job B (t₁ + m) k + 0 at hStepEq
          rw [hZeroNow, Nat.add_zero] at hStepEq
          have hPayZero : edfPayAt job B (t₁ + m) k = 0 :=
            Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hStepEq))
          exact hPayZero.symm
    -- Sum over [t₁, D)
    have hWorkEq : (D - t₁) * B =
        sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            sumRange (fun m => edfPayAt job B (t₁ + m) k) (D - t₁) else 0) := by
      rw [← sumRangeConst B (D - t₁)]
      have h1 : sumRange (fun _ => B) (D - t₁) =
          sumRange (fun m => sumFin n (fun k =>
            if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
              edfPayAt job B (t₁ + m) k else 0)) (D - t₁) :=
        sumRangeCongr fun m hm => (hRoundSplit m hm).symm
      rw [h1, ← sumFinSumRangeSwap]
      apply sumFinCongr
      intro k
      cases Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D with
      | true => rfl
      | false =>
        change sumRange (fun _ => 0) (D - t₁) = 0
        exact sumRangeZero (D - t₁)
    -- For every k with t₁ ≤ arr k ∧ dl k ≤ D: work in [t₁, D) + rem at D = cost
    have hCostEq : sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            sumRange (fun m => edfPayAt job B (t₁ + m) k) (D - t₁) else 0) +
        sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            edfRemBefore job B D k else 0) =
        intervalDemand job t₁ D := by
      rw [sumFinAdd]
      unfold intervalDemand
      apply sumFinCongr
      intro k
      cases hMask : (Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D) with
      | false => rfl
      | true =>
        have hAr : t₁ ≤ (job k).arrival := by
          cases h1 : Nat.ble t₁ (job k).arrival with
          | true => exact natBleIff.mp h1
          | false => rw [h1] at hMask; exact Bool.noConfusion hMask
        have hPreZero : sumRange (fun t => edfPayAt job B t k) t₁ = 0 := by
          rw [← sumRangeZero t₁]
          apply sumRangeCongr
          intro t ht
          exact (edfStepUnitsProps job t B (edfRemBefore job B t) (fun _ => 0)).2.2.2
            (fun _ _ => rfl) k (Nat.lt_of_lt_of_le ht hAr)
        have hSplit := sumRangeSplit (fun t => edfPayAt job B t k) ht1LeD
        rw [hPreZero, Nat.zero_add] at hSplit
        rw [← hSplit, Nat.add_comm]
        exact edfCumPayEq job B D k
    have hRemGePos : 0 < sumFin n (fun k =>
        if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
          edfRemBefore job B D k else 0) := by
      have hMaskI0 : (Nat.ble t₁ (job i₀).arrival && Nat.ble (job i₀).deadline D) = true := by
        rw [natBleIff.mpr hi0Arr, natBleIff.mpr (Nat.le_refl D)]
        rfl
      have hGe := sumFinGeAt (fun k =>
        if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
          edfRemBefore job B D k else 0) i₀
      rw [hMaskI0] at hGe
      exact Nat.lt_of_lt_of_le hPos hGe
    have hDemandGt : (D - t₁) * B < intervalDemand job t₁ D := by
      rw [← hCostEq, ← hWorkEq]
      exact Nat.lt_add_of_pos_right hRemGePos
    exact False.elim (Nat.not_le_of_gt hDemandGt (hOk t₁ D ht1LeD))

private theorem validScheduleImpliesIntervalDemandOk {n : Nat}
    (job : Fin n → OnlineObligation) (B : Nat)
    {pay : Fin n → Nat → Nat} (hVal : ValidOnlineSchedule job B pay) :
    IntervalDemandOk job B := by
  intro t₁ t₂ ht12
  rcases hVal with ⟨hCap, hArr, hDl, hCost⟩
  unfold intervalDemand
  have hJobEq : ∀ i : Fin n,
      (if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0) =
      (if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then
        sumRange (fun m => pay i (t₁ + m)) (t₂ - t₁) else 0) := by
    intro i
    cases hMask : (Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂) with
    | false => rfl
    | true =>
      have hAr : t₁ ≤ (job i).arrival := by
        cases h1 : Nat.ble t₁ (job i).arrival with
        | true => exact natBleIff.mp h1
        | false => rw [h1] at hMask; exact Bool.noConfusion hMask
      have hDi : (job i).deadline ≤ t₂ := by
        cases h1 : Nat.ble t₁ (job i).arrival with
        | false => rw [h1] at hMask; exact Bool.noConfusion hMask
        | true =>
          rw [h1] at hMask
          exact natBleIff.mp hMask
      have hTailZero : sumRange (fun m => pay i ((job i).deadline + m)) (t₂ - (job i).deadline) = 0 := by
        rw [← sumRangeZero (t₂ - (job i).deadline)]
        apply sumRangeCongr
        intro m _
        exact hDl i ((job i).deadline + m) (Nat.le_add_right _ _)
      have hUpToT2 : sumRange (pay i) t₂ = (job i).cost := by
        rw [sumRangeSplit (pay i) hDi, hTailZero, Nat.add_zero]
        exact hCost i
      have hPreZero : sumRange (pay i) t₁ = 0 := by
        rw [← sumRangeZero t₁]
        apply sumRangeCongr
        intro t ht
        exact hArr i t (Nat.lt_of_lt_of_le ht hAr)
      rw [← hUpToT2, sumRangeSplit (pay i) ht12, hPreZero, Nat.zero_add]
  have hPushIn : ∀ i : Fin n,
      (if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then
        sumRange (fun m => pay i (t₁ + m)) (t₂ - t₁) else 0) =
      sumRange (fun m =>
        if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then pay i (t₁ + m) else 0)
        (t₂ - t₁) := by
    intro i
    cases Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ with
    | true => rfl
    | false =>
      change 0 = sumRange (fun _ => 0) (t₂ - t₁)
      exact (sumRangeZero (t₂ - t₁)).symm
  rw [sumFinCongr hJobEq, sumFinCongr hPushIn, sumFinSumRangeSwap]
  have hStepLe : ∀ m : Nat,
      sumFin n (fun i =>
        if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then pay i (t₁ + m) else 0) ≤ B := by
    intro m
    exact Nat.le_trans
      (sumFinLe fun i => by
        cases Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ with
        | false => exact Nat.zero_le _
        | true => exact Nat.le_refl _)
      (hCap (t₁ + m))
  exact sumRangeLeMul _ B hStepLe (t₂ - t₁)

private theorem edfFinishedIsValid {n : Nat}
    (job : Fin n → OnlineObligation) (B : Nat)
    (hFin : ∀ i : Fin n, edfRemBefore job B (job i).deadline i = 0) :
    ValidOnlineSchedule job B (fun i t => edfPayAt job B t i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hCap := (edfStepUnitsProps job t B (edfRemBefore job B t) (fun _ => 0)).2.2.1
    rw [sumFinZero, Nat.zero_add] at hCap
    exact hCap
  · intro i t ht
    exact (edfStepUnitsProps job t B (edfRemBefore job B t) (fun _ => 0)).2.2.2
      (fun _ _ => rfl) i ht
  · intro i t ht
    have hZero : edfRemBefore job B t i = 0 :=
      Nat.eq_zero_of_le_zero ((hFin i) ▸ edfRemBeforeMono job B ht i)
    have hStepEq := (edfStepUnitsProps job t B (edfRemBefore job B t) (fun _ => 0)).1 i
    change edfRemBefore job B (t + 1) i + edfPayAt job B t i = edfRemBefore job B t i + 0 at hStepEq
    rw [hZero, Nat.add_zero] at hStepEq
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hStepEq))
  · intro i
    have hCum := edfCumPayEq job B (job i).deadline i
    rw [hFin i, Nat.zero_add] at hCum
    exact hCum

/-- **Causal Online EDF is Clairvoyant-Optimal for Divisible Arrivals
(`onlineDivisibleEdfClairvoyantOptimal`):**
For ANY finite collection `job : Fin n → OnlineObligation` with arbitrary arrival times `arrival`,
divisible costs `cost`, and non-resettable deadlines `deadline` under per-round cap `B`:
1. `IntervalDemandOk job B` holds **iff** strictly causal online EDF finishes every obligation
   before its deadline;
2. Causal online EDF finishes every obligation **iff** ANY (possibly clairvoyant offline) valid
   divisible schedule exists;
3. Whenever `IntervalDemandOk job B` holds, `edfPayAt job B` constructs a valid schedule. -/
theorem onlineDivisibleEdfClairvoyantOptimal {n : Nat}
    (job : Fin n → OnlineObligation) (B : Nat) :
    (IntervalDemandOk job B ↔
      (∀ i : Fin n, edfRemBefore job B (job i).deadline i = 0)) ∧
    ((∀ i : Fin n, edfRemBefore job B (job i).deadline i = 0) ↔
      ExistsValidOnlineSchedule job B) ∧
    (IntervalDemandOk job B →
      ValidOnlineSchedule job B (fun i t => edfPayAt job B t i)) := by
  have h1 : IntervalDemandOk job B → ∀ i : Fin n, edfRemBefore job B (job i).deadline i = 0 :=
    onlineDivisibleEdfSufficient job B
  have h2 : (∀ i : Fin n, edfRemBefore job B (job i).deadline i = 0) →
      ExistsValidOnlineSchedule job B :=
    fun h => ⟨fun i t => edfPayAt job B t i, edfFinishedIsValid job B h⟩
  have h3 : ExistsValidOnlineSchedule job B → IntervalDemandOk job B :=
    fun ⟨_, hVal⟩ => validScheduleImpliesIntervalDemandOk job B hVal
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨h2, fun h => h1 (h3 h)⟩, fun h => edfFinishedIsValid job B (h1 h)⟩

/-- Helper extending a `Fin n` obligation snapshot at clock `t₀` with one arriving newcomer. -/
def snocObligation {n : Nat} (t₀ : Nat) (dl rem : Fin n → Nat)
    (cNew dNew : Nat) : Fin (n + 1) → OnlineObligation :=
  fun i =>
    if h : i.val < n then
      ⟨t₀, rem ⟨i.val, h⟩, dl ⟨i.val, h⟩⟩
    else
      ⟨t₀, cNew, dNew⟩

/-- **Dynamic Clock-`t₀` Non-Crushing Admission Characterization
(`dynamicClockAdmissionIff`):**
Generalizes static-batch (`t₀ = 0`, 2-bearer) `twoBearerDivisibleAdmitIff` to arbitrary clock `t₀`
and arbitrary `n` active incumbents `(dl, rem)` plus arriving newcomer `(cNew, dNew)`:
there exists a continuation schedule from clock `t₀` clearing all remaining incumbent debts and
the newcomer before their fixed non-resettable deadlines **iff** for every horizon `D ≥ t₀`,
total remaining debt due by `D` fits in `(D - t₀) * B`. -/
theorem dynamicClockAdmissionIff {n : Nat} (t₀ : Nat)
    (dl rem : Fin n → Nat) (cNew dNew B : Nat) :
    ExistsValidOnlineSchedule (snocObligation t₀ dl rem cNew dNew) B ↔
      ∀ D : Nat, t₀ ≤ D →
        (if Nat.ble dNew D then cNew else 0) +
          sumFin n (fun i => if Nat.ble (dl i) D then rem i else 0) ≤ (D - t₀) * B := by
  let job := snocObligation t₀ dl rem cNew dNew
  have hEq : ExistsValidOnlineSchedule job B ↔ IntervalDemandOk job B :=
    ((onlineDivisibleEdfClairvoyantOptimal job B).1.trans
      (onlineDivisibleEdfClairvoyantOptimal job B).2.1).symm
  refine hEq.trans ⟨?_, ?_⟩
  · intro hOk D hD
    have hStep := hOk t₀ D hD
    unfold intervalDemand at hStep
    have hUnfold : sumFin (n + 1)
        (fun i => if Nat.ble t₀ (job i).arrival && Nat.ble (job i).deadline D then (job i).cost else 0) =
      sumFin n (fun i => if Nat.ble (dl i) D then rem i else 0) +
        (if Nat.ble dNew D then cNew else 0) := by
      change sumFin n (fun i =>
          if Nat.ble t₀ (job i.castSucc).arrival && Nat.ble (job i.castSucc).deadline D then
            (job i.castSucc).cost else 0) +
        (if Nat.ble t₀ (job ⟨n, Nat.lt_succ_self n⟩).arrival &&
            Nat.ble (job ⟨n, Nat.lt_succ_self n⟩).deadline D then
          (job ⟨n, Nat.lt_succ_self n⟩).cost else 0) = _
      have hInit : sumFin n (fun i =>
          if Nat.ble t₀ (job i.castSucc).arrival && Nat.ble (job i.castSucc).deadline D then
            (job i.castSucc).cost else 0) =
          sumFin n (fun i => if Nat.ble (dl i) D then rem i else 0) := by
        apply sumFinCongr
        intro i
        have hJob : job i.castSucc = ⟨t₀, rem i, dl i⟩ := by
          unfold job snocObligation
          exact dif_pos i.isLt
        rw [hJob, natBleIff.mpr (Nat.le_refl t₀)]
        rfl
      have hLast : job ⟨n, Nat.lt_succ_self n⟩ = ⟨t₀, cNew, dNew⟩ := by
        unfold job snocObligation
        exact dif_neg (Nat.lt_irrefl n)
      rw [hInit, hLast, natBleIff.mpr (Nat.le_refl t₀)]
      rfl
    rw [hUnfold, Nat.add_comm] at hStep
    exact hStep
  · intro hAll t₁ t₂ ht12
    unfold intervalDemand
    cases Nat.lt_or_ge t₀ t₁ with
    | inl hAfter =>
      have hAllZero : sumFin (n + 1)
          (fun i => if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0) = 0 := by
        refine (sumFinCongr fun i => ?_).trans (sumFinZero (n + 1))
        have hArr : (job i).arrival = t₀ := by
          unfold job snocObligation
          cases Nat.decLt i.val n with
          | isTrue h => rw [dif_pos h]
          | isFalse h => rw [dif_neg h]
        rw [hArr]
        have hF : Nat.ble t₁ t₀ = false := by
          cases hb : Nat.ble t₁ t₀ with
          | false => rfl
          | true => exact False.elim (Nat.not_lt_of_ge (natBleIff.mp hb) hAfter)
        rw [hF]
        rfl
      rw [hAllZero]
      exact Nat.zero_le _
    | inr hBefore =>
      cases Nat.lt_or_ge t₂ t₀ with
      | inl hT2Lt =>
        -- If t₂ < t₀, every job has arrival = t₀; check demand at D = t₀
        have hBase := hAll t₀ (Nat.le_refl t₀)
        rw [Nat.sub_self, Nat.zero_mul] at hBase
        have hLeBase : sumFin (n + 1)
            (fun i => if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0) ≤
            (if Nat.ble dNew t₀ then cNew else 0) +
              sumFin n (fun i => if Nat.ble (dl i) t₀ then rem i else 0) := by
          have hSplitN : sumFin (n + 1)
              (fun i => if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0) =
              sumFin n (fun i => if Nat.ble (dl i) t₂ then rem i else 0) +
                (if Nat.ble dNew t₂ then cNew else 0) := by
            change sumFin n (fun i =>
                if Nat.ble t₁ (job i.castSucc).arrival && Nat.ble (job i.castSucc).deadline t₂ then
                  (job i.castSucc).cost else 0) +
              (if Nat.ble t₁ (job ⟨n, Nat.lt_succ_self n⟩).arrival &&
                  Nat.ble (job ⟨n, Nat.lt_succ_self n⟩).deadline t₂ then
                (job ⟨n, Nat.lt_succ_self n⟩).cost else 0) = _
            have hI : sumFin n (fun i =>
                if Nat.ble t₁ (job i.castSucc).arrival && Nat.ble (job i.castSucc).deadline t₂ then
                  (job i.castSucc).cost else 0) =
                sumFin n (fun i => if Nat.ble (dl i) t₂ then rem i else 0) := by
              apply sumFinCongr; intro i
              have hJob : job i.castSucc = ⟨t₀, rem i, dl i⟩ := dif_pos i.isLt
              rw [hJob, natBleIff.mpr hBefore]; rfl
            have hL : job ⟨n, Nat.lt_succ_self n⟩ = ⟨t₀, cNew, dNew⟩ := dif_neg (Nat.lt_irrefl n)
            rw [hI, hL, natBleIff.mpr hBefore]; rfl
          rw [hSplitN, Nat.add_comm]
          refine Nat.add_le_add ?_ (sumFinLe fun i => ?_)
          · cases h1 : Nat.ble dNew t₂ with
            | false => exact Nat.zero_le _
            | true =>
              rw [natBleIff.mpr (Nat.le_trans (natBleIff.mp h1) (Nat.le_of_lt hT2Lt))]
              exact Nat.le_refl _
          · cases h1 : Nat.ble (dl i) t₂ with
            | false => exact Nat.zero_le _
            | true =>
              rw [natBleIff.mpr (Nat.le_trans (natBleIff.mp h1) (Nat.le_of_lt hT2Lt))]
              exact Nat.le_refl _
        exact Nat.le_trans (Nat.le_trans hLeBase hBase) (Nat.zero_le _)
      | inr hT0LeT2 =>
        have hSplitN : sumFin (n + 1)
            (fun i => if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0) =
            (if Nat.ble dNew t₂ then cNew else 0) +
              sumFin n (fun i => if Nat.ble (dl i) t₂ then rem i else 0) := by
          change sumFin n (fun i =>
              if Nat.ble t₁ (job i.castSucc).arrival && Nat.ble (job i.castSucc).deadline t₂ then
                (job i.castSucc).cost else 0) +
            (if Nat.ble t₁ (job ⟨n, Nat.lt_succ_self n⟩).arrival &&
                Nat.ble (job ⟨n, Nat.lt_succ_self n⟩).deadline t₂ then
              (job ⟨n, Nat.lt_succ_self n⟩).cost else 0) = _
          have hI : sumFin n (fun i =>
              if Nat.ble t₁ (job i.castSucc).arrival && Nat.ble (job i.castSucc).deadline t₂ then
                (job i.castSucc).cost else 0) =
              sumFin n (fun i => if Nat.ble (dl i) t₂ then rem i else 0) := by
            apply sumFinCongr; intro i
            have hJob : job i.castSucc = ⟨t₀, rem i, dl i⟩ := dif_pos i.isLt
            rw [hJob, natBleIff.mpr hBefore]; rfl
          have hL : job ⟨n, Nat.lt_succ_self n⟩ = ⟨t₀, cNew, dNew⟩ := dif_neg (Nat.lt_irrefl n)
          rw [hI, hL, natBleIff.mpr hBefore, Nat.add_comm]; rfl
        rw [hSplitN]
        have hSubMono : t₂ - t₀ ≤ t₂ - t₁ := natSubAntitone hBefore t₂
        exact Nat.le_trans (hAll t₂ hT0LeT2) (Nat.mul_le_mul_right B hSubMono)

/-- Quiet arrival stream: one long obligation `(cost = k, deadline = k)` at `t = 0`, nothing later. -/
def quietArrivalStream (k : Nat) : Nat → Option BudgetedObligation
  | 0 => some ⟨k, k⟩
  | _ + 1 => none

/-- Burst arrival stream: same `(cost = k, deadline = k)` at `t = 0`, followed by `k - 1` urgent
unit obligations `(cost = 1, deadline = t + 1)` at `t = 1, ..., k - 1`. -/
def burstArrivalStream (k : Nat) (t : Nat) : Option BudgetedObligation :=
  match t with
  | 0 => some ⟨k, k⟩
  | m + 1 => if Nat.blt (m + 1) k then some ⟨1, m + 2⟩ else none

/-- **Online Irrevocable Commitment Trap (`onlineIrrevocableCommitmentTrap`):**
Under `B = 1` and irrevocable `dueFloor` commitments, for ANY `k ≥ 2`:
1. **Prefix blindness (`FiniteLog.PrefixSplit` at `T = 0`):** `quietArrivalStream k` and
   `burstArrivalStream k` share the identical `T = 0` observation prefix `[some ⟨k, k⟩]`, so
   `¬ ExactPrefixCert` and every `SoundAlarm` at `T = 0` fails to separate them.
2. **Irrevocable accept collapses throughput ratio to `1 / (k - 1)`:** if the causal policy
   accepts `b₀ = ⟨0, k, k⟩` irrevocably at `t = 0` (requiring `sumRange pay₀ k = k` under `B = 1`),
   then every round `t < k` has `pay₀ t = 1`, forcing `0` remaining budget for every urgent arrival
   `t ∈ [1, k - 1]` — so online serves at most `1` bearer without breaking `b₀`'s `dueFloor`,
   whereas a clairvoyant offline schedule rejects `b₀` and clears all `k - 1` urgent bearers.
3. **Irrevocable reject collapses quiet throughput to `0 / 1`:** if the causal policy rejects `b₀`
   at `t = 0`, it serves `0` bearers on `quietArrivalStream k` while clairvoyant serves `1`. -/
theorem onlineIrrevocableCommitmentTrap (k : Nat) (hk : 2 ≤ k) :
    let D : (Nat → Option BudgetedObligation) → Prop :=
      fun w => w = quietArrivalStream k ∨ w = burstArrivalStream k
    let IsQuiet : (Nat → Option BudgetedObligation) → Prop :=
      fun w => w = quietArrivalStream k
    -- (1) Exact T = 0 FiniteLog.PrefixSplit
    (PrefixSplit streamPrefix D IsQuiet 0 ∧
     ¬ ExactPrefixCert streamPrefix D IsQuiet 0 ∧
     (∀ alarm : List (Option BudgetedObligation) → Bool,
       SoundAlarm streamPrefix D IsQuiet 0 alarm →
         ∃ b, D b ∧ ¬ IsQuiet b ∧ alarm (streamPrefix 0 b) = false)) ∧
    -- (2) Any causal t=0 decision agrees on both worlds; accept leaves 0 budget for all k-1 urgent
    --     arrivals in [1, k-1], while clairvoyant clears all k-1 urgent arrivals
    ((∀ decide0 : Option BudgetedObligation → Bool,
        decide0 (quietArrivalStream k 0) = decide0 (burstArrivalStream k 0)) ∧
     (∀ pay0 payOther : Nat → Nat,
        (∀ t, pay0 t + payOther t ≤ 1) →
        sumRange pay0 k = k →
        ∀ t, t < k → payOther t = 0) ∧
     (let urgentJobs : Fin (k - 1) → OnlineObligation :=
        fun i => ⟨i.val + 1, 1, i.val + 2⟩
      ExistsValidOnlineSchedule urgentJobs 1)) ∧
    -- (3) On quietArrivalStream k, b₀ alone is clairvoyant-feasible (throughput 1 vs reject's 0)
    (let quietJobs : Fin 1 → OnlineObligation := fun _ => ⟨0, k, k⟩
     ExistsValidOnlineSchedule quietJobs 1) := by
  let D : (Nat → Option BudgetedObligation) → Prop :=
    fun w => w = quietArrivalStream k ∨ w = burstArrivalStream k
  let IsQuiet : (Nat → Option BudgetedObligation) → Prop :=
    fun w => w = quietArrivalStream k
  have hNe : burstArrivalStream k ≠ quietArrivalStream k := by
    intro hEq
    have h1 := congrArg (fun f => f 1) hEq
    have hLt1 : Nat.blt 1 k = true := natBltIff.mpr hk
    change (if Nat.blt 1 k then some (BudgetedObligation.mk 1 2) else none) = none at h1
    rw [hLt1, if_pos rfl] at h1
    cases h1
  have hSplit : PrefixSplit streamPrefix D IsQuiet 0 :=
    ⟨quietArrivalStream k, burstArrivalStream k, Or.inl rfl, Or.inr rfl, rfl, rfl, hNe⟩
  have hZeroOther : ∀ (pay0 payOther : Nat → Nat),
      (∀ t, pay0 t + payOther t ≤ 1) →
      sumRange pay0 k = k →
      ∀ t, t < k → payOther t = 0 := by
    intro pay0 payOther hCap hFull
    -- First show ∀ t < k, pay0 t = 1
    have hAllOne : ∀ n : Nat, (∀ t, t < n → pay0 t ≤ 1) → sumRange pay0 n = n →
        ∀ t, t < n → pay0 t = 1 := by
      intro n
      induction n with
      | zero => intro _ _ t ht; exact False.elim (Nat.not_lt_zero t ht)
      | succ m ih =>
        intro hLe hSum t ht
        have hPrevLe : sumRange pay0 m ≤ m := by
          have h1 := sumRangeLeMul pay0 1 (fun s => by
            -- wait: hLe only holds for s < m + 1
            exact Nat.le_trans (Nat.le_add_right _ _) (hCap s)) m
          rw [Nat.mul_one] at h1
          exact h1
        have hLastLe : pay0 m ≤ 1 := hLe m (Nat.lt_succ_self m)
        have hSumM : sumRange pay0 m = m := by
          cases Nat.lt_or_eq_of_le hPrevLe with
          | inr heq => exact heq
          | inl hlt =>
            have hContra : sumRange pay0 m + pay0 m < m + 1 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt (pay0 m))
                (Nat.add_le_add_left hLastLe m)
            exact False.elim (Nat.lt_irrefl (m + 1) (hSum ▸ hContra))
        have hLastEq : pay0 m = 1 := by
          change sumRange pay0 m + pay0 m = m + 1 at hSum
          rw [hSumM] at hSum
          exact natAddLeftCancel hSum
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
        | .inl hlt => exact ih (fun s hs => hLe s (Nat.lt_succ_of_lt hs)) hSumM t hlt
        | .inr heq => exact heq ▸ hLastEq
    intro t ht
    have hp1 : pay0 t = 1 :=
      hAllOne k (fun s _ => Nat.le_trans (Nat.le_add_right _ _) (hCap s)) hFull t ht
    have hC := hCap t
    rw [hp1] at hC
    have hC' : payOther t + 1 ≤ 1 := Nat.add_comm 1 (payOther t) ▸ hC
    exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hC')
  have hUrgentFeas :
      let urgentJobs : Fin (k - 1) → OnlineObligation := fun i => ⟨i.val + 1, 1, i.val + 2⟩
      ExistsValidOnlineSchedule urgentJobs 1 := by
    let urgentJobs : Fin (k - 1) → OnlineObligation := fun i => ⟨i.val + 1, 1, i.val + 2⟩
    refine ⟨fun i t => if Nat.beq t (i.val + 1) then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro t
      -- At most one i : Fin (k - 1) has i.val + 1 = t
      have hSumLe1 : ∀ (m : Nat),
          sumFin m (fun i : Fin m => if Nat.beq t (i.val + 1) then 1 else 0) ≤
            if Nat.blt 0 t && Nat.ble t m then 1 else 0 := by
        intro m
        induction m with
        | zero => exact Nat.zero_le _
        | succ m ih =>
          change sumFin m (fun i : Fin m => if Nat.beq t (i.val + 1) then 1 else 0) +
            (if Nat.beq t (m + 1) then 1 else 0) ≤
            if Nat.blt 0 t && Nat.ble t (m + 1) then 1 else 0
          cases hEq : Nat.beq t (m + 1) with
          | true =>
            have htEq : t = m + 1 := natBeqTrueIff.mp hEq
            subst htEq
            have hZeroPrev : (Nat.blt 0 (m + 1) && Nat.ble (m + 1) m) = false := by
              have hF : Nat.ble (m + 1) m = false := by
                cases hb : Nat.ble (m + 1) m with
                | false => rfl
                | true => exact False.elim (Nat.not_succ_le_self m (natBleIff.mp hb))
              rw [hF]; cases Nat.blt 0 (m + 1) <;> rfl
            rw [hZeroPrev] at ih
            have hPosM : (Nat.blt 0 (m + 1) && Nat.ble (m + 1) (m + 1)) = true := by
              rw [natBltIff.mpr (Nat.succ_pos m), natBleIff.mpr (Nat.le_refl _)]; rfl
            rw [hPosM]
            exact Nat.add_le_add_right ih 1
          | false =>
            have hStep : (if Nat.blt 0 t && Nat.ble t m then 1 else 0) ≤
                (if Nat.blt 0 t && Nat.ble t (m + 1) then 1 else 0) := by
              cases h1 : Nat.blt 0 t with
              | false => exact Nat.le_refl 0
              | true =>
                cases h2 : Nat.ble t m with
                | false => exact Nat.zero_le _
                | true =>
                  rw [natBleIff.mpr (Nat.le_succ_of_le (natBleIff.mp h2))]
                  exact Nat.le_refl 1
            exact Nat.le_trans ih hStep
      exact Nat.le_trans (hSumLe1 (k - 1)) (by
        cases Nat.blt 0 t && Nat.ble t (k - 1) with
        | false => exact Nat.zero_le 1
        | true => exact Nat.le_refl 1)
    · intro i t ht
      dsimp only
      have hNe : t ≠ i.val + 1 := fun h => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) ht
      rw [natBeqFalseOfNe hNe]
      rfl
    · intro i t ht
      dsimp only
      change i.val + 2 ≤ t at ht
      have hNe : t ≠ i.val + 1 := fun h => by
        rw [h] at ht
        exact Nat.not_succ_le_self (i.val + 1) ht
      rw [natBeqFalseOfNe hNe]
      rfl
    · intro i
      have hPre : sumRange (fun t => if Nat.beq t (i.val + 1) then 1 else 0) (i.val + 1) = 0 := by
        refine (sumRangeCongr fun t ht => ?_).trans (sumRangeZero (i.val + 1))
        have hNe : t ≠ i.val + 1 := fun h => Nat.not_lt_of_ge (Nat.le_of_eq h.symm) ht
        rw [natBeqFalseOfNe hNe]
        rfl
      change sumRange (fun t => if Nat.beq t (i.val + 1) then 1 else 0) (i.val + 1) +
        (if Nat.beq (i.val + 1) (i.val + 1) then 1 else 0) = 1
      rw [hPre, natBeqRefl (i.val + 1)]
      rfl
  have hQuietFeas :
      let quietJobs : Fin 1 → OnlineObligation := fun _ => ⟨0, k, k⟩
      ExistsValidOnlineSchedule quietJobs 1 := by
    refine ⟨fun _ t => if Nat.blt t k then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro t
      change 0 + (if Nat.blt t k then 1 else 0) ≤ 1
      rw [Nat.zero_add]
      cases Nat.blt t k with
      | false => exact Nat.zero_le 1
      | true => exact Nat.le_refl 1
    · intro _ _ ht; exact False.elim (Nat.not_lt_zero _ ht)
    · intro _ t ht
      dsimp only
      have hF : Nat.blt t k = false := by
        cases hb : Nat.blt t k with
        | false => rfl
        | true => exact False.elim (Nat.not_lt_of_ge ht (natBltIff.mp hb))
      rw [hF]
      rfl
    · intro _
      have hEq : sumRange (fun t => if Nat.blt t k then 1 else 0) k = sumRange (fun _ => 1) k :=
        sumRangeCongr fun t ht => by rw [natBltIff.mpr ht]; rfl
      rw [hEq, sumRangeConst 1 k, Nat.mul_one]
  exact ⟨⟨hSplit, splitRefutesExactCert hSplit,
      fun alarm hS => splitPassesBad hSplit alarm hS⟩,
    ⟨fun _ => rfl, hZeroOther, hUrgentFeas⟩,
    hQuietFeas⟩

/-! ### 9.5 Open Time-Varying Net-Flow EDF & Exogenous Outflow Prefix-Split Wall -/

/-- Remaining divisible debt under causal online EDF driven by an arbitrary time-varying
per-round capacity `cap : Nat → Nat` (e.g., open net flow `cap t = inflow t - outflow t`). -/
def edfRemBeforeVar {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat) :
    Nat → (Fin n → Nat)
  | 0 => fun i => (job i).cost
  | t + 1 => (edfStepUnits job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).1

/-- Causal online EDF payment on round `t` under time-varying per-round capacity `cap`. -/
def edfPayAtVar {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat) (t : Nat) :
    Fin n → Nat :=
  (edfStepUnits job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).2

private theorem edfRemBeforeVarMono {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat) :
    ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ i : Fin n,
      edfRemBeforeVar job cap t₂ i ≤ edfRemBeforeVar job cap t₁ i
  | _, _, hLe, i => by
    induction hLe with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      exact Nat.le_trans
        ((edfStepUnitsProps job m (cap m) (edfRemBeforeVar job cap m) (fun _ => 0)).2.1 i) ih

private theorem edfCumPayVarEq {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat) :
    ∀ (t : Nat) (i : Fin n),
      edfRemBeforeVar job cap t i + sumRange (fun k => edfPayAtVar job cap k i) t = (job i).cost
  | 0, _ => rfl
  | t + 1, i => by
    have hStep := (edfStepUnitsProps job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).1 i
    change edfRemBeforeVar job cap (t + 1) i + edfPayAtVar job cap t i =
      edfRemBeforeVar job cap t i + 0 at hStep
    rw [Nat.add_zero] at hStep
    change edfRemBeforeVar job cap (t + 1) i +
      (sumRange (fun k => edfPayAtVar job cap k i) t + edfPayAtVar job cap t i) = (job i).cost
    rw [Nat.add_comm (sumRange (fun k => edfPayAtVar job cap k i) t) (edfPayAtVar job cap t i),
        ← Nat.add_assoc, hStep]
    exact edfCumPayVarEq job cap t i

/-- Interval-demand feasibility condition under open time-varying per-round capacity `cap`:
for every `[t₁, t₂]`, total demand arriving `≥ t₁` with deadline `≤ t₂` fits in the cumulative
net-flow capacity `∑_{m < t₂ - t₁} cap (t₁ + m)`. -/
def IntervalDemandVarOk {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat) : Prop :=
  ∀ t₁ t₂ : Nat, t₁ ≤ t₂ → intervalDemand job t₁ t₂ ≤ sumRange (fun m => cap (t₁ + m)) (t₂ - t₁)

/-- A valid divisible schedule under open time-varying per-round capacity `cap`. -/
def ValidOnlineVarSchedule {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    (pay : Fin n → Nat → Nat) : Prop :=
  (∀ t, sumFin n (fun i => pay i t) ≤ cap t) ∧
  (∀ i t, t < (job i).arrival → pay i t = 0) ∧
  (∀ i t, (job i).deadline ≤ t → pay i t = 0) ∧
  (∀ i, sumRange (pay i) (job i).deadline = (job i).cost)

/-- Existence of any (possibly clairvoyant) valid schedule under time-varying `cap`. -/
def ExistsValidOnlineVarSchedule {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat) : Prop :=
  ∃ pay : Fin n → Nat → Nat, ValidOnlineVarSchedule job cap pay

private def edfSpentLeVar {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    (D t : Nat) : Nat :=
  sumFin n (fun k => if Nat.ble (job k).deadline D then edfPayAtVar job cap t k else 0)

private def findBusyStartVar {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    (D : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => if Nat.blt (edfSpentLeVar job cap D s) (cap s) then s + 1 else findBusyStartVar job cap D s

private theorem findBusyStartVarProps {n : Nat} (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    (D : Nat) :
    ∀ s : Nat,
      let t₁ := findBusyStartVar job cap D s
      t₁ ≤ s ∧
      (∀ t, t₁ ≤ t → t < s → edfSpentLeVar job cap D t = cap t) ∧
      (t₁ = 0 ∨ edfSpentLeVar job cap D (t₁ - 1) < cap (t₁ - 1))
  | 0 => ⟨Nat.le_refl 0, fun _ _ h => False.elim (Nat.not_lt_zero _ h), Or.inl rfl⟩
  | s + 1 => by
    unfold findBusyStartVar
    cases hLt : Nat.blt (edfSpentLeVar job cap D s) (cap s) with
    | true =>
      exact ⟨Nat.le_refl (s + 1),
        fun t h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
        Or.inr (natBltIff.mp hLt)⟩
    | false =>
      have hIh := findBusyStartVarProps job cap D s
      have hGe : cap s ≤ edfSpentLeVar job cap D s := by
        cases Nat.lt_or_ge (edfSpentLeVar job cap D s) (cap s) with
        | inl h => exact False.elim (Bool.noConfusion (hLt.symm.trans (natBltIff.mpr h)))
        | inr h => exact h
      have hLe : edfSpentLeVar job cap D s ≤ cap s := by
        have hCap := (edfStepUnitsProps job s (cap s) (edfRemBeforeVar job cap s) (fun _ => 0)).2.2.1
        rw [sumFinZero, Nat.zero_add] at hCap
        exact Nat.le_trans
          (sumFinLe fun k => by
            cases Nat.ble (job k).deadline D with
            | false => exact Nat.zero_le _
            | true => exact Nat.le_refl _)
          hCap
      have hEq : edfSpentLeVar job cap D s = cap s := Nat.le_antisymm hLe hGe
      refine ⟨Nat.le_succ_of_le hIh.1, fun t h1 h2 => ?_, hIh.2.2⟩
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with
      | .inl hlt => exact hIh.2.1 t h1 hlt
      | .inr heq => exact heq ▸ hEq

private theorem sumRangeLeFun (f g : Nat → Nat) (hLe : ∀ k, f k ≤ g k) :
    ∀ n : Nat, sumRange f n ≤ sumRange g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumRangeLeFun f g hLe n) (hLe n)

private theorem openTimeVaryingEdfSufficient {n : Nat}
    (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    (hOk : IntervalDemandVarOk job cap) :
    ∀ i : Fin n, edfRemBeforeVar job cap (job i).deadline i = 0 := by
  intro i₀
  cases Nat.eq_zero_or_pos (edfRemBeforeVar job cap (job i₀).deadline i₀) with
  | inl hZ => exact hZ
  | inr hPos =>
    let D := (job i₀).deadline
    let t₁ := findBusyStartVar job cap D D
    have hBusy := findBusyStartVarProps job cap D D
    have ht1LeD : t₁ ≤ D := hBusy.1
    have hBusyEq : ∀ t, t₁ ≤ t → t < D → edfSpentLeVar job cap D t = cap t := hBusy.2.1
    have hBusyStart : t₁ = 0 ∨ edfSpentLeVar job cap D (t₁ - 1) < cap (t₁ - 1) := hBusy.2.2
    have hBeforeZero : ∀ k : Fin n, (job k).deadline ≤ D → (job k).arrival < t₁ →
        edfRemBeforeVar job cap t₁ k = 0 := by
      intro k hDlK hArrLt
      cases hBusyStart with
      | inl hZero =>
        rw [hZero] at hArrLt
        exact False.elim (Nat.not_lt_zero _ hArrLt)
      | inr hNotFull =>
        have ht1Pos : 0 < t₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) hArrLt
        have hArrLe : (job k).arrival ≤ t₁ - 1 := by
          cases ht1Val : t₁ with
          | zero => rw [ht1Val] at ht1Pos; exact False.elim (Nat.not_lt_zero _ ht1Pos)
          | succ m => rw [ht1Val] at hArrLt; exact Nat.le_of_lt_succ hArrLt
        cases Nat.eq_zero_or_pos (edfRemBeforeVar job cap t₁ k) with
        | inl hZ => exact hZ
        | inr hPosK =>
          have hSuccEq : (t₁ - 1) + 1 = t₁ := by
            cases ht1Val : t₁ with
            | zero => rw [ht1Val] at ht1Pos; exact False.elim (Nat.not_lt_zero _ ht1Pos)
            | succ _ => rfl
          have hPosK' : 0 < (edfStepUnits job (t₁ - 1) (cap (t₁ - 1))
              (edfRemBeforeVar job cap (t₁ - 1)) (fun _ => 0)).1 k := by
            change 0 < edfRemBeforeVar job cap ((t₁ - 1) + 1) k
            rw [hSuccEq]
            exact hPosK
          have hSat := edfStepUnitsSaturates job (t₁ - 1) D (cap (t₁ - 1))
            (edfRemBeforeVar job cap (t₁ - 1)) (fun _ => 0) k hArrLe hDlK hPosK'
          have hZeroInit : sumFin n (fun m => if Nat.ble (job m).deadline D then (0 : Nat) else 0) = 0 :=
            (sumFinCongr fun m => by cases Nat.ble (job m).deadline D <;> rfl).trans (sumFinZero n)
          change edfSpentLeVar job cap D (t₁ - 1) =
            sumFin n (fun m => if Nat.ble (job m).deadline D then (0 : Nat) else 0) + cap (t₁ - 1) at hSat
          rw [hZeroInit, Nat.zero_add] at hSat
          rw [hSat] at hNotFull
          exact False.elim (Nat.lt_irrefl _ hNotFull)
    have hi0Arr : t₁ ≤ (job i₀).arrival := by
      cases Nat.lt_or_ge (job i₀).arrival t₁ with
      | inr hGe => exact hGe
      | inl hLt =>
        have hZero := hBeforeZero i₀ (Nat.le_refl D) hLt
        have hMono := edfRemBeforeVarMono job cap ht1LeD i₀
        rw [hZero] at hMono
        exact False.elim (Nat.not_lt_of_ge hMono hPos)
    have hRoundSplit : ∀ m : Nat, m < D - t₁ →
        sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            edfPayAtVar job cap (t₁ + m) k else 0) = cap (t₁ + m) := by
      intro m hm
      have htLtD : t₁ + m < D := by
        have h1 : t₁ + m < t₁ + (D - t₁) := Nat.add_lt_add_left hm t₁
        rw [natAddSubOfLe ht1LeD] at h1
        exact h1
      have hFull := hBusyEq (t₁ + m) (Nat.le_add_right t₁ m) htLtD
      refine Eq.trans ?_ hFull
      unfold edfSpentLeVar
      apply sumFinCongr
      intro k
      cases hDl : Nat.ble (job k).deadline D with
      | false => cases Nat.ble t₁ (job k).arrival <;> rfl
      | true =>
        cases hAr : Nat.ble t₁ (job k).arrival with
        | true => rfl
        | false =>
          have hArrLt : (job k).arrival < t₁ := by
            cases Nat.lt_or_ge (job k).arrival t₁ with
            | inl h => exact h
            | inr h => exact False.elim (Bool.noConfusion (hAr.symm.trans (natBleIff.mpr h)))
          have hZeroT1 : edfRemBeforeVar job cap t₁ k = 0 := hBeforeZero k (natBleIff.mp hDl) hArrLt
          have hZeroNow : edfRemBeforeVar job cap (t₁ + m) k = 0 :=
            Nat.eq_zero_of_le_zero (hZeroT1 ▸ edfRemBeforeVarMono job cap (Nat.le_add_right t₁ m) k)
          have hStepEq := (edfStepUnitsProps job (t₁ + m) (cap (t₁ + m))
            (edfRemBeforeVar job cap (t₁ + m)) (fun _ => 0)).1 k
          change edfRemBeforeVar job cap (t₁ + m + 1) k + edfPayAtVar job cap (t₁ + m) k =
            edfRemBeforeVar job cap (t₁ + m) k + 0 at hStepEq
          rw [hZeroNow, Nat.add_zero] at hStepEq
          have hPayZero : edfPayAtVar job cap (t₁ + m) k = 0 :=
            Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hStepEq))
          exact hPayZero.symm
    have hWorkEq : sumRange (fun m => cap (t₁ + m)) (D - t₁) =
        sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            sumRange (fun m => edfPayAtVar job cap (t₁ + m) k) (D - t₁) else 0) := by
      have h1 : sumRange (fun m => cap (t₁ + m)) (D - t₁) =
          sumRange (fun m => sumFin n (fun k =>
            if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
              edfPayAtVar job cap (t₁ + m) k else 0)) (D - t₁) :=
        sumRangeCongr fun m hm => (hRoundSplit m hm).symm
      rw [h1, ← sumFinSumRangeSwap]
      apply sumFinCongr
      intro k
      cases Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D with
      | true => rfl
      | false =>
        change sumRange (fun _ => 0) (D - t₁) = 0
        exact sumRangeZero (D - t₁)
    have hCostEq : sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            sumRange (fun m => edfPayAtVar job cap (t₁ + m) k) (D - t₁) else 0) +
        sumFin n (fun k =>
          if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
            edfRemBeforeVar job cap D k else 0) =
        intervalDemand job t₁ D := by
      rw [sumFinAdd]
      unfold intervalDemand
      apply sumFinCongr
      intro k
      cases hMask : (Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D) with
      | false => rfl
      | true =>
        have hAr : t₁ ≤ (job k).arrival := by
          cases h1 : Nat.ble t₁ (job k).arrival with
          | true => exact natBleIff.mp h1
          | false => rw [h1] at hMask; exact Bool.noConfusion hMask
        have hPreZero : sumRange (fun t => edfPayAtVar job cap t k) t₁ = 0 := by
          rw [← sumRangeZero t₁]
          apply sumRangeCongr
          intro t ht
          exact (edfStepUnitsProps job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).2.2.2
            (fun _ _ => rfl) k (Nat.lt_of_lt_of_le ht hAr)
        have hSplit := sumRangeSplit (fun t => edfPayAtVar job cap t k) ht1LeD
        rw [hPreZero, Nat.zero_add] at hSplit
        rw [← hSplit, Nat.add_comm]
        exact edfCumPayVarEq job cap D k
    have hRemGePos : 0 < sumFin n (fun k =>
        if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
          edfRemBeforeVar job cap D k else 0) := by
      have hMaskI0 : (Nat.ble t₁ (job i₀).arrival && Nat.ble (job i₀).deadline D) = true := by
        rw [natBleIff.mpr hi0Arr, natBleIff.mpr (Nat.le_refl D)]
        rfl
      have hGe := sumFinGeAt (fun k =>
        if Nat.ble t₁ (job k).arrival && Nat.ble (job k).deadline D then
          edfRemBeforeVar job cap D k else 0) i₀
      rw [hMaskI0] at hGe
      exact Nat.lt_of_lt_of_le hPos hGe
    have hDemandGt : sumRange (fun m => cap (t₁ + m)) (D - t₁) < intervalDemand job t₁ D := by
      rw [← hCostEq, ← hWorkEq]
      exact Nat.lt_add_of_pos_right hRemGePos
    exact False.elim (Nat.not_le_of_gt hDemandGt (hOk t₁ D ht1LeD))

private theorem validVarScheduleImpliesIntervalDemandVarOk {n : Nat}
    (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    {pay : Fin n → Nat → Nat} (hVal : ValidOnlineVarSchedule job cap pay) :
    IntervalDemandVarOk job cap := by
  intro t₁ t₂ ht12
  rcases hVal with ⟨hCap, hArr, hDl, hCost⟩
  unfold intervalDemand
  have hJobEq : ∀ i : Fin n,
      (if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then (job i).cost else 0) =
      (if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then
        sumRange (fun m => pay i (t₁ + m)) (t₂ - t₁) else 0) := by
    intro i
    cases hMask : (Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂) with
    | false => rfl
    | true =>
      have hAr : t₁ ≤ (job i).arrival := by
        cases h1 : Nat.ble t₁ (job i).arrival with
        | true => exact natBleIff.mp h1
        | false => rw [h1] at hMask; exact Bool.noConfusion hMask
      have hDi : (job i).deadline ≤ t₂ := by
        cases h1 : Nat.ble t₁ (job i).arrival with
        | false => rw [h1] at hMask; exact Bool.noConfusion hMask
        | true =>
          rw [h1] at hMask
          exact natBleIff.mp hMask
      have hTailZero : sumRange (fun m => pay i ((job i).deadline + m)) (t₂ - (job i).deadline) = 0 := by
        rw [← sumRangeZero (t₂ - (job i).deadline)]
        apply sumRangeCongr
        intro m _
        exact hDl i ((job i).deadline + m) (Nat.le_add_right _ _)
      have hUpToT2 : sumRange (pay i) t₂ = (job i).cost := by
        rw [sumRangeSplit (pay i) hDi, hTailZero, Nat.add_zero]
        exact hCost i
      have hPreZero : sumRange (pay i) t₁ = 0 := by
        rw [← sumRangeZero t₁]
        apply sumRangeCongr
        intro t ht
        exact hArr i t (Nat.lt_of_lt_of_le ht hAr)
      rw [← hUpToT2, sumRangeSplit (pay i) ht12, hPreZero, Nat.zero_add]
  have hPushIn : ∀ i : Fin n,
      (if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then
        sumRange (fun m => pay i (t₁ + m)) (t₂ - t₁) else 0) =
      sumRange (fun m =>
        if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then pay i (t₁ + m) else 0)
        (t₂ - t₁) := by
    intro i
    cases Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ with
    | true => rfl
    | false =>
      change 0 = sumRange (fun _ => 0) (t₂ - t₁)
      exact (sumRangeZero (t₂ - t₁)).symm
  rw [sumFinCongr hJobEq, sumFinCongr hPushIn, sumFinSumRangeSwap]
  have hStepLe : ∀ m : Nat,
      sumFin n (fun i =>
        if Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ then pay i (t₁ + m) else 0) ≤
        cap (t₁ + m) := by
    intro m
    exact Nat.le_trans
      (sumFinLe fun i => by
        cases Nat.ble t₁ (job i).arrival && Nat.ble (job i).deadline t₂ with
        | false => exact Nat.zero_le _
        | true => exact Nat.le_refl _)
      (hCap (t₁ + m))
  exact sumRangeLeFun _ (fun m => cap (t₁ + m)) hStepLe (t₂ - t₁)

private theorem edfVarFinishedIsValid {n : Nat}
    (job : Fin n → OnlineObligation) (cap : Nat → Nat)
    (hFin : ∀ i : Fin n, edfRemBeforeVar job cap (job i).deadline i = 0) :
    ValidOnlineVarSchedule job cap (fun i t => edfPayAtVar job cap t i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hCap := (edfStepUnitsProps job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).2.2.1
    rw [sumFinZero, Nat.zero_add] at hCap
    exact hCap
  · intro i t ht
    exact (edfStepUnitsProps job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).2.2.2
      (fun _ _ => rfl) i ht
  · intro i t ht
    have hZero : edfRemBeforeVar job cap t i = 0 :=
      Nat.eq_zero_of_le_zero ((hFin i) ▸ edfRemBeforeVarMono job cap ht i)
    have hStepEq := (edfStepUnitsProps job t (cap t) (edfRemBeforeVar job cap t) (fun _ => 0)).1 i
    change edfRemBeforeVar job cap (t + 1) i + edfPayAtVar job cap t i =
      edfRemBeforeVar job cap t i + 0 at hStepEq
    rw [hZero, Nat.add_zero] at hStepEq
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hStepEq))
  · intro i
    have hCum := edfCumPayVarEq job cap (job i).deadline i
    rw [hFin i, Nat.zero_add] at hCum
    exact hCum

/-- Observation prefix of a time-varying `(inflow, outflow)` net-flow stream through round `T`. -/
def flowPrefix : Nat → (Nat → Nat × Nat) → List (Nat × Nat)
  | 0, w => [w 0]
  | T + 1, w => flowPrefix T w ++ [w (T + 1)]

/-- **Open Time-Varying Net-Flow EDF & Exogenous Outflow Prefix-Split Wall
(`openTimeVaryingNetFlowEdfAndExogenousOutflowWall`):**
Drops closed-budget conservation (`cap t ≡ B`) in favor of a per-round, zero-storage open
time-varying net-flow service-capacity stream `netCap t := inflow t - outflow t` (`Nat`
truncating subtraction: when `outflow t > inflow t`, round `t` capacity saturates at `0` with
no negative debt carry-over or inter-round reserve storage):
1. **Exact open net-flow EDF `↔`:** For ANY finite online obligation set `job` and ANY open
   `(inflow, outflow)` stream, causal online EDF finishes every obligation before its deadline
   **iff** `IntervalDemandVarOk job (fun t => inflow t - outflow t)` holds **iff** ANY clairvoyant
   offline valid schedule exists.
2. **Exogenous outflow shock blindness wall (`FiniteLog.PrefixSplit`):** For any nominal inflow
   `0 < B` and any calibration horizon `T`, the healthy open stream `wGood` (`(B, 0)` forever) and
   the shocked stream `wShock` (`(B, 0)` on `0..T`, exogenous outflow `outflow (T + 1) = B` at
   `T + 1`) share the identical `[0..T]` prefix (`PrefixSplit`), refute `ExactPrefixCert`, blind
   every `SoundAlarm`, and render the post-horizon unit obligation `⟨T + 1, 1, T + 2⟩`
   infeasible under `wShock` while feasible under `wGood`. -/
theorem openTimeVaryingNetFlowEdfAndExogenousOutflowWall {n : Nat}
    (job : Fin n → OnlineObligation) (inflow outflow : Nat → Nat) :
    let cap : Nat → Nat := fun t => inflow t - outflow t
    -- (1) Exact open time-varying net-flow EDF biconditional
    ((IntervalDemandVarOk job cap ↔
        (∀ i : Fin n, edfRemBeforeVar job cap (job i).deadline i = 0)) ∧
     ((∀ i : Fin n, edfRemBeforeVar job cap (job i).deadline i = 0) ↔
        ExistsValidOnlineVarSchedule job cap) ∧
     (IntervalDemandVarOk job cap →
        ValidOnlineVarSchedule job cap (fun i t => edfPayAtVar job cap t i))) ∧
    -- (2) Exogenous outflow shock PrefixSplit wall for any B > 0 and horizon T
    (∀ B T : Nat, 0 < B →
      let wGood : Nat → Nat × Nat := fun _ => (B, 0)
      let wShock : Nat → Nat × Nat := fun t => if Nat.ble t T then (B, 0) else (B, B)
      let postJob : Fin 1 → OnlineObligation := fun _ => ⟨T + 1, 1, T + 2⟩
      let D : (Nat → Nat × Nat) → Prop := fun w => w = wGood ∨ w = wShock
      let Feas : (Nat → Nat × Nat) → Prop :=
        fun w => ExistsValidOnlineVarSchedule postJob (fun t => (w t).1 - (w t).2)
      Feas wGood ∧ ¬ Feas wShock ∧
      PrefixSplit flowPrefix D Feas T ∧
      ¬ ExactPrefixCert flowPrefix D Feas T ∧
      (∀ alarm : List (Nat × Nat) → Bool, SoundAlarm flowPrefix D Feas T alarm →
        ∃ b, D b ∧ ¬ Feas b ∧ alarm (flowPrefix T b) = false)) := by
  let cap : Nat → Nat := fun t => inflow t - outflow t
  have h1 : IntervalDemandVarOk job cap → ∀ i : Fin n, edfRemBeforeVar job cap (job i).deadline i = 0 :=
    openTimeVaryingEdfSufficient job cap
  have h2 : (∀ i : Fin n, edfRemBeforeVar job cap (job i).deadline i = 0) →
      ExistsValidOnlineVarSchedule job cap :=
    fun h => ⟨fun i t => edfPayAtVar job cap t i, edfVarFinishedIsValid job cap h⟩
  have h3 : ExistsValidOnlineVarSchedule job cap → IntervalDemandVarOk job cap :=
    fun ⟨_, hVal⟩ => validVarScheduleImpliesIntervalDemandVarOk job cap hVal
  refine ⟨⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨h2, fun h => h1 (h3 h)⟩,
    fun h => edfVarFinishedIsValid job cap (h1 h)⟩, ?_⟩
  intro B T hBPos
  let wGood : Nat → Nat × Nat := fun _ => (B, 0)
  let wShock : Nat → Nat × Nat := fun t => if Nat.ble t T then (B, 0) else (B, B)
  let postJob : Fin 1 → OnlineObligation := fun _ => ⟨T + 1, 1, T + 2⟩
  let D : (Nat → Nat × Nat) → Prop := fun w => w = wGood ∨ w = wShock
  let Feas : (Nat → Nat × Nat) → Prop :=
    fun w => ExistsValidOnlineVarSchedule postJob (fun t => (w t).1 - (w t).2)
  have hFeasGood : Feas wGood := by
    refine ⟨fun _ t => if Nat.beq t (T + 1) then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro t
      change 0 + (if Nat.beq t (T + 1) then 1 else 0) ≤ B - 0
      rw [Nat.zero_add]
      cases Nat.beq t (T + 1) with
      | false => exact Nat.zero_le B
      | true => exact hBPos
    · intro _ t ht
      have hNe : t ≠ T + 1 := Nat.ne_of_lt ht
      dsimp only
      rw [natBeqFalseOfNe hNe]
      rfl
    · intro _ t ht
      have hNe : t ≠ T + 1 := fun heq => by
        rw [heq] at ht
        exact Nat.not_succ_le_self (T + 1) ht
      dsimp only
      rw [natBeqFalseOfNe hNe]
      rfl
    · intro _
      have hPre : sumRange (fun t => if Nat.beq t (T + 1) then 1 else 0) (T + 1) = 0 := by
        refine (sumRangeCongr fun t ht => ?_).trans (sumRangeZero (T + 1))
        rw [natBeqFalseOfNe (Nat.ne_of_lt ht)]
        rfl
      change sumRange (fun t => if Nat.beq t (T + 1) then 1 else 0) (T + 1) +
        (if Nat.beq (T + 1) (T + 1) then 1 else 0) = 1
      rw [hPre, natBeqRefl (T + 1)]
      rfl
  have hNotFeasShock : ¬ Feas wShock := by
    intro ⟨_, hVal⟩
    have hOk := validVarScheduleImpliesIntervalDemandVarOk postJob
      (fun t => (wShock t).1 - (wShock t).2) hVal
    have hAt := hOk (T + 1) (T + 2) (Nat.le_succ (T + 1))
    have hDem : intervalDemand postJob (T + 1) (T + 2) = 1 := by
      change 0 + (if Nat.ble (T + 1) (T + 1) && Nat.ble (T + 2) (T + 2) then 1 else 0) = 1
      rw [natBleIff.mpr (Nat.le_refl (T + 1)), natBleIff.mpr (Nat.le_refl (T + 2))]
      rfl
    have hSuccSub : ∀ n : Nat, (n + 1) - n = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih
    have hSub1 : (T + 2) - (T + 1) = 1 := hSuccSub (T + 1)
    have hBleF : Nat.ble (T + 1) T = false := by
      cases hb : Nat.ble (T + 1) T with
      | false => rfl
      | true => exact False.elim (Nat.not_succ_le_self T (natBleIff.mp hb))
    have hCap0 : (wShock (T + 1)).1 - (wShock (T + 1)).2 = 0 := by
      change (if Nat.ble (T + 1) T then (B, 0) else (B, B)).1 -
             (if Nat.ble (T + 1) T then (B, 0) else (B, B)).2 = 0
      rw [hBleF]
      exact Nat.sub_self B
    rw [hDem, hSub1] at hAt
    change 1 ≤ 0 + ((wShock (T + 1 + 0)).1 - (wShock (T + 1 + 0)).2) at hAt
    rw [Nat.zero_add, Nat.add_zero, hCap0] at hAt
    exact Nat.not_succ_le_zero 0 hAt
  have hPrefEq : ∀ k : Nat, k ≤ T → flowPrefix k wGood = flowPrefix k wShock := by
    intro k hk
    induction k with
    | zero =>
      change [(B, 0)] = [if Nat.ble 0 T then (B, 0) else (B, B)]
      rw [natBleIff.mpr (Nat.zero_le T)]
      rfl
    | succ m ih =>
      change flowPrefix m wGood ++ [(B, 0)] =
        flowPrefix m wShock ++ [if Nat.ble (m + 1) T then (B, 0) else (B, B)]
      rw [ih (Nat.le_trans (Nat.le_succ m) hk), natBleIff.mpr hk]
      rfl
  have hSplit : PrefixSplit flowPrefix D Feas T :=
    ⟨wGood, wShock, Or.inl rfl, Or.inr rfl, hPrefEq T (Nat.le_refl T), hFeasGood, hNotFeasShock⟩
  exact ⟨hFeasGood, hNotFeasShock, hSplit, splitRefutesExactCert hSplit,
    fun alarm hS => splitPassesBad hSplit alarm hS⟩


end OnlineArrival

end Dao.Alignment.Theory.CompatBoundary.OnlineArrival
