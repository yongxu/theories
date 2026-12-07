import Init
import MetamathematicalMinimalBasis.ConstructiveOracleCalibration

/-!
# Dense Rest Calibration: Constructive `EveryRunRests` vs. `NoEndlessFall` (`Row I67`)

Pure `0`-axiom (`[]`, including zero `propext`, zero `Classical.choice`, zero `Quot.sound`),
`Init`-only constructive reverse-mathematics calibration addressing `08-METHOD.md` Item 6
(*"whether rest over every world in given amounts is, constructively, the absence of an endless
fall"*):

1. **Forward Implication (`everyRunRests_implies_noEndlessFall`):**
   Over any type `A` with an irreflexive step comparison `lt`, if every non-increasing run rests
   (`EveryRunRests A lt`), then no run can have an endless strict fall (`NoEndlessFall A lt`).
2. **Dense Halving Counterexample (`dyadic_has_endless_fall`, `dyadic_not_everyRunRests`):**
   Over dyadic halving amounts `2^(-t)` (ordered by exponent `dyadicLt a b := b < a`),
   `dyadicHalvingRun` has an endless strict fall, refuting `EveryRunRests Nat dyadicLt`.
3. **Boolean & Natural-Number Reverse Calibration (`everyRunRests_bool_iff_lpo`,
   `everyRunRests_nat_iff_lpo`):**
   - Constructively (`0` axioms), `NoEndlessFall Bool boolLt` and `NoEndlessFall Nat (· < ·)` BOTH
     hold without any omniscience oracle; moreover `nat_not_not_rests` proves `¬¬ Rests r` for
     every non-increasing `Nat` run by pure `Init` strong induction without `LPO`.
   - Yet asserting `EveryRunRests Bool boolLt` or `EveryRunRests Nat (· < ·)` (turning absence of
     an endless fall into positive stabilization `Rests r`) is **constructively equivalent to
     Bishop's `LPO`**. Thus, over discrete whole amounts, `NoEndlessFall` is constructively true
     while `EveryRunRests` requires `LPO`, separating the two constructively.

## Scope & Limitations (Rule 2)
Proved strictly inside pure `Init` over abstract `NonIncreasingRun A lt` trajectories; empirical
correspondence with physical or financial quantities, unprovability of `LPO` without classical or
computability axioms, and real-analytic convergence remain outside these proofs (`验 ⊭`, `独 ⊭`).
-/

namespace MetamathematicalMinimalBasis
namespace DenseRestCalibration

open ConstructiveOracleCalibration

theorem addSubOfLe : ∀ {a b : Nat}, a ≤ b → a + (b - a) = b
  | 0, b, _ => Nat.zero_add b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h =>
    have ih : a + (b - a) = b := addSubOfLe (Nat.le_of_succ_le_succ h)
    ((congrArg (a + 1 + ·) (Nat.succ_sub_succ b a)).trans (Nat.succ_add a (b - a))).trans
      (congrArg Nat.succ ih)

theorem leSubOfAddLe : ∀ {k T t : Nat}, k + T ≤ t → T ≤ t - k
  | 0, T, t, h => (Nat.sub_zero t).symm ▸ (Nat.zero_add T ▸ h : T ≤ t)
  | k + 1, T, 0, h => absurd (Nat.le_trans (Nat.le_add_right (k + 1) T) h) (Nat.not_succ_le_zero k)
  | k + 1, T, t + 1, h =>
    have hStep : k + T ≤ t := Nat.le_of_succ_le_succ ((Nat.succ_add k T).symm ▸ h)
    (Nat.succ_sub_succ t k).symm ▸ leSubOfAddLe hStep

/-! ## 1. Strict Orders, Non-Increasing Runs, Rest, and Endless Falls -/

set_option genInjectivity false in
/-- Irreflexive and transitive relation representing strict decrease on an amount carrier `A`. -/
structure StrictOrderRel (A : Type) (lt : A → A → Prop) : Prop where
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c

set_option genInjectivity false in
/-- Discrete trajectory whose steps either hold steady or strictly decrease in `lt`. -/
structure NonIncreasingRun (A : Type) (lt : A → A → Prop) where
  val : Nat → A
  step : ∀ t : Nat, val (t + 1) = val t ∨ lt (val (t + 1)) (val t)

/-- A run rests once its value stays constant from some finite horizon `T` onward. -/
def Rests {A : Type} {lt : A → A → Prop} (r : NonIncreasingRun A lt) : Prop :=
  ∃ T : Nat, ∀ t : Nat, T ≤ t → r.val t = r.val T

/-- Every non-increasing run in `(A, lt)` reaches rest at some finite step. -/
def EveryRunRests (A : Type) (lt : A → A → Prop) : Prop :=
  ∀ r : NonIncreasingRun A lt, Rests r

/-- Existence of a non-increasing run that strictly drops infinitely often. -/
def HasEndlessFall (A : Type) (lt : A → A → Prop) : Prop :=
  ∃ r : NonIncreasingRun A lt, ∀ n : Nat, ∃ k : Nat, n < k ∧ lt (r.val k) (r.val n)

/-- Absence of any non-increasing run with an endless strict fall. -/
def NoEndlessFall (A : Type) (lt : A → A → Prop) : Prop :=
  ¬ HasEndlessFall A lt

/-- If a run rests at `T`, it cannot strictly fall past `T` (under irreflexivity). -/
theorem rests_refutes_endless_fall {A : Type} {lt : A → A → Prop}
    (hIrrefl : ∀ a : A, ¬ lt a a) {r : NonIncreasingRun A lt}
    (hRest : Rests r) (hFall : ∀ n : Nat, ∃ k : Nat, n < k ∧ lt (r.val k) (r.val n)) :
    False :=
  match hRest with
  | ⟨T, hStable⟩ =>
    match hFall T with
    | ⟨k, hTk, hLt⟩ =>
      have hEq : r.val k = r.val T := hStable k (Nat.le_of_lt hTk)
      hIrrefl (r.val T) (Eq.subst (motive := fun x => lt x (r.val T)) hEq hLt)

/-- **Forward direction (`everyRunRests_implies_noEndlessFall`, `0` axioms):**
Every run resting implies no endless strict fall under any irreflexive relation `lt`. -/
theorem everyRunRests_implies_noEndlessFall (A : Type) (lt : A → A → Prop)
    (hIrrefl : ∀ a : A, ¬ lt a a) :
    EveryRunRests A lt → NoEndlessFall A lt :=
  fun hEvery ⟨r, hFall⟩ => rests_refutes_endless_fall hIrrefl (hEvery r) hFall

/-! ## 2. Dense Dyadic Halving Counterexample (`2^(-t)`) -/

/-- Dyadic halving order on exponents: `dyadicLt a b` represents `2^(-a) < 2^(-b)`. -/
def dyadicLt (a b : Nat) : Prop :=
  b < a

/-- `dyadicLt` is a strict order on `Nat`. -/
theorem dyadicStrictOrder : StrictOrderRel Nat dyadicLt where
  irrefl a := Nat.lt_irrefl a
  trans _ _ _ h1 h2 := Nat.lt_trans h2 h1

/-- Canonical dyadic halving trajectory `t ↦ 2^(-t)`. -/
def dyadicHalvingRun : NonIncreasingRun Nat dyadicLt where
  val := fun t => t
  step := fun t => .inr (Nat.lt_succ_self t)

/-- Dense dyadic halving exhibits an endless strict fall (`0` axioms). -/
theorem dyadic_has_endless_fall : HasEndlessFall Nat dyadicLt :=
  ⟨dyadicHalvingRun, fun n => ⟨n + 1, Nat.lt_succ_self n, Nat.lt_succ_self n⟩⟩

/-- **Dense Halving Refutes Universal Rest (`dyadic_not_everyRunRests`, `0` axioms):**
Even though dyadic halving stays positive, it never rests. -/
theorem dyadic_not_everyRunRests : ¬ EveryRunRests Nat dyadicLt :=
  fun hEvery => everyRunRests_implies_noEndlessFall Nat dyadicLt (fun a => Nat.lt_irrefl a)
    hEvery dyadic_has_endless_fall

/-! ## 3. Constructive Calibration on Two-Level Boolean Runs -/

/-- Strict order on `Bool` with `false < true`. -/
def boolLt (a b : Bool) : Prop :=
  a = false ∧ b = true

/-- `boolLt` is a strict order on `Bool`. -/
theorem boolStrictOrder : StrictOrderRel Bool boolLt where
  irrefl _ h := Bool.noConfusion (h.1.symm.trans h.2)
  trans _ _ _ h1 h2 := ⟨h1.1, h2.2⟩

/-- In a non-increasing `Bool` run, `false` persists forever once reached. -/
theorem bool_false_persists (r : NonIncreasingRun Bool boolLt) :
    ∀ k m : Nat, r.val k = false → r.val (k + m) = false
  | _, 0, hk => hk
  | k, m + 1, hk =>
    have hPrev : r.val (k + m) = false := bool_false_persists r k m hk
    match r.step (k + m) with
    | .inl hEq => hEq.trans hPrev
    | .inr hLt => hLt.1

theorem bool_false_from (r : NonIncreasingRun Bool boolLt) (k t : Nat)
    (hk : r.val k = false) (hle : k ≤ t) : r.val t = false :=
  have hDiff : k + (t - k) = t := addSubOfLe hle
  Eq.subst (motive := fun x => r.val x = false) hDiff (bool_false_persists r k (t - k) hk)

/-- **Two-Level Runs Have No Endless Fall Without Any Oracle (`bool_noEndlessFall`, `0` axioms).** -/
theorem bool_noEndlessFall : NoEndlessFall Bool boolLt :=
  fun ⟨_, hFall⟩ =>
    match hFall 0 with
    | ⟨k1, _, h1⟩ =>
      match hFall k1 with
      | ⟨_, _, h2⟩ => Bool.noConfusion (h1.1.symm.trans h2.2)

/-- Non-increasing `Bool` run encoding `f : Nat → Bool` via `! (latchTrue f n)`. -/
def boolRunOfStream (f : Nat → Bool) : NonIncreasingRun Bool boolLt where
  val := fun n => ! (latchTrue f n)
  step := fun n =>
    match hLat : latchTrue f n with
    | true =>
      have hNext : latchTrue f (n + 1) = true := latchTrue_monotone f n hLat
      .inl (congrArg (fun b => ! b) hNext)
    | false =>
      match latchTrue f (n + 1) with
      | true => .inr ⟨rfl, rfl⟩
      | false => .inl rfl

theorem boolRunOfStream_rest_to_lpo (f : Nat → Bool) (hRest : Rests (boolRunOfStream f)) :
    (∃ n, f n = true) ∨ (∀ n, f n = false) :=
  match hRest with
  | ⟨T, hT⟩ =>
    match hLatT : latchTrue f T with
    | true =>
      match latchTrue_witness_of_true f T hLatT with
      | ⟨k, _, hfk⟩ => .inl ⟨k, hfk⟩
    | false =>
      .inr fun n =>
        match nat_le_or_gt n T with
        | .inl hLe =>
          match hfn : f n with
          | false => rfl
          | true =>
            have hLatN : latchTrue f n = true := latchTrue_of_true f n hfn
            have hLatAll : ∀ d : Nat, latchTrue f (n + d) = true := fun d => by
              induction d with
              | zero => exact hLatN
              | succ d ih => exact latchTrue_monotone f (n + d) ih
            have hTTrue : latchTrue f T = true :=
              Eq.subst (motive := fun x => latchTrue f x = true)
                (addSubOfLe hLe) (hLatAll (T - n))
            Bool.noConfusion (hTTrue.symm.trans hLatT)
        | .inr hGt =>
          have hEq : (! (latchTrue f n)) = (! (latchTrue f T)) := hT n (Nat.le_of_lt hGt)
          have hNeg : (! (latchTrue f n)) = true :=
            hEq.trans (congrArg (fun b => ! b) hLatT)
          have hLatN : latchTrue f n = false := bool_not_true_eq_false _ hNeg
          match n with
          | 0 => hLatN
          | m + 1 =>
            have hOr : (latchTrue f m || f (m + 1)) = false := hLatN
            match hfm : f (m + 1) with
            | false => rfl
            | true =>
              have hTrue : (latchTrue f m || f (m + 1)) = true :=
                (congrArg (latchTrue f m || ·) hfm).trans (bool_or_true (latchTrue f m))
              Bool.noConfusion (hOr.symm.trans hTrue)

theorem lpo_to_boolRun_rest (hLpo : LPO) (r : NonIncreasingRun Bool boolLt) : Rests r :=
  match h0 : r.val 0 with
  | false =>
    ⟨0, fun t hle => (bool_false_from r 0 t h0 hle).trans h0.symm⟩
  | true =>
    match hLpo (fun n => !(r.val n)) with
    | .inl ⟨k, hk⟩ =>
      have hFalse : r.val k = false := bool_not_true_eq_false _ hk
      ⟨k, fun t hle => (bool_false_from r k t hFalse hle).trans hFalse.symm⟩
    | .inr hAll =>
      ⟨0, fun t _ =>
        have hTrue : r.val t = true := bool_not_false_eq_true _ (hAll t)
        hTrue.trans h0.symm⟩

/-- **Boolean Rest Equivalence (`everyRunRests_bool_iff_lpo`, `0` axioms):**
Every non-increasing `Bool` run rests if and only if `LPO` holds, even though `NoEndlessFall Bool boolLt`
holds constructively without `LPO`. -/
theorem everyRunRests_bool_iff_lpo : EveryRunRests Bool boolLt ↔ LPO :=
  ⟨fun hEvery f => boolRunOfStream_rest_to_lpo f (hEvery (boolRunOfStream f)),
   lpo_to_boolRun_rest⟩

/-! ## 4. Constructive Calibration on Natural-Number Runs (`¬¬ Rests` vs `LPO`) -/

/-- Monotonicity of a non-increasing `Nat` run across arbitrary step intervals. -/
theorem natRun_monotone_from (r : NonIncreasingRun Nat (· < ·)) :
    ∀ k m : Nat, r.val (k + m) ≤ r.val k
  | _, 0 => Nat.le_refl _
  | k, m + 1 =>
    have ih := natRun_monotone_from r k m
    match r.step (k + m) with
    | .inl hEq => Eq.subst (motive := fun x => x ≤ r.val k) hEq.symm ih
    | .inr hLt => Nat.le_trans (Nat.le_of_lt hLt) ih

theorem natRun_monotone (r : NonIncreasingRun Nat (· < ·)) {s t : Nat} (hle : s ≤ t) :
    r.val t ≤ r.val s :=
  Eq.subst (motive := fun x => r.val x ≤ r.val s)
    (addSubOfLe hle) (natRun_monotone_from r s (t - s))

/-- Shift a `Nat` run forward by `k` steps. -/
def shiftNatRun (k : Nat) (r : NonIncreasingRun Nat (· < ·)) :
    NonIncreasingRun Nat (· < ·) where
  val := fun t => r.val (k + t)
  step := fun t =>
    Eq.subst (motive := fun x => r.val x = r.val (k + t) ∨ r.val x < r.val (k + t))
      (Nat.add_assoc k t 1) (r.step (k + t))

theorem rests_of_shiftNatRun (k : Nat) (r : NonIncreasingRun Nat (· < ·))
    (hShift : Rests (shiftNatRun k r)) : Rests r :=
  match hShift with
  | ⟨T, hT⟩ =>
    ⟨k + T, fun t hle =>
      have hSub : T ≤ t - k := leSubOfAddLe hle
      have hEq : r.val (k + (t - k)) = r.val (k + T) := hT (t - k) hSub
      Eq.subst (motive := fun x => r.val x = r.val (k + T)) (addSubOfLe (Nat.le_trans (Nat.le_add_right k T) hle)) hEq⟩

theorem natRun_rests_of_zero {r : NonIncreasingRun Nat (· < ·)} (hz : r.val 0 = 0) :
    Rests r :=
  ⟨0, fun t _ =>
    have hLe : r.val t ≤ 0 := Eq.subst (motive := fun x => r.val t ≤ x) hz (natRun_monotone r (Nat.zero_le t))
    (Nat.eq_zero_of_le_zero hLe).trans hz.symm⟩

theorem natRun_not_not_rests_bound :
    ∀ b : Nat, ∀ r : NonIncreasingRun Nat (· < ·), r.val 0 ≤ b → ¬¬ Rests r
  | 0, _, hLe => fun hNot =>
    hNot (natRun_rests_of_zero (Nat.eq_zero_of_le_zero hLe))
  | b + 1, r, hLe => fun hNot =>
    have hDrop : ¬ (∀ t : Nat, ¬ (r.val t < r.val 0)) := fun hNoDrop =>
      hNot ⟨0, fun t _ =>
        match Nat.lt_or_eq_of_le (natRun_monotone r (Nat.zero_le t)) with
        | .inl hLt => absurd hLt (hNoDrop t)
        | .inr hEq => hEq⟩
    hDrop fun t hLt =>
      have hShiftedLe : (shiftNatRun t r).val 0 ≤ b :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)
      natRun_not_not_rests_bound b (shiftNatRun t r) hShiftedLe
        fun hShiftRest => hNot (rests_of_shiftNatRun t r hShiftRest)

/-- **Double-Negation Stabilization Without Any Oracle (`nat_not_not_rests`, `0` axioms):**
Every non-increasing `Nat` run satisfies `¬¬ Rests r` purely constructively in `Init`. -/
theorem nat_not_not_rests (r : NonIncreasingRun Nat (· < ·)) : ¬¬ Rests r :=
  natRun_not_not_rests_bound (r.val 0) r (Nat.le_refl (r.val 0))

/-- **Natural-Number Runs Have No Endless Fall Without Any Oracle (`nat_noEndlessFall`, `0` axioms).** -/
theorem nat_noEndlessFall : NoEndlessFall Nat (· < ·) :=
  fun ⟨r, hFall⟩ =>
    nat_not_not_rests r fun hRest =>
      rests_refutes_endless_fall Nat.lt_irrefl hRest hFall

/-- Embed a non-increasing `Bool` run into `Nat` (`false ↦ 0`, `true ↦ 1`). -/
def natRunOfBoolRun (r : NonIncreasingRun Bool boolLt) : NonIncreasingRun Nat (· < ·) where
  val := fun t => cond (r.val t) 1 0
  step := fun t =>
    match r.step t with
    | .inl hEq => .inl (congrArg (fun b => cond b 1 0) hEq)
    | .inr hLt =>
      have h0 : cond (r.val (t + 1)) 1 0 = 0 := congrArg (fun b => cond b 1 0) hLt.1
      have h1 : cond (r.val t) 1 0 = 1 := congrArg (fun b => cond b 1 0) hLt.2
      .inr (Eq.subst (motive := fun x => x < cond (r.val t) 1 0) h0.symm
        (Eq.subst (motive := fun y => 0 < y) h1.symm Nat.zero_lt_one))

theorem boolRun_rests_of_natRun (r : NonIncreasingRun Bool boolLt)
    (hNat : Rests (natRunOfBoolRun r)) : Rests r :=
  match hNat with
  | ⟨T, hT⟩ =>
    ⟨T, fun t hle =>
      have hEq : cond (r.val t) 1 0 = cond (r.val T) 1 0 := hT t hle
      match ht : r.val t, hTVal : r.val T with
      | false, false => rfl
      | true, true => rfl
      | false, true =>
        have hContra : (0 : Nat) = 1 :=
          (congrArg (fun b => cond b 1 0) ht).symm.trans (hEq.trans (congrArg (fun b => cond b 1 0) hTVal))
        Nat.noConfusion hContra
      | true, false =>
        have hContra : (1 : Nat) = 0 :=
          (congrArg (fun b => cond b 1 0) ht).symm.trans (hEq.trans (congrArg (fun b => cond b 1 0) hTVal))
        Nat.noConfusion hContra⟩

theorem lpo_to_natRun_rest_bound (hLpo : LPO) :
    ∀ b : Nat, ∀ r : NonIncreasingRun Nat (· < ·), r.val 0 ≤ b → Rests r
  | 0, _, hLe => natRun_rests_of_zero (Nat.eq_zero_of_le_zero hLe)
  | b + 1, r, hLe =>
    match hLpo (fun t => ! leBool (r.val 0) (r.val t)) with
    | .inl ⟨k, hk⟩ =>
      have hLt : r.val k < r.val 0 :=
        (leBool_false_iff (r.val 0) (r.val k)).mp (bool_not_true_eq_false _ hk)
      have hShiftedLe : (shiftNatRun k r).val 0 ≤ b :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)
      rests_of_shiftNatRun k r (lpo_to_natRun_rest_bound hLpo b (shiftNatRun k r) hShiftedLe)
    | .inr hAll =>
      ⟨0, fun t _ =>
        have hGe : r.val 0 ≤ r.val t :=
          (leBool_true_iff (r.val 0) (r.val t)).mp (bool_not_false_eq_true _ (hAll t))
        Nat.le_antisymm (natRun_monotone r (Nat.zero_le t)) hGe⟩

/-- **Natural-Number Rest Equivalence (`everyRunRests_nat_iff_lpo`, `0` axioms):**
Every non-increasing `Nat` run rests if and only if `LPO` holds, whereas `NoEndlessFall Nat (· < ·)`
and `¬¬ Rests r` hold constructively without `LPO`. -/
theorem everyRunRests_nat_iff_lpo : EveryRunRests Nat (· < ·) ↔ LPO :=
  ⟨fun hNat f =>
     (everyRunRests_bool_iff_lpo.mp fun rBool =>
       boolRun_rests_of_natRun rBool (hNat (natRunOfBoolRun rBool))) f,
   fun hLpo r => lpo_to_natRun_rest_bound hLpo (r.val 0) r (Nat.le_refl (r.val 0))⟩

/-! ## 5. Summary Witness (`Gate 3b`-Compliant) -/

/-- Named `Prop` witness packaging the constructive rest-vs-endless-fall calibration. -/
structure DenseRestCalibrationWitness : Prop where
  rest_implies_no_endless_bool : EveryRunRests Bool boolLt → NoEndlessFall Bool boolLt
  rest_implies_no_endless_nat : EveryRunRests Nat (· < ·) → NoEndlessFall Nat (· < ·)
  dyadic_endless : HasEndlessFall Nat dyadicLt
  dyadic_refutes_rest : ¬ EveryRunRests Nat dyadicLt
  bool_no_endless : NoEndlessFall Bool boolLt
  bool_rest_iff_lpo : EveryRunRests Bool boolLt ↔ LPO
  nat_not_not_rests : ∀ r : NonIncreasingRun Nat (· < ·), ¬¬ Rests r
  nat_no_endless : NoEndlessFall Nat (· < ·)
  nat_rest_iff_lpo : EveryRunRests Nat (· < ·) ↔ LPO

/-- **Master Dense Rest Calibration (`dense_rest_calibration_holds`, `0` axioms).** -/
theorem dense_rest_calibration_holds : DenseRestCalibrationWitness where
  rest_implies_no_endless_bool := everyRunRests_implies_noEndlessFall Bool boolLt boolStrictOrder.irrefl
  rest_implies_no_endless_nat := everyRunRests_implies_noEndlessFall Nat (· < ·) Nat.lt_irrefl
  dyadic_endless := dyadic_has_endless_fall
  dyadic_refutes_rest := dyadic_not_everyRunRests
  bool_no_endless := bool_noEndlessFall
  bool_rest_iff_lpo := everyRunRests_bool_iff_lpo
  nat_not_not_rests := nat_not_not_rests
  nat_no_endless := nat_noEndlessFall
  nat_rest_iff_lpo := everyRunRests_nat_iff_lpo

end DenseRestCalibration
end MetamathematicalMinimalBasis
