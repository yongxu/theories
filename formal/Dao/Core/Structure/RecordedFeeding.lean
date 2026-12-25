import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.ReserveDuration

set_option genInjectivity false
set_option autoImplicit false

/-!
# Recorded Feeding Loops, Multi-Part Living as One, and Escalating Draw

**Main theorem.** `lastingCompositionPluralLoop`: in a feeding-closed list whose members each
consume a required balanced condition beyond its starting stock and give nothing back to the
condition they consume, every member is reached from an internal feeding loop between distinct
formations.

**Main theorem.** `loopInTimeWithinCapacity`: in a feeding-closed list whose members each require
a balanced condition with positive individual consumption and stock bounded by `cap` over a long
enough stretch, a strictly time-ordered feeding loop closes within `members.length * (cap + 1)`
steps when the list is inhabited (attained by `loopAtTheBound`).

**Main theorem.** `liveAsOneIffCrossings`: for an inhabited feeding-closed roster of any number of
parts each depending across, living as one holds exactly when every inhabited proper side receives
an in-window feeding from outside it.

**Main theorem.** `halfStands`: under balance with no replenishment, if each step's draw exceeds
everything drawn before it, more than half the starting stock still stands before each draw in the
specified stretch.

Restores core recorded-course results from the archived Becoming/WhatLasts.lean,
Becoming/FiniteCycles.lean (timed returns), Becoming/FoundedWholes.lean, and
Becoming/MutualDependence.lean (balanced escalating draw) modules in `archive/v1-final`, building
on `ReserveDuration.Web`, `ReserveDuration.Flow`, `OrderAndCycles.hasPredecessorsIffReachedFromCycle`,
`Fixpoint.relClosure`, `FiniteLog.memStepsOfBetween`, and `Arithmetic.revisitsWithin`.

1. **Fed from within and static loops** (§1): `FedBy`, `FedFrom`, `Feeds`, `FedClosed`,
   `GivenFromWithin`, `GiversSupported`, `withinJointOfStockLt`, `givenFromWithinOfStockLt`,
   `GivenFromWithin.supportedGiverLocal`, `membersGivenFromWithin`, `membersHaveSupportedGivers`, `membersFedByOtherKinds`,
   `membersFedByOthers`, `lastingCompositionFedFromALoop`, `lastingCompositionKindsLoop`,
   `lastingCompositionPluralLoop`, and `lastingCompositionTwoNeeds`.
2. **Timed feeding loops within capacity** (§2): `PredecessorsWithin`, `traceBack`,
   `returnsInTime`, `returnsWithin`, `FeedsBefore`, `LoopInTime`, `predecessorsWithinOfFed`,
   `keepsOfCapped`, `loopInTimeWithin`, `loopInTimeWithinCapacity`, and the exact-bound witness
   `Rotation` (`loopsNotSooner` and `loopAtTheBound`).
3. **Many parts living as one** (§3): `givenBy`, `givenAcross`, `takenOwn`, `takenAcross`,
   `boundaryMarginIff`, `netImportIff`, `UsedBy`, `DependsAcross`, `LastsApart`, `LiveAsOne`,
   `oneOnIffCrosses`, `liveAsOneIffCrossings`, `liveAsOneOfShortSides`, and `acrossLoop`.
4. **Balanced escalating draw** (§4): `drawnBefore`, `powLeDrawnBefore`, `levelAddDrawn`,
   `drawnWithin`, `halfStands`, `doublingNeeds`, and the `DoublingDraw` witness (`halfThenNone`).

What was intentionally omitted from the archive: multi-scale whole-flow regrouping, certified-drain
dichotomies, coupling-strength exponential bounds, and narrative witnesses beyond `Rotation` and
`DoublingDraw`.
-/

namespace Dao.Core.Structure.RecordedFeeding

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Structure.ReserveDuration

universe u v

/-! ## 0. Small constructive helpers -/

private theorem addLeftCancel : ∀ {k a b : Nat}, k + a = k + b → a = b
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | k + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact addLeftCancel (Nat.succ.inj h)

private theorem leOfAddLeAddLeft {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b :=
  match k, h with
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact leOfAddLeAddLeft (Nat.le_of_succ_le_succ h)

private theorem eqZeroOfNotPos {n : Nat} (h : ¬ 0 < n) : n = 0 :=
  match n, h with
  | 0, _ => rfl
  | k + 1, h => False.elim (h (Nat.succ_pos k))

private theorem addSubCancelNat (a : Nat) : ∀ b : Nat, a + b - b = a
  | 0 => rfl
  | b + 1 => by
    rw [Nat.add_succ, Nat.succ_sub_succ]
    exact addSubCancelNat a b

private theorem subAddCancelNat : ∀ {a b : Nat}, b ≤ a → a - b + b = a
  | a, 0, _ => rfl
  | 0, b + 1, h => False.elim (Nat.not_succ_le_zero b h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_succ]
    exact congrArg Nat.succ (subAddCancelNat (Nat.le_of_succ_le_succ h))

private theorem subSuccAddOne {a b : Nat} (h : b < a) : a - (b + 1) + 1 = a - b :=
  match a, b, h with
  | a + 1, 0, _ => by
    rw [Nat.succ_sub_succ, Nat.sub_zero, Nat.sub_zero]
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact subSuccAddOne (Nat.le_of_succ_le_succ h)

private theorem ltOfMulLtMulRight {a b v : Nat} (h : a * v < b * v) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl lt => lt
  | .inr ge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right v ge) h)

private theorem neOfGt {a b : Nat} (h : b < a) : a ≠ b :=
  fun eq => Nat.lt_irrefl b (eq ▸ h)

private theorem leIffOfBalance4 {S₁ S₀ T₁ T₂ G₁ G₂ L M : Nat}
    (bal : S₁ + (T₁ + T₂) = S₀ + (G₁ + G₂)) :
    S₁ + (L + T₂) ≤ S₀ + G₂ + M ↔ G₁ + L ≤ T₁ + M := by
  have hShift : S₁ + (L + T₂) + T₁ = S₀ + G₂ + (G₁ + L) := by
    calc S₁ + (L + T₂) + T₁
        = S₁ + (L + T₂ + T₁) := Nat.add_assoc _ _ _
      _ = S₁ + (T₁ + (L + T₂)) := congrArg (S₁ + ·) (Nat.add_comm (L + T₂) T₁)
      _ = S₁ + (T₁ + (T₂ + L)) := congrArg (S₁ + ·) (congrArg (T₁ + ·) (Nat.add_comm L T₂))
      _ = S₁ + ((T₁ + T₂) + L) := congrArg (S₁ + ·) (Nat.add_assoc T₁ T₂ L).symm
      _ = (S₁ + (T₁ + T₂)) + L := (Nat.add_assoc _ _ _).symm
      _ = (S₀ + (G₁ + G₂)) + L := congrArg (· + L) bal
      _ = (S₀ + (G₂ + G₁)) + L := congrArg (· + L) (congrArg (S₀ + ·) (Nat.add_comm G₁ G₂))
      _ = ((S₀ + G₂) + G₁) + L := congrArg (· + L) (Nat.add_assoc S₀ G₂ G₁).symm
      _ = (S₀ + G₂) + (G₁ + L) := Nat.add_assoc (S₀ + G₂) G₁ L
  constructor
  · intro h
    have h1 : S₀ + G₂ + (G₁ + L) ≤ S₀ + G₂ + (T₁ + M) := by
      rw [← hShift]
      have h2 : S₀ + G₂ + (T₁ + M) = S₀ + G₂ + M + T₁ := by
        rw [Nat.add_comm T₁ M, ← Nat.add_assoc]
      rw [h2]
      exact Nat.add_le_add_right h T₁
    exact leOfAddLeAddLeft h1
  · intro h
    have h1 : S₁ + (L + T₂) + T₁ ≤ S₀ + G₂ + M + T₁ := by
      rw [hShift]
      have h2 : S₀ + G₂ + M + T₁ = S₀ + G₂ + (T₁ + M) := by
        rw [Nat.add_assoc, Nat.add_comm M T₁]
      rw [h2]
      exact Nat.add_le_add_left h (S₀ + G₂)
    exact leOfAddLeAddLeft (by rw [Nat.add_comm T₁ _, Nat.add_comm T₁ _]; exact h1)

private theorem totalSwap {α β : Type} (f : α → β → Nat) :
    ∀ (xs : List α) (ys : List β),
      total xs (fun x => total ys (fun y => f x y)) =
        total ys (fun y => total xs (fun x => f x y))
  | [], ys => (totalZero ys).symm
  | x :: xs, ys => by
    show total ys (f x) + total xs (fun x' => total ys (f x')) =
      total ys (fun y => f x y + total xs (fun x' => f x' y))
    rw [totalSwap f xs ys, totalAdd]

private theorem existsBelowDec {P : Nat → Prop} (dec : ∀ k, Decidable (P k)) :
    ∀ n : Nat, (∃ k, k < n ∧ P k) ∨ (∀ k, k < n → ¬ P k)
  | 0 => .inr fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  | n + 1 => match existsBelowDec dec n with
    | .inl ⟨k, lt, pk⟩ => .inl ⟨k, Nat.lt_succ_of_lt lt, pk⟩
    | .inr noneBefore => match dec n with
      | .isTrue pn => .inl ⟨n, Nat.lt_succ_self n, pn⟩
      | .isFalse npn => .inr fun k lt =>
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with
        | .inl hk => noneBefore k hk
        | .inr heq => heq ▸ npn

private theorem decideSomeList {α : Type} {p : α → Prop} (dec : ∀ a, Decidable (p a)) :
    ∀ xs : List α, (∃ x, x ∈ xs ∧ p x) ∨ (∀ x, x ∈ xs → ¬ p x)
  | [] => .inr fun _ mem => nomatch mem
  | x :: xs => match dec x with
    | .isTrue hx => .inl ⟨x, .head _, hx⟩
    | .isFalse hnx => match decideSomeList dec xs with
      | .inl ⟨y, mem, hy⟩ => .inl ⟨y, .tail _ mem, hy⟩
      | .inr noneRest => .inr fun y mem => match memConsCases mem with
        | .inl heq => heq ▸ hnx
        | .inr hrest => noneRest y hrest

private theorem totalSingle {l : List Nat} {x : Nat} (nodup : l.Nodup) (hx : x ∈ l) (v : Nat) :
    total l (fun y => if y = x then v else 0) = v := by
  cases nodup with
  | nil => nomatch hx
  | @cons a as hNotMem hRestNodup =>
    cases memConsCases hx with
    | inl heq =>
      have hRest : total as (fun y => if y = x then v else 0) = 0 :=
        totalEqZero fun y hy => by
          cases Nat.decEq y x with
          | isTrue hEq => exact False.elim (hNotMem y hy (hEq.trans heq).symm)
          | isFalse hNe => rw [if_neg hNe]
      show (if a = x then v else 0) + total as (fun y => if y = x then v else 0) = v
      rw [if_pos heq.symm, hRest, Nat.add_zero]
    | inr hTail =>
      have hNe : a ≠ x := fun hEq => hNotMem x hTail hEq
      show (if a = x then v else 0) + total as (fun y => if y = x then v else 0) = v
      rw [if_neg hNe, Nat.zero_add, totalSingle hRestNodup hTail v]

private theorem uptoLt : ∀ {n j : Nat}, j ∈ upto n → j < n
  | 0, _, h => nomatch h
  | n + 1, _, h =>
    match memConsCases h with
    | .inl heq => heq ▸ Nat.lt_succ_self n
    | .inr htail => Nat.lt_succ_of_lt (uptoLt htail)

private theorem uptoNodup : ∀ n : Nat, (upto n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 =>
    List.Pairwise.cons
      (fun y hy hEq => by
        have hY : y < n := uptoLt hy
        rw [← hEq] at hY
        exact Nat.lt_irrefl n hY)
      (uptoNodup n)

/-! ## 1. Fed from within and static feeding loops -/

section Feeding

variable {F C : Type}

/-- At one step, `b.1` feeds `a.1` by giving positively to a condition `a.1` requires there. -/
def FedBy (L : Flow F C) (W : Web F C) (a b : F × Nat) : Prop :=
  a.2 = b.2 ∧ ∃ c, W.requires a.2 a.1 c ∧ b.1 ∈ L.present a.2 ∧ 0 < L.give a.2 b.1 c

/-- At some step, `g` feeds `f`. -/
def FedFrom (L : Flow F C) (W : Web F C) (f g : F) : Prop :=
  ∃ t, FedBy L W (f, t) (g, t)

/-- Feeding edge pointing from giver `g` to receiver `f`. -/
def Feeds (L : Flow F C) (W : Web F C) (g f : F) : Prop :=
  FedFrom L W f g

/-- A region `P` contains every giver that feeds any of its members. -/
def FedClosed (L : Flow F C) (W : Web F C) (P : F → Prop) : Prop :=
  ∀ f g, P f → FedFrom L W f g → P g

/-- A region `P` contains every giver that feeds any of its members at step `t`. -/
def FedClosedAt (L : Flow F C) (W : Web F C) (P : F → Prop) (t : Nat) : Prop :=
  ∀ f g, P f → FedBy L W (f, t) (g, t) → P g

/-- Formation `g` is present and gives a positive amount to `c` at step `t`. -/
def GivesAt (L : Flow F C) (g : F) (c : C) (t : Nat) : Prop :=
  g ∈ L.present t ∧ 0 < L.give t g c

/-- At step `t`, giving to `c` covers what is taken from `c`. -/
def WithinJoint (L : Flow F C) (t : Nat) (c : C) : Prop :=
  L.taken t c ≤ L.given t c

/-- Some member of `members`, present during `[T, T + n)`, gives positively to `c`. -/
def GivenFromWithin (L : Flow F C) (members : List F) (c : C) (T n : Nat) : Prop :=
  ∃ k, k < n ∧ ∃ f, f ∈ members ∧ f ∈ L.present (T + k) ∧ 0 < L.give (T + k) f c

/-- Over `n` balanced steps where uptake strictly exceeds giving at every step, the level falls by
at least `n`. -/
theorem excessBoundedAt {L : Flow F C} {W : Web F C} {c : C} {T : Nat} :
    ∀ n : Nat,
      (∀ k, k < n → L.BalancesOn W [c] (T + k)) →
      (∀ k, k < n → L.given (T + k) c < L.taken (T + k) c) →
      W.level (T + n) c + n ≤ W.level T c
  | 0, _, _ => Nat.le_refl _
  | n + 1, bal, short => by
    have ih := excessBoundedAt n
      (fun k hk => bal k (Nat.lt_succ_of_lt hk))
      (fun k hk => short k (Nat.lt_succ_of_lt hk))
    have hStep : W.level (T + n + 1) c + L.taken (T + n) c =
        W.level (T + n) c + L.given (T + n) c :=
      bal n (Nat.lt_succ_self n) c (.head [])
    have hDrop : W.level (T + n + 1) c + 1 ≤ W.level (T + n) c :=
      leOfAddLeAddLeft (k := L.given (T + n) c) (by
        have h1 : L.given (T + n) c + (W.level (T + n + 1) c + 1) ≤
            W.level (T + n + 1) c + L.taken (T + n) c := by
          have hL : L.given (T + n) c + (W.level (T + n + 1) c + 1) =
              W.level (T + n + 1) c + (L.given (T + n) c + 1) := by
            rw [Nat.add_comm (L.given (T + n) c), Nat.add_assoc, Nat.add_comm 1]
          rw [hL]
          exact Nat.add_le_add_left (short n (Nat.lt_succ_self n)) (W.level (T + n + 1) c)
        rw [hStep, Nat.add_comm (W.level (T + n) c)] at h1
        exact h1)
    calc W.level (T + (n + 1)) c + (n + 1)
        = W.level (T + n + 1) c + (1 + n) := by
          rw [← Nat.add_assoc T n 1, Nat.add_comm n 1]
      _ = (W.level (T + n + 1) c + 1) + n := (Nat.add_assoc _ _ _).symm
      _ ≤ W.level (T + n) c + n := Nat.add_le_add_right hDrop n
      _ ≤ W.level T c := ih

/-- Family version of `excessBoundedAt`. -/
theorem familyExcessBoundedAt {L : Flow F C} {W : Web F C} {cs : List C} {T : Nat} :
    ∀ n : Nat,
      (∀ k, k < n → L.BalancesOn W cs (T + k)) →
      (∀ k, k < n → L.replenishment cs (T + k) < L.uptake cs (T + k)) →
      W.stock cs (T + n) + n ≤ W.stock cs T
  | 0, _, _ => Nat.le_refl _
  | n + 1, bal, short => by
    have ih := familyExcessBoundedAt n
      (fun k hk => bal k (Nat.lt_succ_of_lt hk))
      (fun k hk => short k (Nat.lt_succ_of_lt hk))
    have hStep : W.stock cs (T + n + 1) + L.uptake cs (T + n) =
        W.stock cs (T + n) + L.replenishment cs (T + n) :=
      Flow.balancesOnOver (bal n (Nat.lt_succ_self n))
    have hDrop : W.stock cs (T + n + 1) + 1 ≤ W.stock cs (T + n) :=
      leOfAddLeAddLeft (k := L.replenishment cs (T + n)) (by
        have h1 : L.replenishment cs (T + n) + (W.stock cs (T + n + 1) + 1) ≤
            W.stock cs (T + n + 1) + L.uptake cs (T + n) := by
          have hL : L.replenishment cs (T + n) + (W.stock cs (T + n + 1) + 1) =
              W.stock cs (T + n + 1) + (L.replenishment cs (T + n) + 1) := by
            rw [Nat.add_comm (L.replenishment cs (T + n)), Nat.add_assoc, Nat.add_comm 1]
          rw [hL]
          exact Nat.add_le_add_left (short n (Nat.lt_succ_self n)) (W.stock cs (T + n + 1))
        rw [hStep, Nat.add_comm (W.stock cs (T + n))] at h1
        exact h1)
    calc W.stock cs (T + (n + 1)) + (n + 1)
        = W.stock cs (T + n + 1) + (1 + n) := by
          rw [← Nat.add_assoc T n 1, Nat.add_comm n 1]
      _ = (W.stock cs (T + n + 1) + 1) + n := (Nat.add_assoc _ _ _).symm
      _ ≤ W.stock cs (T + n) + n := Nat.add_le_add_right hDrop n
      _ ≤ W.stock cs T := ih

/-- On a balanced stretch losing less than one unit per step on average, some step's giving covers
its uptake (constructive bounded search using `Nat.decLe`). -/
theorem withinJointOfStockLt {L : Flow F C} {W : Web F C} {c : C} {T n : Nat}
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (beyond : W.level T c < W.level (T + n) c + n) :
    ∃ k, k < n ∧ WithinJoint L (T + k) c :=
  match existsBelowDec (fun k => Nat.decLe (L.taken (T + k) c) (L.given (T + k) c)) n with
  | .inl ⟨k, below, within⟩ => ⟨k, below, within⟩
  | .inr absent => False.elim (Nat.not_le_of_lt beyond (excessBoundedAt n balances
      fun k below => Nat.lt_of_not_ge (absent k below)))

/-- In a feeding-closed list, every present giver to a condition required by a member is a member
and feeds it. -/
theorem giverWithin {L : Flow F C} {W : Web F C} {members : List F} {g : F} {c : C}
    (closed : FedClosed L W (fun f => f ∈ members)) (member : g ∈ members) {t : Nat}
    {f : F} (requires : W.requires t g c) (present : f ∈ L.present t) (gives : 0 < L.give t f c) :
    f ∈ members ∧ Feeds L W f g :=
  have fed : FedFrom L W g f := ⟨t, rfl, c, requires, present, gives⟩
  ⟨closed g f member fed, fed⟩

/-- A feeding-closed list gives to a required balanced condition with positive uptake whenever the
ending level plus the stretch length exceeds the starting level. -/
theorem givenFromWithinOfStockLt {L : Flow F C} {W : Web F C} {members : List F} {g : F} {c : C}
    {T n : Nat}
    (closed : FedClosed L W (fun f => f ∈ members))
    (member : g ∈ members) (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (requires : ∀ k, k < n → W.requires (T + k) g c)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) c)
    (beyond : W.level T c < W.level (T + n) c + n) :
    GivenFromWithin L members c T n :=
  match withinJointOfStockLt balances beyond with
  | ⟨k, below, within⟩ =>
    match totalPos (L.present (T + k)) (Nat.lt_of_lt_of_le (uptake k below) within) with
    | ⟨f, present, gives⟩ =>
      ⟨k, below, f, (giverWithin closed member (requires k below) present gives).1, present, gives⟩

/-- Every present formation giving positively to `c` at step `t` is supported at step `t`. -/
def GiversSupported (L : Flow F C) (W : Web F C) (t : Nat) (c : C) : Prop :=
  ∀ g, g ∈ L.present t → 0 < L.give t g c → W.Supported t g

/-- Under window-local support of all present givers to `c` during `[T, T + n)`, the internal
giver witnessed by `GivenFromWithin` is supported when it gives. -/
theorem GivenFromWithin.supportedGiverLocal {L : Flow F C} {W : Web F C} {members : List F} {c : C}
    {T n : Nat} (given : GivenFromWithin L members c T n)
    (supported : ∀ k, k < n → GiversSupported L W (T + k) c) :
    ∃ k, k < n ∧ ∃ g, g ∈ members ∧ g ∈ L.present (T + k) ∧ 0 < L.give (T + k) g c ∧
      W.Supported (T + k) g :=
  match given with
  | ⟨k, below, g, member, present, gives⟩ =>
    ⟨k, below, g, member, present, gives, supported k below g present gives⟩

/-- Stronger global corollary: under `Acting` and `Dependent`, the internal giver witnessed by
`GivenFromWithin` is both active and supported when it gives. -/
theorem GivenFromWithin.supportedGiver {L : Flow F C} {W : Web F C} {members : List F} {c : C}
    {T n : Nat} (given : GivenFromWithin L members c T n)
    (acting : L.Acting W) (dependent : W.Dependent) :
    ∃ k, k < n ∧ ∃ g, g ∈ members ∧ g ∈ L.present (T + k) ∧ 0 < L.give (T + k) g c ∧
      W.active (T + k) g ∧ W.Supported (T + k) g :=
  match given with
  | ⟨k, below, g, member, present, gives⟩ =>
    have active := acting (T + k) g c present gives
    ⟨k, below, g, member, present, gives, active, dependent (T + k) g active⟩

/-- A member requiring `c` throughout the stretch gets an internal feeder of another kind when no
member of `f`'s kind gives to `c` during `[T, T + n)`. -/
theorem GivenFromWithin.otherKindFeeder {L : Flow F C} {W : Web F C} {members : List F} {c : C}
    {T n : Nat} {K : Type} (kind : F → K)
    (given : GivenFromWithin L members c T n) {f : F}
    (requires : ∀ k, k < n → W.requires (T + k) f c)
    (noReturn : ∀ g ∈ members, kind g = kind f → ∀ k, k < n → L.give (T + k) g c = 0) :
    ∃ g, g ∈ members ∧ kind g ≠ kind f ∧ Feeds L W g f :=
  match given with
  | ⟨k, below, g, member, present, gives⟩ =>
    ⟨g, member,
     fun same => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le gives
       (Nat.le_of_eq (noReturn g member same k below))),
     ⟨T + k, rfl, c, requires k below, present, gives⟩⟩

/-- Special case of `otherKindFeeder` with each formation as its own kind. -/
theorem GivenFromWithin.otherFeeder {L : Flow F C} {W : Web F C} {members : List F} {c : C}
    {T n : Nat} (given : GivenFromWithin L members c T n) {f : F}
    (requires : ∀ k, k < n → W.requires (T + k) f c)
    (noReturn : ∀ k, k < n → L.give (T + k) f c = 0) :
    ∃ g, g ∈ members ∧ g ≠ f ∧ Feeds L W g f :=
  given.otherKindFeeder id requires fun g _ same k below => by
    change g = f at same
    rw [same]
    exact noReturn k below

section Lasting

variable {L : Flow F C} {W : Web F C} {members : List F} {T : Nat}
variable (need : F → C) (length : F → Nat)
variable (closed : FedClosed L W (fun f => f ∈ members))
variable (balances : ∀ f ∈ members, ∀ k, k < length f → L.BalancesOn W [need f] (T + k))
variable (consumes : ∀ f ∈ members, ∀ k, k < length f →
  W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
variable (beyond : ∀ f ∈ members, W.level T (need f) < W.level (T + length f) (need f) + length f)

include closed balances consumes beyond in
/-- Each member consuming a required balanced condition beyond its starting stock has an internal
feeder in `members`. -/
theorem membersGivenFromWithin :
    ∀ f ∈ members, GivenFromWithin L members (need f) T (length f) ∧
      ∃ g, g ∈ members ∧ Feeds L W g f :=
  fun f member =>
    have given := givenFromWithinOfStockLt closed member (balances f member)
      (fun k below => (consumes f member k below).1)
      (fun k below => totalPosOfMem (consumes f member k below).2.1 (consumes f member k below).2.2)
      (beyond f member)
    match given with
    | ⟨k, below, g, gMem, present, gives⟩ =>
      ⟨⟨k, below, g, gMem, present, gives⟩,
       g, gMem, ⟨T + k, rfl, need f, (consumes f member k below).1, present, gives⟩⟩

include closed balances consumes beyond in
/-- Under `Acting` and `Dependent`, each such member's internal feeder is supported when it gives. -/
theorem membersHaveSupportedGivers (acting : L.Acting W) (dependent : W.Dependent) :
    ∀ f ∈ members, ∃ k, k < length f ∧ ∃ g, g ∈ members ∧ g ∈ L.present (T + k) ∧
      0 < L.give (T + k) g (need f) ∧ W.active (T + k) g ∧ W.Supported (T + k) g :=
  fun f member =>
    (membersGivenFromWithin need length closed balances consumes beyond f member).1.supportedGiver
      acting dependent

include closed balances consumes beyond in
/-- If no member of a kind gives to the condition consumed by a member of that kind on its stretch,
each member is fed by a member of another kind. -/
theorem membersFedByOtherKinds {K : Type} (kind : F → K)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, kind g = kind f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0) :
    HasPredecessors members (fun g f => kind g ≠ kind f ∧ Feeds L W g f) :=
  fun f member =>
    match (membersGivenFromWithin need length closed balances consumes beyond f member).1.otherKindFeeder
        kind (fun k below => (consumes f member k below).1) (noReturn f member) with
    | ⟨g, gMem, apart, feeds⟩ => ⟨g, gMem, apart, feeds⟩

include closed balances consumes beyond in
/-- If no member gives back to the condition it consumes on its stretch, each member is fed by a
different member. -/
theorem membersFedByOthers
    (noReturn : ∀ f ∈ members, ∀ k, k < length f → L.give (T + k) f (need f) = 0) :
    HasPredecessors members (fun g f => g ≠ f ∧ Feeds L W g f) :=
  membersFedByOtherKinds need length closed balances consumes beyond id
    fun f member g _ same k below => by
      change g = f at same
      rw [same]
      exact noReturn f member k below

include closed balances consumes beyond in
/-- In a feeding-closed list whose members consume required balanced conditions beyond their
starting stocks, every member is reached from an internal feeding loop. -/
theorem lastingCompositionFedFromALoop :
    ∀ f ∈ members, ∃ c, PathIn members (Feeds L W) c c ∧ PathIn members (Feeds L W) c f :=
  hasPredecessorsIffReachedFromCycle.mp fun f member =>
    (membersGivenFromWithin need length closed balances consumes beyond f member).2

include closed balances consumes beyond in
/-- Kind form of `lastingCompositionPluralLoop`: every member is reached from an internal loop
whose consecutive edges change kind. -/
theorem lastingCompositionKindsLoop {K : Type} (kind : F → K)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, kind g = kind f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0) :
    let edge := fun g f => kind g ≠ kind f ∧ Feeds L W g f
    ∀ f ∈ members, ∃ c, PathIn members edge c c ∧ PathIn members edge c f :=
  hasPredecessorsIffReachedFromCycle.mp
    (membersFedByOtherKinds need length closed balances consumes beyond kind noReturn)

include closed balances consumes beyond in
/-- In a feeding-closed list whose members consume required balanced conditions beyond their
starting stocks and give nothing back to the condition they consume, every member is reached from
an internal feeding loop between distinct formations. -/
theorem lastingCompositionPluralLoop
    (noReturn : ∀ f ∈ members, ∀ k, k < length f → L.give (T + k) f (need f) = 0) :
    let edge := fun g f => g ≠ f ∧ Feeds L W g f
    ∀ f ∈ members, ∃ c, PathIn members edge c c ∧ PathIn members edge c f :=
  hasPredecessorsIffReachedFromCycle.mp
    (membersFedByOthers need length closed balances consumes beyond noReturn)

include closed balances consumes beyond in
/-- If no member gives to the condition it consumes on the stretch of a member consuming the same
one, a nonempty list contains two members consuming different conditions. -/
theorem lastingCompositionTwoNeeds
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, need g = need f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0)
    (nonempty : members ≠ []) :
    ∃ f g, f ∈ members ∧ g ∈ members ∧ need g ≠ need f :=
  match members, nonempty with
  | [], absent => absurd rfl absent
  | f :: _, _ =>
    match membersFedByOtherKinds need length closed balances consumes beyond need noReturn
        f (.head _) with
    | ⟨g, listed, apart, _⟩ => ⟨f, g, .head _, listed, apart⟩

end Lasting

end Feeding

/-! ## 2. Timed feeding loops within capacity and exact bound -/

section InTime

variable {α : Type u}

/-- Every member of `xs`, at each step from `T + w` through `T + N`, has a listed predecessor
within the preceding `w` steps. -/
def PredecessorsWithin (xs : List α) (Q : α × Nat → α × Nat → Prop) (T N w : Nat) : Prop :=
  ∀ x, x ∈ xs → ∀ t, T + w ≤ t → t ≤ T + N →
    ∃ y s, y ∈ xs ∧ s < t ∧ t ≤ s + w ∧ Q (y, s) (x, t)

/-- Trace `n` backward links from `(x, t)` along strictly time-increasing predecessors. -/
theorem traceBack {xs : List α} {Q : α × Nat → α × Nat → Prop} {T N w : Nat}
    (pred : PredecessorsWithin xs Q T N w) :
    ∀ (n : Nat) (x : α) (t : Nat), x ∈ xs → T + n * w ≤ t → t ≤ T + N →
      ∃ h : Nat → α × Nat,
        h 0 = (x, t) ∧
        (∀ i, i ≤ n → (h i).1 ∈ xs ∧ t ≤ (h i).2 + i * w) ∧
        (∀ i, i < n → Q (h (i + 1)) (h i) ∧ (h (i + 1)).2 < (h i).2)
  | 0, x, t, member, _, _ =>
    ⟨fun _ => (x, t), rfl,
     fun _ _ => ⟨member, Nat.le_add_right t _⟩,
     fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | n + 1, x, t, member, late, within => by
    have hStep : T + w ≤ t := by
      have hMul : w ≤ (n + 1) * w := by
        rw [Nat.succ_mul]
        exact Nat.le_add_left w (n * w)
      exact Nat.le_trans (Nat.add_le_add_left hMul T) late
    obtain ⟨y, s, yMem, before, near, edge⟩ := pred x member t hStep within
    have lateS : T + n * w ≤ s := by
      have h1 : T + n * w + w ≤ t := by
        rw [Nat.add_assoc, ← Nat.succ_mul]
        exact late
      exact leOfAddLeAddLeft (k := w) (by
        rw [Nat.add_comm w (T + n * w), Nat.add_comm w s]
        exact Nat.le_trans h1 near)
    have withinS : s ≤ T + N := Nat.le_trans (Nat.le_of_lt before) within
    obtain ⟨h, start, held, steps⟩ := traceBack pred n y s yMem lateS withinS
    refine ⟨fun i => match i with | 0 => (x, t) | i + 1 => h i, rfl, ?_, ?_⟩
    · intro i le
      cases i with
      | zero => exact ⟨member, Nat.le_add_right t _⟩
      | succ i =>
        have bound := held i (Nat.le_of_succ_le_succ le)
        refine ⟨bound.1, ?_⟩
        show t ≤ (h i).2 + (i + 1) * w
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.le_trans near (Nat.add_le_add_right bound.2 w)
    · intro i below
      cases i with
      | zero =>
        show Q (h 0) (x, t) ∧ (h 0).2 < t
        rw [start]
        exact ⟨edge, before⟩
      | succ i => exact steps i (Nat.lt_of_succ_lt_succ below)

private theorem edgeReachMono {β : Type u} {R R' : β → β → Prop}
    (sub : ∀ a b, R a b → R' a b) {a b : β} : EdgeReach R a b → EdgeReach R' a b
  | .one r => .one (sub _ _ r)
  | .more r rest => .more (sub _ _ r) (edgeReachMono sub rest)

private theorem relClosureMono {β : Type u} {R R' : β → β → Prop}
    (sub : ∀ a b, R a b → R' a b) {a b : β} (h : relClosure R a b) : relClosure R' a b :=
  fun P hClosed hp => h P (fun x hx y r => hClosed x hx y (sub x y r)) hp

private theorem edgeReachTimeLt {β : Type u} {Q : β × Nat → β × Nat → Prop} {a b : β × Nat}
    (p : EdgeReach (fun x y => Q x y ∧ x.2 < y.2) a b) : a.2 < b.2 :=
  match p with
  | .one h => h.2
  | .more h rest => Nat.lt_trans h.2 (edgeReachTimeLt rest)

private theorem relClosureTimeLe {β : Type u} {Q : β × Nat → β × Nat → Prop} {a b : β × Nat}
    (h : relClosure (fun x y => Q x y ∧ x.2 < y.2) a b) : a.2 ≤ b.2 :=
  h (fun z => a.2 ≤ z.2) (fun _ le _ step => Nat.le_trans le (Nat.le_of_lt step.2)) (Nat.le_refl _)

private theorem edgeReachOfBackwardSlice {β : Type u} {R : β → β → Prop} {h : Nat → β}
    {i d : Nat} (lineStep : ∀ m, m < d + 1 → R (h (i + m + 1)) (h (i + m))) :
    ∀ k, k ≤ d → EdgeReach R (h (i + (k + 1))) (h i)
  | 0, _ => .one (lineStep 0 (Nat.succ_pos d))
  | k + 1, hk =>
    .more (lineStep (k + 1) (Nat.succ_le_succ hk))
      (edgeReachOfBackwardSlice lineStep k (Nat.le_of_succ_le hk))

private theorem relClosureOfBackwardPrefix {β : Type u} {R : β → β → Prop} {h : Nat → β}
    {N : Nat} (steps : ∀ k, k < N → R (h (k + 1)) (h k)) :
    ∀ k, k ≤ N → relClosure R (h k) (h 0)
  | 0, _ => relClosureRefl R (h 0)
  | k + 1, hk =>
    relClosureTrans (relClosureStep (steps k hk))
      (relClosureOfBackwardPrefix steps k (Nat.le_of_succ_le hk))

/-- A finite time-ordered predecessor chain returns to some listed member within
`xs.length * w` steps (using `Arithmetic.revisitsWithin` with zero decidable equality). -/
theorem returnsInTime {xs : List α} {Q : α × Nat → α × Nat → Prop} {T N w : Nat}
    (pred : PredecessorsWithin xs Q T N w) {x : α} (member : x ∈ xs)
    {t : Nat} (late : T + xs.length * w ≤ t) (within : t ≤ T + N) :
    ∃ y s s', y ∈ xs ∧ t ≤ s + xs.length * w ∧ s < s' ∧ s' ≤ t ∧
      EdgeReach Q (y, s) (y, s') ∧ relClosure Q (y, s') (x, t) := by
  obtain ⟨h, start, held, steps⟩ := traceBack pred xs.length x t member late within
  obtain ⟨i, j, lt, le, same⟩ := revisitsWithin xs (fun n => (h n).1) (fun n le => (held n le).1)
  obtain ⟨d, gap⟩ := gapOfLt lt
  subst gap
  let Qlt : α × Nat → α × Nat → Prop := fun a b => Q a b ∧ a.2 < b.2
  have lineStep : ∀ m, m < d + 1 → Qlt (h (i + m + 1)) (h (i + m)) :=
    fun m hm => steps (i + m) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm i) le)
  have loopLt : EdgeReach Qlt (h (i + (d + 1))) (h i) :=
    edgeReachOfBackwardSlice lineStep d (Nat.le_refl d)
  have onwardLt : relClosure Qlt (h i) (h 0) :=
    relClosureOfBackwardPrefix steps i (Nat.le_trans (Nat.le_add_right i (d + 1)) le)
  have later : (h (i + (d + 1))).2 < (h i).2 := edgeReachTimeLt loopLt
  have ending : (h i).2 ≤ (h 0).2 := relClosureTimeLe onwardLt
  rw [start] at ending onwardLt
  have hBound : t ≤ (h (i + (d + 1))).2 + xs.length * w :=
    Nat.le_trans (held (i + (d + 1)) le).2
      (Nat.add_le_add_left (Nat.mul_le_mul_right w le) _)
  have hLoop : EdgeReach Q ((h i).1, (h (i + (d + 1))).2) ((h i).1, (h i).2) :=
    Eq.subst (motive := fun a => EdgeReach Q (a, (h (i + (d + 1))).2) (h i))
      same.symm (edgeReachMono (fun _ _ q => q.1) loopLt)
  exact ⟨(h i).1, (h (i + (d + 1))).2, (h i).2,
    (held i (Nat.le_trans (Nat.le_add_right i (d + 1)) le)).1,
    hBound, later, ending, hLoop, relClosureMono (fun _ _ q => q.1) onwardLt⟩

/-- Within the first `xs.length * w` steps, a timed loop returns. -/
theorem returnsWithin {xs : List α} {Q : α × Nat → α × Nat → Prop} {T N w : Nat}
    (pred : PredecessorsWithin xs Q T N w) {x : α} (member : x ∈ xs)
    (room : xs.length * w ≤ N) :
    ∃ y s s', y ∈ xs ∧ T ≤ s ∧ s < s' ∧ s' ≤ T + xs.length * w ∧
      EdgeReach Q (y, s) (y, s') := by
  obtain ⟨y, s, s', listed, bound, later, ending, loop, _⟩ :=
    returnsInTime pred member (Nat.le_refl _) (Nat.add_le_add_left room T)
  have early : T ≤ s := leOfAddLeAddLeft (k := xs.length * w) (by
    rw [Nat.add_comm _ T, Nat.add_comm _ s]
    exact bound)
  exact ⟨y, s, s', listed, early, later, ending, loop⟩

variable {F C : Type}

/-- Time-ordered feeding edge between listed members: `a.1` feeds `b.1` at step `a.2 < b.2`. -/
def FeedsBefore (L : Flow F C) (W : Web F C) (members : List F) (a b : F × Nat) : Prop :=
  a.1 ∈ members ∧ b.1 ∈ members ∧ a.2 < b.2 ∧ FedBy L W (b.1, a.2) a

/-- A strictly time-ordered loop of feeding returning to `f` between steps `s` and `s'`. -/
def LoopInTime (L : Flow F C) (W : Web F C) (members : List F) (f : F) (s s' : Nat) : Prop :=
  EdgeReach (FeedsBefore L W members) (f, s) (f, s')

/-- If every member receives a gift to its required condition inside every window of length `w`,
then `FeedsBefore` satisfies `PredecessorsWithin`. -/
theorem predecessorsWithinOfFed {L : Flow F C} {W : Web F C} {members : List F} {T N w : Nat}
    (need : F → C)
    (closed : FedClosed L W (fun f => f ∈ members))
    (requires : ∀ f ∈ members, ∀ k, k < N → W.requires (T + k) f (need f))
    (fed : ∀ f ∈ members, ∀ k, k + w ≤ N →
      ∃ j, j < w ∧ ∃ g, g ∈ L.present (T + k + j) ∧ 0 < L.give (T + k + j) g (need f)) :
    PredecessorsWithin members (FeedsBefore L W members) T N w := by
  intro f member t late within
  obtain ⟨d, start⟩ := leDest late
  have room : d + w ≤ N :=
    leOfAddLeAddLeft (k := T) (by
      have hL : T + (d + w) = T + w + d := by
        rw [Nat.add_assoc, Nat.add_comm w d]
      rw [hL, ← start]
      exact within)
  obtain ⟨j, below, g, present, gives⟩ := fed f member d room
  have stepLt : d + j < N :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left below d) room
  have tEq : t = T + d + w := by
    calc t = T + w + d := start
      _ = T + (w + d) := Nat.add_assoc T w d
      _ = T + (d + w) := congrArg (T + ·) (Nat.add_comm w d)
      _ = T + d + w := (Nat.add_assoc T d w).symm
  have before : T + d + j < t := by
    rw [tEq]
    exact Nat.add_lt_add_left below (T + d)
  have near : t ≤ T + d + j + w := by
    rw [tEq, Nat.add_assoc (T + d) j w, Nat.add_comm j w, ← Nat.add_assoc]
    exact Nat.le_add_right _ j
  have req : W.requires (T + d + j) f (need f) := by
    rw [Nat.add_assoc]
    exact requires f member (d + j) stepLt
  have gMem : g ∈ members :=
    (giverWithin closed member req present gives).1
  exact ⟨g, T + d + j, gMem, before, near, gMem, member, before, rfl, need f, req, present, gives⟩

/-- Conditions bounded by `cap` lose strictly fewer than `cap + 1` units across any `cap + 1`
steps. -/
theorem keepsOfCapped {W : Web F C} {members : List F} {T N cap : Nat} {need : F → C}
    (capped : ∀ f ∈ members, ∀ k, k < N → W.level (T + k) (need f) ≤ cap) :
    ∀ f ∈ members, ∀ k, k + (cap + 1) ≤ N →
      W.level (T + k) (need f) < W.level (T + k + (cap + 1)) (need f) + (cap + 1) :=
  fun f member k room =>
    Nat.lt_of_le_of_lt
      (capped f member k (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos cap)) room))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self cap) (Nat.le_add_left (cap + 1) _))

/-- Under balanced consumption keeping each condition from falling by `w` across any `w` steps, a
feeding loop in time closes within the first `members.length * w` steps. -/
theorem loopInTimeWithin {L : Flow F C} {W : Web F C} {members : List F} {T N w : Nat}
    (need : F → C)
    (closed : FedClosed L W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)
    {f : F} (member : f ∈ members) (room : members.length * w ≤ N) :
    ∃ g s s', T ≤ s ∧ s' ≤ T + members.length * w ∧ LoopInTime L W members g s s' :=
  have pred := predecessorsWithinOfFed (T := T) (N := N) (w := w) need closed
    (fun g gm k hk => (consumes g gm k hk).1)
    (fun g gm k hk =>
      match givenFromWithinOfStockLt (L := L) (W := W) (members := members) (g := g) (c := need g)
          (T := T + k) (n := w) closed gm
          (fun j hj => by
            rw [Nat.add_assoc]
            exact balances g gm (k + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj k) hk))
          (fun j hj => by
            rw [Nat.add_assoc]
            exact (consumes g gm (k + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj k) hk)).1)
          (fun j hj => by
            rw [Nat.add_assoc]
            have c := consumes g gm (k + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj k) hk)
            exact totalPosOfMem c.2.1 c.2.2)
          (keeps g gm k hk) with
      | ⟨j, hj, h, _, present, gives⟩ => ⟨j, hj, h, present, gives⟩)
  match returnsWithin pred member room with
  | ⟨g, s, s', _, early, _, ending, loop⟩ => ⟨g, s, s', early, ending, loop⟩

/-- Under a capacity `cap` on every consumed condition, a strictly time-ordered feeding loop closes
within the first `members.length * (cap + 1)` steps. -/
theorem loopInTimeWithinCapacity {L : Flow F C} {W : Web F C} {members : List F} {T N : Nat}
    (need : F → C) (cap : Nat)
    (closed : FedClosed L W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (capped : ∀ f ∈ members, ∀ k, k < N → W.level (T + k) (need f) ≤ cap)
    {f : F} (member : f ∈ members) (room : members.length * (cap + 1) ≤ N) :
    ∃ g s s', T ≤ s ∧ s' ≤ T + members.length * (cap + 1) ∧ LoopInTime L W members g s s' :=
  loopInTimeWithin need closed balances consumes (keepsOfCapped capped) member room

/-! ### Exactness witness for `members.length * (cap + 1)` -/

namespace Rotation

/-- Euclidean `(quotient, remainder)` clock for period `p`, zero axioms. -/
def cyclePair (p : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | t + 1 =>
    let qr := cyclePair p t
    match Nat.decLt (qr.2 + 1) p with
    | .isTrue _ => (qr.1, qr.2 + 1)
    | .isFalse _ => (qr.1 + 1, 0)

theorem cyclePairSpec (p : Nat) (hp : 0 < p) :
    ∀ t : Nat, (cyclePair p t).1 * p + (cyclePair p t).2 = t ∧ (cyclePair p t).2 < p
  | 0 => ⟨by show 0 * p + 0 = 0; rw [Nat.zero_mul, Nat.add_zero], hp⟩
  | t + 1 => by
    have ⟨hEq, hLt⟩ := cyclePairSpec p hp t
    unfold cyclePair
    dsimp only
    cases hD : Nat.decLt ((cyclePair p t).2 + 1) p with
    | isTrue hNext =>
      dsimp only
      exact ⟨by rw [← Nat.add_assoc, hEq], hNext⟩
    | isFalse hNot =>
      dsimp only
      have hFull : (cyclePair p t).2 + 1 = p :=
        Nat.le_antisymm hLt (Nat.le_of_not_lt hNot)
      refine ⟨?_, hp⟩
      rw [Nat.add_zero, Nat.succ_mul]
      calc (cyclePair p t).1 * p + p
          = (cyclePair p t).1 * p + ((cyclePair p t).2 + 1) := congrArg _ hFull.symm
        _ = ((cyclePair p t).1 * p + (cyclePair p t).2) + 1 := (Nat.add_assoc _ _ _).symm
        _ = t + 1 := congrArg (· + 1) hEq

/-- Steps since last refill (`0..cap`). -/
def phase (cap t : Nat) : Nat := (cyclePair (cap + 1) t).2

/-- Refills completed before step `t`. -/
def refills (cap t : Nat) : Nat := (cyclePair (cap + 1) t).1

theorem phaseLe (cap t : Nat) : phase cap t ≤ cap :=
  Nat.le_of_lt_succ (cyclePairSpec (cap + 1) (Nat.succ_pos cap) t).2

theorem clock (cap t : Nat) : t = refills cap t * (cap + 1) + phase cap t :=
  (cyclePairSpec (cap + 1) (Nat.succ_pos cap) t).1.symm

theorem phaseSucc (cap t : Nat) :
    phase cap (t + 1) = if phase cap t = cap then 0 else phase cap t + 1 := by
  have low := phaseLe cap t
  unfold phase
  dsimp only [cyclePair]
  cases hD : Nat.decLt ((cyclePair (cap + 1) t).2 + 1) (cap + 1) with
  | isTrue hNext =>
    dsimp only
    change phase cap t + 1 = if phase cap t = cap then 0 else phase cap t + 1
    have hNe : phase cap t ≠ cap := Nat.ne_of_lt (Nat.lt_of_succ_lt_succ hNext)
    rw [if_neg hNe]
  | isFalse hNot =>
    dsimp only
    change 0 = if phase cap t = cap then 0 else phase cap t + 1
    have hEq : phase cap t = cap := Nat.le_antisymm low (Nat.le_of_succ_le_succ (Nat.le_of_not_lt hNot))
    rw [if_pos hEq]

theorem refillsLt {cap s u : Nat} (before : s < u) (atS : phase cap s = cap)
    (atU : phase cap u = cap) : refills cap s < refills cap u :=
  Nat.lt_of_not_le fun le => Nat.lt_irrefl s (Nat.lt_of_lt_of_le before (by
    rw [clock cap u, clock cap s, atS, atU]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (cap + 1) le) cap))

theorem refillsBound {E cap t : Nat} (within : t + 1 < E * (cap + 1)) (at_ : phase cap t = cap) :
    refills cap t + 1 < E := by
  apply ltOfMulLtMulRight (v := cap + 1)
  rw [Nat.succ_mul]
  have round := clock cap t
  rw [at_] at round
  have hEq : t + 1 = refills cap t * (cap + 1) + (cap + 1) :=
    (congrArg (· + 1) round).trans (Nat.add_assoc _ _ _)
  rw [← hEq]
  exact within

/-- Previous member around the circle of `n`. -/
def prev (n c : Nat) : Nat := if c = 0 then n - 1 else c - 1

/-- Refill pulse of `cap + 1` at each refill step while fewer than `E - 1` refills have fired. -/
def pulse (E cap t : Nat) : Nat :=
  if phase cap t = cap ∧ refills cap t + 1 < E then cap + 1 else 0

/-- Circle of `n` formations, each taking `1` of its own condition every step and giving `pulse`
to the next formation's condition. -/
def flow (n E cap : Nat) : Flow Nat Nat :=
  ⟨fun _ => upto n, fun _ j c => if c = j then 1 else 0,
    fun t j c => if prev n c = j then pulse E cap t else 0⟩

def web (cap : Nat) : Web Nat Nat :=
  ⟨fun t _ => cap - phase cap t, fun _ _ => True, fun _ j c => c = j, fun _ _ _ => 1,
    fun _ _ _ => True⟩

theorem prevLt {n c : Nat} (inside : c < n) : prev n c < n := by
  unfold prev
  cases Nat.decEq c 0 with
  | isTrue zero =>
    rw [if_pos zero]
    exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le c) inside) Nat.zero_lt_one
  | isFalse other =>
    rw [if_neg other]
    exact Nat.lt_of_le_of_lt (Nat.sub_le c 1) inside

theorem prevCases {n x y : Nat} (pos : 0 < n) (fed : prev n y = x) :
    (y = 0 ∧ x + 1 = n) ∨ y = x + 1 := by
  unfold prev at fed
  cases Nat.decEq y 0 with
  | isTrue zero =>
    rw [if_pos zero] at fed
    subst fed
    exact .inl ⟨zero, subAddCancelNat pos⟩
  | isFalse other =>
    rw [if_neg other] at fed
    subst fed
    exact .inr (subAddCancelNat (Nat.pos_of_ne_zero other)).symm

/-- A step round the circle of `n` at a refill step with count below `E - 1`. -/
def Step (n E cap : Nat) (a b : Nat × Nat) : Prop :=
  a.1 < n ∧ b.1 < n ∧ prev n b.1 = a.1 ∧ a.2 < b.2 ∧ phase cap a.2 = cap ∧ refills cap a.2 + 1 < E

theorem chain {n E cap : Nat} (few : E ≤ n) : ∀ {a b : Nat × Nat}, EdgeReach (Step n E cap) a b →
    a.1 < n ∧ phase cap a.2 = cap ∧
      ∃ m, 0 < m ∧ refills cap a.2 + m < E ∧ (b.1 = a.1 + m ∨ b.1 + n = a.1 + m) := by
  intro a b reach
  induction reach with
  | one step =>
    obtain ⟨giver, _, fed, _, atRefill, fewer⟩ := step
    refine ⟨giver, atRefill, 1, Nat.zero_lt_one, fewer, ?_⟩
    cases prevCases (Nat.lt_of_le_of_lt (Nat.zero_le _) giver) fed with
    | inl hWrap => exact .inr (by rw [hWrap.1, Nat.zero_add]; exact hWrap.2.symm)
    | inr hNext => exact .inl hNext
  | more step _ ih =>
    obtain ⟨giver, _, fed, before, atRefill, _⟩ := step
    obtain ⟨_, atNext, m, _, fewer, place⟩ := ih
    have earlier := refillsLt before atRefill atNext
    refine ⟨giver, atRefill, m + 1, Nat.succ_pos m, ?_, ?_⟩
    · rw [← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right earlier m) fewer
    · cases prevCases (Nat.lt_of_le_of_lt (Nat.zero_le _) giver) fed with
      | inr hNext =>
        cases place with
        | inl ahead => exact .inl (by rw [ahead, hNext, Nat.add_assoc, Nat.add_comm 1 m])
        | inr round => exact .inr (by rw [round, hNext, Nat.add_assoc, Nat.add_comm 1 m])
      | inl hWrap =>
        cases place with
        | inl ahead =>
          exact .inr (by rw [ahead, hWrap.1, Nat.zero_add, ← hWrap.2]; exact Nat.add_left_comm m _ 1)
        | inr round =>
          rw [hWrap.1, Nat.zero_add] at round
          exact False.elim (Nat.lt_irrefl n (Nat.lt_of_lt_of_le
            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left n _) (Nat.le_of_eq round))
              (Nat.lt_of_le_of_lt (Nat.le_add_left m _) fewer)) few))

theorem link {n E cap : Nat} {a b : Nat × Nat}
    (step : FeedsBefore (flow n E cap) (web cap) (upto n) a b) : Step n E cap a b := by
  obtain ⟨giver, fedIn, before, _, c, required, _, gives⟩ := step
  change c = b.1 at required
  change 0 < (if prev n c = a.1 then pulse E cap a.2 else 0) at gives
  cases Nat.decEq (prev n c) a.1 with
  | isFalse other => rw [if_neg other] at gives; exact False.elim (Nat.lt_irrefl 0 gives)
  | isTrue same =>
    rw [if_pos same] at gives
    unfold pulse at gives
    cases Nat.decEq (phase cap a.2) cap with
    | isFalse other =>
      rw [if_neg (fun both => other both.1)] at gives
      exact False.elim (Nat.lt_irrefl 0 gives)
    | isTrue atRefill =>
      cases Nat.decLt (refills cap a.2 + 1) E with
      | isFalse other =>
        rw [if_neg (fun both => other both.2)] at gives
        exact False.elim (Nat.lt_irrefl 0 gives)
      | isTrue fewer =>
        exact ⟨uptoLt giver, uptoLt fedIn, required ▸ same, before, atRefill, fewer⟩

theorem premises (n E cap : Nat) :
    FedClosed (flow n E cap) (web cap) (fun f => f ∈ upto n) ∧
    (∀ f ∈ upto n, ∀ t, t + 1 < E * (cap + 1) →
      (flow n E cap).BalancesOn (web cap) [f] (0 + t)) ∧
    (∀ f ∈ upto n, ∀ t,
      (web cap).requires (0 + t) f f ∧ f ∈ (flow n E cap).present (0 + t) ∧
        0 < (flow n E cap).take (0 + t) f f) ∧
    (∀ f ∈ upto n, ∀ t, (web cap).level (0 + t) f ≤ cap) := by
  refine ⟨fun _ _ _ ⟨_, _, _, _, present, _⟩ => present, ?_, ?_, fun _ _ t => Nat.sub_le cap _⟩
  · intro f inside t within
    rw [Nat.zero_add]
    intro d listed
    have same : d = f := match listed with
      | .head _ => rfl
      | .tail _ nothing => nomatch nothing
    subst same
    have hTaken : (flow n E cap).taken t d = 1 :=
      (totalCongrOn fun y _ => by
        show (if d = y then 1 else 0) = (if y = d then 1 else 0)
        cases Nat.decEq d y with
        | isTrue h => rw [if_pos h, if_pos h.symm]
        | isFalse h => rw [if_neg h, if_neg (fun hy => h hy.symm)]).trans
      (totalSingle (uptoNodup n) (memUpto (uptoLt inside)) 1)
    have hGiven : (flow n E cap).given t d = pulse E cap t :=
      totalSingle (uptoNodup n) (memUpto (prevLt (uptoLt inside))) (pulse E cap t) |> fun h =>
        (totalCongrOn fun y _ => by
          show (if prev n d = y then pulse E cap t else 0) =
            (if y = prev n d then pulse E cap t else 0)
          cases Nat.decEq (prev n d) y with
          | isTrue h' => rw [if_pos h', if_pos h'.symm]
          | isFalse h' => rw [if_neg h', if_neg (fun hy => h' hy.symm)]).trans h
    show cap - phase cap (t + 1) + (flow n E cap).taken t d =
      cap - phase cap t + (flow n E cap).given t d
    rw [hTaken, hGiven, phaseSucc]
    unfold pulse
    cases Nat.decEq (phase cap t) cap with
    | isTrue atRefill =>
      rw [if_pos atRefill, if_pos ⟨atRefill, refillsBound within atRefill⟩, atRefill,
        Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    | isFalse other =>
      rw [if_neg other, if_neg (fun both => other both.1), Nat.add_zero]
      exact subSuccAddOne (Nat.lt_of_le_of_ne (phaseLe cap t) other)
  · intro f inside _
    refine ⟨rfl, inside, ?_⟩
    show 0 < (if f = f then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one

/-- No loop in time closes before step `n * (cap + 1)` on the `n`-formation rotation. -/
theorem loopsNotSooner {n E cap g s s' : Nat}
    (loop : LoopInTime (flow n E cap) (web cap) (upto n) g s s') :
    n * (cap + 1) ≤ s' := by
  have reachStep : EdgeReach (Step n E cap) (g, s) (g, s') :=
    edgeReachMono (fun _ _ => link) loop
  match Nat.lt_or_ge s' (n * (cap + 1)) with
  | .inr ge => exact ge
  | .inl lt =>
    have hSub : ∀ a b, Step n E cap a b → b.2 < n * (cap + 1) → Step n n cap a b :=
      fun a b st hb =>
        have ha : a.2 + 1 < n * (cap + 1) :=
          Nat.lt_of_le_of_lt st.2.2.2.1 hb
        ⟨st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1,
         refillsBound ha st.2.2.2.2.1⟩
    have hCut : ∀ {a b : Nat × Nat}, EdgeReach (Step n E cap) a b → b.2 < n * (cap + 1) →
        EdgeReach (Step n n cap) a b := by
      intro a b r hb
      induction r with
      | one st => exact .one (hSub _ _ st hb)
      | more st rest ih =>
        have hEnd : _ < n * (cap + 1) := Nat.lt_trans (edgeReachTimeLt (edgeReachMono
          (fun _ _ x => ⟨x, x.2.2.2.1⟩) rest)) hb
        exact .more (hSub _ _ st hEnd) (ih hb)
    have loopN : EdgeReach (Step n n cap) (g, s) (g, s') := hCut reachStep lt
    obtain ⟨_, _, m, positive, fewer, place⟩ := chain (Nat.le_refl n) loopN
    cases place with
    | inl same =>
      have zero : 0 = m := addLeftCancel (k := g) (by rw [Nat.add_zero]; exact same)
      exact False.elim (Nat.lt_irrefl 0 (zero ▸ positive))
    | inr round =>
      have equal : n = m := addLeftCancel round
      exact False.elim (Nat.lt_irrefl n (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_of_eq equal) (Nat.le_add_left m (refills cap s))) fewer))

/-- The bound `members.length * (cap + 1)` of `loopInTimeWithinCapacity` is attained exactly for
every positive `n` and every capacity `cap`. -/
theorem loopAtTheBound {n : Nat} (cap : Nat) (pos : 0 < n) :
    ∃ g s, LoopInTime (flow n (n + 1) cap) (web cap) (upto n) g s (n * (cap + 1)) :=
  have enough : ∀ t, t < n * (cap + 1) → t + 1 < (n + 1) * (cap + 1) := fun _ below => by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt below (Nat.lt_add_of_pos_right (Nat.succ_pos cap))
  match premises n (n + 1) cap with
  | ⟨closed, balances, consumes, capped⟩ =>
    match loopInTimeWithinCapacity (T := 0) (N := n * (cap + 1)) (fun f => f) cap closed
        (fun f inside t below => balances f inside t (enough t below))
        (fun f inside t _ => consumes f inside t) (fun f inside t _ => capped f inside t)
        (memUpto pos) (by rw [uptoLength]; exact Nat.le_refl _) with
    | ⟨g, s, s', _, ending, loop⟩ =>
      have by_ : s' ≤ n * (cap + 1) := by
        rw [uptoLength, Nat.zero_add] at ending; exact ending
      have same : s' = n * (cap + 1) := Nat.le_antisymm by_ (loopsNotSooner loop)
      ⟨g, s, same ▸ loop⟩

end Rotation

end InTime

/-! ## 3. Many parts living as one -/

section FoundedWholes

variable {F C D : Type}

/-- What present members labelled `d` give to condition family `cs` at step `t`. -/
def givenBy [DecidableEq D] (L : Flow F C) (q : F → D) (d : D) (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then total cs (L.give t f) else 0

/-- What present formations not labelled `d` give to condition family `cs` at step `t`. -/
def givenAcross [DecidableEq D] (L : Flow F C) (q : F → D) (d : D) (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then 0 else total cs (L.give t f)

/-- What present members labelled `d` take from condition family `cs` at step `t`. -/
def takenOwn [DecidableEq D] (L : Flow F C) (q : F → D) (d : D) (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then total cs (L.take t f) else 0

/-- What present formations not labelled `d` take from condition family `cs` at step `t`. -/
def takenAcross [DecidableEq D] (L : Flow F C) (q : F → D) (d : D) (cs : List C) (t : Nat) : Nat :=
  total (L.present t) fun f => if q f = d then 0 else total cs (L.take t f)

private theorem splitBy {p : Prop} [Decidable p] (v : Nat) :
    v = (if p then v else 0) + (if p then 0 else v) := by
  by_cases h : p
  · rw [if_pos h, if_pos h, Nat.add_zero]
  · rw [if_neg h, if_neg h, Nat.zero_add]

private theorem splitAmount [DecidableEq D] (q : F → D) (d : D) (xs : List F) (cs : List C)
    (v : F → C → Nat) :
    total cs (fun c => total xs (fun x => v x c)) =
      total xs (fun x => if q x = d then total cs (v x) else 0) +
      total xs (fun x => if q x = d then 0 else total cs (v x)) :=
  (totalSwap (fun c x => v x c) cs xs).trans
    ((totalCongrOn fun x _ => splitBy (p := q x = d) (total cs (v x))).trans (totalAdd _ _ xs))

/-- Replenishment and uptake split cleanly into resident and outsider totals. -/
theorem amountsByPart [DecidableEq D] {L : Flow F C} (q : F → D) (d : D) (cs : List C) (t : Nat) :
    L.replenishment cs t = givenBy L q d cs t + givenAcross L q d cs t ∧
    L.uptake cs t = takenOwn L q d cs t + takenAcross L q d cs t :=
  ⟨splitAmount q d (L.present t) cs (L.give t),
   splitAmount q d (L.present t) cs (L.take t)⟩

private theorem partBalance [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {d : D}
    {cs : List C} {T n : Nat} (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t) :
    W.stock cs (T + n) + (total (steps T n) (takenOwn L q d cs) + total (steps T n) (takenAcross L q d cs)) =
      W.stock cs T + (total (steps T n) (givenBy L q d cs) + total (steps T n) (givenAcross L q d cs)) := by
  have h := Flow.balancesOnAccumulates (L := L) (W := W) (cs := cs) (S := T) (n := n)
    fun t lo hi => bal t (by
      have hSub : t < T + n := hi
      exact memStepsOfBetween n T t lo hSub)
  have tk := (totalCongrOn (as := steps T n) fun t _ => (amountsByPart (L := L) q d cs t).2).trans
    (totalAdd _ _ _)
  have gv := (totalCongrOn (as := steps T n) fun t _ => (amountsByPart (L := L) q d cs t).1).trans
    (totalAdd _ _ _)
  rw [tk, gv] at h
  exact h

/-- Over balanced steps, final stock plus outside withdrawals and cost fits initial stock plus
outside gifts and credit exactly when resident gifts plus cost fit resident takes plus credit. -/
theorem boundaryMarginIff [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {d : D}
    {cs : List C} {T n : Nat} (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t)
    (cost credit : Nat) :
    (W.stock cs (T + n) + (cost + total (steps T n) (takenAcross L q d cs)) ≤
      W.stock cs T + total (steps T n) (givenAcross L q d cs) + credit) ↔
    (total (steps T n) (givenBy L q d cs) + cost ≤
      total (steps T n) (takenOwn L q d cs) + credit) :=
  leIffOfBalance4 (partBalance (q := q) (d := d) bal)

/-- Over balanced steps, outside gifts exceed outside withdrawals exactly when final stock plus
resident takes exceeds initial stock plus resident gifts. -/
theorem netImportIff [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D} {d : D}
    {cs : List C} {T n : Nat} (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t) :
    total (steps T n) (takenAcross L q d cs) < total (steps T n) (givenAcross L q d cs) ↔
    W.stock cs T + total (steps T n) (givenBy L q d cs) <
      W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs) := by
  have hBal := partBalance (q := q) (d := d) bal
  constructor
  · intro hImp
    have hSum : W.stock cs T + total (steps T n) (givenBy L q d cs) +
        total (steps T n) (givenAcross L q d cs) =
        W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs) +
        total (steps T n) (takenAcross L q d cs) := by
      rw [Nat.add_assoc, Nat.add_assoc, hBal]
    exact Nat.lt_of_not_ge fun hLe => Nat.not_lt_of_ge hLe (by
      have hCross : W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs) +
          total (steps T n) (givenAcross L q d cs) ≤
          W.stock cs T + total (steps T n) (givenBy L q d cs) +
          total (steps T n) (givenAcross L q d cs) := Nat.add_le_add_right hLe _
      rw [hSum] at hCross
      have hBad := leOfAddLeAddLeft (k := W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs)) hCross
      exact False.elim (Nat.not_lt_of_ge hBad hImp))
  · intro hRes
    have hSum : W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs) +
        total (steps T n) (takenAcross L q d cs) =
        W.stock cs T + total (steps T n) (givenBy L q d cs) +
        total (steps T n) (givenAcross L q d cs) := by
      rw [Nat.add_assoc, Nat.add_assoc, hBal]
    have hStep : W.stock cs T + total (steps T n) (givenBy L q d cs) +
        (total (steps T n) (takenAcross L q d cs) + 1) ≤
        W.stock cs T + total (steps T n) (givenBy L q d cs) +
        total (steps T n) (givenAcross L q d cs) := by
      rw [← hSum]
      calc W.stock cs T + total (steps T n) (givenBy L q d cs) +
              (total (steps T n) (takenAcross L q d cs) + 1)
          = W.stock cs T + total (steps T n) (givenBy L q d cs) +
              (1 + total (steps T n) (takenAcross L q d cs)) := by
            rw [Nat.add_comm (total (steps T n) (takenAcross L q d cs)) 1]
        _ = (W.stock cs T + total (steps T n) (givenBy L q d cs) + 1) +
              total (steps T n) (takenAcross L q d cs) := (Nat.add_assoc _ _ _).symm
        _ ≤ W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs) +
              total (steps T n) (takenAcross L q d cs) := Nat.add_le_add_right hRes _
    exact leOfAddLeAddLeft hStep

/-- A proper inhabited sub-roster of `ws`. -/
abbrev Side (ws side : List D) : Prop :=
  (∀ d, d ∈ side → d ∈ ws) ∧ (∃ d, d ∈ side) ∧ ∃ e, e ∈ ws ∧ ¬ e ∈ side

/-- Every ordered pair of labels in `ws` is connected by `StepIn ws R`. -/
abbrev OneOn (ws : List D) (R : D → D → Prop) : Prop :=
  ∀ d, d ∈ ws → ∀ e, e ∈ ws → relClosure (StepIn ws R) d e

/-- Label `d` is fed by label `e` through some pair of members at a step satisfying `I`. -/
def PartFedByOn (L : Flow F C) (W : Web F C) (q : F → D) (I : Nat → Prop) (d e : D) : Prop :=
  ∃ f g, q f = d ∧ (∃ t, I t ∧ FedBy L W (f, t) (g, t)) ∧ q g = e

/-- Every condition in `cs` has an active resident requirer, and some active present resident takes
from `cs`. -/
def UsedBy (L : Flow F C) (W : Web F C) (q : F → D) (d : D) (cs : List C) (t : Nat) : Prop :=
  (∀ c, c ∈ cs → ∃ f, q f = d ∧ W.active t f ∧ W.requires t f c) ∧
  ∃ f, q f = d ∧ W.active t f ∧ f ∈ L.present t ∧ 0 < total cs (L.take t f)

/-- Throughout `[T, T + n)`, `cs` balances, is used by part `d`, resident giving falls short of
resident uptake at every step, and stock loses less than `n`. -/
structure DependsAcross [DecidableEq D] (L : Flow F C) (W : Web F C) (q : F → D)
    (d : D) (cs : List C) (T n : Nat) : Prop where
  used : ∀ t, t ∈ steps T n → UsedBy L W q d cs t
  balances : ∀ t, t ∈ steps T n → L.BalancesOn W cs t
  short : ∀ t, t ∈ steps T n → givenBy L q d cs t < takenOwn L q d cs t
  beyond : W.stock cs T < W.stock cs (T + n) + n

/-- Each fibre in `ws` is separately feeding-closed at every step, uses a balanced family, and
loses less than `n` stock. -/
structure LastsApart (L : Flow F C) (W : Web F C) (q : F → D)
    (ws : List D) (own : D → List C) (T n : Nat) : Prop where
  closed : ∀ d, d ∈ ws → ∀ t, t ∈ steps T n → FedClosedAt L W (fun f => q f = d) t
  used : ∀ d, d ∈ ws → ∀ t, t ∈ steps T n → UsedBy L W q d (own d) t
  balances : ∀ d, d ∈ ws → ∀ t, t ∈ steps T n → L.BalancesOn W (own d) t
  beyond : ∀ d, d ∈ ws → W.stock (own d) T < W.stock (own d) (T + n) + n

/-- An inhabited feeding-closed roster where each part depends across and all listed labels are
strongly connected by in-window feeding. -/
structure LiveAsOne [DecidableEq D] (L : Flow F C) (W : Web F C) (q : F → D)
    (ws : List D) (own : D → List C) (T n : Nat) : Prop where
  inhabited : ∃ d, d ∈ ws
  closed : ∀ t, t ∈ steps T n → FedClosedAt L W (fun f => q f ∈ ws) t
  across : ∀ d, d ∈ ws → DependsAcross L W q d (own d) T n
  one : OneOn ws (PartFedByOn L W q (fun t => t ∈ steps T n))

private theorem groupedPosOfMem [DecidableEq D] {q : F → D} {d : D} {xs : List F}
    {v : F → Nat} {f : F} (mem : f ∈ xs) (hf : q f = d) (pos : 0 < v f) :
    0 < total xs (fun x => if q x = d then v x else 0) :=
  totalPosOfMem mem (by rw [if_pos hf]; exact pos)

private theorem outsider [DecidableEq D] {L : Flow F C} {q : F → D} {d : D} {cs : List C} {t : Nat}
    (positive : 0 < givenAcross L q d cs t) :
    ∃ g c, q g ≠ d ∧ c ∈ cs ∧ GivesAt L g c t := by
  obtain ⟨g, mem, h⟩ := totalPos (L.present t) positive
  change 0 < (if q g = d then 0 else total cs (L.give t g)) at h
  cases decEq (q g) d with
  | isTrue same => rw [if_pos same] at h; exact False.elim (Nat.lt_irrefl _ h)
  | isFalse diff =>
    rw [if_neg diff] at h
    obtain ⟨c, hc, pos⟩ := totalPos cs h
    exact ⟨g, c, diff, hc, mem, pos⟩

private theorem coverStep {L : Flow F C} {W : Web F C} {cs : List C} {T n : Nat}
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t)
    (beyond : W.stock cs T < W.stock cs (T + n) + n) :
    ∃ t, t ∈ steps T n ∧ L.uptake cs t ≤ L.replenishment cs t :=
  match existsBelowDec
      (fun k => Nat.decLe (L.uptake cs (T + k)) (L.replenishment cs (T + k))) n with
  | .inl ⟨k, hk, hCov⟩ =>
    ⟨T + k, memStepsOfBetween n T (T + k) (Nat.le_add_right T k) (Nat.add_lt_add_left hk T), hCov⟩
  | .inr no =>
    False.elim (Nat.not_le_of_gt beyond
      (familyExcessBoundedAt n
        (fun k hk => bal (T + k)
          (memStepsOfBetween n T (T + k) (Nat.le_add_right T k) (Nat.add_lt_add_left hk T)))
        (fun k hk => Nat.lt_of_not_ge (no k hk))))

private theorem sumLtLeAdd (a b : Nat → Nat) (T : Nat) :
    ∀ m : Nat, (∀ k, k < m → a (T + k) < b (T + k)) →
      total (steps T m) a + m ≤ total (steps T m) b
  | 0, _ => Nat.le_refl _
  | m + 1, hs => by
    rw [stepsLast, stepsLast]
    have ih := sumLtLeAdd a b T m fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have hLast := hs m (Nat.lt_succ_self m)
    calc total (steps T m) a + a (T + m) + (m + 1)
        = total (steps T m) a + (a (T + m) + (m + 1)) := Nat.add_assoc _ _ _
      _ = total (steps T m) a + ((m + 1) + a (T + m)) :=
          congrArg (total (steps T m) a + ·) (Nat.add_comm _ _)
      _ = (total (steps T m) a + m) + (1 + a (T + m)) := by
          rw [← Nat.add_assoc, ← Nat.add_assoc (total (steps T m) a) m 1, Nat.add_assoc (total (steps T m) a + m)]
      _ = (total (steps T m) a + m) + (a (T + m) + 1) :=
          congrArg ((total (steps T m) a + m) + ·) (Nat.add_comm 1 _)
      _ ≤ total (steps T m) b + b (T + m) := Nat.add_le_add ih hLast

/-- Resident shortage plus stock bound forces summed outside gifts to exceed outside withdrawals. -/
theorem DependsAcross.netImport [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {d : D} {cs : List C} {T n : Nat} (dep : DependsAcross L W q d cs T n) :
    total (steps T n) (takenAcross L q d cs) < total (steps T n) (givenAcross L q d cs) := by
  apply (netImportIff dep.balances).mpr
  have hLe : total (steps T n) (givenBy L q d cs) + n ≤
      total (steps T n) (takenOwn L q d cs) :=
    sumLtLeAdd (givenBy L q d cs) (takenOwn L q d cs) T n fun k hk =>
      dep.short (T + k) (memStepsOfBetween n T (T + k) (Nat.le_add_right T k) (Nat.add_lt_add_left hk T))
  calc W.stock cs T + total (steps T n) (givenBy L q d cs)
      < (W.stock cs (T + n) + n) + total (steps T n) (givenBy L q d cs) :=
        Nat.add_lt_add_right dep.beyond _
    _ = W.stock cs (T + n) + (total (steps T n) (givenBy L q d cs) + n) := by
        rw [Nat.add_assoc, Nat.add_comm n]
    _ ≤ W.stock cs (T + n) + total (steps T n) (takenOwn L q d cs) :=
        Nat.add_le_add_left hLe _

/-- Resident shortage plus stock bound identifies an outside feeder at some step of `[T, T + n)`. -/
theorem DependsAcross.fedAcross [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {d : D} {cs : List C} {T n : Nat} (dep : DependsAcross L W q d cs T n) :
    ∃ t, t ∈ steps T n ∧ ∃ f g, q f = d ∧ q g ≠ d ∧ W.active t f ∧ FedBy L W (f, t) (g, t) := by
  obtain ⟨t, ht, cover⟩ := coverStep dep.balances dep.beyond
  rw [(amountsByPart (L := L) q d cs t).1, (amountsByPart (L := L) q d cs t).2] at cover
  have hPosOut : 0 < givenAcross L q d cs t :=
    Nat.lt_of_not_ge fun hZero =>
      Nat.not_lt_of_ge (Nat.le_trans cover (by
        have hZ : givenAcross L q d cs t = 0 := eqZeroOfNotPos (Nat.not_lt_of_ge hZero)
        rw [hZ, Nat.add_zero]
        exact Nat.le_refl _))
      (Nat.lt_of_lt_of_le (dep.short t ht) (Nat.le_add_right _ _))
  obtain ⟨g, c, diff, hc, gift⟩ := outsider hPosOut
  obtain ⟨f, hf, active, req⟩ := (dep.used t ht).1 c hc
  exact ⟨t, ht, f, g, hf, diff, active, rfl, c, req, gift⟩

/-- For a fibre closed at step `t`, a family with a resident requirer of each condition receives
zero from outsiders. -/
theorem outsideGivingZero [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {d : D} {cs : List C} {t : Nat}
    (closed : FedClosedAt L W (fun f => q f = d) t)
    (required : ∀ c, c ∈ cs → ∃ f, q f = d ∧ W.requires t f c) :
    givenAcross L q d cs t = 0 :=
  eqZeroOfNotPos fun pos =>
    match outsider pos with
    | ⟨g, c, diff, hc, gift⟩ =>
      match required c hc with
      | ⟨f, hf, req⟩ => diff (closed f g hf ⟨rfl, c, req, gift⟩)

/-- Each part lasting apart has a step with positive resident uptake, zero outside gift, and
resident giving covering the whole family uptake. -/
theorem LastsApart.covers [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : List D} {own : D → List C} {T n : Nat}
    (old : LastsApart L W q ws own T n) {d : D} (member : d ∈ ws) :
    ∃ t, t ∈ steps T n ∧ givenAcross L q d (own d) t = 0 ∧
      0 < takenOwn L q d (own d) t ∧ L.uptake (own d) t ≤ givenBy L q d (own d) t := by
  obtain ⟨t, ht, cover⟩ := coverStep (old.balances d member) (old.beyond d member)
  have use := old.used d member t ht
  have zero := outsideGivingZero (old.closed d member t ht) fun c hc =>
    match use.1 c hc with | ⟨f, hf, _, req⟩ => ⟨f, hf, req⟩
  obtain ⟨f, hf, _, mem, pos⟩ := use.2
  rw [(amountsByPart (L := L) q d (own d) t).1, zero, Nat.add_zero] at cover
  exact ⟨t, ht, zero, groupedPosOfMem mem hf pos, cover⟩

/-- Positive giving charged to an additional family `out` funded by resident uptake forces
resident shortage on `cs`. -/
theorem dependsAcrossOfExport [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {d : D} {cs out : List C} {T n : Nat}
    (used : ∀ t, t ∈ steps T n → UsedBy L W q d cs t)
    (bal : ∀ t, t ∈ steps T n → L.BalancesOn W cs t)
    (funded : ∀ t, t ∈ steps T n →
      givenBy L q d cs t + givenBy L q d out t ≤ takenOwn L q d cs t)
    (exports : ∀ t, t ∈ steps T n → 0 < givenBy L q d out t)
    (beyond : W.stock cs T < W.stock cs (T + n) + n) :
    DependsAcross L W q d cs T n :=
  ⟨used, bal, fun t ht => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (exports t ht)) (funded t ht),
   beyond⟩

private def eraseOnce [DecidableEq D] (x : D) : List D → List D
  | [] => []
  | y :: ys =>
    match decEq x y with
    | .isTrue _ => ys
    | .isFalse _ => y :: eraseOnce x ys

private theorem memEraseOnceOfNe [DecidableEq D] {x z : D} (hne : z ≠ x) :
    ∀ {ws : List D}, z ∈ ws → z ∈ eraseOnce x ws
  | [], hz => nomatch hz
  | y :: ys, hz => by
    unfold eraseOnce
    cases decEq x y with
    | isTrue hEq =>
      cases memConsCases hz with
      | inl hzy => exact False.elim (hne (hzy.trans hEq.symm))
      | inr hys => exact hys
    | isFalse _ =>
      cases memConsCases hz with
      | inl hzy => exact hzy ▸ .head _
      | inr hys => exact .tail y (memEraseOnceOfNe hne hys)

private theorem lengthEraseOnceSucc [DecidableEq D] {x : D} :
    ∀ {ws : List D}, x ∈ ws → (eraseOnce x ws).length + 1 = ws.length
  | [], hx => nomatch hx
  | y :: ys, hx => by
    unfold eraseOnce
    cases decEq x y with
    | isTrue _ => rfl
    | isFalse hne =>
      cases memConsCases hx with
      | inl hxy => exact False.elim (hne hxy)
      | inr hys =>
        show (eraseOnce x ys).length + 1 + 1 = ys.length + 1
        exact congrArg Nat.succ (lengthEraseOnceSucc hys)

private theorem lengthLeOfSub [DecidableEq D] :
    ∀ {seen ws : List D}, seen.Nodup → (∀ z, z ∈ seen → z ∈ ws) → seen.length ≤ ws.length
  | [], _, _, _ => Nat.zero_le _
  | x :: seen, ws, nodup, sub =>
    match nodup with
    | .cons hNotMem hRestNodup =>
      have hSub : ∀ z, z ∈ seen → z ∈ eraseOnce x ws := fun z hz =>
        memEraseOnceOfNe (fun eq => hNotMem z hz eq.symm) (sub z (.tail x hz))
      have hRest : seen.length ≤ (eraseOnce x ws).length := lengthLeOfSub hRestNodup hSub
      have hErase : (eraseOnce x ws).length + 1 = ws.length := lengthEraseOnceSucc (sub x (.head _))
      hErase ▸ Nat.succ_le_succ hRest

/-- On a finite list with decidable equality, every pair is connected internally exactly when every
inhabited proper side has an edge to its listed complement. -/
theorem oneOnIffCrosses [DecidableEq D] (ws : List D) (R : D → D → Prop) :
    OneOn ws R ↔ ∀ side, Side ws side →
      ∃ d e, d ∈ side ∧ e ∈ ws ∧ ¬ e ∈ side ∧ R d e := by
  constructor
  · rintro one side ⟨sub, ⟨x, hx⟩, y, hy, out⟩
    let Cross := ∃ d e, d ∈ side ∧ e ∈ ws ∧ ¬ e ∈ side ∧ R d e
    have arrived := one x (sub x hx) y hy (fun z => z ∈ side ∨ Cross)
      (fun a state b edge => match state with
        | .inr found => .inr found
        | .inl ha =>
          match decideSomeList (fun z => decEq b z) side with
          | .inl ⟨_, hMem, hEq⟩ => .inl (hEq ▸ hMem)
          | .inr hNo => .inr ⟨a, b, ha, edge.2.1, fun hb => hNo b hb rfl, edge.2.2⟩)
      (.inl hx)
    exact arrived.elim (fun m => False.elim (out m)) id
  · intro crosses x hx y hy
    have grow : ∀ fuel (seen : List D), seen.Nodup → (∀ z, z ∈ seen → z ∈ ws) →
        (∀ z, z ∈ seen → relClosure (StepIn ws R) x z) → x ∈ seen →
        ws.length < seen.length + fuel → relClosure (StepIn ws R) x y := by
      intro fuel
      induction fuel with
      | zero =>
        intro seen nodup sub _ _ h
        exact False.elim (Nat.not_lt_of_ge (lengthLeOfSub nodup sub) h)
      | succ fuel ih =>
        intro seen nodup sub reached start h
        match decideSomeList (fun z => decEq y z) seen with
        | .inl ⟨_, hMem, hEq⟩ => exact hEq ▸ reached _ hMem
        | .inr hNotY =>
          have hSide : Side ws seen := ⟨sub, ⟨x, start⟩, y, hy, fun hy' => hNotY y hy' rfl⟩
          obtain ⟨u, v, hu, hv, outV, edge⟩ := crosses seen hSide
          have fresh : ∀ z, z ∈ seen → v ≠ z := fun z hz eq => outV (eq ▸ hz)
          have got : relClosure (StepIn ws R) x v :=
            relClosureTrans (reached u hu) (relClosureStep ⟨sub u hu, hv, edge⟩)
          apply ih (v :: seen) (List.Pairwise.cons fresh nodup)
            (fun z hz => (memConsCases hz).elim (fun eq => eq ▸ hv) (sub z))
            (fun z hz => (memConsCases hz).elim (fun eq => eq ▸ got) (reached z))
            (.tail _ start)
          show ws.length < (seen.length + 1) + fuel
          rw [Nat.succ_add]
          exact h
    apply grow ws.length [x] (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)
      (fun z hz => (memConsCases hz).elim (fun eq => eq ▸ hx) (fun h => nomatch h))
      (fun z hz => (memConsCases hz).elim (fun eq => eq ▸ relClosureRefl _ _) (fun h => nomatch h))
      (.head _)
    show ws.length < 1 + ws.length
    rw [Nat.one_add]
    exact Nat.lt_succ_self _

/-- For an inhabited feeding-closed roster where every part depends across, living as one holds
exactly when every inhabited proper side receives an in-window feeding from outside it. -/
theorem liveAsOneIffCrossings [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : List D} {own : D → List C} {T n : Nat}
    (nonempty : ∃ d, d ∈ ws)
    (closed : ∀ t, t ∈ steps T n → FedClosedAt L W (fun f => q f ∈ ws) t)
    (across : ∀ d, d ∈ ws → DependsAcross L W q d (own d) T n) :
    LiveAsOne L W q ws own T n ↔ ∀ side, Side ws side →
      ∃ t, t ∈ steps T n ∧ ∃ f g, q f ∈ side ∧ q g ∈ ws ∧ ¬ q g ∈ side ∧
        FedBy L W (f, t) (g, t) := by
  constructor
  · intro live side div
    obtain ⟨_, _, hd, he, out, f, g, rfl, ⟨t, ht, edge⟩, rfl⟩ :=
      (oneOnIffCrosses ws _).mp live.one side div
    exact ⟨t, ht, f, g, hd, he, out, edge⟩
  · intro crossings
    refine ⟨nonempty, closed, across, (oneOnIffCrosses ws _).mpr ?_⟩
    intro side div
    obtain ⟨t, ht, f, g, hf, hg, out, edge⟩ := crossings side div
    exact ⟨q f, q g, hf, hg, out, f, g, rfl, ⟨t, ht, edge⟩, rfl⟩

private def memBool [DecidableEq D] (d : D) : List D → Bool
  | [] => false
  | x :: xs =>
    match decEq d x with
    | .isTrue _ => true
    | .isFalse _ => memBool d xs

private theorem memBoolIff [DecidableEq D] (d : D) : ∀ xs : List D, memBool d xs = true ↔ d ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | x :: xs => by
    change (match decEq d x with | .isTrue _ => true | .isFalse _ => memBool d xs) = true ↔ d ∈ x :: xs
    cases decEq d x with
    | isTrue heq => exact ⟨fun _ => heq ▸ .head xs, fun _ => rfl⟩
    | isFalse hne =>
      exact ⟨fun h => .tail x ((memBoolIff d xs).mp h),
             fun h => match memConsCases h with
               | .inl heq => False.elim (hne heq)
               | .inr hrest => (memBoolIff d xs).mpr hrest⟩

/-- A closed inhabited roster of parts depending across lives as one if every proper side with at
least two labels has a balanced family required inside whose final stock plus resident takes
exceeds its initial stock plus resident gifts. -/
theorem liveAsOneOfShortSides [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : List D} {own : D → List C} {T n : Nat}
    (nonempty : ∃ d, d ∈ ws)
    (closed : ∀ t, t ∈ steps T n → FedClosedAt L W (fun f => q f ∈ ws) t)
    (across : ∀ d, d ∈ ws → DependsAcross L W q d (own d) T n)
    (larger : ∀ side, Side ws side → (∃ d e, d ∈ side ∧ e ∈ side ∧ d ≠ e) →
      let p : F → Bool := fun f => memBool (q f) side
      ∃ cs : List C, (∀ t, t ∈ steps T n → L.BalancesOn W cs t) ∧
        (∀ t, t ∈ steps T n → ∀ c, c ∈ cs → ∃ f, q f ∈ side ∧ W.requires t f c) ∧
        W.stock cs T + total (steps T n) (givenBy L p true cs) <
          W.stock cs (T + n) + total (steps T n) (takenOwn L p true cs)) :
    LiveAsOne L W q ws own T n := by
  apply (liveAsOneIffCrossings nonempty closed across).mpr
  intro side div
  obtain ⟨d, hd⟩ := div.2.1
  match decideSomeList (p := fun e => e ≠ d)
      (fun e => match decEq e d with
        | .isTrue heq => .isFalse (fun hne => hne heq)
        | .isFalse hne => .isTrue hne) side with
  | .inr alone =>
    obtain ⟨t, ht, f, g, hf, diff, _, edge⟩ := (across d (div.1 d hd)).fedAcross
    have inside : q f ∈ side := hf ▸ hd
    have outside : ¬ q g ∈ side := fun hg => alone (q g) hg (hf ▸ diff)
    have inWs : q g ∈ ws := closed t ht f g (div.1 (q f) inside) edge
    exact ⟨t, ht, f, g, inside, inWs, outside, edge⟩
  | .inl ⟨e, he, ne⟩ =>
    let p : F → Bool := fun f => memBool (q f) side
    have pTrue : ∀ f, p f = true ↔ q f ∈ side := fun f => memBoolIff (q f) side
    obtain ⟨cs, bal, req, short⟩ := larger side div ⟨e, d, he, hd, ne⟩
    have imp := (netImportIff (q := p) (d := true) bal).mpr short
    have posOut : 0 < total (steps T n) (givenAcross L p true cs) :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) imp
    obtain ⟨t, ht, hPosT⟩ := totalPos (steps T n) posOut
    obtain ⟨g, c, diff, hc, gift⟩ := outsider hPosT
    obtain ⟨f, hf, hReq⟩ := req t ht c hc
    have outSide : ¬ q g ∈ side := fun hg => diff ((pTrue g).mpr hg)
    have inWs : q g ∈ ws := closed t ht f g (div.1 (q f) hf) ⟨rfl, c, hReq, gift⟩
    exact ⟨t, ht, f, g, hf, inWs, outSide, rfl, c, hReq, gift⟩

/-- Every listed label depending across on a feeding-closed roster is reached from an internal
loop of distinct labels fed during the window. -/
theorem acrossLoop [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : List D} {own : D → List C} {T n : Nat}
    (closed : ∀ t, t ∈ steps T n → FedClosedAt L W (fun f => q f ∈ ws) t)
    (across : ∀ d, d ∈ ws → DependsAcross L W q d (own d) T n) :
    let edge := fun e d => e ≠ d ∧ PartFedByOn L W q (fun t => t ∈ steps T n) d e
    ∀ d ∈ ws, ∃ e, PathIn ws edge e e ∧ PathIn ws edge e d :=
  hasPredecessorsIffReachedFromCycle.mp fun d hd => by
    obtain ⟨t, ht, f, g, hf, diff, _, fed⟩ := (across d hd).fedAcross
    have hInF : q f ∈ ws := by rw [hf]; exact hd
    have hg : q g ∈ ws := closed t ht f g hInF fed
    exact ⟨q g, hg, hf ▸ diff, f, g, hf, ⟨t, ht, fed⟩, rfl⟩

end FoundedWholes

/-! ## 4. Balanced escalating and doubling draw -/

section EscalatingDraw

/-- Sum of `draw` over steps `0, …, j - 1`. -/
def drawnBefore (draw : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => drawnBefore draw j + draw j

/-- When each draw exceeds everything drawn before it, `2 ^ j ≤ drawnBefore draw j + 1`. -/
theorem powLeDrawnBefore {draw : Nat → Nat} {n : Nat}
    (exceeds : ∀ j, j < n → drawnBefore draw j < draw j) :
    ∀ j, j ≤ n → natPow 2 j ≤ drawnBefore draw j + 1
  | 0, _ => Nat.le_refl 1
  | j + 1, le => by
    have ih := powLeDrawnBefore exceeds j (Nat.le_of_succ_le le)
    have hTwo : natPow 2 (j + 1) = natPow 2 j + natPow 2 j := by
      show 2 * natPow 2 j = natPow 2 j + natPow 2 j
      rw [Nat.two_mul]
    rw [hTwo]
    exact Nat.le_trans (Nat.add_le_add ih ih)
      (Nat.le_trans (Nat.add_le_add_left (exceeds j (Nat.lt_of_succ_le le)) _)
        (Nat.le_of_eq (Nat.add_right_comm (drawnBefore draw j) 1 (draw j))))

variable {F C : Type} {L : Flow F C} {W : Web F C}

/-- Under balance with no giving across `[T, T + n)`, remaining level plus cumulative draw equals
the starting stock. -/
theorem levelAddDrawn (balances : L.Balances W) {c : C} {T n : Nat}
    (unfed : ∀ i, i < n → L.given (T + i) c = 0) :
    ∀ j, j ≤ n → W.level (T + j) c + drawnBefore (fun i => L.taken (T + i) c) j = W.level T c
  | 0, _ => rfl
  | j + 1, le =>
    have step : W.level (T + j + 1) c + L.taken (T + j) c = W.level (T + j) c :=
      (balances (T + j) c).trans (congrArg (W.level (T + j) c + ·) (unfed j (Nat.lt_of_succ_le le)))
    ((congrArg (W.level (T + j + 1) c + ·)
        (Nat.add_comm (drawnBefore (fun i => L.taken (T + i) c) j) (L.taken (T + j) c))).trans
      (Nat.add_assoc _ _ _).symm).trans
      ((congrArg (· + drawnBefore (fun i => L.taken (T + i) c) j) step).trans
        (levelAddDrawn balances unfed j (Nat.le_of_succ_le le)))

/-- Under balance with no giving, total draw across `[T, T + n)` cannot exceed starting stock. -/
theorem drawnWithin (balances : L.Balances W) {c : C} {T n : Nat}
    (unfed : ∀ i, i < n → L.given (T + i) c = 0) :
    drawnBefore (fun i => L.taken (T + i) c) n ≤ W.level T c :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (levelAddDrawn balances unfed n (Nat.le_refl n)))

/-- Under balance with no replenishment, if each draw exceeds everything drawn before it, more than
half the starting stock stands before each draw in the specified stretch (this neither assumes nor
proves depletion). -/
theorem halfStands (balances : L.Balances W) {c : C} {T n : Nat}
    (unfed : ∀ i, i < n → L.given (T + i) c = 0)
    (exceeds : ∀ j, j < n → drawnBefore (fun i => L.taken (T + i) c) j < L.taken (T + j) c) :
    ∀ j, j < n → W.level T c < W.level (T + j) c + W.level (T + j) c :=
  fun j lt =>
    have step : W.level (T + j + 1) c + L.taken (T + j) c = W.level (T + j) c :=
      (balances (T + j) c).trans (congrArg (W.level (T + j) c + ·) (unfed j lt))
    have met : L.taken (T + j) c ≤ W.level (T + j) c :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq step)
    Nat.lt_of_le_of_lt (Nat.le_of_eq (levelAddDrawn balances unfed j (Nat.le_of_lt lt)).symm)
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (exceeds j lt) met) _)

/-- Sustaining `n` steps of escalating draw with no replenishment requires starting stock at least
`2 ^ n - 1`. -/
theorem doublingNeeds (balances : L.Balances W) {c : C} {T n : Nat}
    (unfed : ∀ i, i < n → L.given (T + i) c = 0)
    (exceeds : ∀ j, j < n → drawnBefore (fun i => L.taken (T + i) c) j < L.taken (T + j) c) :
    natPow 2 n ≤ W.level T c + 1 :=
  Nat.le_trans (powLeDrawnBefore exceeds n (Nat.le_refl n))
    (Nat.add_le_add_right (drawnWithin balances unfed) 1)

namespace DoublingDraw

/-- Draws of `1`, `2`, `4`, then `0`. -/
def flow : Flow Unit Unit where
  present _ := [()]
  take t _ _ := match t with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | _ + 3 => 0
  give _ _ _ := 0

/-- Levels `7`, `6`, `4`, then `0`. -/
def web : Web Unit Unit where
  level t _ := match t with
    | 0 => 7
    | 1 => 6
    | 2 => 4
    | _ + 3 => 0
  active _ _ := True
  requires _ _ _ := True
  need _ _ _ := 0
  draws _ _ _ := True

theorem balances : flow.Balances web
  | 0, () => rfl
  | 1, () => rfl
  | 2, () => rfl
  | _ + 3, () => rfl

theorem exceeds : ∀ j, j < 3 →
    drawnBefore (fun i => flow.taken (0 + i) ()) j < flow.taken (0 + j) ()
  | 0, _ => Nat.zero_lt_one
  | 1, _ => Nat.lt_succ_self 1
  | 2, _ => Nat.lt_succ_self 3
  | _ + 3, lt => False.elim (Nat.not_lt_of_le (Nat.le_add_left 3 _) lt)

/-- Four of seven stand at step `2`, zero after step `3`, and `2 ^ 3 = 7 + 1`. -/
theorem halfThenNone :
    flow.Balances web ∧ web.level 0 () < web.level 2 () + web.level 2 () ∧ web.level 3 () = 0 ∧
      natPow 2 3 = web.level 0 () + 1 :=
  ⟨balances, halfStands balances (fun _ _ => rfl) exceeds 2 (Nat.lt_succ_self 2), rfl, rfl⟩

end DoublingDraw

end EscalatingDraw

end Dao.Core.Structure.RecordedFeeding
