import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# Scheduler Fairness and Eventual Service

**Main theorem.** `boundedFairRestoresBoundedService`: if an action `a` stays enabled across `Pending`, transitions directly to `Recover`, and every other step preserves `Pending` or reaches `Recover`, then `BoundedFair P Δ r a` ensures `BoundedEventualService r Pending Recover (Δ + 1)`.

Provides carrier-polymorphic weak and bounded scheduler fairness predicates (`PosWeakFair`,
`BoundedFair`), qualitative and quantitative eventual service predicates (`EventualService`,
`BoundedEventualService`), the bounded-to-eventual weakening
(`boundedEventualServiceToEventual`), the finite-window scan lemma (`scanPendingWindow`), and
the two service-restoration theorems (`posWeakFairRestoresEventualService`,
`boundedFairRestoresBoundedService`).
-/

namespace Dao.Core.Dissipation.Fairness

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Arithmetic

/-- Positive weak fairness: from every step `N` onward, action `a` is either taken or disabled at
some step `m ≥ N`. -/
def PosWeakFair {S : Type _} {A : Type _} (P : Process S A) (r : Run P) (a : A) : Prop :=
  ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

/-- Bounded scheduler fairness: within every window `[n, n + Δ]`, action `a` is either taken or
disabled at some step `m`. -/
def BoundedFair {S : Type _} {A : Type _} (P : Process S A) (Δ : Nat) (r : Run P) (a : A) : Prop :=
  ∀ n : Nat, ∃ m : Nat, n ≤ m ∧ m ≤ n + Δ ∧ (r.act m = a ∨ ¬ Enabled P (r.state m) a)

/-- Qualitative liveness: every visit to `Pending` along infinite run `r` eventually reaches
`Recover`. -/
def EventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop) : Prop :=
  ∀ n : Nat, Pending (r.state n) → ∃ k : Nat, n ≤ k ∧ Recover (r.state k)

/-- Quantitative liveness: every visit to `Pending` reaches `Recover` within `B` steps. -/
def BoundedEventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop) (B : Nat) : Prop :=
  ∀ n : Nat, Pending (r.state n) → ∃ k : Nat, n ≤ k ∧ k ≤ n + B ∧ Recover (r.state k)

/-- Dropping the explicit step bound turns `BoundedEventualService` into `EventualService`. -/
theorem boundedEventualServiceToEventual {S : Type _} {A : Type _} {P : Process S A}
    {r : Run P} {Pending Recover : S → Prop} {B : Nat}
    (h : BoundedEventualService r Pending Recover B) :
    EventualService r Pending Recover :=
  fun n hP =>
    let ⟨k, hnk, _, hRec⟩ := h n hP
    ⟨k, hnk, hRec⟩

/-- Along any run, if every transition from `Pending` either stays in `Pending` or reaches
`Recover`, then after `d` steps from a `Pending` state either `Recover` was already visited
within `[n, n + d]` or the run is still in `Pending` at `n + d`. -/
theorem scanPendingWindow {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Pending Recover : S → Prop)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (n : Nat) :
    ∀ d : Nat, Pending (r.state n) →
      (∃ j : Nat, n ≤ j ∧ j ≤ n + d ∧ Recover (r.state j)) ∨ Pending (r.state (n + d))
  | 0, hP => Or.inr hP
  | d + 1, hP =>
    match scanPendingWindow r Pending Recover hStayOrRec n d hP with
    | .inl ⟨j, hnj, hjd, hRec⟩ =>
      Or.inl ⟨j, hnj, Nat.le_trans hjd (Nat.le_succ (n + d)), hRec⟩
    | .inr hPendD =>
      match hStayOrRec (r.state (n + d)) (r.act (n + d)) (r.state (n + d + 1)) hPendD (r.step (n + d)) with
      | .inl hPendNext => Or.inr hPendNext
      | .inr hRecNext =>
        Or.inl ⟨n + d + 1, Nat.le_trans (Nat.le_add_right n d) (Nat.le_succ (n + d)),
          Nat.le_refl _, hRecNext⟩

/-- Positive weak fairness restores `EventualService` whenever `a` is enabled across `Pending`,
moves `Pending` directly to `Recover`, and every other step keeps `Pending` or reaches `Recover`. -/
theorem posWeakFairRestoresEventualService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (a : A) (Pending Recover : S → Prop)
    (hEn : ∀ s, Pending s → Enabled P s a)
    (hStepRec : ∀ s t, Pending s → P.step s a t → Recover t)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (hFair : PosWeakFair P r a) :
    EventualService r Pending Recover := by
  intro n hP
  obtain ⟨m, hnm, hFairM⟩ := hFair n
  have hmEq : n + (m - n) = m := addSubOfLe hnm
  match scanPendingWindow r Pending Recover hStayOrRec n (m - n) hP with
  | .inl ⟨j, hnj, _, hRec⟩ => exact ⟨j, hnj, hRec⟩
  | .inr hPendM =>
    have hPM : Pending (r.state m) := hmEq ▸ hPendM
    cases hFairM with
    | inl hAct =>
      exact ⟨m + 1, Nat.le_trans hnm (Nat.le_succ m),
        hStepRec (r.state m) (r.state (m + 1)) hPM (hAct ▸ r.step m)⟩
    | inr hDis => exact False.elim (hDis (hEn (r.state m) hPM))

/-- Bounded scheduler fairness (`BoundedFair P Δ r a`) upgrades `EventualService` to an explicit
`Δ + 1` quantitative step bound (`BoundedEventualService r Pending Recover (Δ + 1)`). -/
theorem boundedFairRestoresBoundedService {S : Type _} {A : Type _} {P : Process S A}
    (r : Run P) (Δ : Nat) (a : A) (Pending Recover : S → Prop)
    (hEn : ∀ s, Pending s → Enabled P s a)
    (hStepRec : ∀ s t, Pending s → P.step s a t → Recover t)
    (hStayOrRec : ∀ s b t, Pending s → P.step s b t → Pending t ∨ Recover t)
    (hFair : BoundedFair P Δ r a) :
    BoundedEventualService r Pending Recover (Δ + 1) := by
  intro n hP
  obtain ⟨m, hnm, hmCap, hFairM⟩ := hFair n
  have hmEq : n + (m - n) = m := addSubOfLe hnm
  match scanPendingWindow r Pending Recover hStayOrRec n (m - n) hP with
  | .inl ⟨j, hnj, hjm, hRec⟩ =>
    have hjm' : j ≤ m := hmEq ▸ hjm
    exact ⟨j, hnj, Nat.le_trans hjm' (Nat.le_trans hmCap (Nat.le_succ (n + Δ))), hRec⟩
  | .inr hPendM =>
    have hPM : Pending (r.state m) := hmEq ▸ hPendM
    cases hFairM with
    | inl hAct =>
      exact ⟨m + 1, Nat.le_trans hnm (Nat.le_succ m), Nat.succ_le_succ hmCap,
        hStepRec (r.state m) (r.state (m + 1)) hPM (hAct ▸ r.step m)⟩
    | inr hDis => exact False.elim (hDis (hEn (r.state m) hPM))

end Dao.Core.Dissipation.Fairness
