import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.JointKernel

set_option genInjectivity false

/-!
# Margin Transfer Between Two Worlds With the Same Reading

**Main theorem.** `blindSafetyLeavesOffset`: when two states share a reading and differ in hidden margin by `δ`, any viability kernel keeping the thin state above `need` also keeps the thick state above `need + δ`.

A process `P` is read through a window `q`; a readable score `u ∘ q` is paid one for one from a
hidden margin `m` while the margin is at least `need` (`PaidFromMargin`). Under `ReachLift`
(`Dao.Core.Kernel.JointKernel`: states with the same reading reach the same readings), take two states
`s` (thin) and `t` (thick) with the same reading and `m s + δ = m t`. If the process, started at
`t`, ever takes the margin below `need + δ`, then started at `s` it reaches a state below `need`
(`offsetUsedBreaches`, a finite witness of the breach). In kernel form: whatever persists for
`need ≤ m` at `s` persists for `need + δ ≤ m` at `t` (`blindSafetyLeavesOffset`).

What this says and what it does not:

* It is a lower bound on the margin left unused in the thick world. It is not a measure of what
  the reader forgoes by not seeing the margin: in `oneShotNothingForgone` the offset is `3` and
  the thick world's best score is reached in the thin world too, safely. Comparing what an informed
  policy and a common safe policy can each obtain needs policies and a value functional, which
  are not defined here.
* `ReachLift` compares reachable endpoints, not histories. In `ringsHistoriesApart` two directed
  rings satisfy every premise of `offsetUsedBreaches`, the thin ring breaches, and a reader with
  memory tells the two rings apart at the first new reading, before the breach. The reader of the
  centre is memoryless; `reachLiftId` shows that the identity window satisfies `ReachLift` for
  every process.
* The other face of `ReachLift` is exact: it holds iff, for every guard, "some state with the same
  reading persists" (`LooksAlive`) is invariant under the process
  (`reachLiftIffLooksAliveInvariant`): the window never denies persistence. Only "looks alive" is
  kept; "looks alive and does not persist" need not be (`looksAliveOutNotInvariant`).

Two small seams close the module. `noExit`: from a state in an invariance kernel, every reachable
state is in it again, so a run that breaches was never in the kernel. `unreadIffFiberLift`: the
`Unread` premise that the library's closed-capture lock (`Observation.Unread`, used with
`unreadCourse` and `lockedStays`) is combined with is exactly `FiberLift` of the reading step on
the window (share, rule).

All of this is the standard theory of knowledge and time on a transition system; no new mathematics is claimed. Nothing here says that optimising on a window
drives a system into a blind region or out of its kernel.
-/

namespace Dao.Core.Dissipation.MarginTransfer

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Observation

open Dao.Core.Kernel.JointKernel

universe u v w

/-! ## 1. Staying in the kernel -/

section Stay

variable {S : Type u} {A : Type v}

/-- From a state in the invariance kernel of `G`, every reachable state is in that kernel again. -/
theorem noExit {P : Process S A} {G : S → Prop} {s t : S}
    (hs : ViabilityKernel P G s) (h : Reach P s t) : ViabilityKernel P G t :=
  fun x hx => hs x (Reach.trans h hx)

end Stay

/-! ## 2. The window never denies persistence -/

section Looks

variable {S : Type u} {A : Type v} {O : Type w}

/-- Some state with the same reading as `s` is in the invariance kernel of `G`. -/
def LooksAlive (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  ∃ t, q s = q t ∧ ViabilityKernel P G t

/-- Under `ReachLift`, `LooksAlive` is kept by every step, for every guard. -/
theorem looksAliveInvariant {P : Process S A} {q : S → O} (hL : ReachLift P q) (G : S → Prop) :
    Invariant P (LooksAlive P q G) :=
  fun s _ s' step ⟨t, hq, ht⟩ =>
    match hL t s hq.symm s' (Reach.ofStep step) with
    | ⟨t', hr, hq'⟩ => ⟨t', hq'.symm, noExit ht hr⟩

/-- `ReachLift` holds iff, for every guard, `LooksAlive` is invariant under the process. -/
theorem reachLiftIffLooksAliveInvariant (P : Process S A) (q : S → O) :
    ReachLift P q ↔ ∀ G : S → Prop, Invariant P (LooksAlive P q G) :=
  ⟨fun hL G => looksAliveInvariant hL G,
   fun hInv s _ hq _ hr =>
     match (hInv (fun x => Reach P s x)).reach hr ⟨s, hq.symm, fun _ hx => hx⟩ with
     | ⟨s', hq', hs'⟩ => ⟨s', hs' s' (Reach.refl P s'), hq'.symm⟩⟩

/-- The identity window satisfies `ReachLift` for every process. -/
theorem reachLiftId (P : Process S A) : ReachLift P (fun s => s) :=
  fun _ _ hq t' hr => ⟨t', Eq.subst (motive := fun x => Reach P x t') hq.symm hr, rfl⟩

/-- A process on `Bool` that steps every state to `true`. -/
def recoverProc : Process Bool Unit :=
  detProcess (fun _ => true)

theorem recoverKernelTrue : ViabilityKernel recoverProc (fun b => b = true) true :=
  ViabilityCert.kernel (K := fun b => b = true)
    ⟨fun _ h => h, fun _ _ _ step _ => step⟩ rfl

/-- Only "looks alive" is kept. Under a constant window (`ReachLift` holds), the state `false`
lies outside the guard `b = true` and looks alive, and its step leads into the kernel: "looks alive
and is not in the kernel" is not invariant. -/
theorem looksAliveOutNotInvariant :
    ReachLift recoverProc (fun _ : Bool => ()) ∧
    ¬ Invariant recoverProc (fun s =>
        LooksAlive recoverProc (fun _ : Bool => ()) (fun b => b = true) s ∧
        ¬ ViabilityKernel recoverProc (fun b => b = true) s) :=
  ⟨fun s _ _ _ _ => ⟨s, Reach.refl _ s, rfl⟩,
   fun hInv =>
     (hInv false () true rfl
        ⟨⟨true, rfl, recoverKernelTrue⟩,
         fun h => nomatch h false (Reach.refl _ false)⟩).2 recoverKernelTrue⟩

end Looks

/-! ## 3. The score is paid from a hidden margin -/

section Coupling

variable {S : Type u} {A : Type v} {O : Type w}

/-- Inside `need ≤ m`, every step keeps `u (q ·) + m`: whatever the readable score gains, the
hidden margin loses, one for one. -/
def PaidFromMargin (P : Process S A) (q : S → O) (u : O → Nat) (m : S → Nat) (need : Nat) : Prop :=
  ∀ x a y, P.step x a y → need ≤ m x → u (q y) + m y = u (q x) + m x

variable {P : Process S A} {q : S → O} {u : O → Nat} {m : S → Nat} {need : Nat}

/-- Along a trace, either `u (q ·) + m` is the same at the end as at the start, or the trace
passes a state below `need` at which it is still the same as at the start. -/
theorem budgetOrDip (hPay : PaidFromMargin P q u m need) :
    ∀ {s s' : S} {as : List A}, Trace P s as s' →
      (∃ x, Reach P s x ∧ m x < need ∧ u (q x) + m x = u (q s) + m s) ∨
        u (q s') + m s' = u (q s) + m s
  | _, _, [], .nil _ => .inr rfl
  | s, _, _ :: _, .cons step rest =>
    match Nat.lt_or_ge (m s) need with
    | .inl low => .inl ⟨s, Reach.refl P s, low, rfl⟩
    | .inr ok =>
      match budgetOrDip hPay rest with
      | .inl ⟨x, hr, low, kept⟩ =>
        .inl ⟨x, Reach.trans (Reach.ofStep step) hr, low, kept.trans (hPay _ _ _ step ok)⟩
      | .inr kept => .inr (kept.trans (hPay _ _ _ step ok))

/-- With the same reading at the start and at the end of two runs whose sums are both unchanged,
the margins still differ by the starting offset `δ`. -/
theorem offsetCarried {s t s' y : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hqs : q s' = q y)
    (hby : u (q y) + m y = u (q t) + m t) (hbs : u (q s') + m s' = u (q s) + m s) :
    m y = m s' + δ :=
  have e : u (q y) + m y = u (q y) + (m s' + δ) :=
    calc u (q y) + m y = u (q t) + m t := hby
      _ = u (q s) + (m s + δ) := by rw [hδ, congrArg u hq]
      _ = (u (q s) + m s) + δ := (Nat.add_assoc _ _ _).symm
      _ = (u (q s') + m s') + δ := by rw [hbs]
      _ = (u (q y) + m s') + δ := by rw [congrArg u hqs]
      _ = u (q y) + (m s' + δ) := Nat.add_assoc _ _ _
  addLeftCancel e

/-- `s` (thin) and `t` (thick) have the same reading and `m s + δ = m t`. If the process,
started at `t`, ever takes the margin below `need + δ`, then started at `s` it reaches a state
below `need`. -/
theorem offsetUsedBreaches (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t t' : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hr : Reach P t t') (uses : m t' < need + δ) :
    ∃ x, Reach P s x ∧ m x < need :=
  have dipped : ∃ y, Reach P t y ∧ m y < need + δ ∧ u (q y) + m y = u (q t) + m t :=
    match hr with
    | ⟨_, tr⟩ =>
      match budgetOrDip hPay tr with
      | .inl ⟨y, hry, low, kept⟩ =>
        ⟨y, hry, Nat.lt_of_lt_of_le low (Nat.le_add_right need δ), kept⟩
      | .inr kept => ⟨t', hr, uses, kept⟩
  match dipped with
  | ⟨y, hry, lowY, keptY⟩ =>
    match hL s t hq y hry with
    | ⟨s', ⟨_, trs⟩, hqs⟩ =>
      match budgetOrDip hPay trs with
      | .inl ⟨x, hrx, low, _⟩ => ⟨x, hrx, low⟩
      | .inr keptS =>
        ⟨s', ⟨_, trs⟩, Nat.lt_of_add_lt_add_right
          (Nat.lt_of_le_of_lt (Nat.le_of_eq (offsetCarried hq hδ hqs keptY keptS).symm) lowY)⟩

/-- Kernel form: if `s` persists for `need ≤ m`, then `t`, with the same reading and `δ` more
margin, persists for `need + δ ≤ m`. A lower bound on the margin left unused at `t`. -/
theorem blindSafetyLeavesOffset (hL : ReachLift P q) (hPay : PaidFromMargin P q u m need)
    {s t : S} {δ : Nat} (hq : q s = q t) (hδ : m s + δ = m t)
    (hThin : ViabilityKernel P (fun x => need ≤ m x) s) :
    ViabilityKernel P (fun x => need + δ ≤ m x) t :=
  fun t' hr =>
    match Nat.lt_or_ge (m t') (need + δ) with
    | .inr ok => ok
    | .inl uses =>
      match offsetUsedBreaches hL hPay hq hδ hr uses with
      | ⟨x, hrx, low⟩ => absurd (hThin x hrx) (Nat.not_le_of_gt low)

end Coupling

/-! ## 4. The two limits, as models

`oneShot`: states are pairs (score, margin); the one step goes from score `0` to score `1` and
takes one unit of margin. `TwoRings`: two directed rings of three states each. -/

section OneShot

/-- From score `0`, one step to score `1`, paid with one unit of margin. -/
def oneShot : Process (Nat × Nat) Unit where
  step x _ y := x.1 = 0 ∧ y = (1, x.2 - 1)

theorem oneShotReach : ∀ {x y : Nat × Nat}, Reach oneShot x y → y = x ∨ (x.1 = 0 ∧ y = (1, x.2 - 1))
  | _, _, ⟨_, .nil _⟩ => .inl rfl
  | _, _, ⟨_, .cons step (.nil _)⟩ => .inr step
  | _, _, ⟨_, .cons step (.cons step' _)⟩ =>
    absurd (Eq.subst (motive := fun z : Nat × Nat => z.1 = 0) step.2 step'.1 : (1 : Nat) = 0)
      (fun e => Nat.lt_irrefl 0 (Eq.subst (motive := fun z => 0 < z) e Nat.zero_lt_one))

theorem oneShotPaid : PaidFromMargin oneShot (fun x => x.1) (fun z => z) (fun x => x.2) 2 := by
  intro x _ y step hm
  obtain ⟨h0, e⟩ := step
  show y.1 + y.2 = x.1 + x.2
  rw [e, h0]
  exact (Nat.add_comm 1 (x.2 - 1)).trans
    ((subAddCancel (Nat.le_trans (Nat.le_succ 1) hm)).trans (Nat.zero_add _).symm)

theorem oneShotReachLift : ReachLift oneShot (fun x => x.1) := by
  intro s t hq t' hr
  cases oneShotReach hr with
  | inl e => exact ⟨s, Reach.refl _ s, by rw [e]; exact hq⟩
  | inr h => exact ⟨(1, s.2 - 1), Reach.ofStep (a := ()) ⟨hq.trans h.1, rfl⟩, by rw [h.2]⟩

theorem oneShotSafe {k : Nat} (hk : 3 ≤ k) :
    ViabilityKernel oneShot (fun x => 2 ≤ x.2) (0, k) := by
  intro y hr
  cases oneShotReach hr with
  | inl e => rw [e]; exact Nat.le_trans (Nat.le_succ 2) hk
  | inr h =>
    rw [h.2]
    exact Nat.le_of_succ_le_succ
      (Eq.subst (motive := fun z => 3 ≤ z) (subAddCancel (Nat.le_trans (Nat.le_succ_of_le
        (Nat.le_succ 1)) hk)).symm hk)

/-- The offset is a lower bound on the margin left, not what the reader forgoes. Thin margin `5`,
thick margin `8`, floor `2`, one paid step: every premise of `blindSafetyLeavesOffset` holds and
it leaves `3` units unused in the thick world, yet no reachable state of the thick world scores
more than `1`, and the thin world reaches score `1` while persisting. -/
theorem oneShotNothingForgone :
    PaidFromMargin oneShot (fun x => x.1) (fun z => z) (fun x => x.2) 2 ∧
    ReachLift oneShot (fun x => x.1) ∧
    ViabilityKernel oneShot (fun x => 2 ≤ x.2) (0, 5) ∧
    ViabilityKernel oneShot (fun x => 2 + 3 ≤ x.2) (0, 8) ∧
    (∃ x, Reach oneShot (0, 5) x ∧ x.1 = 1) ∧
    (∀ x, Reach oneShot (0, 8) x → x.1 ≤ 1) :=
  ⟨oneShotPaid, oneShotReachLift, oneShotSafe (Nat.le_of_ble_eq_true rfl),
   blindSafetyLeavesOffset (s := (0, 5)) (δ := 3) oneShotReachLift oneShotPaid rfl rfl
     (oneShotSafe (Nat.le_of_ble_eq_true rfl)),
   ⟨(1, 4), Reach.ofStep (a := ()) ⟨rfl, rfl⟩, rfl⟩,
   fun x hr => match oneShotReach hr with
     | .inl e => by rw [e]; exact Nat.zero_le 1
     | .inr h => by rw [h.2]; exact Nat.le_refl 1⟩

end OneShot

section Rings

/-- Two directed rings: `a0 → a1 → a2 → a0` and `b0 → b1 → b2 → b0`. -/
inductive TwoRings where
  | a0 | a1 | a2 | b0 | b1 | b2

namespace TwoRings

def next : TwoRings → TwoRings
  | a0 => a1 | a1 => a2 | a2 => a0 | b0 => b1 | b1 => b2 | b2 => b0

/-- Readings `0, 1, 2` around the first ring and `0, 2, 1` around the second. -/
def reading : TwoRings → Nat
  | a0 => 0 | a1 => 1 | a2 => 2 | b0 => 0 | b1 => 2 | b2 => 1

/-- Margin `3 - reading` on the first ring and `4 - reading` on the second. -/
def margin : TwoRings → Nat
  | a0 => 3 | a1 => 2 | a2 => 1 | b0 => 4 | b1 => 2 | b2 => 3

/-- The second ring. -/
def thick : TwoRings → Prop
  | a0 | a1 | a2 => False
  | b0 | b1 | b2 => True

end TwoRings

open TwoRings

def rings : Process TwoRings Unit :=
  detProcess TwoRings.next

theorem ringsReadingsCovered (s t : TwoRings) :
    t.reading = s.reading ∨ t.reading = s.next.reading ∨ t.reading = s.next.next.reading := by
  cases s <;> cases t <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

theorem ringsReachLift : ReachLift rings TwoRings.reading :=
  fun s _ _ t' _ =>
    match ringsReadingsCovered s t' with
    | .inl e => ⟨s, Reach.refl _ s, e.symm⟩
    | .inr (.inl e) => ⟨s.next, Reach.ofStep (a := ()) rfl, e.symm⟩
    | .inr (.inr e) =>
      ⟨s.next.next, Reach.trans (Reach.ofStep (a := ()) rfl) (Reach.ofStep (a := ()) rfl), e.symm⟩

theorem ringsPaid : PaidFromMargin rings TwoRings.reading (fun z => z) TwoRings.margin 2 := by
  intro x _ y step _
  rw [step]
  cases x <;> rfl

theorem ringsThickKernel : ViabilityKernel rings (fun x => 2 ≤ x.margin) b0 :=
  ViabilityCert.kernel (K := thick)
    ⟨fun s h => by
       cases s <;> first | exact False.elim h | exact Nat.le_of_ble_eq_true rfl,
     fun s _ t step h => by
       rw [step]
       cases s <;> first | exact trivial | exact False.elim h⟩
    trivial

/-- `ReachLift` compares endpoints, not histories. The two rings satisfy every premise of
`offsetUsedBreaches` with `s = a0`, `t = b0`, `δ = 1`, `need = 2`; the second ring persists and
the first reaches margin `1`. Yet every successor of `a0` reads `1` and every successor of `b0`
reads `2`, and the first ring is still above `need` there: a reader that remembers the first new
reading tells the worlds apart before the breach. -/
theorem ringsHistoriesApart :
    PaidFromMargin rings TwoRings.reading (fun z => z) TwoRings.margin 2 ∧
    ReachLift rings TwoRings.reading ∧
    a0.reading = b0.reading ∧
    a0.margin + 1 = b0.margin ∧
    ViabilityKernel rings (fun x => 2 ≤ x.margin) b0 ∧
    (∃ x, Reach rings a0 x ∧ x.margin < 2) ∧
    (∀ a y, rings.step a0 a y → 2 ≤ y.margin ∧ y.reading = 1) ∧
    (∀ a y, rings.step b0 a y → y.reading = 2) :=
  ⟨ringsPaid, ringsReachLift, rfl, rfl, ringsThickKernel,
   ⟨a2, Reach.trans (Reach.ofStep (a := ()) rfl) (Reach.ofStep (a := ()) rfl), Nat.lt_succ_self 1⟩,
   fun _ _ e => Eq.subst (motive := fun z => 2 ≤ z.margin ∧ z.reading = 1) e.symm
     ⟨Nat.le_refl 2, rfl⟩,
   fun _ _ e => Eq.subst (motive := fun z => z.reading = 2) e.symm rfl⟩

end Rings

/-! ## 5. The closed-capture lock's `Unread` is `FiberLift` on (share, rule) -/

section Lock

variable {A : Type u} {B : Type v} {R : Type w}

/-- The window of the lock: the share `A` and the rule `R`, not the part `B` beyond the share. -/
def shareRule (c : (A × B) × R) : A × R :=
  (c.1.1, c.2)

theorem unreadFiberLift {f : A × B → R → A × B} {h : A × B → R → R} (unread : Unread f h)
    (r : Bool) : FiberLift (detProcess (turn f h r)) (shareRule (A := A) (B := B) (R := R)) := by
  intro s t hq _ t' step
  refine ⟨turn f h r s, rfl, ?_⟩
  have h1 : s.1.1 = t.1.1 := congrArg (fun p : A × R => p.1) hq
  have h2 : s.2 = t.2 := congrArg (fun p : A × R => p.2) hq
  have same := turnUnread unread r s t h1 h2
  rw [step]
  show ((turn f h r s).1.1, (turn f h r s).2) = ((turn f h r t).1.1, (turn f h r t).2)
  rw [same.1, same.2]

/-- `Unread f h` is exactly `FiberLift` of the reading step `turn f h true` on (share, rule). -/
theorem unreadIffFiberLift {f : A × B → R → A × B} {h : A × B → R → R} :
    Unread f h ↔ FiberLift (detProcess (turn f h true)) (shareRule (A := A) (B := B) (R := R)) :=
  ⟨fun unread => unreadFiberLift unread true,
   fun hF =>
     have key : ∀ a b b' g, (f (a, b) g).1 = (f (a, b') g).1 ∧ h (a, b) g = h (a, b') g :=
       fun a b b' g =>
         match hF ((a, b), g) ((a, b'), g) rfl () (turn f h true ((a, b'), g)) rfl with
         | ⟨s', hs', hq⟩ =>
           have e : shareRule (turn f h true ((a, b), g)) =
               shareRule (turn f h true ((a, b'), g)) := by
             rw [hs'] at hq
             exact hq
           ⟨congrArg (fun p : A × R => p.1) e, congrArg (fun p : A × R => p.2) e⟩
     ⟨fun a b b' g => (key a b b' g).1, fun a b b' g => (key a b b' g).2⟩⟩

end Lock

end Dao.Core.Dissipation.MarginTransfer
