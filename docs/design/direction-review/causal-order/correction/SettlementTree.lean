import FirstPolicy
import OneRecovery
import HistoryTree
import Reconstruction

/-!
# SettlementTree: Multi-Step Repair Tree with Arbitrary Delivery Wire

Base causal tree for settlement after a silent break following an unknown prior workload `n`:
- Input constraints: prior workload steps emit only a single identical `Msg.load` (never revealing
  `n`), `breakAt` is silent, and each post-break repair step emits whatever an arbitrary delivery
  wire `c : Wire` produces — which may be silent (`none`) or reuse earlier messages (including
  `Msg.load` or prior receipts).
- Control authority: binary choice (`admits`) between continuing repair work (`false`) and
  settling/closing (`true`), while pre-repair and break events remain unconstrained.
- External acceptance: `P : Nat → Nat → Prop` is a given relation specifying which settlement
  counts `k` are acceptable for prior workload `n`; the process is not assumed to discover `P`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System

/-- Physical states of the settlement tree: initial root, prior workload accumulation `prior n`,
active repair after a silent break with `k` repair steps done (`active n k`), and settled terminal
state (`closed n k`). -/
inductive Site where
  | start
  | prior (n : Nat)
  | active (n k : Nat)
  | closed (n k : Nat)

open Site

/-- One-step physical transitions of the settlement tree. -/
inductive Move : Site → Site → Prop where
  | beginRun : Move start (prior 0)
  | grow (n : Nat) : Move (prior n) (prior (n + 1))
  | breakAt (n : Nat) : Move (prior n) (Site.active n 0)
  | work (n k : Nat) : Move (Site.active n k) (Site.active n (k + 1))
  | close (n k : Nat) : Move (Site.active n k) (closed n k)

/-- Underlying transition system for the settlement tree. -/
def process : System Site := ⟨start, Move⟩

def rank : Site → Nat
  | Site.start => 0
  | Site.prior n => n + 1
  | Site.active n k => n + k + 2
  | Site.closed n k => n + k + 3

theorem rank_step {x y : Site} (h : Move x y) : rank y = rank x + 1 := by
  cases h <;> rfl

private def pred : Site → Option Site
  | Site.start => none
  | Site.prior 0 => some Site.start
  | Site.prior (n + 1) => some (Site.prior n)
  | Site.active n 0 => some (Site.prior n)
  | Site.active n (k + 1) => some (Site.active n k)
  | Site.closed n k => some (Site.active n k)

private theorem pred_of_move {x y : Site} (h : Move x y) : pred y = some x := by
  cases h <;> rfl

private theorem step_pred_unique {x₁ x₂ y : Site}
    (h1 : Move x₁ y) (h2 : Move x₂ y) : x₁ = x₂ :=
  Option.some.inj ((pred_of_move h1).symm.trans (pred_of_move h2))

/-- The settlement tree satisfies the intrinsic order laws. -/
theorem laws : process.Laws := by
  have hprior : ∀ n, process.Reach Site.start (Site.prior n) := by
    intro n
    induction n with
    | zero => exact Reach.ofStep Move.beginRun
    | succ n ih => exact Reach.tail ih (Move.grow n)
  have hactive : ∀ n k, process.Reach Site.start (Site.active n k) := by
    intro n k
    induction k with
    | zero => exact Reach.tail (hprior n) (Move.breakAt n)
    | succ k ih => exact Reach.tail ih (Move.work n k)
  have hroot : ∀ x, process.Reach process.root x := by
    intro x
    cases x with
    | start => exact Reach.refl Site.start
    | prior n => exact hprior n
    | active n k => exact hactive n k
    | closed n k => exact Reach.tail (hactive n k) (Move.close n k)
  exact laws_of_rank_unique_pred process hroot rank
    (fun h => rank_step h) (fun h1 h2 => step_pred_unique h1 h2)

/-- Intrinsic events of `process`. -/
abbrev Event := process.Event

/-- Canonical presentation of `process` by its intrinsic events. -/
abbrev H : Presentation process Settlement.Event := Settlement.laws.presentation

/-- Any freshly added event in a one-step transition is positioned at the target site. -/
theorem dest {e : Settlement.Event} {x y : Site} (h : AddsOne H e x y) : e.val = y := by
  have hreach : process.Reach e.val y := h.2.2
  cases hreach with
  | refl => rfl
  | tail hpre hstep =>
    cases step_pred_unique hstep h.1
    exact False.elim (h.2.1 hpre)

/-- Every physical move adds some intrinsic event in `H`. -/
theorem available {x y : Site} (h : Move x y) : ∃ e, AddsOne H e x y := by
  rcases (H.step_iff x y).mp h with ⟨e, hnxe, hy⟩
  exact ⟨e, h, hnxe, (hy e).mpr (Or.inr rfl)⟩

/-- Any event already seen at the target of a move was either seen at its source or is the target
event itself. -/
theorem seen_or_past {e : Settlement.Event} {x y : Site}
    (mv : Move x y) (h : H.seen y e) : H.seen x e ∨ e.val = y := by
  have hreach : process.Reach e.val y := h
  cases hreach with
  | refl => exact Or.inr rfl
  | tail hpre hstep =>
    cases step_pred_unique hstep mv
    exact Or.inl hpre

/-- No event has occurred at the root site `Site.start`. -/
theorem not_start (e : Settlement.Event) : ¬H.seen start e :=
  fun h => e.property.1 (Settlement.laws.antisymm h (Settlement.laws.rooted e.val))

/-- Messages routed to the controller: a single identical `load`, plus optional receipt symbols
`receipt i` (which may also be reused or overlapped with `load` by an arbitrary wire). -/
inductive Msg where
  | load
  | receipt (i : Nat)
  deriving DecidableEq

/-- Arbitrary per-step message delivery wire for post-break work steps. -/
abbrev Wire := Nat → Option Msg

/-- Message emitted upon entering a site under wire `c`: `prior _` emits `load`, `breakAt` is
silent, and `active _ (k + 1)` emits `c k`. -/
def send (c : Wire) : Site → Option Msg
  | Site.prior _ => some .load
  | Site.active _ (k + 1) => c k
  | _ => none

/-- Event-to-message routing determined by wire `c` and the event's destination site. -/
def route (c : Wire) (e : Settlement.Event) : Option Msg := send c e.val

/-- Messages already heard by the controller at `Site.active _ k`: either `load` or some message
delivered at an earlier repair step `i < k`. -/
def Heard (c : Wire) (k : Nat) (m : Msg) : Prop :=
  m = .load ∨ ∃ i, i < k ∧ c i = some m

/-- Step `i` delivers a genuinely new message `m` not heard at any earlier step. -/
def NewAt (c : Wire) (i : Nat) (m : Msg) : Prop :=
  c i = some m ∧ ¬Heard c i m

/-- Progress mark predicate: `0` is trivially marked, and `i + 1` is marked when step `i` delivers
a message not previously heard. -/
def Mark (c : Wire) : Nat → Prop
  | 0 => True
  | i + 1 => ∃ m, NewAt c i m

/-- Repair actions are post-break work steps and final settlement. -/
def isRepair : Site → Prop
  | Site.active _ (_ + 1) | closed _ _ => True
  | _ => False

/-- Predicate identifying repair events. -/
def repair (e : Settlement.Event) : Prop := isRepair e.val

/-- Binary control menu: `false` permits continuing repair work, `true` permits closing, and
non-repair events are always admitted. -/
def admits (stop : Bool) : Site → Prop
  | Site.active _ (_ + 1) => stop = false
  | closed _ _ => stop = true
  | _ => True

/-- State-independent supply menu indexed by the controller's binary decision. -/
def menus (b : Bool) (_ : Site) (e : Settlement.Event) : Prop := admits b e.val

/-- External outcome predicate for a given acceptance relation `P : Nat → Nat → Prop`: active
states require further action, and closing at `(n, k)` succeeds iff `P n k`. -/
def good (P : Nat → Nat → Prop) : Site → Prop
  | Site.active _ _ => False
  | closed n k => P n k
  | _ => True

/-- Reactive recovery mandate induced by `repair` and `good P`. -/
abbrev task (P : Nat → Nat → Prop) : Mandate Site Settlement.Event :=
  recovery Settlement.repair (good P)

/-- Live reactive service of `task P` by controller `(upd, init, sel)` under wire `c`. -/
abbrev Works {V : Type} (c : Wire) (P : Nat → Nat → Prop)
    (upd : Msg → V → V) (init : V) (sel : V → Bool) : Prop :=
  Serves H (task P) menus (route c) upd init sel

/-- Joint `(site, memory)` reachability from `(Site.start, init)` under wire `c` and controller
`(upd, init, sel)`. -/
abbrev Arrived {V : Type} (c : Wire) (upd : Msg → V → V) (init : V) (sel : V → Bool)
    (x : Site) (v : V) : Prop :=
  (driven H menus (route c) upd init sel).Reach (Site.start, init) (x, v)

/-- Every event seen at `Site.prior n` routes to `some Msg.load`. -/
theorem seen_prior {c : Wire} {n : Nat} {e : Settlement.Event} (h : H.seen (Site.prior n) e) :
    route c e = some Msg.load := by
  induction n with
  | zero =>
    rcases seen_or_past Move.beginRun h with hstart | hval
    · exact False.elim (not_start e hstart)
    · show send c e.val = some Msg.load
      rw [hval]
      rfl
  | succ n ih =>
    rcases seen_or_past (Move.grow n) h with hprev | hval
    · exact ih hprev
    · show send c e.val = some Msg.load
      rw [hval]
      rfl

private theorem seen_step_msg {c : Wire} {x y : Site} {m : Msg} (mv : Move x y) :
    (∃ e, H.seen y e ∧ route c e = some m) ↔
      (∃ e, H.seen x e ∧ route c e = some m) ∨ send c y = some m := by
  constructor
  · rintro ⟨e, hy, hroute⟩
    rcases seen_or_past mv hy with hx | hval
    · exact Or.inl ⟨e, hx, hroute⟩
    · exact Or.inr (by rw [← hval]; exact hroute)
  · rcases available mv with ⟨e₀, he₀⟩
    rintro (⟨e, hx, hroute⟩ | hsend)
    · exact ⟨e, (he₀.seen e).mpr (Or.inl hx), hroute⟩
    · refine ⟨e₀, he₀.2.2, ?_⟩
      show send c e₀.val = some m
      rw [dest he₀]
      exact hsend

private theorem seen_prior_iff {c : Wire} {n : Nat} {m : Msg} :
    (∃ e, H.seen (Site.prior n) e ∧ route c e = some m) ↔ m = .load := by
  constructor
  · rintro ⟨e, hseen, hroute⟩
    have hload : route c e = some Msg.load := seen_prior hseen
    exact Option.some.inj (hroute.symm.trans hload)
  · rintro rfl
    cases n with
    | zero =>
      rcases available Move.beginRun with ⟨e, he⟩
      refine ⟨e, he.2.2, ?_⟩
      show send c e.val = some Msg.load
      rw [dest he]
      rfl
    | succ n =>
      rcases available (Move.grow n) with ⟨e, he⟩
      refine ⟨e, he.2.2, ?_⟩
      show send c e.val = some Msg.load
      rw [dest he]
      rfl

/-- A message `m` has been heard by step `k` under wire `c` iff some event already seen at
`Site.active n k` routes to `some m`. -/
theorem seen_iff {c : Wire} {n k : Nat} {m : Msg} :
    Heard c k m ↔ ∃ e, H.seen (Site.active n k) e ∧ route c e = some m := by
  induction k with
  | zero =>
    rw [seen_step_msg (Move.breakAt n), seen_prior_iff]
    constructor
    · rintro (rfl | ⟨i, hi, _⟩)
      · exact Or.inl rfl
      · have hi' : Nat.le (Nat.succ i) 0 := hi
        cases hi'
    · rintro (rfl | hnone)
      · exact Or.inl rfl
      · have hnone' : (none : Option Msg) = some m := hnone
        cases hnone'
  | succ k ih =>
    rw [seen_step_msg (Move.work n k), ← ih]
    constructor
    · rintro (rfl | ⟨i, hi, hci⟩)
      · exact Or.inl (Or.inl rfl)
      · have hi' : Nat.le (Nat.succ i) (Nat.succ k) := hi
        cases hi' with
        | refl => exact Or.inr hci
        | step hlt => exact Or.inl (Or.inr ⟨i, hlt, hci⟩)
    · rintro ((rfl | ⟨i, hi, hci⟩) | hck)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, Nat.le.step hi, hci⟩
      · exact Or.inr ⟨k, Nat.le.refl, hck⟩

/-- Messages heard are monotone in the repair step count. -/
theorem Heard.mono {c : Wire} {i j : Nat} {m : Msg} (h : Heard c i m) (le : i ≤ j) :
    Heard c j m := by
  rcases h with rfl | ⟨k, hk, hck⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, Nat.le_trans hk le, hck⟩

end Intrinsic.Repair.Receipt.Settlement
