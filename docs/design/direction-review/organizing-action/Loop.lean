import Silence

/-! Autonomous repetition of actual responses. The selected port returns
events to the very same trace that produced its activity. -/
set_option autoImplicit false
namespace Organizing.Ports
open Organizing.Balance

def cycle (R : Return) (h : H) : Nat → H
  | 0 => h
  | t+1 => cycle R (run add (reply R) h ()) t

/-- Effective return sizes. The return may contain any number of other
events and can use a different word for each physical port. -/
def Opposing (R : Return) (a b : Nat) :=
  ∀ c r, effect R c r = if r then -(a : Int) else (b : Int)

variable {R : Return} {a b : Nat}
theorem Opposing.preserves (e : Opposing R a b) : Preserves add ask (reply R) :=
  (local_test R).mpr fun r => (e false r).trans (e true r).symm

theorem step_net (e : Opposing R a b) (h : H) :
    net (run add (reply R) h ()) = move a b (net h) := by
  unfold run
  rw [append_net, sent]
  unfold role sign move
  split
  · simp [e _ _, Int.sub_eq_add_neg]
  · split <;> simp [e _ _]

theorem from_trace (e : Opposing R a b) (h : H) (n : Nat) :
    net (cycle R h n) = path a b (net h) n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [cycle, ih, step_net e, path]

theorem falls_silent (e : Opposing R a b) (ha : 0 < a) (hb : 0 < b) (h : H) :
    (∃ n, port (cycle R h n) = none) ↔ (↑(Nat.gcd a b) : Int) ∣ net h := by
  rw [← stops_iff ha hb]
  unfold Stops
  apply exists_congr
  intro n
  rw [routing]
  simp [role, sign_none, from_trace e]

/-- Entire sequences of surviving roles, allowing different physical
ports and different durations for each complete response. -/
theorem distinction (e : Opposing R a b) (ha : 0 < a) (hb : 0 < b)
    {h k : H} (lt : net h < net k) :
    (∀ n, role (cycle R h n) = role (cycle R k n)) ↔
      ∀ z : Int, net h ≤ z → z ≤ net k → ¬ (↑(Nat.gcd a b) : Int) ∣ z := by
  simp only [role, from_trace e]
  exact gap_iff ha hb lt

/-- A wiring-aware implementation. If a ≠ b even the number of pulses
at a fixed port depends on the crossing. Passive.lean removes this
assumption. The second port also leaves an unmatched trace. -/
def compensated (a b : Nat) (c p : Bool) : H :=
  let r := via c p
  List.replicate (if r then a else b) (single (!r)) ++ (if p then [] else [quiet])

theorem compensated_law (a b : Nat) : Opposing (compensated a b) a b := by
  have pad (h : H) : net (h ++ [quiet]) = net h := by
    induction h with
    | nil => rfl
    | cons u h ih =>
      change net (add (h ++ [quiet]) u) = net (add h u)
      rw [add_net,ih,add_net]
  intro c r
  cases c <;> cases r <;>
    simp [effect, compensated, via, pad, copies]

/-- Only re-pairing the same two inventories reverses the physical
survivor, hence which return is written, with the wiring held fixed. -/
theorem formed (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    let h : H := [(true,true),(false,false)]
    let k : H := [(true,false),(false,true)]
    let R := compensated a b
    Concern.Reaction.Same h k ∧ wire h = wire k ∧
      port h = some true ∧ port k = some false ∧
      net (cycle R h 1) < net h ∧ net k < net (cycle R k 1) := by
  refine ⟨Concern.Reaction.switch_same .., rfl, rfl, rfl, ?_, ?_⟩
  · rw [from_trace (compensated_law a b)]
    change (1 : Int) - a < 1
    omega
  · rw [from_trace (compensated_law a b)]
    change (-1 : Int) < -1 + b
    omega

end Organizing.Ports
