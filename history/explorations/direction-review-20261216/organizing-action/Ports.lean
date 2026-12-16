import Responses
import Faces

/-! Feedback through two physical ports. Histories are the finite pairing
traces from formation-of-concern. No score, chosen side or program counter
is stored separately. A silent encounter can still change the wiring. -/
set_option autoImplicit false

namespace Organizing.Ports
open Concern.Reaction

abbrev Event := Bool × Bool
abbrev H := Trace Bool Bool
def add (h : H) (e : Event) := e :: h
def pulses := evoke true true false
def net (h : H) := diff (pulses h)
def value (e : Event) := diff (matchPair true true false e.1 e.2)

theorem add_net (h : H) (e : Event) : net (add h e) = net h + value e := by
  cases e
  simp only [net, pulses, add, evoke, pool, diff_mix, value, Int.add_comm]

theorem append_net (h w : H) : net (w.foldl add h) = net h + net w := by
  induction w generalizing h with
  | nil => exact (Int.add_zero _).symm
  | cons e w ih =>
    change net (w.foldl add (add h e)) = net h + net (add w e)
    rw [ih, add_net, add_net]; omega

def single (b : Bool) : Event := (true,b)
def quiet : Event := (false,true)

theorem copies (b : Bool) (n : Nat) :
    net (List.replicate n (single b)) = if b then (n : Int) else -(n : Int) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change net (add _ (single b)) = _
    rw [add_net, ih]
    cases b <;> simp [value, single, matchPair, diff] <;> omega

/-- Coding of the terminal support. true = left, false = right, none = silent. -/
def sign (x : Int) : Option Bool :=
  if 0 < x then some true else if x < 0 then some false else none

theorem sign_none (x : Int) : sign x = none ↔ x = 0 := by
  unfold sign
  split <;> simp_all <;> omega

def role (h : H) := sign (net h)
def ask (o : Option Bool) (h : H) := role h = o

theorem prepare (x : Int) : ∃ h, net h = x := by
  by_cases pos : 0 ≤ x
  · exact ⟨List.replicate x.toNat (single true), by rw [copies]; simp; omega⟩
  · exact ⟨List.replicate (-x).toNat (single false), by rw [copies]; simp; omega⟩

/-- A single continuation that silences one history distinguishes every
different net. Only the surviving role is tested, never the pulse count. -/
theorem old (h k : H) : Dao.Core.Continuation.Same add ask h k ↔ net h = net k := by
  constructor
  · intro e
    obtain ⟨w,hw⟩ := prepare (-net h)
    have q := e (w,none)
    simp only [Dao.Core.Continuation.after, ask, role, sign_none, append_net, hw] at q
    omega
  · intro e ⟨w,o⟩
    simp only [Dao.Core.Continuation.after, ask, role, append_net, e]

/-- Crossing the wires swaps the physical outputs. -/
def wire (h : H) : Bool := decide (h.length % 2 = 1)
def physical (cross : Bool) (p : Pulses) := if cross then swap p else p
def via (cross b : Bool) := if cross then !b else b
def port (h : H) := sign (diff (physical (wire h) (pulses h)))

theorem grounded (h : H) :
    let p := physical (wire h) (pulses h)
    (port h = some true ↔ Left p) ∧ (port h = some false ↔ Right p) ∧
    (port h = none ↔ Settles p ⟨0,0⟩) := by
  simp only [port, left_iff, right_iff, silent_iff, sign_none]
  unfold sign
  split <;> simp_all <;> omega

theorem routing (h : H) : port h = (role h).map (via (wire h)) := by
  have neg (p : Pulses) : diff (swap p) = -diff p := by simp [diff, swap]; omega
  unfold port physical role net
  cases wire h
  · simp only [Bool.false_eq_true, if_false]
    cases sign (diff (pulses h)) <;> rfl
  · simp only [if_true, neg]
    generalize diff (pulses h) = x
    by_cases a : 0 < x
    · simp [sign, a, via]; omega
    by_cases b : x < 0
    · simp [sign, a, b, via]
    have z : x = 0 := by omega
    rw [z]
    rfl

/-- Every net has both implementations, reached from empty by prepending
the events of a finite list. One unmatched event swaps the wires. -/
theorem realizable (x : Int) (c : Bool) : ∃ h, net h = x ∧ wire h = c := by
  obtain ⟨h,e⟩ := prepare x
  by_cases hc : wire h = c
  · exact ⟨h,e,hc⟩
  · refine ⟨add h quiet, by rw [add_net, e]; exact Int.add_zero _, ?_⟩
    cases c <;> simp [wire,add] at hc ⊢ <;> omega

/-- Each physical port returns a finite word through the wiring in place
at the start of this round. Silence sends nothing. -/
abbrev Return := Bool → Bool → H
def reply (R : Return) (h : H) (_ : Unit) : H :=
  match port h with
  | none => []
  | some p => R (wire h) p

def effect (R : Return) (c b : Bool) : Int := net (R c (via c b))

theorem sent (R : Return) (h : H) :
    net (reply R h ()) = ((role h).map (effect R (wire h))).getD 0 := by
  unfold reply
  rw [routing]
  cases role h <;> rfl

theorem local_test (R : Return) :
    Preserves add ask (reply R) ↔ ∀ b, effect R false b = effect R true b := by
  rw [substitution]
  simp only [old, append_net, Int.add_right_inj]
  constructor
  · intro e b
    obtain ⟨h,hh,hc⟩ := realizable (if b then 1 else -1) false
    obtain ⟨k,hk,kc⟩ := realizable (if b then 1 else -1) true
    have r := e h k (hh.trans hk.symm) ()
    rw [sent, sent, hc, kc] at r
    unfold role at r
    rw [hh,hk] at r
    cases b <;> exact r
  · intro eq h k he u
    rw [sent, sent]
    unfold role
    rw [he]
    cases sign (net k) with
    | none => rfl
    | some b => cases wire h <;> cases wire k <;> simp [eq]

/-- If the return path ignores the wiring, the ports must have the
same net effect for the old abstraction to remain exact. -/
theorem fixed_return (F : Bool → H) :
    Preserves add ask (reply (fun _ => F)) ↔ net (F true) = net (F false) := by
  rw [local_test]
  exact ⟨fun h => h true, fun e b => by cases b; exact e.symm; exact e⟩

end Organizing.Ports
