import Dao.Core.Communication.LocalRegeneration

/-!
# What does a probe leave behind?

**Main theorem.** `successIff`: the final write completes the period-two orbit without spreading iff it matches the hidden phase bit `b`.

Two pairs at spacing seven start in opposite phases. Lighting −5 just once creates
a repeatable reading at −3 on odd ticks. The two possible final writes are made at
one such tick. The right choice completes a period-two orbit on the whole integer
line. The wrong choice creates three consecutive lights and spreads indefinitely
to the left. The reader, its clock and the two available writes are supplied.
-/

namespace Dao.Core.Communication.ProbeCycle

open Dao.Core.Communication.LocalRegeneration

/-- The left pair starts inside for false and outside for true. -/
def chain : Bool → State
  | false => sites [0, 1, 6, 9]
  | true => sites [-1, 2, 7, 8]

theorem stepChain (b : Bool) : Same (step (chain b)) (chain (!b)) := by
  cases b <;> exact checked rfl (fun _ => rfl)

/-- Neither allowed site reveals the initial phase without intervention. -/
theorem passive (b : Bool) (t : Nat) :
    evolve (chain b) t (-3) = false ∧ evolve (chain b) t 4 = false := by
  have orbit : ∃ c, Same (evolve (chain b) t) (chain c) := by
    induction t with
    | zero => exact ⟨b, fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨c, h⟩ := ih
      exact ⟨!c, h.step.trans (stepChain c)⟩
  obtain ⟨c, h⟩ := orbit
  rw [h, h]
  cases c <;> exact ⟨rfl, rfl⟩

/-- One probe at tick zero, then only the original rule. -/
def trace (b : Bool) := evolve (fun i => (i == -5) || chain b i)

private def odd : Bool → State
  | false => chain true
  | true => sites [-3, 0, 1, 6, 9]

private def even : Bool → State
  | false => chain false
  | true => sites [-2, -1, 2, 7, 8]

private theorem stepOdd (b : Bool) : Same (step (odd b)) (even b) := by
  cases b <;> exact checked rfl (fun _ => rfl)

private theorem stepEven (b : Bool) : Same (step (even b)) (odd b) := by
  cases b <;> exact checked rfl (fun _ => rfl)

private theorem oddTrace (b : Bool) (k : Nat) : Same (trace b (2*k+1)) (odd b) := by
  induction k with
  | zero =>
    change Same (step (fun i => (i == -5) || chain b i)) _
    cases b <;> exact checked rfl (fun _ => rfl)
  | succ k ih => exact (ih.step.trans (stepOdd b)).step.trans (stepEven b)

/-- The old gap still reveals nothing after the probe. -/
theorem gapDark (b : Bool) (t : Nat) : trace b t 4 = false := by
  cases t with
  | zero => cases b <;> rfl
  | succ t =>
    have orbit : Same (trace b (t+1)) (odd b) ∨ Same (trace b (t+1)) (even b) := by
      induction t with
      | zero => exact .inl (oddTrace b 0)
      | succ t ih =>
        cases ih with
        | inl h => exact .inr (h.step.trans (stepOdd b))
        | inr h => exact .inl (h.step.trans (stepEven b))
    cases orbit with
    | inl h => rw [h]; cases b <;> rfl
    | inr h => rw [h]; cases b <;> rfl

theorem readOdd (b : Bool) (k : Nat) : trace b (2*k+1) (-3) = b := by
  rw [oddTrace b k]
  cases b <;> rfl

theorem readEven (b : Bool) (k : Nat) : trace b (2*k) (-3) = false := by
  cases k with
  | zero => cases b <;> rfl
  | succ k =>
    apply ((oddTrace b k).step.trans (stepOdd b) (-3)).trans
    cases b <;> rfl

/-- Two additive completions, without any deletion. -/
def write (d : Bool) (s : State) : State :=
  match d with
  | false => fun i => (i == -5) || ((i == -2) || s i)
  | true => fun i => (i == -4) || s i

def finish (b : Bool) (k : Nat) (d : Bool) : State := write d (trace b (2*k+1))

/-- Add a pair centred at −4 in the same phase as the current left end. -/
def target : Bool → State
  | false => sites [-5, -2, -1, 2, 7, 8]
  | true => sites [-4, -3, 0, 1, 6, 9]

def Success (b : Bool) (k : Nat) (d : Bool) : Prop := Same (finish b k d) (target b)

private theorem finished (b : Bool) (k : Nat) (d : Bool) :
    Same (finish b k d) (write d (odd b)) := by
  intro i
  cases d with
  | false => exact congrArg (fun x => (i == -5) || ((i == -2) || x)) (oddTrace b k i)
  | true => exact congrArg (fun x => (i == -4) || x) (oddTrace b k i)

/-- Exact agreement on the entire line forces the choice already at −5. -/
theorem successIff (b : Bool) (k : Nat) (d : Bool) : Success b k d ↔ d = b := by
  constructor
  · intro h
    have agree := ((finished b k d).symm.trans h) (-5)
    cases b <;> cases d
    · rfl
    · exact Bool.noConfusion (show false = true from agree)
    · exact Bool.noConfusion (show true = false from agree)
    · rfl
  · intro e
    subst d
    apply (finished b k b).trans
    cases b <;> exact fun _ => rfl

theorem stepTarget (b : Bool) : Same (step (target b)) (target (!b)) := by
  cases b <;> exact checked rfl (fun _ => rfl)

/-- No later intervention is needed. -/
theorem completedOrbit (b : Bool) (k n : Nat) :
    Same (evolve (finish b k b) (2*n)) (target b) ∧
    Same (evolve (finish b k b) (2*n+1)) (target (!b)) := by
  have h : Same (evolve (finish b k b) (2*n)) (target b) := by
    induction n with
    | zero => exact (successIff b k b).mpr rfl
    | succ n ih =>
      have next : Same (step (target (!b))) (target b) := by
        cases b <;> exact stepTarget _
      exact (ih.step.trans (stepTarget b)).step.trans next
  exact ⟨h, h.step.trans (stepTarget b)⟩

/-- Either wrong choice creates a run of three within two more ticks. -/
theorem wrongTriple (b : Bool) (k : Nat) (d : Bool) (bad : d ≠ b) :
    let s := evolve (finish b k d) 2
    s (-2) = true ∧ s (-1) = true ∧ s 0 = true := by
  have h := (finished b k d).step.step
  refine ⟨(h (-2)).trans ?_, (h (-1)).trans ?_, (h 0).trans ?_⟩ <;>
    cases b <;> cases d <;> first | rfl | exact False.elim (bad rfl)

private def triple (s : State) (n : Nat) : Prop :=
  s (.negSucc (n+1)) = true ∧ s (.negSucc n) = true ∧ s (-Int.ofNat n) = true

private theorem shift {s : State} {n : Nat} (h : triple s n) : triple (step s) (n+1) := by
  have right (a b c d : Bool) (hc : c = true) (hd : d = true) : fire a b c d = true := by
    rw [hc, hd]
    cases a <;> cases b <;> rfl
  have middle (a b c d : Bool) (hb : b = true) (hc : c = true) : fire a b c d = true := by
    rw [hb, hc]
    cases a <;> cases d <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · exact right _ _ _ _ h.1 h.2.1
  · cases n <;> exact right _ _ _ _ h.2.1 h.2.2
  · cases n <;> exact middle _ _ _ _ h.1 h.2.2

/-- At every later tick the active region reaches another site to the left. -/
theorem wrongSpreads (b : Bool) (k : Nat) (d : Bool) (bad : d ≠ b) (n : Nat) :
    evolve (finish b k d) (2+n) (-Int.ofNat n) = true := by
  have h : triple (evolve (finish b k d) (2+n)) n := by
    induction n with
    | zero => exact wrongTriple b k d bad
    | succ n ih => exact shift ih
  exact h.2.2

end Dao.Core.Communication.ProbeCycle
