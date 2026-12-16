import GapProbe

/-!
# What the four implementations say under one inserted wait or many

A storage site preserves the order through every odd gap. The positive
passing track needs consecutive passages. At an even gap the two
deposits in storage are two sites apart. Their sole common descendant
is not at the sampled site. All formulas below cover every later tick.
-/

namespace GapResponse

open Dao.Core.LocalRegeneration EncounterTrace TwoDrops TwoPassages FixedContact
open GapProbe

def primary (g n : Nat) := if n ≤ g then odd n else !odd n
def pattern (g : Nat) (m : Method) (n : Nat) :=
  match m with
  | .reverse => primary g n
  | .delay => if n = 0 then false else if n ≤ g then true else !odd n
  | .hold => if odd g then primary g n else decide (n ≤ g+1) && odd n
  | .pass => if g = 1 then primary g n else decide (n ≤ g) && odd n

variable {g : Nat}

private theorem bare (pos : 0 < g) (n : Nat) :
    cues g .reverse n = primary g n := by
  obtain ⟨_,a,b,c⟩ := bits pos n
  change SpentSignal.read _ _ = _
  unfold SpentSignal.read primary
  rw [a,b,c]
  by_cases h : n ≤ g
  · rw [decide_eq_true h,if_pos h,decide_eq_false (by omega : ¬g < n)]
    rfl
  · rw [decide_eq_false h,if_neg h,decide_eq_true (by omega : g < n)]
    rfl

private theorem lag (pos : 0 < g) (n : Nat) :
    cues g .delay n = pattern g .delay n := by
  match n with
  | 0 => rfl
  | 1 =>
    change (source g 1 1 || false) = _
    rw [(bits pos 1).2.2.1,decide_eq_true (show 1 ≤ g from pos)]
    unfold pattern
    rw [if_neg (by decide : ¬1 = (0:Nat)),if_pos (show 1 ≤ g from pos)]
    rfl
  | n+2 =>
    change (source g (n+2) 1 || source g n (-1)) = _
    unfold pattern
    rw [(bits pos _).2.2.1,(bits pos n).1,everyTwo,
      if_neg (by omega : ¬n+2=0)]
    by_cases h : n+2 ≤ g
    · rw [if_pos h,decide_eq_true h]
      cases odd n <;> rfl
    · rw [if_neg h,decide_eq_false h]
      rfl

private theorem litStored (p : odd g = true) (n : Nat) :
    evolve (seed g) n 1 = !odd n := by
  have z (k : Nat) : Same (evolve (seed g) k) (RelayGeometry.relayPhase (odd k)) := by
    induction k with
    | zero =>
      unfold seed
      rw [p]
      exact fun _ => rfl
    | succ k ih =>
      apply ih.step.trans
      rw [GapProbe.next]
      cases odd k
      · exact adjacent 1
      · exact separate 1
  rw [z n 1]
  cases odd n <;> rfl

private theorem darkStored (p : odd g = false) (n : Nat) :
    evolve (seed g) (n+1) 1 = false := by
  cases n with
  | zero =>
    unfold seed
    rw [p]
    rfl
  | succ n =>
    have e (k : Nat) : Same (evolve (seed g) (k+2)) dark := by
      induction k with
      | zero =>
        unfold seed
        rw [p]
        exact dies (x := 1) (y := 3) (by unfold lives; decide)
      | succ k ih => exact ih.step
    exact e n 1

private theorem store (pos : 0 < g) (n : Nat) :
    cues g .hold n = pattern g .hold n := by
  change (source g n 1 || (saved g n).out 1) = _
  rw [(bits pos _).2.2.1]
  unfold pattern primary
  by_cases h : n ≤ g
  · have e : (saved g n).out 1 = false := by
      cases n with
      | zero => rfl
      | succ n => exact (waiting (show n < g from h)).2 1
    rw [e,if_pos h,decide_eq_true h,decide_eq_true (by omega : n ≤ g+1)]
    cases odd g <;> cases odd n <;> rfl
  · rw [if_neg h,decide_eq_false h]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : g+1 ≤ n)
    rw [(released pos m).2 1]
    cases e : odd g
    · cases m with
      | zero =>
        unfold seed
        rw [Nat.add_zero,decide_eq_true (Nat.le_refl _),GapProbe.next,e]
        rfl
      | succ m =>
        rw [darkStored e,decide_eq_false (by omega : ¬g+1+(m+1) ≤ g+1)]
        rfl
    · have q : odd (g+1+m) = odd m := by
        unfold odd at *
        have := of_decide_eq_true e
        rw [show (g+1+m)%2=m%2 by omega]
      rw [litStored e,q]
      rfl

private theorem onePort (pos : 0 < g) (n : Nat) :
    emitted g n = (false,false) ∨ emitted g n = (true,false) ∨
      emitted g n = (false,true) := by
  by_cases a : n = 0
  · subst n
    exact Or.inr (Or.inr rfl)
  by_cases b : n = g
  · subst n
    rw [second pos]
    cases odd g <;> decide
  exact Or.inl (blank a b)

private theorem separatePorts (long : 1 < g) (n : Nat) :
    Same (crossing g n).line dark := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    have dis : (crossing g n).previous = (false,false) ∨ emitted g n = (false,false) := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        by_cases e : n+1 = g
        · exact Or.inl (blank (by omega : n ≠ 0) (by omega : n ≠ g))
        · exact Or.inr (blank (by omega) e)
    have prev : (crossing g n).previous = (false,false) ∨
        (crossing g n).previous = (true,false) ∨ (crossing g n).previous = (false,true) := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact onePort (by omega : 0 < g) n
    apply singleDies
    intro i j a b
    unfold ThroughVote.votes at a b
    rw [ih] at a b
    rcases dis with d|d
    · rw [d] at a b
      rcases onePort (by omega : 0 < g) n with r|r|r <;>
        simp [r,dark,ThroughVote.castAt] at a b <;> exact a.trans b.symm
    · rw [d] at a b
      rcases prev with r|r|r <;>
        simp [r,dark,ThroughVote.castAt] at a b <;> exact a.trans b.symm

private theorem aligned (n : Nat) :
    (crossing 1 n) = ThroughVote.track 2 false n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d : emitted 1 n = mouth (struck false n) := by
      match n with
      | 0 | 1 => rfl
      | m+2 =>
        rw [blank (by omega) (by omega)]
        exact ((PairRelay.removed false).2.2 m).symm
    rw [crossing,ih,d]
    rfl

private theorem passing (pos : 0 < g) (n : Nat) :
    cues g .pass n = pattern g .pass n := by
  change (source g n 1 || (crossing g n).line 2) = _
  rw [(bits pos _).2.2.1]
  unfold pattern
  by_cases k : g = 1
  · subst g
    rw [if_pos rfl,aligned]
    match n with
    | 0 | 1 => rfl
    | i+2 =>
      unfold primary
      rw [if_neg (by omega : ¬i+2 ≤ 1),decide_eq_false (by omega : ¬i+2 ≤ 1),
        ReadingDelay.passive false i 2,everyTwo]
      have e : advance false i = odd i := by
        induction i with
        | zero => rfl
        | succ i ih => rw [advance,GapProbe.next,ih]
      rw [e]
      cases odd i <;> rfl
  · rw [if_neg k,separatePorts (by omega : 1 < g) _ 2]
    cases (decide (n ≤ g) && odd n) <;> rfl

theorem exact (pos : 0 < g) (m : Method) (t : Nat) :
    cues g m t = pattern g m t := by
  cases m
  · exact bare pos t
  · exact lag pos t
  · exact store pos t
  · exact passing pos t

#print axioms litStored
#print axioms separatePorts
#print axioms aligned
#print axioms exact

end GapResponse
