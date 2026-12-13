import SeedMisread

/-!
How long must one retain access to the old source? A forward-only test,
starting at the second flash. No copy of the initial device. The bound
is on distinguishable behaviours of the original source from the first
flash, including any transient. The check cannot certify that bound.
-/
namespace Seed.Interval
open Counter Coupling

variable {f p : Signal} {k m : Nat} {s : List Unit}

def watch (p : Signal) : Nat → Session Unit Bool Bool
  | 0 => .finish true
  | n+1 => .probe [()] fun bit =>
    if bit = p [()] then watch (fromWord p [()]) n else .finish false

theorem watchCost (p : Signal) (n : Nat) : Session.Bounded 1 n (watch p n) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    rw [watch]
    refine ⟨Nat.le_refl _,?_⟩
    intro bit
    dsimp only
    by_cases e : bit = p [()]
    · rw [if_pos e]; exact ih _
    · rw [if_neg e]; cases n <;> trivial

theorem watchSpec (now : f s = p []) (n : Nat) :
    ((watch p n).run f s).2 = true ↔ ∀ w, w.length ≤ n → f (s ++ w) = p w := by
  induction n generalizing s p with
  | zero =>
    constructor
    · intro _ w b
      cases w with
      | nil => rw [appNil]; exact now
      | cons _ _ => cases b
    · intro _; rfl
  | succ n ih =>
    rw [watch,Session.run]
    by_cases same : f (s ++ [()]) = p [()]
    · rw [if_pos same]
      apply Iff.trans (ih (p := fromWord p [()]) same)
      constructor
      · intro ok w b
        cases w with
        | nil => rw [appNil]; exact now
        | cons a v =>
          cases a
          have e := ok v (Nat.le_of_succ_le_succ b)
          rw [assoc] at e
          exact e
      · intro ok w b
        rw [assoc]
        exact ok (() :: w) (Nat.succ_le_succ b)
    · rw [if_neg same]
      constructor
      · intro e; cases e
      · intro ok
        exact False.elim (same (ok [()] (Nat.succ_le_succ (Nat.zero_le _))))

theorem watchEnd {n : Nat} (success : ((watch p n).run f s).2 = true) :
    ((watch p n).run f s).1 = s ++ wait n := by
  induction n generalizing s p with
  | zero => exact (appNil s).symm
  | succ n ih =>
    rw [watch,Session.run] at success ⊢
    by_cases eq : f (s ++ [()]) = p [()]
    · rw [if_pos eq] at success ⊢
      rw [ih success,assoc]; rfl
    · rw [if_neg eq] at success; cases success

private theorem span (on : f [] = true) (gap : first (fromWord f [()]) k = true)
    (after : ∀ w, w.length ≤ m → f (wait (k+1) ++ w) = pulse 0 k w) :
    ∀ w, w.length ≤ (k+1)+m → f w = pulse 0 k w := by
  intro w b
  rcases Nat.lt_or_ge w.length (k+1) with small | large
  · exact sameInterval on gap w (Nat.le_of_lt small)
  obtain ⟨n,t⟩ := Nat.le.dest large
  have split : w = wait (k+1) ++ wait n := by rw [← waitAdd,t,waitSelf]
  have size : (wait n).length ≤ m := by
    rw [waitLength]
    have bound : (k+1)+n ≤ (k+1)+m := t ▸ b
    exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_le bound (Nat.add_lt_add_left h _))
  have q : Pattern (pulse 0 k) k := fun _ => rfl
  have sync := (faithfulIff q.next.1 q.next.2).mpr q.marked (wait n)
  rw [advanceRead] at sync
  rw [split,after _ size]
  exact sync

theorem repeatIff (on : f [] = true) (gap : first (fromWord f [()]) k = true) :
    Same f [] (wait (k+1)) ↔ Marked f := by
  constructor
  · intro same
    have prior (n : Nat) (w : List Unit) (b : w.length ≤ n) : f w = pulse 0 k w := by
      induction n generalizing w with
      | zero => exact sameInterval on gap w (Nat.le_trans b (Nat.zero_le _))
      | succ n ih =>
        have enough : n+1 ≤ (k+1)+n := by
          rw [Nat.add_comm (k+1)]
          exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _
        exact span on gap (m := n) (fun x e => (same x).symm.trans (ih x e)) w
          (Nat.le_trans b enough)
    exact Pattern.marked (k := k) (fun w => prior _ w (Nat.le_refl _))
  · intro mark
    exact mark [] _ on (atMark (f := fromWord f [()]) (d := k) gap)

/-- A bound of m+2 behaviours, with m additional steps after the second
flash. This is about the whole continuation, not just the measured gap. -/
theorem watchIff (on : f [] = true) (gap : first (fromWord f [()]) k = true)
    (cap : Cap f (m+2)) :
    ((watch (pulse 0 k) m).run f (wait (k+1))).2 = true ↔ Marked f := by
  have second : f (wait (k+1)) = true := atMark (f := fromWord f [()]) (d := k) gap
  apply Iff.trans (watchSpec (p := pulse 0 k) second m)
  constructor
  · intro after
    apply (repeatIff on gap).mp
    apply (exactTests (abc := unary) cap).mp
    intro w test
    have b := Nat.le_of_lt_succ ((tested unary _ w).mp test)
    have greater : m ≤ k+1+m := Nat.le_add_left _ _
    exact (span on gap after w (Nat.le_trans b greater)).trans (after w b).symm
  · intro mark w _
    have e := (faithfulIff on gap).mpr mark w
    rw [advanceRead] at e
    exact e.symm

end Seed.Interval
