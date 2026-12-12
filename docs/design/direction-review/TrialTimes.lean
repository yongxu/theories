import Restart

/-!
# Which pairs of cues actually count?

Only trial times matter. The first bit determines the cost of a failed
trial, hence which two pulses the device can next use. On a successful
word the recurrence below can be stopped at its first match. No hypothesis
on the signal source is used in the first theorem.
-/

namespace TrialTimes

open WornPaths TwoPassages Restart

def Settles (u : Device) (c : Cue) := ∃ T, ∀ t, T ≤ t → onAt u c t = true
def Good (b x y : Bool) := x = !b ∧ y = b
def Matches (b : Bool) (c : Cue) (t : Nat) := Good b (c t) (c (t+1))
instance (b : Bool) (c : Cue) (t : Nat) : Decidable (Matches b c t) := by
  unfold Matches Good
  infer_instance

def jump (b : Bool) (c : Cue) (t : Nat) := if c t == b then t+4 else t+6
def trial (b : Bool) (c : Cue) : Nat → Nat
  | 0 => 0
  | n+1 => jump b c (trial b c n)

variable {u : Device} {b : Bool} {c : Cue} {t : Nat}

theorem failed (h : Ready (run u c t) b) (bad : ¬ Matches b c t) :
    onAt u c (t+2) = false ∧ Ready (run u c (jump b c t)) b := by
  unfold jump
  by_cases d : c t = b
  · have s := short c t h d
    rw [if_pos (beq_iff_eq.mpr d)]
    exact ⟨s.2.2.1,s.2.2.2.2⟩
  · have v : c t = !b ∧ c (t+1) = !b := by
      unfold Matches Good at bad
      revert bad d
      cases c t <;> cases c (t+1) <;> cases b <;> decide
    have s := long c t h v.1 v.2
    rw [if_neg (fun p => d (beq_iff_eq.mp p))]
    exact ⟨s.2.2.1,s.2.2.2.2.2.2⟩

theorem success (h : Ready (run u c t) b) (yes : Matches b c t) :
    Settles u c := by
  refine ⟨t,fun i le => ?_⟩
  have after : ∃ n, i = t+n := by
    induction le with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨k,rfl⟩ := ih
      exact ⟨k+1,rfl⟩
  obtain ⟨n,rfl⟩ := after
  exact lasting _ _ h yes.1 yes.2 n

private theorem reaches (h : Ready u b) (c : Cue) (n : Nat) :
    Settles u c ∨ Ready (run u c (trial b c n)) b := by
  induction n with
  | zero => exact Or.inr h
  | succ n ih =>
    rcases ih with e | z
    · exact Or.inl e
    by_cases k : Matches b c (trial b c n)
    · exact Or.inl (success z k)
    · exact Or.inr (failed z k).2

private theorem late (c : Cue) (b : Bool) (n : Nat) : n ≤ trial b c n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [trial,jump]
    split
    · exact Nat.add_le_add ih (by decide)
    · exact Nat.add_le_add ih (by decide)

/-- The time of a match, unlike the mere presence of a two-letter word,
is essential. A finite witness can be extracted from any settling bound. -/
theorem witness (h : Ready u b) (c : Cue) (N : Nat) :
    (∃ i, i ≤ N ∧ Matches b c (trial b c i)) ∨
    (Ready (run u c (trial b c (N+1))) b ∧ onAt u c (trial b c N + 2) = false) := by
  have check (n : Nat) (v : Ready (run u c (trial b c n)) b) :
      (∃ i, i ≤ n ∧ Matches b c (trial b c i)) ∨
      (Ready (run u c (trial b c (n+1))) b ∧ onAt u c (trial b c n + 2) = false) := by
    by_cases k : Matches b c (trial b c n)
    · exact Or.inl ⟨n,Nat.le_refl _,k⟩
    · have e := failed v k
      exact Or.inr ⟨e.2,e.1⟩
  induction N with
  | zero => exact check 0 h
  | succ n ih =>
    rcases ih with ⟨i,le,w⟩|⟨k,_⟩
    · exact Or.inl ⟨i,Nat.le_succ_of_le le,w⟩
    · exact check _ k

theorem exact (h : Ready u b) (c : Cue) :
    Settles u c ↔ ∃ i, Matches b c (trial b c i) := by
  constructor
  · rintro ⟨T,e⟩
    rcases witness h c T with ⟨i,_,w⟩|⟨_,no⟩
    · exact ⟨i,w⟩
    · exact False.elim (Bool.noConfusion (no.symm.trans
        (e _ (Nat.le_trans (late c b T) (Nat.le_add_right _ 2)))))
  · rintro ⟨i,w⟩
    rcases reaches h c i with e|v
    · exact e
    · exact success v w

/-- After the first four pulses the cue repeats every two ticks. Every
later trial therefore faces the same pair, even after six-tick runs. -/
theorem afterFour (h : Ready u b) (loop : ∀ n, c (n+6) = c (n+4)) :
    Settles u c ↔ Good b (c 0) (c 1) ∨ Good b (c 4) (c 5) := by
  have pair (i : Nat) :
      c (trial b c (i+1)) = c 4 ∧ c (trial b c (i+1)+1) = c 5 := by
    have next (n : Nat) : ∃ m, trial b c (n+1) = m+4 ∧ c (m+4) = c 4 ∧ c (m+5) = c 5 := by
      induction n with
      | zero =>
        by_cases a : (c 0 == b) = true
        · exact ⟨0,if_pos a,rfl,rfl⟩
        · exact ⟨2,if_neg a,loop 0,loop 1⟩
      | succ n ih =>
        obtain ⟨m,e,x,y⟩ := ih
        by_cases a : (c (m+4) == b) = true
        · exact ⟨m+4,by rw [trial,jump,e,if_pos a],(loop (m+2)).trans ((loop m).trans x),
            (loop (m+3)).trans ((loop (m+1)).trans y)⟩
        · exact ⟨m+6,by rw [trial,jump,e,if_neg a],(loop (m+4)).trans ((loop (m+2)).trans ((loop m).trans x)),
            (loop (m+5)).trans ((loop (m+3)).trans ((loop (m+1)).trans y))⟩
    obtain ⟨m,e,x,y⟩ := next i
    rw [e]
    exact ⟨x,y⟩
  apply (exact h c).trans
  constructor
  · rintro ⟨i,w⟩
    cases i with
    | zero => exact Or.inl w
    | succ i =>
      unfold Matches at w
      rw [(pair i).1,(pair i).2] at w
      exact Or.inr w
  · rintro (w|w)
    · exact ⟨0,w⟩
    · refine ⟨1,?_⟩
      unfold Matches
      rw [(pair 0).1,(pair 0).2]
      exact w

theorem periodic (h : Ready u b) (loop : ∀ n, c (n+4) = c (n+2)) :
    Settles u c ↔ Good b (c 0) (c 1) ∨ Good b (c 2) (c 3) := by
  apply (afterFour h (fun n => loop (n+2))).trans
  rw [loop 0,loop 1]

#print axioms afterFour
#print axioms failed
#print axioms success
#print axioms witness
#print axioms exact
#print axioms periodic

end TrialTimes
