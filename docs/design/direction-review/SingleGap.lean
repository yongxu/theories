import AdaptiveTrials

/-!
# Waiting longer cannot replace a second preparation

Odd gaps leave the reverse and hold signals identical. At even gaps
the hold and pass devices might emit different cues, yet every trial
fails on its first transfer and the running lamps agree at all times.
-/

namespace SingleGap

open GapProbe GapResponse ProbeReport AdaptiveTrials WornPaths Restart TwoPassages

variable {u : Device} {g : Nat}

theorem sameOdd (pos : 0 < g) (e : odd g = true) (t : Nat) :
    cues g .reverse t = cues g .hold t := by
  rw [GapResponse.exact pos,GapResponse.exact pos]
  unfold pattern
  rw [e]
  rfl

private theorem cycle (h : Ready u false) (c : Cue) (bad : ∀ n, c (4*n) = false) (t : Nat) :
    onAt u c t = decide (t % 4 = 0) := by
  have each (n : Nat) : Ready (Restart.run u c (4*n)) false := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Nat.mul_succ]
      exact (short c _ ih (bad n)).2.2.2.2
  obtain ⟨a,b,d,e,_⟩ := short c _ (each (t/4)) (bad (t/4))
  have r : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases r with k|k|k|k
  · rw [decide_eq_true k]
    exact (show t = 4*(t/4) by omega).symm ▸ a
  · rw [decide_eq_false (by omega : ¬t%4=0)]
    conv => lhs; rhs; rw [show t=4*(t/4)+1 by omega]
    exact b
  · rw [decide_eq_false (by omega : ¬t%4=0)]
    conv => lhs; rhs; rw [show t=4*(t/4)+2 by omega]
    exact d
  · rw [decide_eq_false (by omega : ¬t%4=0)]
    conv => lhs; rhs; rw [show t=4*(t/4)+3 by omega]
    exact e

theorem sameEven (h : Ready u false) (pos : 0 < g) (e : odd g = false) (t : Nat) :
    seen u g .hold t = seen u g .pass t := by
  have v : g ≠ 1 := by rintro rfl; exact Bool.noConfusion e
  have z (n : Nat) : odd (4*n) = false := decide_eq_false (by omega)
  unfold seen
  apply (cycle h _ _ t).trans
  · symm
    apply cycle h
    intro n
    rw [GapResponse.exact pos]
    unfold pattern
    rw [if_neg v,z]
    cases decide (4*n ≤ g) <;> rfl
  · intro n
    rw [GapResponse.exact pos]
    unfold pattern
    rw [e,z]
    cases decide (4*n ≤ g+1) <;> rfl

theorem pair (h : Ready u false) (pos : 0 < g) :
    (∀ t, seen u g .reverse t = seen u g .hold t) ∨
    (∀ t, seen u g .hold t = seen u g .pass t) := by
  cases e : odd g
  · exact Or.inr (sameEven h pos e)
  · left
    intro t
    have eq : Restart.run u (cues g .reverse) t = Restart.run u (cues g .hold) t := by
      induction t with
      | zero => rfl
      | succ n ih => rw [Restart.run,Restart.run,ih,sameOdd pos e]
    exact congrArg running eq

/-- The third balanced split (reverse with pass) cannot be a column
at any time. This holds even with no deadline. -/
theorem neverThird (h : Ready u false) (pos : 0 < g) (t : Nat) :
    let c := column u g t
    c.1 = c.2.2.1 ∨ c.2.2.1 = c.2.2.2 := by
  rcases pair h pos with e|e
  · exact Or.inl (e t)
  · exact Or.inr (e t)

theorem noTranscript (h : Ready u false) (pos : 0 < g) :
    ¬ ∃ f : (Nat → Bool) → Method, ∀ m, f (seen u g m) = m := by
  rintro ⟨f,k⟩
  rcases pair h pos with e|e
  · exact Method.noConfusion ((k _).symm.trans ((congrArg f (funext e)).trans (k _)))
  · exact Method.noConfusion ((k _).symm.trans ((congrArg f (funext e)).trans (k _)))

#print axioms sameOdd
#print axioms sameEven
#print axioms pair
#print axioms neverThird
#print axioms noTranscript

end SingleGap
