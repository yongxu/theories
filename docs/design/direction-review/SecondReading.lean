import SpentSignal
import TrialTimes

/-!
# When a changed use of the residual phase is necessary and sufficient

The circuit is time-independent. Changing the reader affects only the
depleted cue. It can output a constant, retain the phase or reverse it.
For each individual failed preparation exactly one of the four choices
breaks the recurrence. Both transient profiles are calculated, including
the infinite unsuccessful tails. No independent resampling is assumed.
-/

namespace SecondReading

open EncounterTrace WornPaths TwoPassages SpentSignal Restart TrialTimes

def delay (longer : Bool) : Nat := if longer then 6 else 4
def date (longer : Bool) : Nat → Nat
  | 0 => 4
  | n+1 => date longer n + delay longer

variable {b p : Bool} {u : Device} {f : Bool → Bool}

private theorem starts (h : Ready u b) (f : Bool → Bool) :
    onAt u (cue f b) 0 = true ∧ onAt u (cue f b) 1 = false ∧
    onAt u (cue f b) 2 = false ∧ onAt u (cue f b) 3 = false ∧
    Ready (run u (cue f b) 4) b :=
  short _ 0 h (ordinary f b).1

private theorem pulses (f : Bool → Bool) (b longer : Bool) (n : Nat) :
    cue f b (date longer n) = f b ∧ cue f b (date longer n + 1) = f (!b) := by
  have e : ∃ m, date longer n = m+2 ∧ advance b m = b := by
    induction n with
    | zero => exact ⟨2,rfl,by cases b <;> rfl⟩
    | succ n ih =>
      obtain ⟨m,i,s⟩ := ih
      refine ⟨m+delay longer,?_,?_⟩
      · rw [date,i]
        cases longer <;> rfl
      · cases longer
        · change (!(!(!(!(advance b m))))) = b
          rw [s]
          cases b <;> rfl
        · change (!(!(!(!(!(!(advance b m))))))) = b
          rw [s]
          cases b <;> rfl
  obtain ⟨m,i,s⟩ := e
  rw [i,(ordinary f b).2.2 m,show m+2+1=m+1+2 from rfl,(ordinary f b).2.2 (m+1),advance,s]
  exact ⟨rfl,rfl⟩

theorem repeatFour (h : Ready u b) (bad : f b = b) (n : Nat) :
    let t := date false n
    onAt u (cue f b) t = true ∧ onAt u (cue f b) (t+1) = false ∧
    onAt u (cue f b) (t+2) = false ∧ onAt u (cue f b) (t+3) = false ∧
    Ready (run u (cue f b) (t+4)) b := by
  induction n with
  | zero => exact short _ _ (starts h f).2.2.2.2 ((pulses f b false 0).1.trans bad)
  | succ n ih => exact short _ _ ih.2.2.2.2 ((pulses f b false (n+1)).1.trans bad)

theorem repeatSix (h : Ready u b) (good : f b = !b) (bad : f (!b) = !b) (n : Nat) :
    let t := date true n
    onAt u (cue f b) t = true ∧ onAt u (cue f b) (t+1) = true ∧
    onAt u (cue f b) (t+2) = false ∧ onAt u (cue f b) (t+3) = false ∧
    onAt u (cue f b) (t+4) = false ∧ onAt u (cue f b) (t+5) = false ∧
    Ready (run u (cue f b) (t+6)) b := by
  have z := pulses f b true n
  induction n with
  | zero => exact long _ _ (starts h f).2.2.2.2 (z.1.trans good) (z.2.trans bad)
  | succ n ih =>
    exact long _ _ (ih (pulses f b true n)).2.2.2.2.2.2 (z.1.trans good) (z.2.trans bad)

theorem recover (h : Ready u b) (flip : ∀ x, f x = !x) :
    onAt u (cue f b) 3 = false ∧ ∀ n, onAt u (cue f b) (4+n) = true := by
  have z := starts h f
  have e := pulses f b false 0
  exact ⟨z.2.2.2.1,lasting _ 4 z.2.2.2.2 (e.1.trans (flip b))
    (e.2.trans ((flip _).trans (by cases b <;> rfl)))⟩

theorem exact (h : Ready u b) (p : Bool) (f : Bool → Bool) :
    Settles u (cue f p) ↔ p ≠ b ∨ ∀ x, f x = !x := by
  obtain ⟨l,r,z⟩ := ordinary f p
  have loop (n : Nat) : cue f p (n+4) = cue f p (n+2) := by
    rw [z (n+2),z n,advance,advance]
    cases advance p n <;> rfl
  apply (periodic h loop).trans
  rw [l,r,z 0,z 1]
  have all : (∀ x, f x = !x) ↔ f false = true ∧ f true = false :=
    ⟨fun m => ⟨m false,m true⟩,fun g x => by cases x; exact g.1; exact g.2⟩
  have split : (p ≠ b ∨ f false = true ∧ f true = false) ↔
      (p ≠ b ∨ ∀ x, f x = !x) :=
    ⟨Or.imp id all.mpr,Or.imp id all.mp⟩
  apply Iff.trans _ split
  change (Good b p (!p) ∨ Good b (f p) (f (!p))) ↔ _
  cases p <;> cases b
  all_goals
    try rw [Bool.not_true]
    try rw [Bool.not_false]
    unfold Good
    cases f true <;> cases f false <;> decide

#print axioms repeatFour
#print axioms repeatSix
#print axioms recover
#print axioms exact

end SecondReading
