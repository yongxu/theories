import TheirOwnReadings

/-! Local stages belong to physical participants. An address
and the pairs to be attempted come from the actual instruction.
Duplicate addresses never collapse two participants into one. -/
set_option autoImplicit false
namespace InTime.Arrivals
open SharedDecision Composite JointDecision.Arrival Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G]

abbrev Assignment (G : Type*) := Past × (Try Past → Call G)
abbrev Local (G : Type*) := Places → Option (Assignment G)

structure Current (G : Type*) where
  stage : Places → Stage Past
  stock : State G

def beginAt (cmd : Local G) (S : Finset Places) (s : State G) : Current G :=
  ⟨fun i => if i ∈ S ∧ (cmd i).isSome then .outside else .finished,s⟩

def advance (z : Current G) (i : Places) (job : Assignment G) (a : Try Past) : Current G :=
  let pair := job.2 a
  let hit := decide (enabled z.stock pair.1 pair.2)
  let now := after (z.stage i) job.1 a hit
  ⟨Function.update z.stage i now,step z.stock pair.1 pair.2⟩

inductive Took (cmd : Local G) (start : Current G) : ℕ → Current G → Prop where
  | here : Took cmd start 0 start
  | add {z n i job a} (soFar : Took cmd start n z)
      (got : cmd i = some job) (can : allowed (z.stage i) a) :
      Took cmd start (n+1) (advance z i job a)

def ended (cmd : Local G) (z : Current G) :=
  ∀ i job, cmd i = some job → ∀ a, ¬allowed (z.stage i) a

variable {cmd : Local G} {s : State G} {S : Finset Places} {z y : Current G} {k : ℕ}

omit [Group G] [DecidableEq G] in
theorem neverFinished {a : Try Past} : ¬allowed .finished a := by
  cases a <;> simp [allowed,due]

theorem noAttempt (silent : ∀ i, cmd i = none)
    (run : Took cmd (beginAt cmd S s) k z) : k = 0 ∧ z.stock = s ∧ ended cmd z := by
  cases run with
  | here => exact ⟨rfl,rfl,fun i job got => by rw [silent i] at got;contradiction⟩
  | add _ got _ => rw [silent] at got;contradiction

theorem followedBy {n : ℕ} {w : Current G}
    (l : Took cmd z k y) (r : Took cmd y n w) : Took cmd z (k+n) w := by
  induction r with
  | here => exact l
  | add _ got can ih => exact ih.add got can

def remaining (z : Current G) := ∑ i, rank (z.stage i)

theorem drops (z : Current G) (i : Places) (job : Assignment G) {a : Try Past}
    (can : allowed (z.stage i) a) : remaining (advance z i job a) < remaining z := by
  apply sum_lt_sum
  · intro j _
    by_cases e : j = i
    · subst j
      simp only [advance,Function.update_self]
      exact (decrease _ can _).le
    simp [advance,e]
  exact ⟨i,mem_univ _,by simp only [advance,Function.update_self];exact decrease _ can _⟩

theorem canFinish (cmd : Local G) (z : Current G) :
    ∃ m w, Took cmd z m w ∧ ended cmd w := by
  by_cases h : ended cmd z
  · exact ⟨_,_,.here,h⟩
  unfold ended at h
  push Not at h
  obtain ⟨i,job,got,a,can⟩ := h
  obtain ⟨m,w,r,done⟩ := canFinish cmd (advance z i job a)
  exact ⟨_,w,followedBy (Took.add Took.here got can) r,done⟩
termination_by remaining z
decreasing_by exact drops z i job can

end
end InTime.Arrivals
