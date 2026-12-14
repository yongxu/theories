import LocalReadout

open Concern.Reaction.Window.Feedback
#print axioms same_step
#print axioms indistinguishable
#print axioms first_book
#print axioms outcome
#print axioms necessary
#print axioms one_suffices
#print axioms responsive
#print axioms deadline_iff
#print axioms ordinary
#print axioms need_walk
#print axioms walked_once
#print axioms detour_iff

namespace DeadlineTest

/-- Both origins reach 3 directly or via 2. Edge 3→2 lets the
    outlet make a two-step round trip, never a one-step loop. -/
def link (i j : Nat) := (i < j ∧ j ≤ 3) ∨ (i = 3 ∧ j = 2)
instance (i j : Nat) : Decidable (link i j) := by unfold link; infer_instance

def network : Routes link 3 0 1 1 2 where
  away := 2
  miss := by decide
  xa := by decide
  ya := by decide
  xo := by decide
  yo := by decide
  xf := .step (.stay _) (by decide)
  xs := .step (.step (y := 0) (z := 2) (.stay _) (by decide)) (by decide)
  yf := .step (.stay _) (by decide)
  ys := .step (.step (y := 1) (z := 2) (.stay _) (by decide)) (by decide)

example (n lag : Nat) : canMeet network n lag 2 1 2 1 :=
  one_suffices network (by decide) (by decide) (by decide) (by decide) (by decide) n lag

example (n lag : Nat) : ¬ ∃ k, canMeet network n lag 3 1 2 k := by
  rw [deadline_iff network (by decide) (by decide) (by decide)]
  decide

example (n lag : Nat) (b : Bool) :
    (Concern.Reaction.Window.tick n lag 3 3 1 ⟨[],[]⟩ (trial network b true)).book ≠
    (Concern.Reaction.Window.tick n lag 3 3 1 ⟨[],[]⟩ (trial network b false)).book :=
  responsive network (by decide) (by decide) (by decide) (by decide) n lag b

open Concern.Reaction.OldUse

theorem two : Walk link 3 3 2 :=
  .step (.step (z := 2) (.stay _) (by decide)) (by decide)

theorem no_one : ¬ Walk link 3 3 1 := by
  intro path
  cases path with
  | step start edge =>
    cases start
    exact (by decide : ¬ link 3 3) edge

/-- All adaptive probes still fail with lifetime 3. -/
theorem noProbe (n lag : Nat) : ¬ ∃ k, withProbes network n lag 3 1 2 k := by
  rw [detour_iff network (by decide) (by decide) (by decide) (by decide)]
  rintro ⟨k,path,low,high⟩
  have eq : k = 1 := by omega
  subst k
  exact no_one path

/-- At lifetime 4 the ordinary interface still fails. The actual walk
    3→2→3 before returning makes one probe sufficient at the same lifetime. -/
example (n lag : Nat) : (¬ ∃ k, canMeet network n lag 4 1 2 k) ∧
    withProbes network n lag 4 1 2 1 := by
  constructor
  · rw [deadline_iff network (by decide) (by decide) (by decide)]
    decide
  · exact walked_once network (by decide) (by decide) (by decide)
      ⟨2,two,by decide,by decide⟩ n lag

/-- Reading the hidden assignment would make the reference book easy to
    reproduce. No reader of the actual history can do so in this case. -/
example (n lag : Nat) : ¬ ∃ k, localReadout network n lag 3 1 2 k := by
  rintro ⟨k,readable⟩
  exact noProbe n lag ⟨k,(readout_iff network (by decide) (by decide) (by decide)).mp readable⟩

end DeadlineTest

#print axioms readout_iff
#print axioms local_iff
