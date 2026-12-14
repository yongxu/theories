import ChangedOptions
import Criterion

/-!
# Reading a change of outputs in both directions

Use the exact outputs of the existing contact dynamics as outcomes.
One orientation of choice is consistent iff some exact output is new.
Only when the reverse orientation cannot be explained either do we
know that no previously attainable output has been lost.
-/
set_option autoImplicit false
namespace ReleaseChoice

open ChangedOptions Release

variable {I V : Type*} [Fintype V] {B C : Matrix I V ℝ}

theorem gain :
    (Pick Can C B ∧ ¬ Pick Can B C) ↔ More B C :=
  direction

variable [DecidableEq I] {i : I}

/-- Given a new output in a single-row update, could some fixed family
of ends also explain the opposite strict choice? Exactly when the changed
row still cannot be driven independently of all the others. -/
theorem alsoLost (same : SameElse B C i) (new : Pick Can C B) :
    Pick Can B C ↔ ¬ Single C i := by
  constructor
  · intro old can
    obtain ⟨y,by',no⟩ := pickIff.mp old
    exact no ((exact_outputs same can y).mpr (by
      obtain ⟨u,rfl⟩ := by'
      exact ⟨u,fun _ _ => rfl⟩))
  · intro no
    exact Classical.byContradiction fun notOld =>
      no (((more_iff same).mp (gain.mp ⟨new,notOld⟩)).1)

variable [DecidableEq V] {s : Net I V}

/-- A statement about the incidence of the network before contact.
It rules out one direction over *all* possible sets of exact-output
goals and witnesses the other one. No preferred output is postulated. -/
theorem contactIff (v : Valid s) (i j : I) :
    (Pick Can (table (meet s i j)) (table s) ∧ ¬ Pick Can (table s) (table (meet s i j))) ↔
      Bypass s i ∧ ∃ w, BalancedAt s w ∧ w (meet s i j i).1 + w (meet s i j i).2 ≠ 0 :=
  gain.trans (criterion v i j)

#print axioms gain
#print axioms alsoLost
#print axioms contactIff

end ReleaseChoice
