import ChangingWhomWeCount
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! One initial pair, one law and one sought rotation. Trace four
successive scenes of a single run. At each cut the last call of the
handoff is unknown, but the lengths may be public. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Nine
open Composite Finset DihedralGroup
set_option maxRecDepth 4096

abbrev D := DihedralGroup 9
def goal : D := r 3
def seed : State D := {sr 0,sr 1}
def three : State D := {sr 0,sr 1,sr 3}
def six : State D := {sr 0,sr 1,sr 3,sr 4,sr 6,sr 7}
def seven : State D := insert (r 1) six
def ten : State D := insert (sr 8) (insert (sr 5) (insert (sr 2) seven))

def early : Script D :=
  [(sr 0,sr 1),(sr 1,r 1),(sr 2,r 1),(sr 1,r 1),(sr 0,sr 1)]
def middle : Script D :=
  [(sr 0,sr 3),(sr 3,r 3),(sr 1,r 3),(sr 4,r 3),(sr 0,sr 3)]
def again : Script D := [(sr 0,sr 1)]
def later : Script D := [(sr 1,r 1),(sr 4,r 1),(sr 7,r 1)]

theorem onePath :
    run seed early = three ∧ run three middle = six ∧ run six again = seven ∧
    run seven later = ten ∧ Live seed early ∧ Live three middle ∧
    Live six again ∧ Live seven later := by
  simp only [early,middle,again,later,Live]
  decide

/-- At each cut one more call could be a miss or could make the
same z. Neither its identity nor its answer is delivered. -/
def unresolved (s : State D) :=
  goal ∉ s ∧ step s (sr 0) (sr 0) = s ∧ step s (sr 0) (sr 3) = insert goal s

theorem eachCut :
    unresolved three ∧ unresolved six ∧ unresolved seven ∧ unresolved ten := by
  unfold unresolved;decide

theorem first (n : ℕ) : possibleWhile three three goal n ↔ 2 ≤ n := by
  have out := eachCut.1.1
  exact ⟨fun h => byWhatTime out (beforeLast out h),
    fun time => (sufficient out (by decide) time).mpr (.inl (by decide))⟩

theorem second (n : ℕ) : possibleWhile six six goal n ↔ 4 ≤ n := by
  have out := eachCut.2.1.1
  have can : canMake six goal := by decide
  constructor
  · intro ok
    have need := byWhatTime out (beforeLast out ok)
    by_contra short
    exact (atAny out can need).mpr ⟨by decide,fun h =>
      (atThree out).mpr (by decide) (newLater (by omega) h)⟩ ok
  intro time
  by_contra no
  have h := ((fourOrNever out can time).mp no).2.2
  have outside := h (sr 0) (by decide) (sr 1) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬noOutside six goal (insert (sr 0 * sr 1) six)) outside

theorem third (n : ℕ) : possibleWhile seven seven goal n ↔ 3 ≤ n := by
  have out := eachCut.2.2.1.1
  have can : canMake seven goal := by decide
  constructor
  · intro ok
    have enough := byWhatTime out (beforeLast out ok)
    by_contra short
    exact (atAny out can enough).mpr ⟨by decide,fun h => atTwo (newLater (by omega) h)⟩ ok
  intro k
  apply (sufficient out can (by omega)).mpr
  right
  apply newLater k
  exact Classical.byContradiction fun no =>
    (by decide : ¬noOutside seven goal seven) ((atThree out).mp no)

theorem last (n : ℕ) : ¬possibleWhile ten ten goal n := by
  apply allPartnersHere eachCut.2.2.2.1 (by decide)
  rintro (i|i)
  · simp [goal,r_mul_r,add_comm]
  exact fun _ => (by decide : ∀ a : ZMod 9, sr a ∈ ten) i

/-- The old request can now be honored even sooner. For any
successful policy honoring it, the cost has to land on a newcomer. -/
theorem keepOld : ¬possibleWhile seven seven goal 2 ∧ restores seven ten goal 2 ∧
    ¬possibleWhile ten ten goal 2 := by
  have out := eachCut.2.2.2.1
  exact ⟨fun h => (by decide : ¬3 ≤ 2) ((third _).mp h),
    releaseAny (by decide) out (enoughForOne out (by decide) le_rfl) (by decide),last 2⟩

/-- Occupying every possible partner is not needed for a permanent
conflict. Here six reflections remain outside this smaller component. -/
def island : State D := {sr 0,sr 3,sr 6}

theorem separated {n : ℕ} (k : 2 ≤ n) :
    sr 1 ∉ island ∧ sr 1 * goal ≠ goal * sr 1 ∧
    common island goal {goal} n ∧ ¬possibleWhile island island goal n := by
  have out : goal ∉ island := by decide
  have can : canMake island goal := by decide
  exact ⟨by decide,by decide,enoughForOne out can k,(atAny out can k).mpr
    ⟨by decide,neverNew (by decide) (by decide)⟩⟩

end JointDecision.Attempts.Futures.Nine
