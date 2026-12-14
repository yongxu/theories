import OpeningAnother
import WhoseTurn

/-! A reachable four-site hub. Repeated changes need not include
every site. The supply of invitations is deliberately external. -/
set_option autoImplicit false
namespace Division.Return.GroupOfFour
open Division.Demo JointDecision.Field

abbrev Sites := Option Demo.I
abbrev Axes := Option Demo.K
def first := some Demo.a
def center := some Demo.m
def second := some Demo.b
def last : Sites := none
def initial := branch line Demo.m

theorem formed : Grown initial ∧ Exact initial ∧ Hub initial center :=
  ⟨grows Demo.origin _,readings lineExact _,Hub.expands reaches.2.1⟩

theorem twoWouldAct :
    let t := step initial center second
    (sample (t last) (sample (t first) (waiting initial center second))).y = 2 ∧
    ¬Meets (step t second first) second last :=
  formed.2.2.stale (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def rotate {I : Type} (x y z : I) (t : ℕ) :=
  if t % 3 = 0 then x else if t % 3 = 1 then y else z

theorem rotates {I : Type} [DecidableEq I] {x y z : I} (a : y ≠ x) (b : z ≠ x) (c : z ≠ y) :
    beyondTwo (rotate x y z) := by
  intro n i j
  rcases outsidePair a b c i j with e | e | e
  · exact ⟨3*n,by omega,by simpa [rotate] using e⟩
  · have d : (3*n+1)%3 = 1 := by omega
    exact ⟨3*n+1,by omega,by simpa [rotate,d] using e⟩
  · have d : (3*n+2)%3 = 2 := by omega
    exact ⟨3*n+2,by omega,by simpa [rotate,d] using e⟩

def skipped := rotate first center second
def start (v : Values Sites) := landed initial center second v

theorem history (v : Values Sites) : History (start v) center :=
  ⟨initial,second,v,formed.2.2,by decide,rfl⟩

theorem notInvited (n : ℕ) : skipped n ≠ last := by
  unfold skipped rotate; split
  · decide
  · split <;> decide

theorem absent (v : Values Sites) :
    continues (start v) skipped ∧ ∀ n, ((start v).run skipped n).holder ≠ last := by
  refine ⟨(history v).uses _ (rotates (by decide) (by decide) (by decide)),?_⟩
  intro n
  induction n with
  | zero => exact show second ≠ last by decide
  | succ n ih =>
    by_cases ne : (start v).run skipped (n+1) ≠ (start v).run skipped n
    · rw [actualSite (history v) n ne]
      exact notInvited n
    · rwa [not_ne_iff.mp ne]

end Division.Return.GroupOfFour
