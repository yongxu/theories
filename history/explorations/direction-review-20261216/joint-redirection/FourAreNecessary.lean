import WhoCanAnswerHere
import ThreeStatesMissOne

/-! Derive all seven output requirements from success on actual trials. No prior selection or prescribed test label is used as a premise. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

namespace Local
open Roles

variable {fire : Word → Bool}

def contrast (w : Word) := ∃ n i j x, i ≤ j ∧
  u ∈ actualStock n i j ∧ x ∈ actualStock n i j ∧
  x ≠ key n ∧ heardHere n i j x = w

theorem six : ∀ w ∈ avoid, contrast w := by
  intro s h
  simp only [avoid,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,5,5,g,by decide⟩
  · exact ⟨6,5,5,d,by decide⟩
  · exact ⟨2,5,5,v,by decide⟩
  · exact ⟨2,5,5,c,by decide⟩
  · exact ⟨1,4,5,f,by decide⟩
  exact ⟨1,5,5,h,by decide⟩

theorem startingSignal (all : worksOnAll fire) :
    fire reachWord = true ∧ ∀ w ∈ avoid, fire w = false := by
  constructor
  · rw [show reachWord = heardHere 0 0 0 (key 0) by decide]
    exact (previous (n := 0) (i := 0) (j := 0) le_rfl all (by decide)).2.1
  intro w hw
  obtain ⟨n,i,j,x,le,yes,here,ne,rfl⟩ := six w hw
  exact (previous le all yes).2.2 _ here ne

theorem needFour {Q : Type*} (d : Reader Q) (small : Q ↪ Fin 3) :
    ¬worksOnAll (voice d) := by
  intro worksHere
  obtain ⟨on,off⟩ := startingSignal worksHere
  obtain ⟨w,old,eq⟩ := repeats d small
  exact Bool.false_ne_true ((off _ old).symm.trans (eq.trans on))

/-- If only the number of successes in which one took part is
known, no amount of local counting is enough. -/
theorem sameCount (byLength : ℕ → Bool) : ¬worksOnAll (fun l => byLength l.length) := by
  intro ok
  obtain ⟨on,off⟩ := startingSignal ok
  exact Bool.false_ne_true ((off [R,L,L,R] (by decide)).symm.trans on)

end Local

end JointDecision.Attempts.Futures.Handoff.Four
