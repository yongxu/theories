import TwoQuestionsOneSource
import DistinguishingParticipants

/-! Check all possible inquiries on the generated material.
There is no need to restrict the menu to two chosen targets.
A common evidence decision is still part of this model. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset
set_option maxRecDepth 4096

def third : Scene stock :=
  ⟨w,2,by decide,enoughForOne (by decide) (by decide) le_rfl⟩

theorem allEight : actsWith stock w = stock ∧ costly third :=
  ⟨by decide,(atAny third.absent (by decide) le_rfl).mpr ⟨by decide,atTwo⟩⟩

theorem onlyThese :
    ∀ x ∈ stock, ∀ y ∈ stock, x*y ≠ y*x → blockedBy stock stock (x*y) →
      x*y = u ∨ x*y = v ∨ x*y = w := by decide

theorem byThree (z : M) (e : z = u ∨ z = v ∨ z = w) :
    ¬noOutside stock z stock := by
  rcases e with rfl|rfl|rfl <;> decide

theorem exactScope (a : Scene stock) :
    costly a ↔ a.limit = 2 ∧ (a.goal = u ∨ a.goal = v ∨ a.goal = w) := by
  have n := byWhatTime a.absent (rightTime a.absent a.attainable)
  constructor
  · intro cost
    obtain ⟨x,hx,y,hy,act,e⟩ :=
      immediateOnly (Subset.refl _) a.absent a.attainable cost
    obtain ⟨closed,never,_⟩ := (lossExactly (Subset.refl _) a.absent a.attainable).mp cost
    have oneOf := onlyThese x hx y hy act (by rw [e];exact closed)
    rw [e] at oneOf
    refine ⟨?_,oneOf⟩
    by_contra time
    exact byThree a.goal oneOf ((atThree a.absent).mp
      (fun h => never (newLater (by omega) h)))
  rintro ⟨time,e⟩
  apply (lossExactly (Subset.refl _) a.absent a.attainable).mpr
  refine ⟨?_,by rw [time];exact atTwo,filter_subset ..⟩
  rcases e with e|e|e <;> rw [e] <;> decide

theorem expands {W : Scene stock → Prop} (l : W left) (r : W right) :
    fixedByStructure (individual W) := by
  apply (byNames _).mpr
  intro i
  obtain ⟨k,lk,cost,eq⟩ := (byNames _).mp identified.2.2 i
  exact ⟨k,lk.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r),cost,eq⟩

/-- The entire collection of inquiries for the result of the ten
calls, including any choice of attempt limit. -/
theorem allFromSource :
    fixedByStructure (individual (fun _ : Scene (run source making) => True)) := by
  rw [encountered.2.1]
  exact expands trivial trivial

/-- The two candidates below overlap where the first two did not.
Adding an inquiry need not help us tell the roles apart. -/
theorem stillAmbiguous : ¬fixedByStructure
    (individual (fun k : Scene stock => k = left ∨ k = third)) := by
  intro fix
  obtain ⟨k,wk,_,same⟩ := (byNames _).mp fix ⟨b,by decide⟩
  rcases wk with rfl|rfl
  · exact (by decide : b*u ≠ u*b) same
  exact (by decide : b*w ≠ w*b) same

theorem longer : ¬fixedByStructure (individual (fun k : Scene stock => 3 ≤ k.limit)) := by
  intro fix
  obtain ⟨k,h,c,_⟩ := (byNames _).mp fix ⟨b,by decide⟩
  have e := ((exactScope k).mp c).1
  omega

end JointDecision.Attempts.Futures.Handoff.Four
