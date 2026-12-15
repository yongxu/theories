import WithoutTheSlotLabels

/-! Cut a real interleaving immediately before its last call. Both other attempts have already taken place. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

abbrev Early := {ij : Timing // ij.val.2.val ≤ 5}
def beforeLast (t : Early) := finish (run source making) 7 (timing t.val)

set_option maxHeartbeats 1300000 in
theorem onlyThePartner (t : Early) :
    beforeLast t = insert tool (actual t.val) ∧ tool ∉ actual t.val ∧
    enabled (beforeLast t) g f ∧ step (beforeLast t) g f = actual t.val ∧
    (audio t.val)[7]? = some true := by
  have checked : ∀ i j : Fin 7, i ≤ j → j.val ≤ 5 →
      finish stock 7 (fixed (shuffle i j)) = insert tool (delivered stock goal (intervals i j)) ∧
      (tape i j)[7]? = some true := by decide
  have all : ∀ h : History, tool ∉ delivered stock goal h ∧
      enabled (insert tool (delivered stock goal h)) g f ∧
      step (insert tool (delivered stock goal h)) g f = delivered stock goal h := by decide
  have time := checked _ _ t.val.property t.property
  rw [beforeLast,timing,encountered.2.1,time.1,(allOrders t.val).1,(allOrders t.val).2.1]
  exact ⟨rfl,(all _).1,(all _).2.1,(all _).2.2,time.2⟩

theorem everyEarlierResult : Function.Surjective (fun t : Early => bits t.val) := by
  rintro ⟨l,r⟩
  cases l <;> cases r
  · exact ⟨⟨⟨(2,3),by decide⟩,by decide⟩,(allOrders _).2.2⟩
  · exact ⟨⟨⟨(2,2),by decide⟩,by decide⟩,(allOrders _).2.2⟩
  · exact ⟨⟨⟨(0,3),by decide⟩,by decide⟩,(allOrders _).2.2⟩
  exact ⟨⟨⟨(0,0),by decide⟩,by decide⟩,(allOrders _).2.2⟩

variable {B : Type*}
theorem afterRemoval (read : History → B) :
    (∃ D send E, ∀ t : Early, handles D send E (read (bits t.val)) (actual t.val)) ↔
      tells read telling := by
  rw [← consecutive paired]
  simp only [liveHistories]
  constructor
  · rintro ⟨D,send,E,ok⟩
    refine ⟨D,send,E,fun h i => ?_⟩
    obtain ⟨t,rfl⟩ := everyEarlierResult h
    exact ok t i
  rintro ⟨D,send,E,ok⟩
  exact ⟨D,send,E,fun t => ok (bits t.val)⟩

theorem mustHear (i : Bool) :
    ¬∃ p, ∀ t : Early, fulfills stock (actual t.val) (goal i) 2 p := by
  rintro ⟨p,ok⟩
  have all : ∀ h, fulfills stock (delivered stock goal h) (goal i) 2 p := by
    intro h
    obtain ⟨t,rfl⟩ := everyEarlierResult h
    rw [← liveHistories]
    exact ok t
  apply noSecondTest (Subset.refl _) (show goal i ∉ stock by cases i <;> decide)
    (paired.origins.closes _ (member goal i))
  have l := all (false,false)
  have r := all (!i,i)
  rw [show delivered stock goal (false,false) = stock by decide] at l
  rw [show delivered stock goal (!i,i) = insert (goal i) stock by cases i <;> decide] at r
  exact ⟨p,l,r⟩

end JointDecision.Attempts.Futures.Handoff.Four
