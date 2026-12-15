import EvenTheWholeFinalField
import OneChangeAtATime

/-! The successful schedules keep the promise of one possible interruption over the entire run. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

namespace Neighbors

open Necessity

def guarded (R : Rule M) (reset : Call M → Bool) (l : Bool) (plan : List (Bool × Slot)) :=
  ∀ n : ℕ, bothPresent.erase (if R bothPresent (e,d) then d else u) ⊆
    (session R reset e d u (origin l) (plan.take n)).stock

theorem guardedAlong (R : Rule M) (l reset b : Bool) (localReset : Call M → Bool) :
    guarded R (fun _ => reset) l four ∧
    guarded R (fun _ => reset) l (three b) ∧ guarded R localReset l (three false) := by
  have on := (setup l).1
  have init := (setup l).2.1
  exact ⟨samePartner on init R _ (everyTime _ _ _ b).1,
    samePartner on init R _ (everyTime _ _ _ _).2.1,samePartner on init R _ (everyTime _ _ _ _).2.2⟩

theorem singleOffers : ∀ p ∈ four, ∀ t : Trio, ¬(p.2.first t ∧ p.2.other t) := by
  intro p hp t
  rcases t with ⟨x,y,z⟩
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> cases y <;> cases z <;>
    simp [Slot.first,Slot.other,first,other,last]

theorem answerAtU (l b : Bool) : learns (fun _ => false) l four ∧ learns (fun _ => false) l (three b) := by
  have sufficient (p : List (Bool × Slot))
      (yes : ∀ R, admitted R → successHere R false l p) : learns (fun _ => false) l p := by
    refine ⟨fun t => decide ((t.marks u).level ≠ 0),?_⟩
    intro R ok
    obtain ⟨back,_,yes⟩ := yes R (allowSize ok)
    refine ⟨back,?_⟩
    rw [decide_eq_true_eq]
    exact yes
  exact ⟨sufficient four (fun _ ok => (noOutsideAnswer ok false l).1),
    sufficient (three b) (fun _ ok => (noOutsideAnswer ok false l).2 b)⟩

/-- Giving an arbitrary tie order at each slot includes giving D priority
at every slot. Even a different reader for each priority order cannot help. -/
theorem anyPriority (l : Bool) (p : List Slot) :
    ¬∀ q : List (Bool × Slot), q.map Prod.snd = p →
      ∃ judge : Lot M → Bool, ∀ R : Rule M, plausible R →
        let t := session R byPartner e d u (origin l) q
        t.stock = bothPresent ∧ (judge t = true ↔ v ∈ applyRule R bothPresent (a,h)) := by
  intro all
  obtain ⟨judge,h⟩ := all (withFirst p) (by simp [withFirst,Function.comp_def])
  exact impossible l p judge h

end Neighbors

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
