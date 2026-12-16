import VisibleAfterTheirOwnCalls

/-! Take the actual two paths. When both kinds of retained material are treated alike, returning and identifying the effect of the next call do not require the decision maker to see a single bit of another place's record. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

namespace Neighbors

def origin (l : Bool) : Lot M :=
  ⟨bothPresent,bare source (Inquiry.history l)⟩

theorem setup (l : Bool) :
    AtTwo (origin l).stock e d u ∧ view (origin l) e d u = start ∧
    sentBy (origin l).stock (fun i => live ((origin l).marks i)) =
      {if l then key 4 else g} := by
  refine ⟨?_,?_,?_⟩
  · change AtTwo bothPresent e d u
    exact ⟨by decide,by decide,by decide,by decide⟩
  · cases l <;> decide
  have orig := actual l
  dsimp only [origin]
  rw [orig.2.2,← orig.1,orig.2.1]
  cases l
  · exact changeOfSpeaker.2
  exact changeOfSpeaker.1

def remaining (q : Lot M) := sentBy q.stock (fun i => live (q.marks i))

theorem keptSpeaker {s t : Lot M} {x y z : M} {answer : Bool}
    (on : AtTwo s.stock x y z) (known : view s x y z = start)
    (kept : confined x y z s t) (result : check (view t x y z) answer) :
    t.stock = s.stock ∧ remaining t = remaining s ∧
    (decide ((t.marks z).level ≠ 0) = answer) := by
  have hy : y ∈ t.stock := by
    by_contra no
    simp [check,view,localView,present,no] at result
  have hz : z ∈ t.stock := by
    by_contra no
    simp [check,view,localView,present,no] at result
  have eq := staysLocal on.start.2.1 on.far kept.rest hy hz
  simp [check,view,localView,present,hy,hz] at result
  simp [view,localView,start,present,on.start.2.1,on.far] at known
  have verdict : decide ((t.marks z).level ≠ 0) = answer := by
    simp [result.2.2]
  refine ⟨eq,?_,verdict⟩
  unfold remaining sentBy
  rw [eq]
  apply filter_congr
  intro i _
  dsimp only
  by_cases h : i = x
  · subst i
    rw [known.1,result.1.1]
    decide
  by_cases hd : i = y
  · subst i
    rw [known.2.1,result.1.2]
    decide
  by_cases hu : i = z
  · subst i
    rw [known.2.2,result.2.1]
    decide
  rw [kept.history i h hd hu]

def successHere (R : Rule M) (reset : Bool) (l : Bool) (program : List (Bool × Slot)) :=
  let t := session R (fun _ => reset) e d u (origin l) program
  t.stock = bothPresent ∧ remaining t = {if l then key 4 else g} ∧
    ((t.marks u).level ≠ 0 ↔ v ∈ applyRule R bothPresent (a,h))

theorem noOutsideAnswer {R : Rule M} (ok : admitted R) (reset l : Bool) :
    successHere R reset l four ∧ ∀ dFirst, successHere R reset l (three dFirst) := by
  have suffice (program : List (Bool × Slot))
      (seen : check (finalView ⟨R bothPresent (e,d),R bothPresent (e,u),reset,reset⟩
        start program) (R bothPresent (e,d))) : successHere R reset l program := by
    obtain ⟨kept,same⟩ := completeRun (setup l).1 program R (fun _ => reset)
    have read := (setup l).2.1
    rw [read] at same
    change check (finalView (real R (fun _ => reset) (origin l).stock e d u)
      start program) (R bothPresent (e,d)) = true at seen
    rw [← same] at seen
    obtain ⟨rest,sole,bit⟩ := keptSpeaker (setup l).1 read kept seen
    refine ⟨rest,sole.trans (setup l).2.2,?_⟩
    rw [theNextChoice,← atTheSameSize ok,← bit,decide_eq_true_eq]
  exact ⟨suffice _ (byD _ _ _).1,fun dFirst => suffice _ (byEither _ _ _ dFirst)⟩

end Neighbors

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
