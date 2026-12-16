import OnlyWhenTheyComeBack
import GoingFirstInTheOtherDirection

/-! Even a final reader of all records, with no restrictions on intermediate losses, must respect the two bounds. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

namespace Neighbors

open Necessity

def atEnd (mem : Call M → Bool) (l : Bool) (p : List (Bool × Slot)) (R : Rule M) :=
  session R mem e d u (origin l) p

def learns (mem : Call M → Bool) (l : Bool) (p : List (Bool × Slot)) :=
  ∃ judge : Lot M → Bool, ∀ R : Rule M, plausible R →
    (atEnd mem l p R).stock = bothPresent ∧
    (judge (atEnd mem l p R) = true ↔ v ∈ applyRule R bothPresent (a,h))

theorem see (mem : Call M → Bool) (l : Bool) (p : List (Bool × Slot)) (R : Rule M)
    {A : Effects} (eq : real R mem bothPresent e d u = A) :
    confined e d u (origin l) (atEnd mem l p R) ∧
    view (atEnd mem l p R) e d u = finalView A start p := by
  have f := completeRun (setup l).1 p R mem
  dsimp only at f
  rw [(setup l).2.1,show (origin l).stock = bothPresent by rfl,eq] at f
  exact f

structure Required (r z : Bool) (p : List (Bool × Slot)) : Prop where
  uIn : (finalView (Necessity.mark toggleU r z) start p).far.isSome
  dIn : (finalView (Necessity.mark toggleD r z) start p).near.isSome
  firstDist : finalView (Necessity.mark toggleU r z) start p ≠ finalView (Necessity.mark hold r z) start p
  secondDist : finalView (Necessity.mark toggleU r z) start p ≠ finalView (Necessity.mark toggleD r z) start p

theorem needed {mem : Call M → Bool} {l : Bool} {p : List (Bool × Slot)} (h : learns mem l p) : Required (mem (e,d)) (mem (e,u)) p := by
  obtain ⟨judge,works⟩ := h
  have a₁ := works _ (accepted false)
  have b₁ := works _ leftOK
  have c₁ := works _ narrowOK
  have av := see mem l p (twoLaws false) (A := Necessity.mark toggleU (mem (e,d)) (mem (e,u))) rfl
  have bv := see mem l p involutiveLeft (A := Necessity.mark hold (mem (e,d)) (mem (e,u))) rfl
  have cv := see mem l p narrow (A := Necessity.mark toggleD (mem (e,d)) (mem (e,u))) rfl
  have leftU : u ∈ (atEnd mem l p (twoLaws false)).stock := by rw [a₁.1];decide
  have leftD : d ∈ (atEnd mem l p (twoLaws false)).stock := by rw [a₁.1];decide
  have rightD : d ∈ (atEnd mem l p narrow).stock := by rw [c₁.1];decide
  have no : ¬judge (atEnd mem l p (twoLaws false)) = true :=
    fun yes => (by decide : v ∉ applyRule (twoLaws false) bothPresent (a,h)) (a₁.2.mp yes)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← av.2]; exact present_iff.mpr leftU
  · rw [← cv.2]; exact present_iff.mpr rightD
  · intro same
    rw [viewSuffices av.1 bv.1 leftD leftU (av.2.trans (same.trans bv.2.symm))] at no
    exact no (b₁.2.mpr (by decide))
  · intro same
    rw [viewSuffices av.1 cv.1 leftD leftU (av.2.trans (same.trans cv.2.symm))] at no
    exact no (c₁.2.mpr (by decide))

theorem needThree {mem : Call M → Bool} {l : Bool} {p : List (Bool × Slot)} (h : learns mem l p) : 3 ≤ p.length := by
  by_contra! short
  have req := needed h
  exact (Necessity.tooSoon _ _ p short req.uIn req.dIn).elim req.firstDist req.secondDist

/-- The environment may give D priority or give U priority. It need not
alternate or make any kind of fair choice within a finite run. -/
theorem needFour {l : Bool} {p : List Slot} (ok : Necessity.separate start p)
    (whenD : learns (fun _ => false) l (withFirst p)) (whenU : learns (fun _ => false) l (withOther p)) :
    2 ≤ number .first start p ∧ 2 ≤ number .other start p ∧ 4 ≤ p.length := by
  exact twiceEach p ok (needed whenD).uIn (needed whenU).dIn (needed whenD).firstDist

theorem priorityWorks {R : Rule M} (ok : admitted R) (reset : Call M → Bool) (l : Bool) :
    let t := session R reset e d u (origin l) (three false)
    t.stock = bothPresent ∧ remaining t = {if l then key 4 else g} ∧
    ((t.marks u).level ≠ 0 ↔ v ∈ applyRule R bothPresent (a,h)) := by
  obtain ⟨kept,same⟩ := completeRun (setup l).1 (three false) R reset
  have read := (setup l).2.1
  rw [read] at same
  have seen : check (view (session R reset e d u (origin l) (three false)) e d u)
      (R bothPresent (e,d)) := by
    rw [same]
    exact otherFirst _ _ _ _
  obtain ⟨rest,sole,bit⟩ := keptSpeaker (setup l).1 read kept seen
  refine ⟨rest,sole.trans (setup l).2.2,?_⟩
  rw [theNextChoice,← atTheSameSize ok,← bit,decide_eq_true_eq]

end Neighbors

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
