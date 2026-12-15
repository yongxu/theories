import TestsOnTheWholeWay
import AWholeCourse

/-! Count the silent opportunities, including those with no proposals. With known resets of D, no competing offer need arise. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

namespace Neighbors

open Necessity

/-- It is enough to exclude conflicts along three actual laws, even if
the plan initially specifies a separate priority for every slot. -/
theorem needFourWithoutConflicts {l : Bool} {q : List (Bool × Slot)}
    (learn : learns (fun _ => false) l q)
    (a : Necessity.apart toggleU start (q.map Prod.snd))
    (b : Necessity.apart hold start (q.map Prod.snd))
    (c : Necessity.apart toggleD start (q.map Prod.snd)) : 4 ≤ q.length := by
  obtain ⟨uIn,dIn,ne,_⟩ := needed learn
  change (finalView toggleU start q).far.isSome = true at uIn
  change (finalView toggleD start q).near.isSome = true at dIn
  change finalView toggleU start q ≠ finalView hold start q at ne
  rw [priorityCannotMatter _ _ _ a] at uIn ne
  rw [priorityCannotMatter _ _ _ b] at ne
  rw [eitherOrder c] at dIn
  simpa using (twiceEach _ (middleApart _ _ b) uIn dIn ne).2.2

def entire (l : Bool) (R : Rule M) (mem : Call M → Bool) (q : List (Bool × Slot)) :=
  let t := atEnd mem l q R
  t.stock = bothPresent ∧ ((t.marks u).level ≠ 0 ↔ v ∈ applyRule R bothPresent (a,h)) ∧
  guarded R mem l q ∧ ∀ n : ℕ,
    let r := atEnd mem l (q.take n) R
    r.stock ⊆ bothPresent ∧ remaining r = {if l then key 4 else g} ∧
    update r.stock ∅ e d = ∅ ∧ update r.stock ∅ e u = ∅

theorem fullTest {R : Rule M} {l : Bool} {mem : Call M → Bool} {q : List (Bool × Slot)}
    (ok : admitted R)
    (checks : check (finalView (real R mem bothPresent e d u) start q) (R bothPresent (e,d)))
    (protection : throughout (real R mem bothPresent e d u) start q) :
    entire l R mem q := by
  obtain ⟨on,read,who⟩ := setup l
  obtain ⟨kept,same⟩ := completeRun on q R mem
  rw [read] at same
  have seen : check (view (atEnd mem l q R) e d u) (R bothPresent (e,d)) := by
    unfold atEnd
    rw [same]
    exact checks
  obtain ⟨rest,_,bit⟩ := keptSpeaker on read kept seen
  refine ⟨rest,?_,samePartner on read R mem protection,?_⟩
  · unfold atEnd
    rw [theNextChoice,← atTheSameSize ok,← bit,decide_eq_true_eq]
  intro n
  have quiet0 : quiet (view (origin l) e d u) := by rw [read];exact ⟨rfl,rfl,rfl⟩
  obtain ⟨sub,clear,speakers⟩ := along on quiet0 R mem (q.take n)
  refine ⟨sub,?_,clear⟩
  rw [← who]
  ext i
  simp only [remaining,sentBy,mem_filter]
  exact speakers i

theorem arbitraryOrder {R : Rule M} (ok : admitted R) (l r b c h : Bool) :
    entire l R (fun _ => r) [(b,first),(c,other),(h,either)] :=
  fullTest ok (orderOfThree _ _ _ _ _ _).1 (orderOfThree _ _ _ _ _ _).2

theorem clearedD {R : Rule M} (ok : admitted R) (l : Bool)
    (mem : Call M → Bool) (cleared : mem (e,u) = true) :
    Necessity.apart (real R mem bothPresent e d u) start [first,other,either] ∧
    entire l R mem (three false) := by
  refine ⟨?_,fullTest ok (otherFirst _ _ _ _) (everyTime _ _ _ _).2.2⟩
  unfold real
  rw [cleared]
  exact startsOver _ _ _

theorem neverTogether {R : Rule M} (ok : admitted R) (l reset : Bool) :
    entire l R (fun _ => reset) four :=
  fullTest ok (byD _ _ _).1 (everyTime _ _ _ false).1

end Neighbors

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
