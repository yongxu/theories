import WhoWasIntroduced

/-! The role of the histories above ends at the cut. All subsequent
contacts arise from their own participants. Only finiteness of the
inventory and the choice to run to quiescence enter the general result. -/
namespace Composite.Invitation
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : World H}

def harvest (s : World H) : State H := s.here ∪ s.pending.image s.out

theorem settle {l : List H} (f : Free s) (h : Follows s l) (t : Stopped (follow s l))
    (access : ∀ i ∈ s.pending, Due s (s.partner i)) :
    (follow s l).here = harvest s ∧ (follow s l).pending = ∅ ∧
    (harvest s).card + l.length = weight s := by
  obtain ⟨a,b⟩ := endpoint f h t
  have e : (follow s l).here = harvest s := by
    ext x
    rw [a]
    constructor
    · intro p
      apply p (· ∈ harvest s)
      exact ⟨fun _ k => mem_union_left _ k,fun j k _ => mem_union_right _ (mem_image_of_mem _ k)⟩
    · intro m
      rcases mem_union.mp m with p|p
      · exact already p
      obtain ⟨i,q,rfl⟩ := mem_image.mp p
      exact propagate q (access _ q)
  have g : (follow s l).pending = ∅ := by
    ext j
    rw [b]
    exact iff_of_false (fun p => p.2 (access _ p.1)) (notMem_empty _)
  refine ⟨e,g,?_⟩
  simpa [weight,e,g] using exact_length f h

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def startAt (d lost : Bool) : Local :=
  if lost then Invitation.drop (arrived d) U else arrived d

def readyAt (d lost : Bool) : Local :=
  ⟨input (traceItem d) lost,(prepared d).note⟩

theorem exactly (d lost : Bool) : startAt d lost = readyAt d lost := by
  rw [startAt,at_handoff]
  cases lost
  · rfl
  · have b : (prepared d).note U = Mark.blank := by cases d <;> rfl
    have e : (fun i => if i = U then Mark.blank else (prepared d).note i) = (prepared d).note := by
      funext i
      split
      · subst i; exact b.symm
      · rfl
    simp only [if_true,Invitation.drop,e]
    rfl

theorem independent_requests (d lost : Bool) : Free (startAt d lost) := by
  rw [exactly]
  unfold Free
  cases d <;> cases lost <;> decide

theorem only_opening (d : Bool) :
    let s := startAt d true
    (∀ i, Open s i ↔ i = traceItem d) ∧
    s.pair (traceItem d) = firstPair d ∧
    (advance s (traceItem d)).here = insert (traceItem d) base := by
  rw [exactly]
  have one : ∀ i ∈ (readyAt d true).here, Open (readyAt d true) i → i = traceItem d := by
    cases d <;> decide
  refine ⟨fun i => ⟨fun o => one i (pending_iff.mp o.1).1 o,?_⟩,?_⟩
  · rintro rfl; cases d <;> decide
  · cases d <;> decide

theorem partners (d lost : Bool) :
    ∀ i ∈ (startAt d lost).pending, Due (startAt d lost) ((startAt d lost).partner i) := by
  rw [exactly]
  let s := readyAt d lost
  have link : traceItem d ∈ s.pending ∧ s.out (traceItem d) = U ∧ s.partner (traceItem d) ∈ s.here := by
    unfold s
    cases d <;> cases lost <;> decide
  have u := propagate link.1 (already link.2.2)
  rw [link.2.1] at u
  have all : ∀ i ∈ s.pending, s.partner i ∈ s.here ∨ s.partner i = U := by
    unfold s
    cases d <;> cases lost <;> decide
  intro i h
  rcases all i h with m|e
  · exact already m
  · change Due s (s.partner i)
    rwa [e]

theorem count_here (d lost : Bool) :
    harvest (startAt d lost) = insert (traceItem d) (house full) ∧
    (harvest (startAt d lost)).card = 7 ∧
    weight (startAt d lost) = (if lost then 10 else 11) := by
  rw [exactly]
  cases d <;> cases lost <;> decide

/-- No requirement that the first or second of the two later requests
be preferred. Every complete run ends with all individual replacements
possible. It takes three actual contacts after loss, four without loss. -/
theorem all_orders (d lost : Bool) {l : List G} (h : Follows (startAt d lost) l)
    (t : Stopped (follow (startAt d lost) l)) :
    let last := follow (startAt d lost) l
    last.here = insert (traceItem d) (house full) ∧ last.pending = ∅ ∧
    allBack last.here ∧ l.length = (if lost then 3 else 4) := by
  obtain ⟨a,b,c⟩ := settle (independent_requests d lost) h t (partners d lost)
  obtain ⟨x,y,z⟩ := count_here d lost
  have m := a.trans x
  rw [y,z] at c
  refine ⟨m,b,?_,by split_ifs at c ⊢ <;> omega⟩
  rw [m]
  have v := back_from_support (traceItem d) (by cases d <;> decide)
  obtain ⟨_,_,_,_,_,_,r,q,_⟩ := v
  rwa [← r]

end Composite.Possibility.Four.Echo
