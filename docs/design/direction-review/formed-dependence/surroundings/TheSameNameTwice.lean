import AOneStepDifference

/-! A local insertion can draw an actual loop in the record. The
original action instead removes U. The revised preference blocks
this history here; it is not a general substitute for a presence
test. -/
namespace Composite.Ties.Return.Gap
open Finset Generative Composite.Possibility.Four Interval

def otherP := born middle viaQ
def otherQ := born (born met attach) viaU
def addsU := asScene (change (net otherP) undoU)
def addsQ := asScene (change (net otherQ) makeQ)

theorem two_ways_to_make_P :
    chosen false middle viaQ ∧ ¬chosen true middle viaQ ∧
    otherP.here = watching.here ∧ attach ∉ otherP.parents ∧
    Trace (growOn false) (net met) [makeQ,viaQ] (net otherP) := by
  have h : chosen false middle viaQ := by decide
  have b := h.both middle_made
  exact ⟨h,by decide,by decide,by decide,
    .cons ⟨by rw [starts_at_T];simp,making_both.2.2.1.symm⟩ (.cons b.1 (.nil _))⟩

theorem through_met : Ranked met := by
  have b : Ranked s₂ := planted.2 ▸ ordered_from_scratch ..
  have m : Made s₂ := planted.2 ▸ from_empty ..
  have z : Ranked s₃ := reversed_steps.1.2.2 ▸ b.after m.1 extra
  have a : Made s₃ := reversed_steps.1.2.2 ▸ m.after extra
  have d : Ranked losing := reversed_steps.2.1.2.2 ▸ z.after a.1 other
  have e : Ranked separated := actual_break.1.2.2 ▸ d.after losing_made.1 extra
  exact actual_break.2.1.2.2 ▸ e.after separated_made.1 other

theorem actual_or_cycle :
    undoU ∈ proposals false (net otherP) ∧ U ∉ (act otherP undoU).here ∧
    Ranked (act otherP undoU) ∧ U ∈ addsU.here ∧ Leads addsU U U ∧ ¬Ranked addsU := by
  have q : Ranked middle := unfolded.1.2.2 ▸ through_met.after
    (show Made met from actual_break.2.1.2.2 ▸ separated_made.after other).1 makeQ
  have z := two_ways_to_make_P.1.both middle_made
  have m : Made otherP := Interval.Planted.made middle_made z.2
  have r : Ranked (born middle viaQ) := z.2.2 ▸ q.through middle_made.1 [viaQ]
  have y : undoU ∈ proposals false (net otherP) := proposed_here.mpr (by
    unfold fromBoth;decide)
  have d : child undoU = U := new_risk.2.2.1
  have t : Feeds otherP U T := ⟨other,by decide,by decide,by decide⟩
  have w : Feeds otherP T Q := ⟨makeQ,by decide,by decide,by decide⟩
  have x := proposal_cycle m r y
  rw [d] at x
  have k : Leads addsU U U := x.mpr (.inr (.tail (.single t) w))
  have p : U ∈ otherP.here := by decide
  refine ⟨y,?_,r.after m.1 _,?_,k,fun h => h.no_cycle U k⟩
  · rw [← d,switched (can_try m y).1,d];exact not_not.mpr p
  · rw [addsU,(what_the_pair_does m y).1];exact mem_insert_of_mem p

theorem distinct_producers :
    chosen false (born met attach) viaU ∧ Q ∈ otherQ.here ∧
    makeQ ∈ proposals true (net otherQ) ∧
    Q ∉ (act otherQ makeQ).here ∧ Q ∈ addsQ.here ∧
    Ranked addsQ ∧ ¬Unique addsQ := by
  have d : child makeQ = Q := by decide
  have t : Made met := actual_break.2.1.2.2 ▸ separated_made.after other
  have r : chosen false met attach := by decide
  have v : chosen false (born met attach) viaU := by decide
  have m : Made otherQ :=
    Interval.Planted.made (Interval.Planted.made t (r.both t).2)
      (v.both (Interval.Planted.made t (r.both t).2)).2
  have q : makeQ ∈ proposals true (net otherQ) := proposed_here.mpr (by
    unfold fromBoth;decide)
  have y : Q ∈ otherQ.here := by decide
  refine ⟨v,y,q,?_,?_,?_,?_⟩
  · rw [← d,switched (can_try m q).1,d];exact not_not.mpr y
  · rw [addsQ,(what_the_pair_does m q).1];exact mem_insert_of_mem y
  · rw [addsQ,(what_the_pair_does m q).1]
    refine ⟨fun p => if p = Q then 3 else if p = P then 2 else if p = T then 1 else 0,?_⟩
    unfold OrderedBy;decide
  · rw [addsQ,(what_the_pair_does m q).1]
    intro h
    exact (show makeQ ≠ viaU by decide) (h makeQ (by decide) viaU (by decide) (by decide))

end Composite.Ties.Return.Gap
