import FromMeetings

/-! Finite descent, without a clock, fairness or pairwise disjointness.
A move that restores an item spends a request. An actual withdrawal
lowers the inventory and never adds a request in this part of a run. -/
namespace Composite.Invitation
open Mark Finset
variable {G : Type*} [Group G] [DecidableEq G]
variable {s : World G} {i a : G}

omit [Group G] [DecidableEq G] in
theorem asking (q : i ∈ s.pending) :
    s.note i = ask (side (s.note i)) (s.partner i) := by
  have w := (pending_iff.mp q).2
  unfold World.partner
  cases e : s.note i <;> rw [e] at w <;> first | rfl | contradiction

theorem matter (h : Open s i) : (advance s i).here = flip (s.out i) s.here := by
  change step s.here _ _ = _
  rw [step,if_pos (live_pair h)]
  rfl

theorem independent (a₁ : a ≠ i) (a₂ : a ≠ s.partner i) (a₃ : a ≠ s.out i) :
    (advance s i).note a = s.note a := by
  apply off_site _ _ a₃
  · unfold World.pair put; split <;> assumption
  · unfold World.pair put; split <;> assumption

theorem used (h : Open s i) :
    (advance s i).note (s.out i) = blank ∧
    (advance s i).note i = (if s.out i ∈ s.here then s.note i else made (s.out i)) ∧
    (advance s i).note (s.partner i) =
      (if s.out i ∈ s.here then
        if s.note (s.partner i) = ask (!(side (s.note i))) i then s.note (s.partner i)
        else blank
       else made (s.out i)) := by
  refine ⟨newborn (live_pair h),?_⟩
  have ne : s.partner i ≠ i := fun k => h.2.2 (by rw [k])
  have e := live_pair h
  have m := asking h.1
  cases b : side (s.note i) <;> rw [b] at m <;>
    simp only [advance,World.out,World.pair,put,b,Bool.false_eq_true,if_false,if_true] at e ⊢ <;>
    simp [meet,e,changed,ne,Ne.symm ne,onLoss,inheritAt,m]

theorem pending_decreases (h : Open s i) :
    (advance s i).pending ⊆ s.pending := by
  intro a p
  obtain ⟨m,w⟩ := pending_iff.mp p
  rw [matter h] at m
  have ne : a ≠ s.out i := by
    rintro rfl
    rw [(used h).1] at w
    contradiction
  rw [other _ ne] at m
  apply pending_iff.mpr
  refine ⟨m,?_⟩
  by_cases e : a = i
  · exact e.symm ▸ (pending_iff.mp h.1).2
  by_cases f : a = s.partner i
  · subst a
    rw [(used h).2.2] at w
    split_ifs at w <;> first | assumption | contradiction
  rw [independent e f ne] at w
  exact w

theorem spent (h : Open s i) (new : s.out i ∉ s.here) :
    (advance s i).pending ⊆ s.pending.erase i := by
  intro a p
  apply mem_erase.mpr
  refine ⟨?_,pending_decreases h p⟩
  rintro rfl
  have w := (pending_iff.mp p).2
  rw [(used h).2.1,if_neg new] at w
  contradiction

def weight (s : World G) := 2 * s.pending.card + s.here.card

theorem count (h : Open s i) :
    (advance s i).here.card =
      if s.out i ∈ s.here then s.here.card - 1 else s.here.card + 1 := by
  rw [matter h,flip]
  split
  · exact card_erase_of_mem (by assumption)
  · exact card_insert_of_notMem (by assumption)

theorem descent (h : Open s i) : weight (advance s i) < weight s := by
  unfold weight
  rw [count h]
  split
  next old =>
    have a := card_le_card (pending_decreases h)
    have b := card_pos.mpr ⟨_,old⟩
    omega
  next new =>
    have a := card_le_card (spent h new)
    rw [card_erase_of_mem h.1] at a
    have b := card_pos.mpr ⟨_,h.1⟩
    omega

theorem bound {l : List G} (h : Follows s l) :
    l.length + weight (follow s l) ≤ weight s := by
  induction l generalizing s with
  | nil => simp [follow]
  | cons i l ih =>
    have a := ih h.2
    have b := descent h.1
    rw [follow,List.length_cons]
    omega

theorem finish (s : World G) :
    ∃ l, Follows s l ∧ Stopped (follow s l) := by
  by_cases e : ∃ i, Open s i
  · obtain ⟨i,h⟩ := e
    obtain ⟨l,r,t⟩ := finish (advance s i)
    exact ⟨i::l,⟨h,r⟩,t⟩
  · exact ⟨[],trivial,fun i a => e ⟨i,a⟩⟩
termination_by weight s
decreasing_by exact descent h

end Composite.Invitation
