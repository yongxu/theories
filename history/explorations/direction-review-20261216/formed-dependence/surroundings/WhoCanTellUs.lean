import AReportAtTheNextMeeting

/-! Across a single unseen step, this third party necessarily
knows about any return. X can find it among its own previous
withdrawals. Neither result uses a list of benefactors. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval
variable {n : Nat} {l : Script G}

theorem if_T_returns (v : Unnoticed ask n separated l) (b : l.length ≤ 1)
    (z : T ∈ (sceneAfter separated l).here) :
    other ∈ (sceneAfter separated l).parents := by
  have y : T ∉ separated.here := by decide
  match l with
  | [] => exact (y z).elim
  | [g] =>
    obtain ⟨u,c⟩ := newly_seen (g := g) y z
    have w : child g ∉ separated.here := c.symm ▸ y
    have a := (unseen_fresh separated_made at_the_break.2.2.2.2.1 u w).mp v.1
    have x : g.1 ∈ outside separated ask n := mem_sdiff.mpr ⟨u.1,fun h => a (.inl h)⟩
    have r : g.2 ∈ outside separated ask n := mem_sdiff.mpr ⟨u.2.1,fun h => a (.inr h)⟩
    rw [outside_after,mem_insert,mem_singleton] at x r
    have m : other = g := by
      obtain ⟨i,j⟩ := g
      change i = U ∨ i = L at x
      change j = U ∨ j = L at r
      rcases x with rfl|rfl <;> rcases r with rfl|rfl
      · exact (u.2.2 rfl).elim
      · rfl
      · exact ((show child (L,U) ≠ T by decide) c).elim
      · exact (u.2.2 rfl).elim
    rw [sceneAfter,sceneAfter,act,if_pos u,if_neg w,m]
    exact mem_insert_self g separated.parents
  | _::_::_ => simp at b

theorem ask_U (v : Unnoticed ask n separated l) (b : l.length ≤ 1)
    (k : extra ∈ (view (sceneAfter separated l) {X}).cuts) :
    let s := sceneAfter separated l
    let p := peerBit (change (net s) extra) U ask
    (p = true ↔ T ∈ s.here) ∧
    twoActions s extra ask = net (if p then act s extra else act (act s extra) ask) ∧
    A ∈ (twoActions s extra ask).1 ∧ T ∈ (twoActions s extra ask).1 := by
  let s := sceneAfter separated l
  have m : Made s := separated_made.path l
  have e : enabled s.here extra.1 extra.2 := (may_reconnect v k).1
  have y : child extra ∉ s.here := own_witness_still_missing v
  have d : child ask = T := by decide
  have q : T ∈ (act s extra).here ↔ T ∈ s.here := by
    rw [grow_here e y,mem_insert,or_iff_right (show T ≠ child extra by decide)]
  have r : child ask ∈ (act s extra).here →
      child ask ∈ near (asScene (net (act s extra))) {U} := by
    rw [d,q]
    intro u
    have z : other ∈ (act s extra).parents := by
      rw [act,if_pos e,if_neg y];exact mem_insert_of_mem (if_T_returns v b u)
    refine mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_biUnion.mpr ⟨other,?_,by decide⟩))))
    exact mem_filter.mpr ⟨z,.inl (mem_singleton_self U)⟩
  have o := after_one_contact (g := extra) (f := ask) m k (by decide) y
    (v.available separated_made at_the_break.2.2.2.2.1) (by decide) r
  dsimp only at o ⊢
  rw [d,q] at o
  exact o

theorem available_choice :
    (view met {X}).cuts = {extra} ∧ (view turned {X}).cuts = {extra} ∧
    twoActions met extra ask = net (act met extra) ∧
    twoActions turned extra ask = net (act (act turned extra) ask) ∧
    (A ∈ (twoActions met extra ask).1 ∧ T ∈ (twoActions met extra ask).1) ∧
    (A ∈ (twoActions turned extra ask).1 ∧ T ∈ (twoActions turned extra ask).1) := by
  have x : (view met {X}).cuts = {extra} := by decide
  have y : (view turned {X}).cuts = {extra} := by decide
  have m : sceneAfter separated [other] = met := actual_break.2.1.2.2
  have w : sceneAfter separated [aside] = turned := actual_break.2.2.2.2
  obtain ⟨_,_,u,v⟩ := fills_now 0
  have a := ask_U u (by decide) (by rw [m,x];exact mem_singleton_self _)
  have b := ask_U v (by decide) (by rw [w,y];exact mem_singleton_self _)
  dsimp only at a b
  rw [m] at a
  rw [w] at b
  rw [if_pos (a.1.mpr effects.1)] at a
  rw [if_neg (mt b.1.mp effects.2.1)] at b
  exact ⟨x,y,a.2.1,b.2.1,a.2.2,b.2.2⟩

end Composite.Ties.Return.Gap
