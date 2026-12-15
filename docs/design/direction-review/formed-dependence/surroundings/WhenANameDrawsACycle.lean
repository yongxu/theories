import NoFreshProductIsLost

/-! What goes wrong if an unseen old value is inserted under the
same name? At a genuine contact the insertion draws a cycle back
to the product precisely when it was upstream of a participant.
The original withdrawal would preserve the partial order. -/
namespace Composite.Ties.Return.Interval
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {g : Call H} {x y : H}

theorem old_or_new (p : Feeds (born s g) x y) :
    Feeds s x y ∨ (touches x g ∧ child g = y) := by
  obtain ⟨a,v,b,c⟩ := p
  rcases Finset.mem_insert.mp v with t|t
  · subst a;exact .inr ⟨b,c⟩
  · exact .inl ⟨a,t,b,c⟩

theorem keep_path (g : Call H) (t : Leads s x y) : Leads (born s g) x y := by
  have k {i j : H} : Feeds s i j → Feeds (born s g) i j :=
    fun ⟨e,p,q,r⟩ => ⟨e,Finset.mem_insert_of_mem p,q,r⟩
  induction t with
  | single h => exact .single (k h)
  | tail _ h ih => exact .tail ih (k h)

theorem cycle_iff (a : Ranked s) (z : g.1*g.2 ≠ g.2*g.1) :
    Leads (born s g) (child g) (child g) ↔
      Leads s (child g) g.1 ∨ Leads s (child g) g.2 := by
  constructor
  · intro c
    by_contra n
    have all {y : H} (q : Leads (born s g) (child g) y) : Leads s (child g) y := by
      induction q with
      | single d =>
        rcases old_or_new d with e|⟨b,_⟩
        · exact .single e
        · exact (misses_actors z b).elim
      | tail _ d ih =>
        rcases old_or_new d with e|⟨b,_⟩
        · exact .tail ih e
        · rcases b with rfl|rfl
          · exact (n (.inl ih)).elim
          · exact (n (.inr ih)).elim
    exact a.no_cycle _ (all c)
  · rintro (w|w)
    · exact .tail (keep_path g w)
        ⟨g,Finset.mem_insert_self g s.parents,.inl rfl,rfl⟩
    · exact .tail (keep_path g w)
        ⟨g,Finset.mem_insert_self g s.parents,.inr rfl,rfl⟩

theorem proposal_cycle (a : Made s) (b : Ranked s) {i : Bool}
    (k : g ∈ proposals i (net s)) :
    Leads (asScene (change (net s) g)) (child g) (child g) ↔
      Leads s (child g) g.1 ∨ Leads s (child g) g.2 := by
  rw [(what_the_pair_does a k).1]
  exact cycle_iff b (can_try a k).1.2.2

end Composite.Ties.Return.Interval
