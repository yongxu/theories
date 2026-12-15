import AnExtraWitness

/-! Both parents can pair with the child, in either order.
A second test asks if an earlier birth, still directly visible,
can suggest the same product. Only the *shape* of that older
proposal is tested. It need not still be on offer. -/
namespace Composite.Ties.Return.Interval
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]

def fromBirth (g : Call H) : Marks H :=
  {(g.1,child g),(child g,g.1),(g.2,child g),(child g,g.2)}

def earlierWay (v : Scene H) (g f : Call H) :=
  ∃ h ∈ v.parents, touches (child h) g ∧ ∃ j ∈ fromBirth h, child j = child f

instance (v : Scene H) (g f : Call H) : Decidable (earlierWay v g f) := by
  unfold earlierWay;infer_instance

def consider (prefer : Bool) (v : Scene H) (g f : Call H) :=
  child f ∉ names v ∧ (prefer = true → ¬ earlierWay v g f)

instance (i : Bool) (v : Scene H) (g f : Call H) : Decidable (consider i v g f) := by
  unfold consider;infer_instance

def proposals (i : Bool) (b : Net H) :=
  b.2.biUnion fun g =>
    (fromBirth g).filter fun f => consider i (view (asScene b) (pair f)) g f

def fromBoth (i : Bool) (v : Scene H) (f : Call H) :=
  ∃ g ∈ v.parents, f ∈ fromBirth g ∧ consider i v g f

instance (i : Bool) (v : Scene H) (f : Call H) : Decidable (fromBoth i v f) := by
  unfold fromBoth;infer_instance

def growOn (i : Bool) : Process (Net H) (Call H) where
  step b f t := f ∈ proposals i b ∧ t = change b f

variable {s : Scene H} {g f : Call H} {b : Net H} {i : Bool}

theorem parent_and_child (w : f ∈ fromBirth g) :
    ∃ k, touches k g ∧ (f = (k,child g) ∨ f = (child g,k)) := by
  simp only [fromBirth,mem_insert,mem_singleton] at w
  rcases w with rfl|rfl|rfl|rfl
  · exact ⟨g.1,.inl rfl,.inl rfl⟩
  · exact ⟨g.1,.inl rfl,.inr rfl⟩
  · exact ⟨g.2,.inr rfl,.inl rfl⟩
  · exact ⟨g.2,.inr rfl,.inr rfl⟩

theorem proposed_here :
    f ∈ proposals i b ↔ fromBoth i (view (asScene b) (pair f)) f := by
  constructor
  · intro w
    obtain ⟨g,m,u⟩ := mem_biUnion.mp w
    obtain ⟨d,h⟩ := mem_filter.mp u
    obtain ⟨k,_,v⟩ := parent_and_child d
    refine ⟨g,mem_filter.mpr ⟨m,.inr (.inr ?_)⟩,d,h⟩
    rcases v with rfl|rfl <;> simp [pair]
  · rintro ⟨g,m,d,h⟩
    exact mem_biUnion.mpr ⟨g,(mem_filter.mp m).1,mem_filter.mpr ⟨d,h⟩⟩

theorem can_try (a : Made s) (u : f ∈ proposals i (net s)) :
    enabled s.here f.1 f.2 ∧ child f ∉ one (asScene (net s)) f := by
  obtain ⟨g,m,q⟩ := mem_biUnion.mp u
  obtain ⟨p,d⟩ := mem_filter.mp q
  obtain ⟨k,t,w⟩ := parent_and_child p
  obtain ⟨⟨l,r⟩,c⟩ := a.1.1 g m
  have z := switches (a.2 g m)
  refine ⟨?_,d.1⟩
  rcases t with rfl|rfl <;> rcases w with rfl|rfl
  · exact ⟨l,c,z.2⟩
  · exact ⟨c,l,Ne.symm z.2⟩
  · exact ⟨r,c,Ne.symm z.1⟩
  · exact ⟨c,r,z.1⟩

theorem what_the_pair_does (a : Made s) (u : f ∈ proposals i (net s)) :
    change (net s) f = net (born s f) ∧
      (change (net s) f = net (act s f) ↔ child f ∉ s.here) := by
  obtain ⟨e,k⟩ := can_try a u
  have x : change (net s) f = net (born s f) := by
    rw [change,show (net s).1 = s.here from rfl,if_pos e,if_neg k];rfl
  refine ⟨x,?_,?_⟩
  · intro d p
    have v : child f ∈ (act s f).here := by
      change child f ∈ (net (act s f)).1
      rw [← d,x];exact mem_insert_self (child f) s.here
    exact (switched e).mp v p
  · exact fun q => a.same_change (fun _ v => (q v).elim)

end Composite.Ties.Return.Interval
