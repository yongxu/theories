import WhenNothingStarts

/-! Two requests can share a partner. The same two successful births
commute on matter but compete for the partner's last memory. -/
namespace Composite.Invitation
open Mark Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : World H} {i j k x y : H}

/-- Record the effect in the order convenient for the requester. -/
def addOne (s : World H) (i j x : H) : World H :=
  ⟨insert x s.here,fun a =>
    if a = i ∨ a = j then made x else if a = x then blank else s.note a⟩

def CanAdd (s : World H) (i j x : H) :=
  Open s i ∧ s.partner i = j ∧ s.out i = x ∧ x ∉ s.here

instance (s : World H) (i j x : H) : Decidable (CanAdd s i j x) := by
  unfold CanAdd; infer_instance

theorem adds (h : CanAdd s i j x) : advance s i = addOne s i j x := by
  obtain ⟨a,rfl,rfl,f⟩ := h
  obtain ⟨p,l,r⟩ := used a
  rw [if_neg f] at l r
  have e : (advance s i).here = insert (s.out i) s.here := by
    rw [matter a,flip,if_neg f]
  refine congrArg₂ World.mk e ?_
  change (advance s i).note = (addOne s i (s.partner i) (s.out i)).note
  funext b
  unfold addOne
  dsimp only
  split
  next m =>
    rcases m with rfl|rfl
    · exact l
    · exact r
  next m =>
    split
    next u => rw [u,p]
    next u => exact independent (fun z => m (.inl z)) (fun z => m (.inr z)) u

theorem may_follow (a : CanAdd s i j x) (b : CanAdd s k j y) (n : i ≠ k) (f : x ≠ y) :
    CanAdd (addOne s i j x) k j y := by
  have p : k ∈ s.here := (pending_iff.mp b.1.1).1
  have t : k ≠ x := fun h => a.2.2.2 (h ▸ p)
  have r : k ≠ j := by
    have u := b.1.2.2
    rw [b.2.1] at u
    exact fun h => u (by rw [h])
  have m : (addOne s i j x).note k = s.note k := by
    simp [addOne,n.symm,r,t]
  have q : (addOne s i j x).partner k = s.partner k := by simp [World.partner,m]
  have z : (addOne s i j x).out k = s.out k := by simp [World.out,World.pair,q,m]
  refine ⟨⟨pending_iff.mpr ⟨mem_insert_of_mem p,by rw [m]; exact (pending_iff.mp b.1.1).2⟩,?_⟩,
    q.trans b.2.1,z.trans b.2.2.1,?_⟩
  · rw [q]
    exact ⟨mem_insert_of_mem b.1.2.1,b.1.2.2⟩
  · exact fun h => (mem_insert.mp h).elim f.symm b.2.2.2

theorem take_both (a : CanAdd s i j x) (b : CanAdd s k j y) (n : i ≠ k) (f : x ≠ y) :
    Follows s [i,k] ∧ follow s [i,k] = addOne (addOne s i j x) k j y := by
  have c := may_follow a b n f
  simp only [Follows,follow,adds a,adds c]
  exact ⟨⟨a.1,c.1,trivial⟩,trivial⟩

theorem last_writer (a : CanAdd s i j x) (b : CanAdd s k j y) (n : i ≠ k) (f : x ≠ y) :
    Follows s [i,k] ∧ Follows s [k,i] ∧
    (follow s [i,k]).here = (follow s [k,i]).here ∧
    (follow s [i,k]).note j = made y ∧ (follow s [k,i]).note j = made x ∧
    (follow s [i,k]).note j ≠ (follow s [k,i]).note j := by
  obtain ⟨p,r⟩ := take_both a b n f
  obtain ⟨q,t⟩ := take_both b a n.symm f.symm
  rw [r,t]
  refine ⟨p,q,insert_comm ..,?_⟩
  simp [addOne,f.symm]

end Composite.Invitation
