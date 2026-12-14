import Conservation

open Finset Intrinsic
namespace Alternatives.Family
variable {α : Type*} [DecidableEq α] (F : Family α) {s t : F.State}

/-- Every comparison changes at most one entry of any target's deficit. -/
theorem bound {n : Nat} (p : Walk F.system s t n) :
    (t.val \ s.val).card ≤ n := by
  induction p with
  | stop => simp
  | @next s u t n h _ ih =>
    obtain ⟨k,a,b,_,_,g,f,_⟩ := (F.edge _ _).mp h
    refine (card_le_card (t := insert b (t.val \ u.val)) ?_).trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ ih))
    intro e he
    rw [g,mem_sdiff,mem_insert] at he
    rw [f,mem_insert,mem_sdiff,mem_insert]
    grind

private theorem fit (st : F.Stable) (h : F.Same s t) :
    ∃ u : F.State, Walk F.system s u (t.val \ s.val).card ∧ t.val ⊆ u.val :=
  F.fill st t s (fun e et free => ((h e).mp free).1 et)

/-- The entire connected component can be recovered without taking a walk. -/
theorem geodesic (st : F.Stable) (h : F.Same s t) :
    Walk F.system s t (t.val \ s.val).card := by
  obtain ⟨u,p,tu⟩ := F.fit st h
  obtain ⟨v,q,sv⟩ := F.fit (s := t) (t := s) st (fun e => (h e).symm)
  have le : u.val.card ≤ t.val.card := by
    rw [← (F.walk_laws st p).2,(F.walk_laws st q).2]
    exact card_le_card sv
  have eq : t = u := Subtype.ext (eq_of_subset_of_card_le tu le)
  rwa [← eq] at p

theorem components (st : F.Stable) :
    (∃ n, Walk F.system s t n) ↔ F.Same s t :=
  ⟨fun ⟨_,p⟩ => (F.walk_laws st p).1, fun h => ⟨_,F.geodesic st h⟩⟩

/-- Every other conserved readout is constant on precisely these fibers
or on a coarser partition. -/
theorem universal (st : F.Stable) {β : Type*} (f : F.State → β) :
    (∀ x y, F.system.Neighbor x y → f x = f y) ↔
    (∀ x y, F.Same x y → f x = f y) := by
  refine ⟨?_, fun p x y h => p x y (st h)⟩
  intro p x y h
  have path := F.geodesic st h
  generalize (y.val \ x.val).card = n at path
  clear h
  induction path with
  | stop => rfl
  | next e _ ih => exact (p _ _ e).trans ih

end Alternatives.Family
