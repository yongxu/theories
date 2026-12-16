import EveryRepeat
import FixedTrack

/-! A finite list of bills suffices to copy all cells at all the
specified scales, including both legs of every return trip. -/
namespace Relay.TrackPlan
noncomputable section
open Filter Lattice Set Radar Radar.CausalCuts

abbrev Stamp := ℤ × Sites

def bills (K : Set Stamp) (N : ℕ) : Set Sites :=
  (fun t : ℕ × Stamp × Stamp => t.1 • (t.2.2.2-t.2.1.2)) '' (Iic N ×ˢ (K ×ˢ K))

theorem bills_finite {K : Set Stamp} (t : K.Finite) (N : ℕ) :
    (bills K N).Finite :=
  ((Set.finite_Iic N).prod (t.prod t)).image _

variable {D H : TrackPlan Sites} {F : Finset Sites} {N m : ℕ}
  (d : Function.Surjective D.jump) (h : Function.Surjective H.jump)
  {K : Set Stamp}

theorem SameData.read (a : D.SameData H F N) (sub : bills K N ⊆ F)
    (le : m ≤ N) {X Y : Stamp} (x : X ∈ K) (y : Y ∈ K) :
    ((D.medium d).SendsBefore X Y m ↔ (H.medium h).SendsBefore X Y m) ∧
    ((D.medium d).ReturnsBefore X Y m ↔ (H.medium h).ReturnsBefore X Y m) := by
  obtain ⟨_,_,r,_⟩ := a
  have eq {U V : Stamp} (u : U ∈ K) (v : V ∈ K) :
      (D.medium d).clock.bill (V.2-U.2) m = (H.medium h).clock.bill (V.2-U.2) m := by
    unfold Travel.bill
    exact congrArg Nat.cast (r _ (sub ⟨(m,U,V),⟨le,u,v⟩,rfl⟩))
  rw [(D.medium d).send_bill,(H.medium h).send_bill,(D.medium d).return_bill,
    (H.medium h).return_bill,neg_sub,eq x y,eq y x]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem SameData.tables {J : Type*} {p : J → Stamp} {y z : Set J → Stamp}
    (a : D.SameData H F N)
    (sub : bills (range p ∪ range y ∪ range z) N ⊆ F)
    (le : m ≤ N) (ok : (H.medium h).BothTables p y z m) :
    (D.medium d).BothTables p y z m := by
  have k A i := a.read d h sub le (X := p i) (Y := y A)
    (Or.inl (Or.inl ⟨i,rfl⟩)) (Or.inl (Or.inr ⟨A,rfl⟩))
  have q A i := a.read d h sub le (X := z A) (Y := p i)
    (Or.inr ⟨A,rfl⟩) (Or.inl (Or.inl ⟨i,rfl⟩))
  exact ⟨fun A i => ⟨(k A i).1.trans (ok.1 A i).1,(q A i).1.trans (ok.1 A i).2⟩,
    fun A i => ⟨(k A i).2.trans (ok.2 A i).1,(q A i).2.trans (ok.2 A i).2⟩⟩

end
end Relay.TrackPlan
