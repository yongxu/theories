import Programs
import Catalog

/-! One common experiment covers both all short instructions and
the exact arrival times at any prescribed finite set of displacements. -/
namespace Relay.TrackPlan
noncomputable section
variable {G : Type*} [AddCommGroup G]
  {D H : TrackPlan G} {m : ℕ}

theorem Indistinguishable.exact (same : D.Indistinguishable H m)
    (a : Function.Surjective D.jump) (b : Function.Surjective H.jump)
    (x : G) (p : (D.medium a).clock.ticks x ≤ m) (q : (H.medium b).clock.ticks x ≤ m) :
    (D.medium a).clock.ticks x = (H.medium b).clock.ticks x := by
  have iff (n : ℕ) (le : n ≤ m) :
      (D.medium a).clock.ticks x ≤ n ↔ (H.medium b).clock.ticks x ≤ n :=
    (duration_le _).trans ((same.table 0 x le).trans (duration_le _).symm)
  exact le_antisymm ((iff _ q).mpr le_rfl) ((iff _ p).mp le_rfl)

namespace Catalog
variable (C : Catalog G)

theorem same (p q : ℕ → ℕ) (F : Finset G) (N : ℕ) :
    ∃ m ≥ N, (C.lay (shared p q m)).Indistinguishable (C.lay (shared q p m)) m ∧
      ∀ x ∈ F, ((C.lay (shared p q m)).medium C.all).clock.ticks x =
        ((C.lay (shared q p m)).medium C.all).clock.ticks x := by
  obtain ⟨m,l,h⟩ := C.horizon p q F N
  have matchUp : (C.lay (shared p q m)).Match (C.lay (shared q p m)) m :=
    C.shared_match p q m
  refine ⟨m,l,matchUp.transcript,fun x a => ?_⟩
  obtain ⟨k,_,rfl,u,v⟩ := h x a
  exact matchUp.transcript.exact C.all C.all _
    (((C.lay _).upper C.all k).trans u) (((C.lay _).upper C.all k).trans v)

end Catalog
end
end Relay.TrackPlan
