import Timetables

/-! For a proposed lower clock, every reliable transmission from
one encoding to another pays for the displacement after adding a
fixed correction for each encoding. No finiteness assumption. -/
namespace Relay.Medium
noncomputable section
open Set
variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} (M : Medium L P) (φ : G →+ ℝ)

def returns (i : T) := {r : ℝ | ∃ x k, Delivers L k (P 0 i) (P x M.ref) ∧ r = φ x - k}

def credit (i : T) := sSup (M.returns φ i)

theorem available (i : T) : (M.returns φ i).Nonempty := by
  obtain ⟨k,h⟩ := M.change i M.ref
  exact ⟨_,0,k,h,rfl⟩

theorem affordable (clock : ∀ x, φ x ≤ M.clock.rate x) (i : T) :
    BddAbove (M.returns φ i) := by
  obtain ⟨c,a⟩ := M.change M.ref i
  refine ⟨c,?_⟩
  rintro _ ⟨x,k,p,rfl⟩
  have h := (M.clock.lower_iff φ (fun n y => by rw [map_nsmul,nsmul_eq_mul])).mp clock x
  have t := h.trans (Nat.cast_le.mpr ((duration_le _).mpr (a.serial p)))
  rw [Nat.cast_add] at t
  linarith

theorem balance (clock : ∀ x, φ x ≤ M.clock.rate x)
    {i j : T} {x : G} {k : ℕ} (edge : Delivers L k (P 0 i) (P x j)) :
    φ x + M.credit φ j - M.credit φ i ≤ k := by
  rw [sub_le_iff_le_add,add_comm (φ x),← le_sub_iff_add_le]
  apply csSup_le (M.available φ j)
  rintro _ ⟨y,n,t,rfl⟩
  have r := M.translate t x
  rw [add_zero] at r
  have b := le_csSup (M.affordable φ clock i)
    (show φ (x+y) - (↑(k+n:ℕ) : ℝ) ∈ M.returns φ i from ⟨_,_,edge.serial r,rfl⟩)
  rw [map_add,Nat.cast_add] at b
  unfold credit
  linarith

end
end Relay.Medium
