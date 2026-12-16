import OneTick

/-! Count deliveries that arrive exactly at the last tick. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

def SendsBy (X Y : ℤ × G) (m : ℕ) :=
  ∃ k : ℕ, Delivers L k (P (m • X.2) M.ref) (P (m • Y.2) M.ref) ∧
    (k:ℝ) ≤ m * ((Y.1:ℝ)-X.1)

def ReturnsBy (X Y : ℤ × G) (m : ℕ) :=
  ∃ k l : ℕ, Delivers L k (P (m • X.2) M.ref) (P (m • Y.2) M.ref) ∧
    Delivers L l (P (m • Y.2) M.ref) (P (m • X.2) M.ref) ∧
      (k:ℝ) + l ≤ m * (2 * ((Y.1:ℝ)-X.1))

theorem by_cost (X Y : ℤ × G) (m : ℕ) :
    M.SendsBy X Y m ↔ M.clock.bill (Y.2-X.2) m ≤ m * ((Y.1:ℝ)-X.1) := by
  unfold SendsBy Travel.bill
  rw [smul_sub]
  simp only [M.sends]
  exact ⟨fun ⟨_,a,b⟩ => (Nat.cast_le.mpr a).trans b,fun h => ⟨_,le_rfl,h⟩⟩

theorem by_trip (X Y : ℤ × G) (m : ℕ) :
    M.ReturnsBy X Y m ↔ M.clock.bill (Y.2-X.2) m + M.clock.bill (-(Y.2-X.2)) m ≤
      m * (2 * ((Y.1:ℝ)-X.1)) := by
  unfold ReturnsBy Travel.bill
  rw [neg_sub,smul_sub,smul_sub]
  simp only [M.sends]
  exact ⟨fun ⟨_,_,a,b,c⟩ => (add_le_add (Nat.cast_le.mpr a) (Nat.cast_le.mpr b)).trans c,
    fun h => ⟨_,_,le_rfl,le_rfl,h⟩⟩

end
end Relay.Medium

namespace Relay.Deadline
noncomputable section
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup G]
  (f : V → Prop) (a : G →+ V)

omit [InnerProductSpace ℝ V] in
theorem exact_tick (x : V) (d : ℤ) (e : ‖x‖ = d) :
    (charge f x : ℝ) ≤ ‖x‖ ↔ f x := by
  have k : 0 ≤ d := by exact_mod_cast ((norm_nonneg x).trans_eq e)
  have u : ‖x‖ = (d.toNat:ℝ) := e.trans (by exact_mod_cast (Int.toNat_of_nonneg k).symm)
  rw [u,Nat.cast_le,charge_le,u]
  simp

variable {f} (r : Rule f)
include r

theorem Rule.rescale (v : V) {t : ℝ} (h : t ≠ 0) : f (t • v) ↔ f v := by
  refine ⟨fun e => ?_,fun e => r.scale v e t⟩
  simpa only [inv_smul_smul₀ h] using r.scale _ e t⁻¹

theorem Rule.minus (v : V) : f (-v) ↔ f v := by
  simpa using r.rescale v (by norm_num : (-1:ℝ) ≠ 0)

theorem Rule.symmetric (v : V) : charge f (-v) = charge f v := by
  by_cases t : f v
  · simp only [charge,if_pos ((r.minus v).mpr t),if_pos t,norm_neg]
  simp only [charge,if_neg ((r.minus v).not.mpr t),if_neg t,norm_neg]

end
end Relay.Deadline
