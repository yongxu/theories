import LastTick

/-! For exact null separation every positive scale reads
the same line rule. Both tests use only delivery protocols. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddCommGroup G]
  (f : V → Prop) (a : G →+ V)

variable {f} (r : Rule f)

theorem Rule.read {W I O T : Type*} {S : Survey W I O} {L : Lab W}
    {P : G → T → Port S} (M : Medium L P) (clock : M.clock = r.clock a)
    {X Y : ℤ × G} (light : ‖a (Y.2-X.2)‖ = (Y.1:ℝ) - X.1)
    {m : ℕ} (pos : 0 < m) :
    (M.SendsBy X Y m ↔ f (a (Y.2-X.2))) ∧
    (M.ReturnsBy X Y m ↔ f (a (Y.2-X.2))) := by
  let v := a (Y.2-X.2)
  let w := (m:ℝ) • v
  have e : ‖w‖ = m * ((Y.1:ℝ)-X.1) := by
    rw [show w = (m:ℝ) • v from rfl,norm_smul_of_nonneg (Nat.cast_nonneg _)]
    exact congrArg _ light
  have b : (r.clock a).bill (Y.2-X.2) m = charge f w := by
    change (charge f (a (m • (Y.2-X.2))):ℝ) = _
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ]
  have c : (r.clock a).bill (-(Y.2-X.2)) m = charge f w := by
    change (charge f (a (m • -(Y.2-X.2))):ℝ) = _
    rw [smul_neg,map_neg,r.symmetric]
    exact b
  have h : (charge f w:ℝ) ≤ m * ((Y.1:ℝ)-X.1) ↔ f v := by
    rw [← e,exact_tick _ _ ((m:ℤ) * (Y.1-X.1)) (by push_cast; exact e)]
    exact r.rescale v (ne_of_gt (Nat.cast_pos.mpr pos))
  rw [M.by_cost,M.by_trip,clock,b,c]
  exact ⟨h,(show (charge f w:ℝ) + charge f w ≤ m*(2*((Y.1:ℝ)-X.1)) ↔
    (charge f w:ℝ) ≤ m*((Y.1:ℝ)-X.1) by constructor <;> intro k <;> linarith).trans h⟩

end
end Relay.Deadline
