import InfiniteTies

/-! Control experiment on precisely the same stations and stable clock.
Rounding every direction up gives the ordinary closed light cone. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

def plain := Travel.roundUp (grid 3)

theorem plain_separated : plain.Separated :=
  Travel.distinct _ (distinct_grid 3)

def standard := plain.realize plain_separated

theorem same_rate (x : Grid 3) : standard.clock.rate x = system.clock.rate x := by
  unfold standard
  rw [Travel.clock_eq,(budget x).1]
  exact Travel.round_rate _ x

theorem ceil_int {x : ℝ} (u : 0 ≤ x) {d : ℤ} :
    (⌈x⌉₊:ℝ) ≤ d ↔ x ≤ d := by
  refine ⟨fun h => (Nat.le_ceil x).trans h,fun h => ?_⟩
  have a : 0 ≤ d := by exact_mod_cast u.trans h
  have z : (d:ℝ) = d.toNat := by exact_mod_cast (Int.toNat_of_nonneg a).symm
  rw [z,Nat.cast_le,Nat.ceil_le]
  exact h.trans_eq z

theorem plain_at (X Y : ℤ × Grid 3) {m : ℕ} (p : 0 < m) :
    (standard.SendsBy X Y m ↔ Flat (register (grid 3) 0 X) (register (grid 3) 0 Y)) ∧
    (standard.ReturnsBy X Y m ↔ standard.SendsBy X Y m) := by
  let x := grid 3 (m • (Y.2-X.2))
  have b : standard.clock.bill (Y.2-X.2) m = ⌈‖x‖⌉₊ := by
    unfold standard
    rw [Travel.clock_eq]
    rfl
  have c : standard.clock.bill (-(Y.2-X.2)) m = ⌈‖x‖⌉₊ := by
    unfold standard
    rw [Travel.clock_eq]
    change (⌈‖grid 3 (m • -(Y.2-X.2))‖⌉₊:ℝ) = _
    rw [smul_neg,map_neg,norm_neg]
  rw [standard.by_trip,standard.by_cost,b,c]
  refine ⟨?_,by constructor <;> intro h <;> linarith⟩
  rw [show (m:ℝ)*((Y.1:ℝ)-X.1) = (↑((m:ℤ)*(Y.1-X.1)) : ℝ) by simp,
    ceil_int (norm_nonneg x)]
  dsimp only [x]
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  rw [mul_le_mul_iff_right₀ (Nat.cast_pos.mpr p)]
  simp only [Flat,Radar.Future,register,Prod.snd_sub,Prod.fst_sub,map_sub,Pi.zero_apply,sub_zero]

end
end Relay.Deadline
