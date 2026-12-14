import OneCone
import DelayClock

/-! No subsequence restriction. Tile a sufficiently good finite send
and absorb the final incomplete block and both encoding changes. -/
namespace Relay
noncomputable section
open Filter Topology
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : Travel G) (a : G →+ V) {v : V} {t : ℝ}

theorem Travel.every_scale (sync : D.gauge.Reciprocal)
    (full : Submodule.span ℝ (Set.range a) = ⊤)
    (size : ∀ x, ‖a x‖ = D.gauge.radar.time x)
    (ok : ‖v‖ ≤ t) (c : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ x, ‖a x - (n:ℝ) • v‖ < n*ε ∧
      (D.ticks x:ℝ) + c - D.gauge.drift x ≤ n*(t+ε) := by
  obtain ⟨m,x,mp,near,b⟩ := (D.region sync a full size t v).mpr ok 0 (ε/2) (half_pos pos)
  specialize b 0
  rw [D.gauge.reciprocal_iff.mp sync,add_sub_cancel_left] at b
  obtain ⟨N,large⟩ := exists_nat_gt (max ((m:ℝ)*‖v‖) c / (ε/2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have room := max_lt_iff.mp ((div_lt_iff₀ (half_pos pos)).mp
    (large.trans_le (Nat.cast_le.mpr hn)))
  let k := n / m
  let r := n % m
  have qr : (k:ℝ)*m+r = (n:ℝ) := by
    exact_mod_cast (show k*m+r = n from by rw [mul_comm,add_comm]; exact Nat.mod_add_div n m)
  have small : (r:ℝ) < m := Nat.cast_lt.mpr (Nat.mod_lt _ mp)
  have le : (k:ℝ)*m ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have kp : (0:ℝ) ≤ k := Nat.cast_nonneg _
  refine ⟨k • x,?_,?_⟩
  · have id : a (k • x) - (n:ℝ) • v =
        (k:ℝ) • (a x - (m:ℝ) • v) - (r:ℝ) • v := by
      rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← qr,add_smul,mul_smul,smul_sub,sub_add_eq_sub_sub]
    rw [id]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul_of_nonneg kp,norm_smul_of_nonneg (Nat.cast_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left near.le kp,
      mul_le_mul_of_nonneg_right le pos.le,
      mul_le_mul_of_nonneg_right small.le (norm_nonneg v)]
  · have shift : D.gauge.drift (k • x) = k*D.gauge.drift x := by
      change D.gauge.offset sync (k • x) = _
      rw [map_nsmul,nsmul_eq_mul]
      rfl
    have cost := (Nat.cast_le (α := ℝ)).mpr (D.copies_le x k)
    rw [Nat.cast_mul] at cost
    rw [shift]
    linarith [mul_le_mul_of_nonneg_left b kp,
      mul_le_mul_of_nonneg_right le (add_nonneg ((norm_nonneg _).trans ok) (half_pos pos).le)]

namespace Medium
variable {W I O T : Type*} {S : Survey W I O} {L : Lab W} {P : G → T → Port S}
  (M : Medium L P)

def EventuallyCovers (a : G →+ V) (t : ℝ) (v : V) := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∃ x, ‖a x - (n:ℝ) • v‖ < n*ε ∧
    ∀ y i j, ∃ k, Delivers L k (P y i) (P (y+x) j) ∧
      (k:ℝ) - (M.clock.gauge.drift (y+x) - M.clock.gauge.drift y) ≤ n*(t+ε)

theorem eventual (c : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (Set.range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (s : ℝ) (w : V) :
    M.EventuallyCovers a s w ↔ ‖w‖ ≤ s := by
  constructor
  · intro h
    apply (M.clock.region sync a full size _ _).mp
    apply (M.common_region c a _ _).mp
    intro N ε p
    obtain ⟨n,⟨x,q⟩,b⟩ := ((h ε p).and (eventually_gt_atTop N)).exists
    exact ⟨n,x,b,q⟩
  · intro h ε p
    obtain ⟨r,comp⟩ := c
    filter_upwards [M.clock.every_scale a sync full size h r p] with n b
    obtain ⟨x,near,spare⟩ := b
    refine ⟨x,near,fun y i j => ?_⟩
    have u := M.translate (fastest (M.reach x)) y
    rw [add_zero] at u
    refine ⟨M.clock.ticks x+r,comp _ _ _ _ _ _ _ u,?_⟩
    rw [Nat.cast_add,M.clock.gauge.reciprocal_iff.mp sync,add_sub_cancel_left]
    exact spare

end Medium
end
end Relay
