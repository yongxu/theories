import Circuit

/-! Two experiments can agree on all sends up to a prescribed
horizon and have different long-distance rates. Preserve finiteness
of every forward ball by also charging a sublinear buffer cost. -/
namespace Relay.Travel
noncomputable section
open Filter Topology
variable {G : Type*} [AddCommGroup G] (D E : Travel G)

theorem copies_le (x : G) (n : ℕ) : D.ticks (n • x) ≤ n * D.ticks x := by
  induction n with
  | zero => simp [D.idle]
  | succ n h =>
    rw [succ_nsmul,add_mul,one_mul]
    exact (D.join _ _).trans (Nat.add_le_add_right h _)

theorem square_room (n : ℕ) : n ≤ n^2 := by nlinarith

def root (n : ℕ) := Nat.find (show ∃ k : ℕ, n ≤ k^2 from ⟨_,square_room n⟩)

theorem root_le {n k : ℕ} : root n ≤ k ↔ n ≤ k^2 := by
  have a : ∃ k : ℕ, n ≤ k^2 := ⟨_,square_room n⟩
  exact ⟨fun h => (Nat.find_spec a).trans (Nat.pow_le_pow_left h _),Nat.find_min' a⟩

def slow : Travel G where
  ticks x := root (D.ticks x)
  idle := Nat.eq_zero_of_le_zero (root_le.mpr (by simp [D.idle]))
  join x y := by
    rw [root_le]
    have a : D.ticks x ≤ (root (D.ticks x))^2 := root_le.mp le_rfl
    have b : D.ticks y ≤ (root (D.ticks y))^2 := root_le.mp le_rfl
    exact (D.join x y).trans (by nlinarith [Nat.zero_le (root (D.ticks x) * root (D.ticks y))])

theorem slow_zero (x : G) : D.slow.rate x = 0 := by
  refine le_antisymm ?_ (D.slow.no_negative x)
  by_contra! pos
  obtain ⟨k,h⟩ := exists_nat_gt ((D.ticks x:ℝ)/D.slow.rate x)
  have le := (div_lt_iff₀ pos).mp h
  have kp : (0:ℝ) < k := (div_nonneg (Nat.cast_nonneg _) pos.le).trans_lt h
  have u : D.slow.ticks ((k^2:ℕ) • x) ≤ k*D.ticks x := by
    apply root_le.mpr
    rw [mul_pow]
    exact (D.copies_le x _).trans (Nat.mul_le_mul_left _ (square_room _))
  have neg := (D.slow.no_larger x (n := k^2) (pow_pos (Nat.cast_pos.mp kp) 2)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (Nat.cast_nonneg _))
  rw [Nat.cast_mul,Nat.cast_pow] at neg
  have b := (le_div_iff₀ (pow_pos kp 2)).mp neg
  linarith [mul_lt_mul_of_pos_left le kp]

def both : Travel G where
  ticks x := max (D.ticks x) (E.ticks x)
  idle := by simp [D.idle,E.idle]
  join x y := by have a := D.join x y; have b := E.join x y; omega

theorem both_rate (x : G) : (D.both E).rate x = max (D.rate x) (E.rate x) := by
  apply tendsto_nhds_unique ((D.both E).limit x)
  have h := (D.limit x).max (E.limit x)
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  simp only [bill,both,Nat.cast_max]
  exact max_div_div_right (Nat.cast_nonneg _) _ _

def hide (B : ℕ) := D.both ((E.cap (B+1)).both E.slow)

theorem hidden_rate (B : ℕ) (x : G) : (D.hide E B).rate x = D.rate x := by
  rw [hide,both_rate,both_rate,cap_zero,slow_zero,max_self,max_eq_left (D.no_negative x)]

theorem hidden_low (B : ℕ) (x : G) {n : ℕ} (le : n ≤ B) :
    (D.hide E B).ticks x ≤ n ↔ D.ticks x ≤ n ∧ E.ticks x ≤ n := by
  simp only [hide,both,cap,slow,max_le_iff,root_le]
  have := square_room n
  omega

theorem same_below (B : ℕ) (x : G) {n : ℕ} (le : n ≤ B) :
    (D.hide E B).ticks x ≤ n ↔ (E.hide D B).ticks x ≤ n := by
  rw [hidden_low _ _ _ _ le,hidden_low _ _ _ _ le,and_comm]

theorem same_edge (B : ℕ) (i j : G × ℕ) (p : i.2 < B) :
    (D.hide E B).Edge i j ↔ (E.hide D B).Edge i j := by
  by_cases h : j.2 ≤ i.2 + 1
  · rw [Edge,Edge,← Nat.le_sub_iff_add_le h,← Nat.le_sub_iff_add_le h]
    exact D.same_below E B _ (by omega)
  · unfold Edge; omega

theorem hidden_sep (B : ℕ) (h : D.Separated) : (D.hide E B).Separated := by
  intro x k
  exact h x (Nat.eq_zero_of_le_zero (((D.hidden_low E B x (Nat.zero_le _)).mp k.le).1))

def LocallyFinite := ∀ n, {x | D.ticks x ≤ n}.Finite

theorem hidden_finite (B : ℕ) (h : E.LocallyFinite) : (D.hide E B).LocallyFinite := by
  intro n
  apply (h (n^2)).subset
  intro x le
  simp only [Set.mem_setOf_eq,hide,both,slow,max_le_iff] at le
  exact root_le.mp le.2.2

theorem finite_fan (h : D.LocallyFinite) (i : G × ℕ) : {j | D.Edge i j}.Finite := by
  have f := (h (i.2+1)).prod (Set.finite_Iic (i.2+1))
  apply (f.image (fun k => (k.1+i.1,k.2))).subset
  rintro ⟨x,n⟩ k
  change D.ticks (x-i.1) + n ≤ i.2 + 1 at k
  exact ⟨(x-i.1,n),⟨(Nat.le_add_right _ _).trans k,(Nat.le_add_left _ _).trans k⟩,
    by simp⟩

end
end Relay.Travel
