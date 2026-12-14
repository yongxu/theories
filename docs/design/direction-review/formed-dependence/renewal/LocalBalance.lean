import HandoffLimit

/-! Norm accounting for a unit payment. Neither the gain nor the
existence of the next contact is a condition on the outgoing pair. -/
namespace Division.Return
variable {I K : Type} [Fintype K]

abbrev Row (K : Type) := K → ℤ
def size (x : Row K) := -gain x x
def shift (x : Row K) (c : ℤ) (y : Row K) : Row K := fun k => x k + c * y k
def scale (c : ℤ) (y : Row K) : Row K := fun k => c * y k
def total (x y : Row K) := shift x 1 y

theorem shift_gain (x y z : Row K) (c : ℤ) :
    gain (shift x c y) z = gain x z + c * gain y z := add_gain y x z c

theorem scale_gain (y z : Row K) (c : ℤ) :
    gain (scale c y) z = c * gain y z := by
  simp only [scale,gain,mul_assoc,← Finset.mul_sum,mul_neg]

theorem positive {x y : Row K} (nz : gain x y ≠ 0) : 0 < size y := by
  have sum : size y = ∑ k, y k * y k := by simp [size,gain]
  rw [sum]
  obtain ⟨k,h⟩ := witness nz
  have ne := right_ne_zero_of_mul h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k,Finset.mem_univ _,mul_self_pos.mpr ne⟩

theorem weight (x y : Row K) :
    size (total x y) = size x + size y - 2 * gain x y := by
  unfold size total
  rw [shift_gain,swap x (shift _ _ _),swap y (shift _ _ _),
    shift_gain,shift_gain,swap y x]
  ring

variable {x y : Row K}

/-- For arbitrary outputs of the same sum, the change in squared norm
is exactly twice the change in coupling. -/
theorem defect (u v : Row K) (same : total x y = total u v) :
    size u + size v - (size x + size y) = 2 * (gain u v - gain x y) := by
  have e := congrArg size same
  rw [weight,weight] at e
  omega

theorem vanished (g : gain x y = 1) :
    size x + size y = size (total x y) + 2 := by
  rw [weight,g]; ring

/-- The return line is an extra local assumption. Its direction is y
as it was at the encounter, not a direction invented afterwards. -/
def rest (x y : Row K) (t : ℤ) := shift x (1-t) y
def Closed (x y : Row K) (t : ℤ) :=
  size (scale t y) + size (rest x y t) = size x + size y

omit [Fintype K] in
theorem balanced (x y : Row K) (t : ℤ) :
    total x y = total (scale t y) (rest x y t) := by
  funext k; simp only [total,scale,rest,shift]; ring

theorem echo_gain (g : gain x y = 1) (t : ℤ) :
    gain (scale t y) (rest x y t) - 1 = (t-1) * (t * size y + 1) := by
  rw [rest,scale_gain,swap,shift_gain,g,size]; ring

theorem possibilities (g : gain x y = 1) (t : ℤ) :
    Closed x y t ↔ t = 1 ∨ (size y = 1 ∧ t = -1) := by
  have eq := defect _ _ (balanced x y t)
  rw [g,echo_gain g] at eq
  have n := positive (show gain x y ≠ 0 by omega)
  constructor
  · intro h
    unfold Closed at h
    have z : (t-1) * (t * size y + 1) = 0 := by omega
    rcases mul_eq_zero.mp z with e|e
    · exact Or.inl (by omega)
    right
    have lt : t < 0 := by
      by_contra! p
      have := mul_nonneg p n.le
      omega
    have bound := mul_le_mul_of_nonpos_left (show 1 ≤ size y by omega) lt.le
    have a : t = -1 := by omega
    rw [a,neg_one_mul] at e
    exact ⟨by omega,a⟩
  · rintro (rfl|⟨h,rfl⟩) <;> unfold Closed <;> simp_all <;> omega

omit [Fintype K] in
theorem exchange_only (x y : Row K) :
    scale 1 y = y ∧ rest x y 1 = x := by
  constructor <;> funext k <;> simp [scale,rest,shift]

theorem without_line (x y : Row K) (g : gain x y = 1) : ¬Closed x y 0 := by
  rw [possibilities g]; simp

theorem payment {s : Stock I K} [DecidableEq I] {i j : I}
    (on : Meets s i j) (g : gain (s i) (s j) = 1) :
    pay s i j i = (fun _ => 0) ∧ pay s i j j = total (s i) (s j) := by
  refine ⟨spent g,?_⟩
  funext k
  have h := paid (s := s) on.1 k
  rw [spent g,zero_add] at h
  simpa [total,shift] using h

end Division.Return
