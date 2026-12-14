import Residual

namespace Division.Return
variable {K : Type} [Fintype K] {x y : Row K}

theorem concentrated (one : size y = 1) (k : K) (active : y k ≠ 0) :
    ∀ l, l ≠ k → y l = 0 := by
  classical
  have sum : ∑ r, y r*y r = 1 := by simpa [size,gain] using one
  intro l ne
  by_contra other
  have h : ∑ r ∈ ({k,l} : Finset K), y r*y r ≤ ∑ r, y r*y r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_self_nonneg _)
  rw [sum,Finset.sum_pair ne.symm] at h
  have a := mul_self_pos.mpr active
  have b := mul_self_pos.mpr other
  omega

theorem opposite (one : size y = 1) (g : gain x y = 1)
    {k : K} (nz : y k ≠ 0) : x k + y k = 0 := by
  have t : ∑ l, x l*y l = x k*y k := by
    refine Finset.sum_eq_single k ?_ (by simp)
    intro i _ ne; rw [concentrated one k nz i ne,mul_zero]
  rw [gain,t] at g
  have := Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp (show x k*y k = -1 by omega)
  omega

theorem fit (one : size y = 1) (g : gain x y = 1) : Compatible x y := by
  intro k
  by_cases z : y k = 0
  · exact Or.inr (Or.inl z)
  exact Or.inr (Or.inr (opposite one g z))

theorem returns (one : size y = 1) (g : gain x y = 1) :
    back x y = scale (-1) y ∧ forth x y = shift x 2 y := by
  have e : back x y = scale (-1) y := by
    funext k
    rw [(compute _ _ k).1,scale]
    by_cases z : y k = 0
    · simp [z]
    · rw [if_pos (opposite one g z),neg_one_mul]; exact eq_neg_of_add_eq_zero_left (opposite one g z)
  refine ⟨e,?_⟩
  funext k; rw [(compute _ _ k).2,e,scale,shift]; ring

/-- In the reverse direction even an allowed pulse may leave all
response coefficients unchanged. -/
theorem idle (one : size x = 1) (g : gain x y = 1) :
    back x y = x ∧ forth x y = y := by
  have e : back x y = x := by
    funext k
    rw [(compute _ _ k).1]
    by_cases z : x k = 0
    · simp [z]
    · have q := opposite one ((swap _ _).trans g) z
      rw [add_comm,if_pos q]
  refine ⟨e,?_⟩
  funext k; rw [(compute _ _ k).2,e]; ring

theorem unit_realization (one : size y = 1) (g : gain x y = 1) (t : ℤ) :
    (Closed x y t ∧ t ≠ 1) ↔
    scale t y = back x y ∧ rest x y t = forth x y := by
  rw [possibilities g,one,(returns one g).1,(returns one g).2]
  constructor
  · rintro ⟨a,b⟩
    rw [show t = -1 by omega,rest]; constructor <;> rfl
  · rintro ⟨e,_⟩
    have p := congrArg (fun u => gain x u) e
    change gain x (scale t y) = gain x (scale (-1) y) at p
    rw [swap,scale_gain,swap x _,scale_gain,swap y x,g] at p
    omega

end Division.Return
