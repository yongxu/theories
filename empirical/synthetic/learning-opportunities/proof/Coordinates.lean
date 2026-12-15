import Certificate

/-! An exact test of coordinate dependence. Only one positive example has arrived.
A table of columns with unit squared length need not even be orthogonal for this
characterization to hold. -/
set_option autoImplicit false

namespace Asked.Coordinates
open Finset
variable {ι κ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def score (s : Finset ι) (x y : ι → K) : K := ∑ i ∈ s, |x i| * |y i|

def mix (cols : Finset κ) (Q : ι → κ → K) (x : κ → K) (i : ι) :=
  ∑ j ∈ cols, Q i j * x j

def disjoint (s : Finset ι) (cols : Finset κ) (Q : ι → κ → K) :=
  ∀ i ∈ s, ∀ j ∈ cols, ∀ k ∈ cols, j ≠ k → Q i j = 0 ∨ Q i k = 0

def rankings (s : Finset ι) (cols : Finset κ) (Q : ι → κ → K) :=
  ∀ x y z, score cols x y < score cols x z →
    score s (mix cols Q x) (mix cols Q y) < score s (mix cols Q x) (mix cols Q z)

variable {s : Finset ι} {cols : Finset κ} {Q : ι → κ → K}

theorem absMix (sep : disjoint s cols Q) (i : ι) (hi : i ∈ s) (x : κ → K) :
    |mix cols Q x i| = ∑ j ∈ cols, |Q i j| * |x j| := by
  classical
  by_cases ex : ∃ j ∈ cols, Q i j ≠ 0
  · obtain ⟨j, hj, nz⟩ := ex
    have zero (k) (hk : k ∈ cols) (diff : k ≠ j) : Q i k = 0 :=
      (sep i hi k hk j hj diff).resolve_right nz
    unfold mix
    rw [sum_eq_single_of_mem j hj (fun k hk h => by rw [zero k hk h, zero_mul]),
        sum_eq_single_of_mem j hj (fun k hk h => by rw [zero k hk h, abs_zero, zero_mul]), abs_mul]
  · have zero (j) (hj : j ∈ cols) : Q i j = 0 :=
      Classical.byContradiction (fun h => ex ⟨j,hj,h⟩)
    unfold mix
    rw [sum_eq_zero (fun j hj => by rw [zero j hj, zero_mul]),
        sum_eq_zero (fun j hj => by rw [zero j hj, abs_zero, zero_mul]), abs_zero]

theorem keep (sep : disjoint s cols Q)
    (unit : ∀ j ∈ cols, ∑ i ∈ s, (Q i j)^2 = 1) (x y : κ → K) :
    score s (mix cols Q x) (mix cols Q y) = score cols x y := by
  classical
  have row (i) (hi : i ∈ s) :
      |mix cols Q x i| * |mix cols Q y i| =
        ∑ j ∈ cols, (Q i j)^2 * (|x j| * |y j|) := by
    rw [absMix sep i hi, absMix sep i hi, sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [mul_sum, sum_eq_single_of_mem j hj]
    · rw [mul_mul_mul_comm, ← sq, sq_abs]
    · intro k hk diff
      rcases sep i hi k hk j hj diff with zk|zj
      · simp [zk]
      · simp [zj]
  unfold score
  rw [sum_congr rfl row, sum_comm]
  exact sum_congr rfl (fun j hj => by rw [← sum_mul, unit j hj, one_mul])

theorem must (preserve : rankings s cols Q) : disjoint s cols Q := by
  classical
  intro i hi j hj k hk diff
  by_cases left : Q i j = 0
  · exact Or.inl left
  right
  apply Classical.byContradiction
  intro right
  let col (a : κ) : ι → K := fun l => Q l a
  let u (a : κ) (b : K) : κ → K := fun l => if l = a then b else 0
  have basis (a : κ) (ha : a ∈ cols) (b : K) (l : ι) :
      mix cols Q (u a b) l = col a l * b := by
    unfold mix u
    rw [sum_eq_single_of_mem a ha (fun t _ h => by simp [h])]
    simp [col]
  have overlap : 0 < score s (col j) (col k) := by
    apply sum_pos'
    · exact fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    · exact ⟨i, hi, mul_pos (abs_pos.mpr left) (abs_pos.mpr right)⟩
  have nonneg : 0 ≤ score s (col j) (col j) :=
    sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  let b := (score s (col j) (col j) + 1) / score s (col j) (col k)
  have positive : 0 ≤ b := div_nonneg (add_nonneg nonneg zero_le_one) overlap.le
  have orig : score cols (u j 1) (u k b) < score cols (u j 1) (u j 1) := by
    have val (v : κ → K) : score cols (u j 1) v = |v j| := by
      unfold score u
      rw [sum_eq_single_of_mem j hj (fun t _ h => by simp [h])]
      simp
    rw [val, val]
    simp [u, diff]
  have gain := preserve _ _ _ orig
  have once : mix cols Q (u j 1) = col j := by
    funext l
    rw [basis j hj]
    simp
  rw [once] at gain
  have reversed : score s (col j) (mix cols Q (u k b)) = score s (col j) (col j) + 1 := by
    calc
      _ = score s (col j) (col k) * b := by
        unfold score
        rw [sum_mul]
        apply sum_congr rfl
        intro l _
        rw [basis k hk, abs_mul, abs_of_nonneg positive, mul_assoc]
      _ = _ := mul_div_cancel₀ _ overlap.ne'
  rw [reversed] at gain
  exact (not_lt_of_ge (le_add_of_nonneg_right zero_le_one)) gain

theorem exact (unit : ∀ j ∈ cols, ∑ i ∈ s, (Q i j)^2 = 1) :
    rankings s cols Q ↔ disjoint s cols Q := by
  refine ⟨must, fun sep x y z h => ?_⟩
  rwa [keep sep unit, keep sep unit]

end Asked.Coordinates
