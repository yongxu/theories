import PathTable
import EndTest

/-! Two different witnesses on the same path. A linear constraint on one
input, and a short certificate for exciting only its two ends on the other. -/
namespace Pulse.Path
noncomputable section
open Matrix Finset Return

variable {L : ℕ}

theorem quiet_null (L : ℕ) : (table L)ᵀ *ᵥ quiet L = 0 := by
  funext a
  cases a with
  | none => exact read_empty _
  | some j =>
    rw [read_column]
    simp only [quiet,Pi.zero_apply,Fin.val_castSucc,Fin.val_succ,sign_next,gainAt]
    have h := height_pos j.castSucc
    have k := height_pos j.succ
    have p := top_pos j
    field_simp
    ring

def feed (L : ℕ) : Option (Fin L) → ℝ
  | none => 0
  | some j => sign j.val * (2 * top j)

theorem cost (L : ℕ) : mass (feed L) ≤ (L:ℝ) * (2*((L:ℝ)+1))^2 := by
  unfold mass dotProduct
  rw [Fintype.sum_option]
  simp only [feed,zero_mul,zero_add]
  have one (j : Fin L) : sign j.val * (2 * top j) * (sign j.val * (2 * top j)) ≤
      (2 * ((L:ℝ)+1))^2 := by
    rw [← sq,mul_pow,sign_sq,one_mul]
    exact pow_le_pow_left₀ (mul_pos (by norm_num) (top_pos j)).le
      (mul_le_mul_of_nonneg_left (top_le j) (by norm_num)) 2
  apply (sum_le_sum (s := univ) fun j _ => one j).trans
  simp

theorem telescope (y : Fin (L+1) → ℝ) :
    ∑ j : Fin L, (y j.castSucc - y j.succ) = y 0 - y (Fin.last L) := by
  have e := (Fin.sum_univ_castSucc y).symm.trans (Fin.sum_univ_succ y)
  rw [sum_sub_distrib]
  linarith

theorem carries (x : Fin (L+1) → ℝ) :
    ((table L)ᵀ *ᵥ x) ⬝ᵥ feed L = x 0 - sign L * x (Fin.last L) := by
  let y := fun i : Fin (L+1) => sign i.val * height i * x i
  unfold dotProduct
  rw [Fintype.sum_option,read_empty,zero_mul,zero_add]
  have each (j : Fin L) : ((table L)ᵀ *ᵥ x) (some j) * feed L (some j) =
      y j.castSucc - y j.succ := by
    simp only [read_column,feed,gainAt,y,Fin.val_castSucc,Fin.val_succ,sign_next]
    have p := top_pos j
    field_simp
    ring
  rw [sum_congr rfl (fun j _ => each j),telescope]
  simp [y,left_height,right_height,sign]

theorem different (h : 0 < L) : (0 : Fin (L+1)) ≠ Fin.last L := by
  simp [Fin.ext_iff,h.ne]

theorem sends (h : 0 < L) :
    half L *ᵥ feed L = point 0 - (sign L / 2) • point (Fin.last L) := by
  have eq (x : Fin (L+1) → ℝ) :
      x ⬝ᵥ (half L *ᵥ feed L) = x ⬝ᵥ (point 0 - (sign L / 2) • point (Fin.last L)) := by
    rw [dotProduct_mulVec,← mulVec_transpose,read_half,carries]
    simp only [factor,if_neg (different h),ite_true,dotProduct_sub,dotProduct_smul,
      point,dotProduct_single,smul_eq_mul]
    ring
  funext i
  simpa only [single_dotProduct,one_mul] using eq (Pi.single i 1)

theorem far {i k : Fin (L+1)} {q : ℕ} (route : Route (table L) q i k) :
    k.val ≤ i.val + q := by
  induction q generalizing k with
  | zero =>
    have eq : i = k := route
    subst k; exact le_rfl
  | succ q ih =>
    obtain ⟨l,p,u⟩ := route
    have le := ih p
    by_cases e : l = k
    · subst l; omega
    have nz := (acts_iff _ e).mp u
    have some_col : ∃ j : Fin L, table L l (some j) ≠ 0 ∧ table L k (some j) ≠ 0 := by
      by_contra! no
      apply nz
      rw [entry,Fintype.sum_option,empty,zero_mul,zero_add]
      have z : (∑ j : Fin L, table L l (some j) * table L k (some j)) = 0 := by
        apply sum_eq_zero
        intro j _
        by_cases a : table L l (some j) = 0
        · rw [a,zero_mul]
        · rw [no j a,mul_zero]
      rw [z,zero_div]
    obtain ⟨j,a,b⟩ := some_col
    have u₁ := supported a
    have u₂ := supported b
    simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at u₁ u₂
    omega

theorem link (j : Fin L) : Acts (table L) j.succ j.castSucc := by
  have ne : j.castSucc ≠ j.succ := by simp [Fin.ext_iff]
  apply (acts_iff _ ne).mpr
  rw [entry]
  apply ne_of_gt
  refine div_pos (sum_pos' (fun a _ => mul_nonneg (nonneg _ _) (nonneg _ _))
    ⟨some j,mem_univ _,?_⟩) (by norm_num)
  rw [left,right]
  exact mul_pos (lt_of_lt_of_le (by norm_num) (value_bound (.inl rfl)).1)
    (lt_of_lt_of_le (by norm_num) (value_bound (.inr rfl)).1)

theorem distance (L : ℕ) :
    Beyond (table L) L 0 (Fin.last L) ∧ Route (table L) L 0 (Fin.last L) := by
  have walk (n : ℕ) (hn : n ≤ L) : Route (table L) n 0 ⟨n,by omega⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact ⟨_,ih (by omega),link ⟨n,by omega⟩⟩
  refine ⟨?_,walk L le_rfl⟩
  intro q lt p
  have b := far p
  simp only [Fin.val_zero,Fin.val_last,zero_add] at b
  omega

end
end Pulse.Path
