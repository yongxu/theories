import PathWeights
import InitialPulse

namespace Pulse.Path
noncomputable section
open Matrix Finset Return

variable {L : ℕ}

def gainAt (i : Fin (L+1)) (j : Fin L) : ℝ := height i / (2 * top j)

/-- Edge j has just its two ends. The empty column is for the receiver. -/
def column (L : ℕ) : Option (Fin L) → Fin (L+1) → ℝ
  | none => 0
  | some j => Pi.single j.castSucc (gainAt j.castSucc j) +
      Pi.single j.succ (gainAt j.succ j)

def table (L : ℕ) : Matrix (Fin (L+1)) (Option (Fin L)) ℝ :=
  Matrix.of fun i j => column L j i

def half (L : ℕ) := scale (table L) (Fin.last L) (1/2)

theorem empty (i : Fin (L+1)) : table L i none = 0 := rfl

theorem left (j : Fin L) : table L j.castSucc (some j) = gainAt j.castSucc j := by
  simp [table,column,Fin.ext_iff]

theorem right (j : Fin L) : table L j.succ (some j) = gainAt j.succ j := by
  simp [table,column,Fin.ext_iff]

theorem supported {i : Fin (L+1)} {j : Fin L} (nz : table L i (some j) ≠ 0) :
    i = j.castSucc ∨ i = j.succ := by
  by_contra! off
  exact nz (by simp [table,column,off.1,off.2])

theorem value_bound {i : Fin (L+1)} {j : Fin L} (e : i = j.castSucc ∨ i = j.succ) :
    1/4 ≤ gainAt i j ∧ gainAt i j ≤ 1/2 := by
  have p := mul_pos (by norm_num : (0:ℝ)<2) (top_pos j)
  have u : height i ≤ top j := by
    rcases e with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have d : top j ≤ 2 * height i := by
    have near : ∀ l : Fin (L+1), l = j.castSucc ∨ l = j.succ →
        min l.val l.rev.val ≤ min i.val i.rev.val + 1 := by
      intro l el
      simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at el e
      simp only [Fin.val_rev]
      omega
    have one (l : Fin (L+1)) (el : l = j.castSucc ∨ l = j.succ) :
        height l ≤ 2 * height i := by
      have m : (min l.val l.rev.val : ℕ) ≤ 2 * min i.val i.rev.val + 1 := by
        have := near l el
        omega
      have c := Nat.cast_le (α := ℝ) |>.mpr m
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at c
      unfold height
      linarith
    exact max_le (one _ (.inl rfl)) (one _ (.inr rfl))
  rw [gainAt,le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith

theorem nonneg (i : Fin (L+1)) (j : Option (Fin L)) : 0 ≤ table L i j := by
  cases j with
  | none => exact le_rfl
  | some j =>
    by_cases h : table L i (some j) = 0
    · exact h.ge
    have p := (value_bound (supported h)).1
    rcases supported h with rfl|rfl
    · rw [left]; linarith
    · rw [right]; linarith

theorem read_column (x : Fin (L+1) → ℝ) (j : Fin L) :
    ((table L)ᵀ *ᵥ x) (some j) = gainAt j.castSucc j * x j.castSucc +
      gainAt j.succ j * x j.succ := by
  change column L (some j) ⬝ᵥ x = _
  rw [column,add_dotProduct,single_dotProduct,single_dotProduct]

theorem read_empty (x : Fin (L+1) → ℝ) : ((table L)ᵀ *ᵥ x) none = 0 :=
  zero_dotProduct x

theorem read_half (x : Fin (L+1) → ℝ) :
    (half L)ᵀ *ᵥ x = (table L)ᵀ *ᵥ (fun i => factor (Fin.last L) (1/2) i * x i) := by
  funext j
  simp only [mulVec,dotProduct,transpose_apply,half,scale,of_apply]
  apply sum_congr rfl
  intro i _
  ring

theorem small (x : Fin (L+1) → ℝ) : mass ((table L)ᵀ *ᵥ x) ≤ mass x := by
  have sq (i : Fin (L+1)) (j : Fin L) (e : i = j.castSucc ∨ i = j.succ) :
      (gainAt i j * x i)^2 ≤ 1/4 * (x i * x i) := by
    obtain ⟨l,u⟩ := value_bound e
    have b := pow_le_pow_left₀ (by linarith : 0 ≤ gainAt i j) u 2
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg (x i))]
  have each (j : Fin L) :
      (((table L)ᵀ *ᵥ x) (some j)) * (((table L)ᵀ *ᵥ x) (some j)) ≤
      (x j.castSucc * x j.castSucc + x j.succ * x j.succ) / 2 := by
    rw [read_column]
    nlinarith only [sq _ j (.inl rfl),sq _ j (.inr rfl),
      sq_nonneg (gainAt j.castSucc j * x j.castSucc - gainAt j.succ j * x j.succ)]
  have a : (∑ j : Fin L, x j.castSucc * x j.castSucc) ≤ mass x := by
    unfold mass dotProduct
    rw [Fin.sum_univ_castSucc (fun i => x i * x i)]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have b : (∑ j : Fin L, x j.succ * x j.succ) ≤ mass x := by
    unfold mass dotProduct
    rw [Fin.sum_univ_succ (fun i => x i * x i)]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  change (∑ j, ((table L)ᵀ *ᵥ x) j * ((table L)ᵀ *ᵥ x) j) ≤ mass x
  rw [Fintype.sum_option,read_empty,zero_mul,zero_add]
  apply (sum_le_sum fun j _ => each j).trans
  simp only [div_eq_mul_inv,← Finset.sum_mul,sum_add_distrib]
  linarith

theorem contracts (L : ℕ) : Contractive (table L) ∧ Contractive (half L) := by
  constructor
  · intro x
    rw [split_form,form_response]
    linarith [small x,mass_pos x]
  · intro x
    let y := fun i => factor (Fin.last L) (1/2) i * x i
    have e : mass y ≤ mass x := by
      unfold mass dotProduct
      refine sum_le_sum fun i _ => ?_
      dsimp only [y,factor]
      split
      · nlinarith [sq_nonneg (x i)]
      · simp
    rw [split_form,form_response,read_half]
    change 0 ≤ mass x - mass ((table L)ᵀ *ᵥ y) / 2
    linarith [small y,mass_pos x]

end
end Pulse.Path
