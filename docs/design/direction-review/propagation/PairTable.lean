import ForkedTrack
import EndTest

/-! Two copies joined at each end. Rows are ordinary unordered pairs.
Every occupied entry has the same strength, independent of size. -/
namespace Pulse
noncomputable section
open Matrix Return Finset

theorem of_output {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {B : Matrix I J ℝ} (h : ∀ u, mass (B *ᵥ u) ≤ mass u) : Contractive B := by
  intro x
  rw [split_form,form_response]
  let y := Bᵀ *ᵥ x
  have eq : x ⬝ᵥ B *ᵥ y = mass y := by
    rw [dotProduct_mulVec,← mulVec_transpose]
    rfl
  have g := mass_pos (x - B *ᵥ y)
  rw [mass,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (B *ᵥ y) x,eq] at g
  have b := h y
  change 0 ≤ mass x - mass y / 2
  have p := mass_pos y
  unfold mass at *
  linarith

theorem scale_contract {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {B : Matrix I J ℝ} (h : Contractive B) (k : I) {s : ℝ} (hs : s^2 ≤ 1) :
    Contractive (scale B k s) := by
  intro x
  let y := fun i => factor k s i * x i
  have m : (scale B k s)ᵀ *ᵥ x = Bᵀ *ᵥ y := by
    funext j
    simp only [mulVec,dotProduct,transpose_apply,scale,of_apply,y]
    apply sum_congr rfl; intro i _
    ring
  have b : mass y ≤ mass x := by
    apply sum_le_sum
    intro i _
    simp only [y,factor]
    split
    · nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (x i))]
    · simp
  have g := h y
  rw [split_form,form_response] at g
  rw [split_form,form_response,m]
  linarith

namespace Track

abbrev Site (V : Type) := Bool × V
abbrev Row (E : Type) := Bool ⊕ Bool × E
abbrev Col (V : Type) := Option (Site V)
abbrev here {E : Type} : Row E := .inl false
abbrev there {E : Type} : Row E := .inl true

variable {V E : Type} [Fintype V] [Fintype E] (G : Track V E)

def left : Row E → Site V
  | .inl false => (false,G.start)
  | .inl true => (false,G.stop)
  | .inr (b,e) => (b,G.src e)

def right : Row E → Site V
  | .inl false => (true,G.start)
  | .inl true => (true,G.stop)
  | .inr (b,e) => (b,G.dst e)

def loc (i : Row E) := G.level (G.left i).2

theorem separate (i : Row E) : G.left i ≠ G.right i := by
  rcases i with (_|_) | ⟨b,e⟩
  · simp [left,right]
  · simp [left,right]
  · intro eq
    have h : G.src e = G.dst e := congrArg Prod.snd eq
    have n := G.next e
    rw [h] at n
    omega

theorem bounded (x : Site V → ℝ) (p : ∀ i, 0 ≤ x i) :
    (∑ i, (x (G.left i) + x (G.right i))) ≤ 5 * ∑ v, x v := by
  have sub (b : Bool) := G.sparse (fun v => x (b,v)) (fun _ => p _)
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [left,right]
  linarith [sub true,sub false]

variable [DecidableEq V]

def pairs : Matrix (Row E) (Col V) ℝ := Matrix.of fun i =>
  Pi.single (some (G.left i)) (1/4) + Pi.single (some (G.right i)) (1/4)

theorem empty (i : Row E) : G.pairs i none = 0 := by
  simp [pairs]

theorem flat (i : Row E) (v : Site V) :
    G.pairs i (some v) = if v = G.left i ∨ v = G.right i then 1/4 else 0 := by
  have ne := G.separate i
  simp only [pairs,of_apply,Pi.add_apply,Pi.single_apply,Option.some.injEq]
  split_ifs <;> first | ring1 | grind

theorem eval_pair (u : Col V → ℝ) (i : Row E) :
    (G.pairs *ᵥ u) i = (u (some (G.left i)) + u (some (G.right i)))/4 := by
  simp only [mulVec,pairs,of_apply,add_dotProduct,single_dotProduct]
  ring

variable [DecidableEq E]

def cut : Matrix (Row E) (Col V) ℝ := scale G.pairs there 0

theorem eval_cut (u : Col V → ℝ) (i : Row E) :
    (G.cut *ᵥ u) i = factor there 0 i * (G.pairs *ᵥ u) i := by
  simp only [mulVec,dotProduct,cut,scale,of_apply,mul_assoc,mul_sum]

theorem contracts : Contractive G.pairs ∧ Contractive G.cut := by
  suffices h : Contractive G.pairs from ⟨h,scale_contract h _ (by norm_num)⟩
  apply of_output
  intro u
  let x := fun v : Site V => u (some v)^2
  have step (i : Row E) :
      (G.pairs *ᵥ u) i * (G.pairs *ᵥ u) i ≤
        (x (G.left i) + x (G.right i))/8 := by
    rw [eval_pair]
    unfold x
    nlinarith [sq_nonneg (u (some (G.left i)) - u (some (G.right i)))]
  apply (sum_le_sum (s := univ) fun i _ => step i).trans
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  have b := G.bounded x (fun v => sq_nonneg _)
  have p : 0 ≤ ∑ v, x v := sum_nonneg (fun i _ => sq_nonneg _)
  rw [mass,dotProduct,Fintype.sum_option]
  simp only [x,sq] at b p ⊢
  linarith [mul_self_nonneg (u none)]

end Track
end
end Pulse
