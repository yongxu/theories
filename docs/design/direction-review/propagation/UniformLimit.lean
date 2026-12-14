import Spreading
import Echo

namespace Pulse
noncomputable section
open Matrix Return
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {B : Matrix I J ℝ} {i k : I} {n : ℕ}

theorem beyond_loss {C δ : ℝ} (pc : 0 < C) (pd : 0 < δ) :
    ∃ r m : ℕ, ∀ {U F : Type} [Fintype U] [Fintype F] [DecidableEq U]
      (A : Matrix U F ℝ) (a b : U),
      Spreads A C → Contractive A → Beyond A r a b → (∃ q, Route A q a b) →
      1 - response (update^[m] A) a a < δ := by
  have dp : 0 < (δ/4)^2 := by positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (4 / (δ/4)^2)
  have large := (div_lt_iff₀ dp).mp hr
  let e := (δ/4) / (r+1:ℝ)
  have pe : 0 < e := by unfold e; positivity
  have small : (r:ℝ)*e ≤ δ/4 := by
    unfold e
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m,hm⟩ := enough_exponent (a := 2*C) (show 0 < e^2 by positivity)
  refine ⟨r,m,?_⟩
  intro U F fu ff du A a b s h off way
  classical
  let d := Nat.find way
  have path : Route A d a b := Nat.find_spec way
  have far : Beyond A d a b := fun _ p => Nat.find_min way p
  have size : r ≤ d := le_of_not_gt (fun l => off d l path)
  obtain ⟨v,loss,z⟩ := necessary h m a
  have t : C * mass (Aᵀ *ᵥ v) ≤ e^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (9/4:ℝ)^m by positivity)
    linarith [mul_le_mul_of_nonneg_right z pc.le]
  exact lt_of_le_of_lt loss (disperses s pd pe.le t path far size large small)

/-- A uniform-in-time tail bound. No convergence of the full table,
and no uniformity of the number of rows or of input valence, is assumed. -/
theorem uniform_limit {C ε : ℝ} (pc : 0 < C) (pe : 0 < ε) :
    ∃ R : ℕ, ∀ {U F : Type} [Fintype U] [Fintype F] [DecidableEq U] [DecidableEq F]
      (A : Matrix U F ℝ) (a b : U) (j : F) (s : ℝ),
      Spreads A C → Contractive A → Contractive (scale A b s) →
      (∀ l, A l j = 0) → Beyond A R a b →
      ∀ t, |echo A a j t - echo (scale A b s) a j t| < ε := by
  obtain ⟨r,m,h⟩ := beyond_loss pc (show 0 < 2*ε by positivity)
  refine ⟨r + count 1 m + 1,?_⟩
  intro U F fu ff du df A a b j s sp ha hx empty far t
  by_cases e : Beyond A (count 1 t + 1) a b
  · rw [before empty e s,sub_self,abs_zero]
    exact pe
  unfold Beyond at e
  push Not at e
  obtain ⟨q,lt,route⟩ := e
  have bound := h A a b sp ha (fun k l => far k (by omega)) ⟨q,route⟩
  have c : Monotone (count 1) := by
    apply monotone_nat_of_le_succ; intro n; rw [count]; omega
  have le : m ≤ t := by
    by_contra! bad
    have l := c bad.le
    exact far q (by omega) route
  have other (l : U) : scale A b s l j = 0 := by simp [scale,empty]
  obtain ⟨u,v⟩ := row_limits (i := a) ha empty le
  obtain ⟨x,y⟩ := row_limits (i := a) hx other le
  have near : Beyond A (count 1 m+1) a b := fun k l => far k (by omega)
  rw [← before empty near s] at y
  rw [reads empty m] at v y
  rw [abs_lt]
  constructor <;> linarith

end
end Pulse
