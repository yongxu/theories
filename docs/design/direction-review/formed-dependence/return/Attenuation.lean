import Range
import Envelope

namespace Return
open Matrix Finset
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Match two matrices at the extreme distance d, with zero entries
beyond it. No positivity and no restriction on shorter distances. -/
def Outer (B : Matrix I J ℝ) (d : Nat) (A T : Matrix I I ℝ) (c : ℝ) :=
  ∀ i k, Beyond B d i k → A i k = c * T i k ∧ (¬Route B d i k → T i k = 0)

variable {B : Matrix I J ℝ} {d e : Nat} {A T M U : Matrix I I ℝ}
  {i k : I} {c f : ℝ}

theorem Outer.outside (h : Outer B d A T c) (off : Beyond B e i k) (lt : d < e) :
    A i k = 0 ∧ T i k = 0 := by
  have r := h i k (fun m l => off m (l.trans lt))
  have z := r.2 (off d lt)
  exact ⟨by rw [r.1,z,mul_zero],z⟩

theorem Outer.product (h : Outer B d A T c) (g : Outer B e M U f) :
    Outer B (d+e) (A*M) (T*U) (c*f) := by
  intro i k off
  have term (j : I) :
      A i j * M j k = c*f * (T i j * U j k) ∧
      (¬Route B (d+e) i k → T i j * U j k = 0) := by
    by_cases l : Beyond B d i j
    · by_cases r : Beyond B e j k
      · have a := h i j l
        have b := g j k r
        refine ⟨by rw [a.1,b.1]; ring,?_⟩
        intro no
        by_cases p : Route B d i j
        · rw [b.2 (fun q => no (cut_route.mpr ⟨j,p,q⟩)),mul_zero]
        · rw [a.2 p,zero_mul]
      · unfold Beyond at r
        push Not at r
        obtain ⟨m,u,p⟩ := r
        have b : Beyond B (d+1) i j :=
          fun n v q => off (n+m) (by omega) (cut_route.mpr ⟨j,q,p⟩)
        have a := h.outside b (Nat.lt_succ_self _)
        simp [a.1,a.2]
    · unfold Beyond at l
      push Not at l
      obtain ⟨m,u,p⟩ := l
      have b : Beyond B (e+1) j k :=
        fun n v q => off (m+n) (by omega) (cut_route.mpr ⟨j,p,q⟩)
      have a := g.outside b (Nat.lt_succ_self _)
      simp [a.1,a.2]
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum]
  exact ⟨sum_congr rfl fun j _ => (term j).1,fun no => sum_eq_zero fun j _ => (term j).2 no⟩

theorem cubic_entry (H : Matrix I J ℝ) (i k : I) :
    let G := response H
    response (update H) i k = (9 * G i k - 6 * (G*G) i k + (G*(G*G)) i k)/4 := by
  intro G
  rw [closes]
  simp only [correct,show response H = G from rfl,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem outer (B : Matrix I J ℝ) (n : Nat) :
    Outer B (3^n) (response (update^[n] B)) (triple^[n] (centered B)) (2*(1/2)^(3^n)) := by
  induction n with
  | zero =>
    intro i k off
    have ne : i ≠ k := off 0 (by decide)
    have eq : centered B i k = response B i k := by simp [centered,ne]
    rw [pow_zero,Function.iterate_zero_apply,Function.iterate_zero_apply,eq]
    refine ⟨by ring,?_⟩
    intro no
    by_contra nz
    exact no ⟨i,rfl,(acts_iff _ ne).mpr nz⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ,
      show 3^n * 3 = 3^n + (3^n + 3^n) by omega]
    intro i k off
    have pos : 0 < 3^n := pow_pos (by decide) _
    have a := ih.outside off (by omega)
    have b := (ih.product ih).outside off (by omega)
    have t := (ih.product (ih.product ih)) i k off
    simp only [triple,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,a.2,mul_zero,sub_zero]
    refine ⟨?_,t.2⟩
    rw [cubic_entry]
    rw [a.1,b.1,t.1,pow_add,pow_add]
    ring

/-- This upper bound also covers signed initial responses. -/
theorem faint (h : Under (response B) 4) (n : Nat) (off : Beyond B (3^n) i k) :
    |response (update^[n] B) i k| ≤ 4 * (1/2:ℝ)^(3^n) := by
  rw [(outer B n i k off).1,abs_mul,abs_of_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg (by norm_num) _))]
  have b := (envelope h n).entry i k
  have p : 0 ≤ (1/2:ℝ)^(3^n) := pow_nonneg (by norm_num) _
  linarith [mul_le_mul_of_nonneg_left b p]

theorem readout (h : Under (response B) 4) (n : Nat) (off : Beyond B (3^(n+1)) i k) (j : J) :
    let C := update^[n+1] B
    2 * (update (erase C k) i j - update C i j)^2 ≤ (4 * (1/2:ℝ)^(3^(n+1)))^2 := by
  intro C
  have ne : i ≠ k := off 0 (pow_pos (by decide) _)
  rw [deletion C ne]
  have u := faint h (n+1) off
  have v : C k j ^ 2 ≤ 2 := bounded_entries h n k j
  have b : response C i k ^ 2 ≤ (4 * (1/2:ℝ)^(3^(n+1)))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) u 2
  linarith [mul_le_mul_of_nonneg_left v (sq_nonneg (response C i k))]

end
end Return
