import Persistence

/-! If approximate constraints must spread along every link at a
uniform rate, they cannot remain concentrated at a distant receiver. -/
namespace Pulse
noncomputable section
open Matrix Return Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {B : Matrix I J ℝ} {i k : I}

theorem coord {A : Type*} [Fintype A] (x : A → ℝ) (a : A) : x a ^ 2 ≤ mass x := by
  rw [sq]
  exact single_le_sum (f := fun y => x y*x y) (fun _ _ => mul_self_nonneg _) (mem_univ _)

omit [DecidableEq I] in
theorem score_bound {v : I → ℝ} (good : 0 ≤ score i v) : mass v ≤ 4 := by
  unfold score at good
  nlinarith [coord v i]

/-- A local test of the *original* incidence. No iterates or clocks. -/
def Spreads (B : Matrix I J ℝ) (C : ℝ) :=
  ∀ a b, a ≠ b → response B a b ≠ 0 → ∀ x : I → ℝ,
    (|x a| - |x b|)^2 ≤ C * mass (Bᵀ *ᵥ x)

omit [DecidableEq I] in
theorem binary_columns
    (h : ∀ a b, a ≠ b → response B a b ≠ 0 → ∃ j, ∀ x : I → ℝ,
      (Bᵀ *ᵥ x) j = (x a + x b)/4) : Spreads B 16 := by
  intro a b ne nz x
  obtain ⟨j,p⟩ := h a b ne nz
  have m := coord (Bᵀ *ᵥ x) j
  rw [p] at m
  have q : -(x a * x b) ≤ |x a| * |x b| := by
    rw [← abs_mul]
    exact neg_le_abs _
  nlinarith [sq_abs (x a),sq_abs (x b)]

theorem fades {C e : ℝ} (s : Spreads B C) {v : I → ℝ}
    (p : 0 ≤ e) (z : C * mass (Bᵀ *ᵥ v) ≤ e^2)
    {n : ℕ} (r : Route B n i k) : |v i| ≤ |v k| + n*e := by
  induction n generalizing k with
  | zero =>
    have eq : i = k := r
    simp [eq]
  | succ n ih =>
    obtain ⟨l,b,a⟩ := r
    have step : |v l| - |v k| ≤ e := by
      by_cases eq : l = k
      · simpa [eq] using p
      have d := (s _ _ eq ((acts_iff _ eq).mp a) v).trans z
      nlinarith
    push_cast
    linarith [ih b]

theorem samples {d r : ℕ} (path : Route B d i k) (far : Beyond B d i k)
    (size : r ≤ d) :
    ∃ f : Fin r → I, Function.Injective f ∧ ∀ a, Route B a.val i (f a) := by
  have one (a : Fin r) : ∃ l, Route B a.val i l ∧ Beyond B a.val i l := by
    have eq : d = a.val + (d-a.val) := by omega
    have way := path
    rw [eq] at way
    obtain ⟨l,u,w⟩ := cut_route.mp way
    refine ⟨l,u,?_⟩
    intro q lt e
    exact far (q+(d-a.val)) (by omega) (cut_route.mpr ⟨l,e,w⟩)
  choose f h g using one
  refine ⟨f,?_,h⟩
  intro a b eq
  rcases lt_trichotomy a.val b.val with lt|same|gt
  · exact (g b _ lt (eq ▸ h a)).elim
  · exact Fin.ext same
  · exact (g a _ gt (eq.symm ▸ h b)).elim

theorem disperses {C δ e : ℝ} (s : Spreads B C) {v : I → ℝ} (p : 0 < δ)
    (pos : 0 ≤ e) (z : C * mass (Bᵀ *ᵥ v) ≤ e^2)
    {d r : ℕ} (path : Route B d i k) (far : Beyond B d i k)
    (size : r ≤ d) (enough : 4 < (r:ℝ)*(δ/4)^2) (low : (r:ℝ)*e ≤ δ/4) :
    score i v < δ := by
  by_contra! high
  have bound := score_bound (p.le.trans high)
  have start : δ/2 ≤ |v i| := by
    unfold score at high
    linarith [mass_pos v,le_abs_self (v i)]
  obtain ⟨f,inj,h⟩ := samples path far size
  have big (a : Fin r) : (δ/4)^2 ≤ v (f a) * v (f a) := by
    have le : (a.val:ℝ) ≤ r := by exact_mod_cast a.isLt.le
    have q : δ/4 ≤ |v (f a)| := by
      linarith [fades s pos z (h a),mul_le_mul_of_nonneg_right le pos]
    rw [← sq,← sq_abs (v (f a))]
    exact pow_le_pow_left₀ (by positivity) q _
  have total := sum_le_sum (s := univ) fun a _ => big a
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have part := sum_le_sum_of_subset_of_nonneg (f := fun t => v t * v t)
    (subset_univ (univ.image f)) (fun t _ _ => mul_self_nonneg _)
  rw [sum_image inj.injOn] at part
  exact enough.not_ge (total.trans (part.trans bound))

end
end Pulse
