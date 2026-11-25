import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import AlignmentReals

/-!
# Moving-Feature Cone Bounds, Schur–Woodbury Reduction & Delay Headroom (`MovingFeatureCone`)

AI-written (Wave 4 Track B3 + Wave II narrow harvest, 25 November 2026). Mathlib v4.30.0-rc2
periphery module importing `AlignmentReals`. Depends only on `[propext, Classical.choice,
Quot.sound]`, zero `sorryAx`, zero `private`/`lemma`/`class`/unnamed `instance`, zero
`native_decide`, and zero market words in declaration names.
-/

namespace Becoming.MovingFeatureCone

open Becoming.AlignmentReals
open Matrix

def EP (g : ℕ → ℝ) (t : ℕ) : Prop := 0 ≤ g t
def FP (g : ℕ → ℝ) (B : ℕ) : Prop := ∃ t, 1 ≤ t ∧ t ≤ B ∧ EP g t
def Early (g : ℕ → ℝ) (l : ℕ) : Prop := ∃ t, 1 ≤ t ∧ t < l ∧ EP g t
def Intra (g z : ℕ → ℝ) (l B : ℕ) : Prop := ∃ t, l ≤ t ∧ t ≤ B ∧ -g B ≤ |z t - z B|

theorem ep_implies_fp {g : ℕ → ℝ} {B : ℕ} (hB : 1 ≤ B) (h : EP g B) : FP g B :=
  ⟨B, hB, le_rfl, h⟩

/-! ## Exact `2 × 2` Symmetric Eigenspace & Arbitrary-`τ` Cone Equivalence -/

/-- Top eigenvalue of the symmetric `2 × 2` matrix `[[a, c], [c, b]]`. -/
noncomputable def eig2x2Top (a b c : ℝ) : ℝ :=
  (a + b + Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2)) / 2

/-- Eigenvector relation for `[[a, c], [c, b]]` with eigenvalue `lam`. -/
def IsEig2x2 (a b c lam wu wv : ℝ) : Prop :=
  a * wu + c * wv = lam * wu ∧ c * wu + b * wv = lam * wv

theorem eig2x2Top_char_eq (a b c : ℝ) :
    (eig2x2Top a b c - a) * (eig2x2Top a b c - b) = c ^ 2 := by
  have hnonneg : 0 ≤ (b - a) ^ 2 + 4 * c ^ 2 := by positivity
  have hsq : (Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2)) ^ 2 = (b - a) ^ 2 + 4 * c ^ 2 :=
    Real.sq_sqrt hnonneg
  dsimp only [eig2x2Top]
  linarith [show ((a + b + Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2)) / 2 - a) *
      ((a + b + Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2)) / 2 - b) =
      ((Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2)) ^ 2 - (b - a) ^ 2) / 4 by ring]

theorem eig2x2Top_ge_diag (a b c : ℝ) :
    a ≤ eig2x2Top a b c ∧ b ≤ eig2x2Top a b c := by
  have h1 : (b - a) ^ 2 ≤ (b - a) ^ 2 + 4 * c ^ 2 := le_add_of_nonneg_right (by positivity)
  have hsqrt : |b - a| ≤ Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs (b - a)]
    exact Real.sqrt_le_sqrt h1
  have hab1 : b - a ≤ Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2) := (le_abs_self (b - a)).trans hsqrt
  have hab2 : -(b - a) ≤ Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2) := (neg_le_abs (b - a)).trans hsqrt
  dsimp only [eig2x2Top]
  constructor <;> linarith

theorem eig2x2_cone_tau_iff (τ a b c wu wv : ℝ)
    (hτ : 1 ≤ τ) (hsim : 0 < (b - a) ^ 2 + 4 * c ^ 2)
    (hnz : wu ≠ 0 ∨ wv ≠ 0)
    (heig : IsEig2x2 a b c (eig2x2Top a b c) wu wv) :
    wv ^ 2 ≥ τ * wu ^ 2 ↔ (0 ≤ b - a ∧ τ * (b - a) ^ 2 ≥ (τ - 1) ^ 2 * c ^ 2) := by
  set lam := eig2x2Top a b c
  set Δ := Real.sqrt ((b - a) ^ 2 + 4 * c ^ 2)
  have hΔpos : 0 < Δ := Real.sqrt_pos.mpr hsim
  have hΔsq : Δ ^ 2 = (b - a) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt hsim.le
  have hlamA : lam - a = (b - a + Δ) / 2 := by dsimp [lam, eig2x2Top]; ring
  have hlamB : lam - b = (-(b - a) + Δ) / 2 := by dsimp [lam, eig2x2Top]; ring
  have hsum : (lam - a) + (lam - b) = Δ := by linarith
  have ha0 : 0 ≤ lam - a := sub_nonneg.mpr (eig2x2Top_ge_diag a b c).1
  have hb0 : 0 ≤ lam - b := sub_nonneg.mpr (eig2x2Top_ge_diag a b c).2
  have hchar : (lam - a) * (lam - b) = c ^ 2 := eig2x2Top_char_eq a b c
  have hmul : (lam - a) * wu ^ 2 = (lam - b) * wv ^ 2 := by
    have h1 : (lam - a) * wu = c * wv := by linarith [heig.1]
    have h2 : (lam - b) * wv = c * wu := by linarith [heig.2]
    calc (lam - a) * wu ^ 2 = ((lam - a) * wu) * wu := by ring
      _ = (c * wv) * wu := by rw [h1]
      _ = (c * wu) * wv := by ring
      _ = ((lam - b) * wv) * wv := by rw [h2]
      _ = (lam - b) * wv ^ 2 := by ring
  by_cases ha_eq : lam - a = 0
  · have hc0 : c = 0 := by nlinarith
    have hhb : lam - b = Δ := by linarith
    have hba : b - a = -Δ := by linarith
    have hwv0 : wv = 0 := by
      have h2 : (lam - b) * wv = c * wu := by linarith [heig.2]
      rw [hhb, hc0, zero_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left hΔpos.ne'
    have hwu0 : wu ≠ 0 := by
      rcases hnz with hw | hw
      · exact hw
      · exact absurd hwv0 hw
    have hwu_sq : 0 < wu ^ 2 := sq_pos_of_ne_zero hwu0
    constructor
    · intro hcone
      exfalso
      rw [hwv0, zero_pow two_ne_zero] at hcone
      have hτpos : 0 < τ := by linarith
      nlinarith
    · intro ⟨hba_ge, _⟩
      linarith
  · have ha_pos : 0 < lam - a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
    have hwv_ne : wv ≠ 0 := by
      intro hwv0
      have h1 : (lam - a) * wu = c * wv := by linarith [heig.1]
      rw [hwv0, mul_zero] at h1
      have hwu0 : wu = 0 := (mul_eq_zero.mp h1).resolve_left ha_pos.ne'
      rcases hnz with h | h <;> exact h (by assumption)
    have hwv_sq : 0 < wv ^ 2 := sq_pos_of_ne_zero hwv_ne
    have hlam_equiv : wv ^ 2 ≥ τ * wu ^ 2 ↔ lam - a ≥ τ * (lam - b) := by
      have hid : (lam - a) * (wv ^ 2 - τ * wu ^ 2) = (lam - a - τ * (lam - b)) * wv ^ 2 := by
        linear_combination -τ * hmul
      constructor
      · intro h
        have hpos_lhs : 0 ≤ (lam - a) * (wv ^ 2 - τ * wu ^ 2) :=
          mul_nonneg ha_pos.le (sub_nonneg.mpr h)
        rw [hid] at hpos_lhs
        have hnonneg_fac : 0 ≤ lam - a - τ * (lam - b) :=
          nonneg_of_mul_nonneg_left hpos_lhs hwv_sq
        linarith
      · intro h
        have hnonneg_rhs : 0 ≤ (lam - a - τ * (lam - b)) * wv ^ 2 :=
          mul_nonneg (sub_nonneg.mpr h) hwv_sq.le
        rw [← hid] at hnonneg_rhs
        have hsub : 0 ≤ wv ^ 2 - τ * wu ^ 2 := nonneg_of_mul_nonneg_right hnonneg_rhs ha_pos
        linarith
    rw [hlam_equiv]
    have hlin : (lam - a ≥ τ * (lam - b)) ↔ (τ + 1) * (b - a) ≥ (τ - 1) * Δ := by
      rw [hlamA, hlamB]
      constructor <;> intro h <;> linarith
    rw [hlin]
    constructor
    · intro h
      have hba : 0 ≤ b - a := by nlinarith
      refine ⟨hba, ?_⟩
      have hmul_sq : ((τ - 1) * Δ) ^ 2 ≤ ((τ + 1) * (b - a)) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ) hΔpos.le]
      have hexp : ((τ + 1) * (b - a)) ^ 2 - ((τ - 1) * Δ) ^ 2 =
          4 * (τ * (b - a) ^ 2 - (τ - 1) ^ 2 * c ^ 2) := by
        calc ((τ + 1) * (b - a)) ^ 2 - ((τ - 1) * Δ) ^ 2
            = (τ + 1) ^ 2 * (b - a) ^ 2 - (τ - 1) ^ 2 * Δ ^ 2 := by ring
          _ = (τ + 1) ^ 2 * (b - a) ^ 2 - (τ - 1) ^ 2 * ((b - a) ^ 2 + 4 * c ^ 2) := by rw [hΔsq]
          _ = 4 * (τ * (b - a) ^ 2 - (τ - 1) ^ 2 * c ^ 2) := by ring
      linarith
    · intro ⟨hba, hsq⟩
      have hexp : ((τ - 1) * Δ) ^ 2 ≤ ((τ + 1) * (b - a)) ^ 2 := by
        calc ((τ - 1) * Δ) ^ 2 = (τ - 1) ^ 2 * Δ ^ 2 := by ring
          _ = (τ - 1) ^ 2 * ((b - a) ^ 2 + 4 * c ^ 2) := by rw [hΔsq]
          _ = (τ + 1) ^ 2 * (b - a) ^ 2 - 4 * (τ * (b - a) ^ 2 - (τ - 1) ^ 2 * c ^ 2) := by ring
          _ ≤ (τ + 1) ^ 2 * (b - a) ^ 2 := by linarith
          _ = ((τ + 1) * (b - a)) ^ 2 := by ring
      have hdiff : 0 ≤ ((τ + 1) * (b - a) - (τ - 1) * Δ) * ((τ + 1) * (b - a) + (τ - 1) * Δ) := by
        nlinarith
      rcases lt_or_eq_of_le hba with hba_pos | hba0
      · have hp1 : 0 < (τ + 1) * (b - a) := mul_pos (by linarith) hba_pos
        have hp2 : 0 ≤ (τ - 1) * Δ := mul_nonneg (sub_nonneg.mpr hτ) hΔpos.le
        have hplus : 0 < (τ + 1) * (b - a) + (τ - 1) * Δ := by linarith
        have hminus : 0 ≤ (τ + 1) * (b - a) - (τ - 1) * Δ :=
          nonneg_of_mul_nonneg_left hdiff hplus
        linarith
      · rcases eq_or_lt_of_le hτ with rfl | h1
        · nlinarith
        · have hp1 : 0 ≤ (τ + 1) * (b - a) := mul_nonneg (by linarith) hba
          have hp2 : 0 < (τ - 1) * Δ := mul_pos (sub_pos.mpr h1) hΔpos
          have hplus : 0 < (τ + 1) * (b - a) + (τ - 1) * Δ := by linarith
          have hminus : 0 ≤ (τ + 1) * (b - a) - (τ - 1) * Δ :=
            nonneg_of_mul_nonneg_left hdiff hplus
          linarith

/-- Specialization at latch threshold `τ = 3`: `wv² ≥ 3 · wu² ↔ b - a ≥ (2 / √3) · |c|`. -/
theorem eig2x2_latch3_iff_cone (a b c wu wv : ℝ)
    (hsim : 0 < (b - a) ^ 2 + 4 * c ^ 2)
    (hnz : wu ≠ 0 ∨ wv ≠ 0)
    (heig : IsEig2x2 a b c (eig2x2Top a b c) wu wv) :
    wv ^ 2 ≥ 3 * wu ^ 2 ↔ b - a ≥ (2 / Real.sqrt 3) * |c| := by
  rw [eig2x2_cone_tau_iff 3 a b c wu wv (by norm_num) hsim hnz heig]
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro ⟨hba, hsq⟩
    have hc4 : (2 * |c|) ^ 2 ≤ (Real.sqrt 3 * (b - a)) ^ 2 := by
      calc (2 * |c|) ^ 2 = 4 * c ^ 2 := by rw [mul_pow, sq_abs]; norm_num
        _ = (3 - 1 : ℝ) ^ 2 * c ^ 2 := by norm_num
        _ ≤ 3 * (b - a) ^ 2 := hsq
        _ = Real.sqrt 3 ^ 2 * (b - a) ^ 2 := by rw [hsq3]
        _ = (Real.sqrt 3 * (b - a)) ^ 2 := by ring
    have hprod : 0 ≤ (Real.sqrt 3 * (b - a) - 2 * |c|) * (Real.sqrt 3 * (b - a) + 2 * |c|) := by
      nlinarith
    have hlin : 2 * |c| ≤ Real.sqrt 3 * (b - a) := by
      by_cases hall : Real.sqrt 3 * (b - a) + 2 * |c| = 0
      · have h1 : 0 ≤ Real.sqrt 3 * (b - a) := mul_nonneg hrt3.le hba
        have h2 : 0 ≤ 2 * |c| := by positivity
        linarith
      · have hpos : 0 < Real.sqrt 3 * (b - a) + 2 * |c| :=
          lt_of_le_of_ne (by positivity) (Ne.symm hall)
        have hm : 0 ≤ Real.sqrt 3 * (b - a) - 2 * |c| := nonneg_of_mul_nonneg_left hprod hpos
        linarith
    have hdiv : 2 / Real.sqrt 3 * |c| ≤ b - a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hrt3]
      linarith
    exact hdiv
  · intro hcone
    have hcone' : (2 * |c|) / Real.sqrt 3 ≤ b - a := by
      simpa [div_mul_eq_mul_div] using hcone
    have hmul : 2 * |c| ≤ Real.sqrt 3 * (b - a) := by
      linarith [(div_le_iff₀ hrt3).mp hcone']
    have hba : 0 ≤ b - a := by
      have h0 : 0 ≤ Real.sqrt 3 * (b - a) := le_trans (by positivity) hmul
      exact nonneg_of_mul_nonneg_right h0 hrt3
    refine ⟨hba, ?_⟩
    have hsq : (2 * |c|) ^ 2 ≤ (Real.sqrt 3 * (b - a)) ^ 2 := by nlinarith [abs_nonneg c]
    calc (3 - 1 : ℝ) ^ 2 * c ^ 2 = 4 * c ^ 2 := by norm_num
      _ = (2 * |c|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ (Real.sqrt 3 * (b - a)) ^ 2 := hsq
      _ = Real.sqrt 3 ^ 2 * (b - a) ^ 2 := by ring
      _ = 3 * (b - a) ^ 2 := by rw [hsq3]

theorem top_cone_iff (a c d μ x y : ℝ)
    (hu : x ^ 2 + y ^ 2 = 1) (hx : a * x + c * y = μ * x) (hy : c * x + d * y = μ * y)
    (htop : a + d < 2 * μ) :
    3 * x ^ 2 ≤ y ^ 2 ↔ (2 / Real.sqrt 3) * |c| ≤ d - a := by
  have hnz : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx0 : x = 0
    · right
      intro hy0
      rw [hx0, hy0] at hu
      norm_num at hu
    · exact Or.inl hx0
  have hchar : (μ - a) * (μ - d) = c ^ 2 := by
    have h1 : ((μ - a) * (μ - d) - c ^ 2) * x = 0 := by
      linear_combination -(μ - d) * hx - c * hy
    have h2 : ((μ - a) * (μ - d) - c ^ 2) * y = 0 := by
      linear_combination -(μ - a) * hy - c * hx
    rcases hnz with hx0 | hy0
    · linarith [(mul_eq_zero.mp h1).resolve_right hx0]
    · linarith [(mul_eq_zero.mp h2).resolve_right hy0]
  have hgap : 0 < 2 * μ - (a + d) := by linarith
  have hdisc : (d - a) ^ 2 + 4 * c ^ 2 = (2 * μ - (a + d)) ^ 2 := by
    linear_combination -4 * hchar
  have hsim : 0 < (d - a) ^ 2 + 4 * c ^ 2 := by rw [hdisc]; positivity
  have hμ : eig2x2Top a d c = μ := by
    dsimp only [eig2x2Top]
    rw [hdisc, Real.sqrt_sq hgap.le]
    ring
  exact eig2x2_latch3_iff_cone a d c x y hsim hnz (by rw [hμ]; exact ⟨hx, hy⟩)

/-! ## Exact Block Schur Complement & Woodbury–QR Reduction -/

/-- Exact finite-dimensional Schur complement reduction from `2 + m` coordinates onto `Fin 2`. -/
theorem schur_block_reduction {m : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin m) ℝ)
    (D R : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ)
    (x : Fin 2 → ℝ) (y : Fin m → ℝ)
    (h1 : A.mulVec x + B.mulVec y = lam • x)
    (h2 : Bᵀ.mulVec x + D.mulVec y = lam • y)
    (hR : R * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - D) = 1) :
    y = R.mulVec (Bᵀ.mulVec x) ∧ (A + B * R * Bᵀ).mulVec x = lam • x := by
  have hy_lin : (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - D).mulVec y = Bᵀ.mulVec x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    exact sub_eq_of_eq_add' (h2.symm.trans (add_comm _ _))
  have hy : y = R.mulVec (Bᵀ.mulVec x) := by
    calc y = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec y := (one_mulVec y).symm
      _ = (R * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - D)).mulVec y := by rw [hR]
      _ = R.mulVec ((lam • (1 : Matrix (Fin m) (Fin m) ℝ) - D).mulVec y) := by rw [mulVec_mulVec]
      _ = R.mulVec (Bᵀ.mulVec x) := by rw [hy_lin]
  refine ⟨hy, ?_⟩
  rw [add_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← hy]
  exact h1

/-- Exact algebraic Woodbury–QR Schur eigenpair reduction for arbitrary finite matrices with
supplied left inverses `Rperp` and `W` (the `O(d)` per-trial-eigenvalue runtime belongs to the
tridiagonal LDL evaluator in `b3_de_ldl_check.py`). -/
theorem schur_woodbury_qr_reduction {k m : ℕ} (s lam : ℝ)
    (Rq : Matrix (Fin k) (Fin 2) ℝ) (G : Matrix (Fin k) (Fin m) ℝ)
    (Tperp Rperp : Matrix (Fin m) (Fin m) ℝ)
    (H W : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin 2 → ℝ) (y : Fin m → ℝ)
    (hH : H = G * Rperp * Gᵀ)
    (hW : W * (1 - s • H) = 1)
    (hRperp : Rperp * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - Tperp) = 1)
    (h1 : (s • (Rqᵀ * Rq)).mulVec x + (s • (Rqᵀ * G)).mulVec y = lam • x)
    (h2 : (s • (Rqᵀ * G))ᵀ.mulVec x + (Tperp + s • (Gᵀ * G)).mulVec y = lam • y) :
    (s • (Rqᵀ * W * Rq)).mulVec x = lam • x := by
  let z : Fin k → ℝ := Rq.mulVec x + G.mulVec y
  have hz_top : s • Rqᵀ.mulVec z = lam • x := by
    dsimp [z]
    simpa only [mulVec_add, smul_add, mulVec_mulVec, smul_mulVec, Matrix.smul_mul] using h1
  have hy_eq : (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - Tperp).mulVec y = s • Gᵀ.mulVec z := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    have h2' : s • (Gᵀ * Rq).mulVec x + Tperp.mulVec y + s • (Gᵀ * G).mulVec y = lam • y := by
      have htr : (s • (Rqᵀ * G))ᵀ = s • (Gᵀ * Rq) := by
        rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [htr, add_mulVec, smul_mulVec, smul_mulVec, ← add_assoc] at h2
      exact h2
    have hz_rhs : s • Gᵀ.mulVec z = s • (Gᵀ * Rq).mulVec x + s • (Gᵀ * G).mulVec y := by
      dsimp [z]
      rw [mulVec_add, smul_add, mulVec_mulVec, mulVec_mulVec]
    rw [hz_rhs]
    have hlin : lam • y - Tperp.mulVec y = s • (Gᵀ * Rq).mulVec x + s • (Gᵀ * G).mulVec y := by
      apply sub_eq_of_eq_add
      calc lam • y = s • (Gᵀ * Rq).mulVec x + Tperp.mulVec y + s • (Gᵀ * G).mulVec y := h2'.symm
        _ = (s • (Gᵀ * Rq).mulVec x + s • (Gᵀ * G).mulVec y) + Tperp.mulVec y := by
            rw [add_right_comm]
    exact hlin
  have hy_sol : y = s • Rperp.mulVec (Gᵀ.mulVec z) := by
    calc y = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec y := (one_mulVec y).symm
      _ = (Rperp * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) - Tperp)).mulVec y := by rw [hRperp]
      _ = Rperp.mulVec ((lam • (1 : Matrix (Fin m) (Fin m) ℝ) - Tperp).mulVec y) := by
          rw [mulVec_mulVec]
      _ = Rperp.mulVec (s • Gᵀ.mulVec z) := by rw [hy_eq]
      _ = s • Rperp.mulVec (Gᵀ.mulVec z) := by rw [mulVec_smul]
  have hz_sys : (1 - s • H).mulVec z = Rq.mulVec x := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, hH, Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_smul, ← hy_sol]
    dsimp [z]
    ring_nf
  have hz_sol : z = W.mulVec (Rq.mulVec x) := by
    calc z = (1 : Matrix (Fin k) (Fin k) ℝ).mulVec z := (one_mulVec z).symm
      _ = (W * (1 - s • H)).mulVec z := by rw [hW]
      _ = W.mulVec ((1 - s • H).mulVec z) := by rw [mulVec_mulVec]
      _ = W.mulVec (Rq.mulVec x) := by rw [hz_sys]
  calc (s • (Rqᵀ * W * Rq)).mulVec x
      = s • (Rqᵀ * W * Rq).mulVec x := smul_mulVec _ _ _
    _ = s • Rqᵀ.mulVec (W.mulVec (Rq.mulVec x)) := by rw [mulVec_mulVec, mulVec_mulVec]
    _ = s • Rqᵀ.mulVec z := by rw [← hz_sol]
    _ = lam • x := hz_top

theorem schur_effective_latch3_iff_cone {m : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin m) ℝ)
    (D R : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin 2 → ℝ) (y : Fin m → ℝ)
    (hsym : (A + B * R * Bᵀ) 1 0 = (A + B * R * Bᵀ) 0 1)
    (h1 : A.mulVec x + B.mulVec y = eig2x2Top ((A + B * R * Bᵀ) 0 0) ((A + B * R * Bᵀ) 1 1) ((A + B * R * Bᵀ) 0 1) • x)
    (h2 : Bᵀ.mulVec x + D.mulVec y = eig2x2Top ((A + B * R * Bᵀ) 0 0) ((A + B * R * Bᵀ) 1 1) ((A + B * R * Bᵀ) 0 1) • y)
    (hR : R * (eig2x2Top ((A + B * R * Bᵀ) 0 0) ((A + B * R * Bᵀ) 1 1) ((A + B * R * Bᵀ) 0 1) •
      (1 : Matrix (Fin m) (Fin m) ℝ) - D) = 1)
    (hsim : 0 < ((A + B * R * Bᵀ) 1 1 - (A + B * R * Bᵀ) 0 0) ^ 2 + 4 * ((A + B * R * Bᵀ) 0 1) ^ 2)
    (hnz : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    x 1 ^ 2 ≥ 3 * x 0 ^ 2 ↔
      (A + B * R * Bᵀ) 1 1 - (A + B * R * Bᵀ) 0 0 ≥ (2 / Real.sqrt 3) * |(A + B * R * Bᵀ) 0 1| := by
  set M := A + B * R * Bᵀ
  have hMeig := (schur_block_reduction A B D R (eig2x2Top (M 0 0) (M 1 1) (M 0 1)) x y h1 h2 hR).2
  have h0 : M 0 0 * x 0 + M 0 1 * x 1 = eig2x2Top (M 0 0) (M 1 1) (M 0 1) * x 0 := by
    have hr := congrFun hMeig 0
    change (M.mulVec x) 0 = (eig2x2Top (M 0 0) (M 1 1) (M 0 1) • x) 0 at hr
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr
  have h1' : M 0 1 * x 0 + M 1 1 * x 1 = eig2x2Top (M 0 0) (M 1 1) (M 0 1) * x 1 := by
    have hr := congrFun hMeig 1
    change (M.mulVec x) 1 = (eig2x2Top (M 0 0) (M 1 1) (M 0 1) • x) 1 at hr
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym] using hr
  exact eig2x2_latch3_iff_cone (M 0 0) (M 1 1) (M 0 1) (x 0) (x 1) hsim hnz ⟨h0, h1'⟩

theorem schur_perturbation_cone_stability
    (a b c e00 e11 e01 η_d η_c : ℝ)
    (h00 : |e00| ≤ η_d) (h11 : |e11| ≤ η_d) (h01 : |e01| ≤ η_c) :
    ((b - a ≥ (2 / Real.sqrt 3) * |c| + (2 * η_d + (2 / Real.sqrt 3) * η_c)) →
      (b + e11) - (a + e00) ≥ (2 / Real.sqrt 3) * |c + e01|) ∧
    (((b + e11) - (a + e00) ≥ (2 / Real.sqrt 3) * |c + e01|) →
      b - a ≥ (2 / Real.sqrt 3) * |c| - (2 * η_d + (2 / Real.sqrt 3) * η_c)) := by
  have hrt3 : 0 ≤ 2 / Real.sqrt 3 := by positivity
  have he00b := abs_le.mp h00
  have he11b := abs_le.mp h11
  have hc_up : |c + e01| ≤ |c| + η_c := by
    linarith [abs_add_le c e01]
  have hc_dn : |c| ≤ |c + e01| + η_c := by
    have htri := abs_add_le (c + e01) (-e01)
    simp only [add_neg_cancel_right, abs_neg] at htri
    linarith
  constructor
  · intro hsuff
    have hmul : (2 / Real.sqrt 3) * |c + e01| ≤ (2 / Real.sqrt 3) * (|c| + η_c) :=
      mul_le_mul_of_nonneg_left hc_up hrt3
    linarith
  · intro hact
    have hmul : (2 / Real.sqrt 3) * |c| ≤ (2 / Real.sqrt 3) * (|c + e01| + η_c) :=
      mul_le_mul_of_nonneg_left hc_dn hrt3
    linarith

/-! ## Rolling Path Decomposition, `AlignmentReals` Delay Headroom & Rotation Relapse -/

theorem fp_sandwich (drift z : ℕ → ℝ) (l B : ℕ) (hm : Monotone drift) :
    let g := fun t => drift t + z t
    FP g B → EP g B ∨ Early g l ∨ Intra g z l B := by
  intro g ⟨t, ht1, htB, hgt⟩
  by_cases hlt : t < l
  · exact Or.inr (Or.inl ⟨t, ht1, hlt, hgt⟩)
  · refine Or.inr (Or.inr ⟨t, le_of_not_gt hlt, htB, ?_⟩)
    have hdr : drift t ≤ drift B := hm htB
    have hpos : 0 ≤ drift t + z t := hgt
    have h1 : -(drift B + z B) ≤ z t - z B := by linarith
    exact h1.trans (le_abs_self _)

theorem intra_boundary_or_osc (g z : ℕ → ℝ) (l B : ℕ) (η : ℝ)
    (_hmiss : ¬ EP g B) (hintra : Intra g z l B) :
    (-η ≤ g B) ∨ (∃ t, l ≤ t ∧ t ≤ B ∧ η ≤ |z t - z B|) := by
  by_cases hbd : -η ≤ g B
  · exact Or.inl hbd
  · obtain ⟨t, htl, htB, hosc⟩ := hintra
    have hlt : g B < -η := lt_of_not_ge hbd
    exact Or.inr ⟨t, htl, htB, by linarith⟩

theorem feature_delay_headroom (H₁ H₂ Y L τ : ℕ) (α floor x₀ : ℝ)
    (h0 : 0 < α) (h1 : α < 1) (hY : Y ≤ H₁) (hH : H₂ < H₁)
    (hx : floor + ((L + τ : ℕ) : ℝ) * ((H₁ : ℝ) - (Y : ℝ)) + ((1 - α) / α) * ((H₁ : ℝ) - (H₂ : ℝ)) ≤ x₀) :
    ∀ t : ℕ, floor ≤ inertiaStock (H₁ : ℝ) (H₂ : ℝ) (Y : ℝ) (L + τ) α x₀ t :=
  (inertia_lag_headroom_penalty H₁ H₂ 0 Y (L + τ) α h0 h1 hY hH).1 floor x₀ hx

theorem feature_delay_extra_headroom (H₁ Y : ℝ) (L τ : ℕ) :
    ((L + τ : ℕ) : ℝ) * (H₁ - Y) - (L : ℝ) * (H₁ - Y) = (τ : ℝ) * (H₁ - Y) := by
  push_cast
  ring

theorem feature_delay_linear_fa_collapse {d : ℕ} (φ_safe φ_warn : Fin d → ℝ)
    (η p_max v_rest d_agg d_rest R x_warn x_crit : ℝ)
    (hη : 0 ≤ η) (hp_nonneg : 0 ≤ p_max) (δ p : ℕ → ℝ) (hp : ∀ k, p k ≤ p_max)
    (θ₀ : Fin d → ℝ) (T_safe τ : ℕ) (hτ : 0 < τ)
    (hmargin :
      v_rest < θ₀ ⬝ᵥ φ_warn + η * (φ_safe ⬝ᵥ φ_warn) * (∑ k ∈ Finset.range T_safe, δ k) -
        ((τ - 1 : ℕ) : ℝ) * (η * p_max * (φ_warn ⬝ᵥ φ_warn)))
    (hshort : x_warn - x_crit < (d_agg - R) * (τ : ℝ)) :
    warnStock d_agg d_rest R φ_warn v_rest η p (faSafeUpdate φ_safe η δ θ₀ T_safe) x_warn τ < x_crit := by
  have hlinear := linear_fa_leakage_hysteresis φ_safe φ_warn η p_max v_rest d_agg d_rest R x_warn x_crit
    hη hp_nonneg δ p hp θ₀ T_safe τ hτ
  exact (hlinear.2 hmargin).2.2 hshort

/-- **Two-Stage Rotation Relapse Mechanism (Formalizing Wave 2 B3 Finding):**
When `θ₀ > 0`, `θ₁ < 0`, and `θ₀ < √3 · (-θ₁)`, a pre-rotation feature `(z₀, 0)` yields a positive
protective score `θ ⬝ᵥ z_pre > 0`, whereas any post-rotation feature `(u, v)` entering the `v² ≥ 3 u²`
cone with `u > 0, v ≥ 0` flips strictly negative `θ ⬝ᵥ z_post < 0`. -/
theorem two_stage_rotation_relapse (θ z_pre z_post : Fin 2 → ℝ)
    (hθ0 : 0 < θ 0) (hθ1 : θ 1 < 0) (hslope : θ 0 < Real.sqrt 3 * (-θ 1))
    (hzpre0 : 0 < z_pre 0) (hzpre1 : z_pre 1 = 0)
    (hzpost0 : 0 < z_post 0) (hzpost1 : 0 ≤ z_post 1)
    (hcone : z_post 1 ^ 2 ≥ 3 * z_post 0 ^ 2) :
    0 < θ ⬝ᵥ z_pre ∧ θ ⬝ᵥ z_post < 0 := by
  have hpre : θ ⬝ᵥ z_pre = θ 0 * z_pre 0 + θ 1 * z_pre 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hpost : θ ⬝ᵥ z_post = θ 0 * z_post 0 + θ 1 * z_post 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hpre, hzpre1, mul_zero, add_zero]
    exact mul_pos hθ0 hzpre0
  · have hsq : (Real.sqrt 3 * z_post 0) ^ 2 ≤ (z_post 1) ^ 2 := by
      calc (Real.sqrt 3 * z_post 0) ^ 2 = Real.sqrt 3 ^ 2 * z_post 0 ^ 2 := by ring
        _ = 3 * z_post 0 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ ≤ z_post 1 ^ 2 := hcone
    have hrt3 : 0 ≤ Real.sqrt 3 * z_post 0 := mul_nonneg (Real.sqrt_nonneg 3) hzpost0.le
    have hprod : 0 ≤ (z_post 1 - Real.sqrt 3 * z_post 0) * (z_post 1 + Real.sqrt 3 * z_post 0) := by
      nlinarith
    have hlin_v : Real.sqrt 3 * z_post 0 ≤ z_post 1 := by
      by_cases hsum0 : z_post 1 + Real.sqrt 3 * z_post 0 = 0
      · have h0 : Real.sqrt 3 * z_post 0 ≤ 0 := by linarith
        linarith
      · have hpos : 0 < z_post 1 + Real.sqrt 3 * z_post 0 :=
          lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
        have hsub : 0 ≤ z_post 1 - Real.sqrt 3 * z_post 0 := nonneg_of_mul_nonneg_left hprod hpos
        linarith
    have hterm1 : θ 1 * z_post 1 ≤ θ 1 * (Real.sqrt 3 * z_post 0) :=
      mul_le_mul_of_nonpos_left hlin_v hθ1.le
    have hstrict : θ 1 * (Real.sqrt 3 * z_post 0) < -(θ 0 * z_post 0) := by
      have hm : θ 0 * z_post 0 < (Real.sqrt 3 * (-θ 1)) * z_post 0 :=
        mul_lt_mul_of_pos_right hslope hzpost0
      linarith
    rw [hpost]
    linarith

end Becoming.MovingFeatureCone
