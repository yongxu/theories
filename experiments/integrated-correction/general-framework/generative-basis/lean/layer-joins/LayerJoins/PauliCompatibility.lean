import LayerJoins.SharpCompatibility

/-!
# Joint measurability of qubit X and Z at equal visibility

For 0 ≤ η ≤ 1 the effects (I + ηX)/2 and (I + ηZ)/2 admit a joint table exactly when
2η² ≤ 1. The four signed X/Z cells give a table throughout this interval. Pairing each
cell of any joint table with a positive matrix gives the converse. The visibility-½
witness in `LayerJoins.unsharp_joint_without_commuting` specializes this threshold.
-/

namespace LayerJoins

open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open scoped Matrix BigOperators

/-- A `2 × 2` matrix with real entries `M 0 0 = p`, `M 0 1 = M 1 0 = q`, `M 1 1 = r`, with
`0 < p` and `q ^ 2 ≤ p * r`, is positive semidefinite. -/
theorem fin2_real_isPosSemidef {M : Matrix (Fin 2) (Fin 2) ℂ} {p q r : ℝ}
    (h00 : M 0 0 = p) (h01 : M 0 1 = q) (h10 : M 1 0 = q) (h11 : M 1 1 = r)
    (hp : 0 < p) (hq : q ^ 2 ≤ p * r) : IsPosSemidef M := by
  refine ⟨?_, fun v => ?_⟩
  · show Mᴴ = M
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply, h00, h01, h10, h11]
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h00, h01, h10, h11]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im]
    have key : 0 ≤ (p * (v 0).re + q * (v 1).re) ^ 2 + (p * (v 0).im + q * (v 1).im) ^ 2 +
        (p * r - q ^ 2) * ((v 1).re ^ 2 + (v 1).im ^ 2) :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hq) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    nlinarith [key, hp]

/-- A sign: `true ↦ 1`, `false ↦ -1`. -/
def boolSign : Bool → ℂ
  | true => 1
  | false => -1

/-- The matrix (I + η A)/2. -/
noncomputable def unsharpMatrix {n : Type*} [DecidableEq n] (η : ℝ) (A : Matrix n n ℂ) :=
  (1 / 2 : ℂ) • (1 + (η : ℂ) • A)

/-- A Hermitian involution gives the effect (I + η A)/2 for 0 ≤ η ≤ 1. -/
noncomputable def unsharpEffect {n : Type*} [Fintype n] [DecidableEq n]
    (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) {A : Matrix n n ℂ}
    (hA : IsHermitian A) (hAA : A * A = 1) : Effect (quantumBaseNormSpace n) := by
  have hsq : IsPosSemidef (1 - ((η : ℂ) • A) * ((η : ℂ) • A)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAA]
    convert (isPosSemidef_one (n := n)).smul_nonneg (show 0 ≤ 1 - η * η by nlinarith) using 1
    push_cast
    rw [sub_smul, one_smul]
  have herm := IsHermitian.smul_real η hA
  have half {M : Matrix n n ℂ} (hM : IsPosSemidef M) : IsPosSemidef ((1 / 2 : ℂ) • M) := by
    simpa using hM.smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine effectOfMatrix (unsharpMatrix η A) (half (.one_add_of_one_sub_sq herm hsq)) ?_
  convert half (.one_sub_of_one_sub_sq herm hsq) using 1
  unfold unsharpMatrix
  module

/-- The equal-visibility candidate table has cells (I + sηX + tηZ)/4. -/
noncomputable def unsharpTableAt (η : ℝ) (ab : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • (1 + (boolSign ab.1 * η) • pauliX + (boolSign ab.2 * η) • pauliZ)

/-- The matrix cI + xX + zZ is positive semidefinite if c + z > 0 and x² + z² ≤ c². -/
theorem pauliPlane_psd {c x z : ℝ} (hp : 0 < c + z) (h : x ^ 2 + z ^ 2 ≤ c ^ 2) :
    IsPosSemidef ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (x : ℂ) • pauliX + (z : ℂ) • pauliZ) := by
  apply fin2_real_isPosSemidef (p := c + z) (q := x) (r := c - z)
    <;> first | assumption | nlinarith | simp [pauliX, pauliZ, sub_eq_add_neg]

/-- Every cell of the candidate table is positive semidefinite when 2η² ≤ 1. -/
theorem unsharpTableAt_isPosSemidef {η : ℝ} (h : 2 * η ^ 2 ≤ 1) (ab : Bool × Bool) :
    IsPosSemidef (unsharpTableAt η ab) := by
  have cell {x z : ℝ} (hp : 0 < 1 + z) (hq : x ^ 2 + z ^ 2 ≤ 1) :
      IsPosSemidef ((1 / 4 : ℂ) • (1 + (x : ℂ) • pauliX + (z : ℂ) • pauliZ)) := by
    simpa using (pauliPlane_psd hp (by simpa using hq)).smul_nonneg
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rcases ab with ⟨a, b⟩
  cases a <;> cases b <;> simp only [unsharpTableAt, boolSign, neg_one_mul, one_mul,
    ← Complex.ofReal_neg] <;> apply cell <;> nlinarith [sq_nonneg (η - 1), sq_nonneg (η + 1)]

/-- The sum of a row is the corresponding X outcome matrix. -/
theorem unsharpTableAt_row (η : ℝ) (a : Bool) :
    unsharpTableAt η (a, true) + unsharpTableAt η (a, false) =
      cond a (unsharpMatrix η pauliX) (1 - unsharpMatrix η pauliX) := by
  cases a <;> simp [unsharpTableAt, unsharpMatrix, boolSign] <;> module

/-- The sum of a column is the corresponding Z outcome matrix. -/
theorem unsharpTableAt_col (η : ℝ) (b : Bool) :
    unsharpTableAt η (true, b) + unsharpTableAt η (false, b) =
      cond b (unsharpMatrix η pauliZ) (1 - unsharpMatrix η pauliZ) := by
  cases b <;> simp [unsharpTableAt, unsharpMatrix, boolSign] <;> module

/-- For every positive table cell G, its signed X and Z readings sum to at most √2 Tr G. -/
theorem cell_trace_bound (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : IsPosSemidef G)
    (a b : Bool) :
    0 ≤ (((Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      boolSign a • pauliX - boolSign b • pauliZ) * G).trace.re := by
  apply IsPosSemidef.trace_mul_nonneg _ hG
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hpos := Real.sqrt_nonneg 2
  have bound (x z : ℝ) (hx : x ^ 2 = 1) (hz : z ^ 2 = 1) :
      IsPosSemidef ((Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (x : ℂ) • pauliX + (z : ℂ) • pauliZ) :=
    pauliPlane_psd (by nlinarith) (by nlinarith)
  cases a <;> cases b
  · simpa [boolSign, sub_eq_add_neg] using bound 1 1 (by norm_num) (by norm_num)
  · simpa [boolSign, sub_eq_add_neg] using bound 1 (-1) (by norm_num) (by norm_num)
  · simpa [boolSign, sub_eq_add_neg] using bound (-1) 1 (by norm_num) (by norm_num)
  · simpa [boolSign, sub_eq_add_neg] using bound (-1) (-1) (by norm_num) (by norm_num)

/-- The effects (I + ηX)/2 and (I + ηZ)/2 at 0 ≤ η ≤ 1 admit a joint measurement iff
2η² ≤ 1. Necessity pairs each cell of an arbitrary PSD table with √2 I − sX − tZ. -/
theorem unsharp_xz_joint_iff (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    JointEffectCompatible (quantumBaseNormSpace (Fin 2))
      (unsharpEffect η h0 h1 pauliX_isHermitian pauliX_sq)
      (unsharpEffect η h0 h1 pauliZ_isHermitian pauliZ_sq) ↔ 2 * η ^ 2 ≤ 1 := by
  constructor
  · intro hj
    obtain ⟨G, hG, row₁, row₀, col₁, col₀⟩ := (jointEffectCompatible_iff_psd_table _ _).mp hj
    simp only [unsharpEffect, rieszHerm_effectOfMatrix] at row₁ row₀ col₁ col₀
    let R := (Real.sqrt 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have bound (a b : Bool) := cell_trace_bound _ (hG (a, b)) a b
    have total := add_nonneg (add_nonneg (bound true true) (bound true false))
      (add_nonneg (bound false true) (bound false false))
    simp only [← Complex.add_re, ← Matrix.trace_add, boolSign, one_smul, neg_one_smul,
      sub_neg_eq_add] at total
    have regroup :
        (R - pauliX - pauliZ) * G (true, true) + (R - pauliX + pauliZ) * G (true, false) +
        ((R + pauliX - pauliZ) * G (false, true) + (R + pauliX + pauliZ) * G (false, false)) =
        R * ((G (true, true) + G (true, false)) + (G (false, true) + G (false, false))) -
        pauliX * ((G (true, true) + G (true, false)) - (G (false, true) + G (false, false))) -
        pauliZ * ((G (true, true) + G (false, true)) - (G (true, false) + G (false, false))) := by
      simp only [add_mul, sub_mul, mul_add, mul_sub]
      abel
    rw [regroup, row₁, row₀, col₁, col₀] at total
    have signed (A : Matrix (Fin 2) (Fin 2) ℂ) :
        unsharpMatrix η A - (1 - unsharpMatrix η A) = (η : ℂ) • A := by
      unfold unsharpMatrix
      module
    rw [signed, signed, Matrix.mul_smul, Matrix.mul_smul, pauliX_sq, pauliZ_sq] at total
    norm_num [R, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.sub_re] at total
    have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hle : 2 * η ≤ Real.sqrt 2 := by linarith
    nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2 * η) hle]
  · intro h
    apply joint_of_psd_table _ _ (unsharpTableAt η) (unsharpTableAt_isPosSemidef h)
    all_goals simp only [unsharpEffect, rieszHerm_effectOfMatrix]
    · exact unsharpTableAt_row η true
    · exact unsharpTableAt_row η false
    · exact unsharpTableAt_col η true
    · exact unsharpTableAt_col η false

end LayerJoins

#print axioms LayerJoins.unsharpTableAt_isPosSemidef
#print axioms LayerJoins.unsharp_xz_joint_iff
