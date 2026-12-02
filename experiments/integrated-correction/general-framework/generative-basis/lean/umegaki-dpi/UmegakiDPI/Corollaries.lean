import UmegakiDPI.Core
import QuantumOperatorLayer.PetzRecovery
import OperationalSpace.Models.QuantumL3

/-!
# UmegakiDPI.Corollaries — Consequences, Recovery, Pinsker, Composition, & Sharp Walls

Machine-checked finite-dimensional corollaries layered cleanly on top of
`UmegakiDPI.Core`, `QuantumOperatorLayer`, and `OperationalSpace.Models.QuantumL3`
(standard axioms `{Classical.choice, Quot.sound, propext}` only; zero frozen-file edits):

1. **Klein's Inequality, Nonnegativity & Definiteness:**
   `umegakiRelEntMat_ge_trace_sub`, `umegakiRelEnt_nonneg`, `umegakiRelEnt_eq_zero_iff`.
2. **Reversibility, Unitary Invariance & Petz Exact Recovery:**
   `umegakiRelEnt_invariant_of_reversible`, `umegakiRelEnt_unitary_invariant`,
   `umegakiRelEnt_eq_of_petz_exact_recovery`.
3. **Joint Convexity via Partial-Trace DPI:**
   `umegakiRelEnt_joint_convex`, `umegakiRelEnt_joint_convex_two`.
4. **Classical KL Downward Recovery & Quantum Pinsker Inequality:**
   `umegakiRelEnt_diagState_eq_klDiv`, `umegakiRelEnt_diagEmbed_eq_klDiv`,
   `two_mul_traceDist_sq_le_umegakiRelEnt`, `two_mul_baseDist_sq_le_umegakiRelEnt`.
5. **Channel Composition, Witnesses, Necessity Wall & Firewall 2:**
   `umegakiRelEnt_dpi_kraus_comp`, `umegaki_noncommuting_qubit_pos`,
   `umegaki_strict_contraction_witness`, `supportLe_necessary_countermodel`,
   `umegaki_dpi_firewall`.
-/

namespace UmegakiDPI

open scoped Matrix BigOperators Kronecker
open QuantumOperatorLayer
open OperationalSpace

/-! ## Section 1: Klein's Inequality, Nonnegativity, and Definiteness -/

section KleinAndDefiniteness

theorem klein_scalar_ineq (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (himp : 0 < p → 0 < q) :
    p - q ≤ p * Real.log p - p * Real.log q := by
  by_cases hp0 : p = 0
  · subst hp0; simp [hq]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq_pos : 0 < q := himp hp_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp
    have h1 : p * (q / p - 1) = q - p := by field_simp [hp0]
    rw [Real.log_div (ne_of_gt hq_pos) hp0] at hmul
    rw [h1] at hmul
    linarith

theorem klein_scalar_eq_zero_iff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p * Real.log p - p * Real.log q - (p - q) = 0 ↔ p = q := by
  constructor
  · intro heq
    by_contra hne
    have hq_div_ne : q / p ≠ 1 := by
      intro hdiv
      apply hne
      have : q = p := by
        calc
          q = (q / p) * p := by field_simp [ne_of_gt hp]
          _ = 1 * p := by rw [hdiv]
          _ = p := one_mul p
      exact this.symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp) hq_div_ne
    have hmul := mul_lt_mul_of_pos_left hlog hp
    have h1 : p * (q / p - 1) = q - p := by field_simp [ne_of_gt hp]
    rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp)] at hmul
    rw [h1] at hmul
    linarith
  · intro h
    subst h
    ring

theorem klein_spectral_sum_identity {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) :
    umegakiRelEntMat hρ.1 hσ.1 - (ρ.trace.re - σ.trace.re) =
      ∑ i : n, ∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
        (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j) -
          (wρ.eigs i - wσ.eigs j)) := by
  have htrρ0 : ρ.trace.re = ∑ i : n, wρ.eigs i := by
    calc
      ρ.trace.re = (wρ.funcApply id).trace.re := by conv_lhs => rw [← wρ.funcApply_id]
      _ = ∑ i : n, wρ.eigs i := by rw [wρ.trace_funcApply, Complex.re_sum]; simp
  have htrσ0 : σ.trace.re = ∑ j : n, wσ.eigs j := by
    calc
      σ.trace.re = (wσ.funcApply id).trace.re := by conv_lhs => rw [← wσ.funcApply_id]
      _ = ∑ j : n, wσ.eigs j := by rw [wσ.trace_funcApply, Complex.re_sum]; simp
  have htrρ : ρ.trace.re = ∑ i : n, ∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i := by
    rw [htrρ0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, wρ.unitary_overlap_row_sum wσ i, one_mul]
  have htrσ : σ.trace.re = ∑ i : n, ∑ j : n, ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wσ.eigs j := by
    rw [htrσ0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, wρ.unitary_overlap_col_sum wσ j, one_mul]
  have hdiff_tr : ρ.trace.re - σ.trace.re =
      ∑ i : n, ∑ j : n,
        (‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wρ.eigs i - ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 * wσ.eigs j) := by
    rw [htrρ, htrσ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib]
  rw [umegakiRelEntMat_spectral hρ.1 hσ.1 wρ wσ, hdiff_tr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem klein_spectral_term_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (hsupp : SupportLe ρ σ) (wρ : SpectralWitness ρ) (wσ : SpectralWitness σ) (i j : n) :
    0 ≤ ‖(wρ.Uᴴ * wσ.U) i j‖ ^ 2 *
      (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j) -
        (wρ.eigs i - wσ.eigs j)) := by
  by_cases hW : (wρ.Uᴴ * wσ.U) i j = 0
  · simp [hW]
  · refine mul_nonneg (sq_nonneg _) ?_
    by_cases hi : 0 < wρ.eigs i
    · have hj : 0 < wσ.eigs j := eig_pos_of_overlap hρ hσ hsupp wρ wσ hi hW
      have hineq := klein_scalar_ineq (wρ.eigs i) (wσ.eigs j) (wρ.eigs_nonneg hρ i)
        (wσ.eigs_nonneg hσ j) (fun _ => hj)
      linarith
    · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hi) (wρ.eigs_nonneg hρ i)
      simp [hi0, wσ.eigs_nonneg hσ j]

/-- **Klein's Inequality (`umegakiRelEntMat_ge_trace_sub`):**
`Tr ρ - Tr σ ≤ D(ρ ‖ σ)` for all PSD `ρ, σ` with `SupportLe ρ σ`. -/
theorem umegakiRelEntMat_ge_trace_sub {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsPosSemidef ρ) (hσ : IsPosSemidef σ)
    (hsupp : SupportLe ρ σ) :
    ρ.trace.re - σ.trace.re ≤ umegakiRelEntMat hρ.1 hσ.1 := by
  let wρ := spectralWitnessOfHermitian hρ.1
  let wσ := spectralWitnessOfHermitian hσ.1
  have hnonneg : 0 ≤ umegakiRelEntMat hρ.1 hσ.1 - (ρ.trace.re - σ.trace.re) := by
    rw [klein_spectral_sum_identity hρ hσ wρ wσ]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      klein_spectral_term_nonneg hρ hσ hsupp wρ wσ i j
  linarith

/-- Nonnegativity of Umegaki relative entropy between supported `DensityState`s. -/
theorem umegakiRelEnt_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportLe ρ.mat σ.mat) :
    0 ≤ umegakiRelEnt ρ σ := by
  have hge := umegakiRelEntMat_ge_trace_sub ρ.psd σ.psd hsupp
  rw [ρ.trace_re, σ.trace_re, sub_self] at hge
  exact hge

/-- **Definiteness (`umegakiRelEnt_eq_zero_iff`):**
For `SupportLe ρ.mat σ.mat`, `D(ρ ‖ σ) = 0 ↔ ρ = σ`. -/
theorem umegakiRelEnt_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro hzero
    let wρ := spectralWitnessOfHermitian ρ.isHermitian
    let wσ := spectralWitnessOfHermitian σ.isHermitian
    let W : Matrix n n ℂ := wρ.Uᴴ * wσ.U
    have hsum : ∑ i : n, ∑ j : n, ‖W i j‖ ^ 2 *
        (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j) -
          (wρ.eigs i - wσ.eigs j)) = 0 := by
      have hid := klein_spectral_sum_identity ρ.psd σ.psd wρ wσ
      have heq0 : umegakiRelEntMat ρ.isHermitian σ.isHermitian - (ρ.mat.trace.re - σ.mat.trace.re) = 0 := by
        change umegakiRelEnt ρ σ - (ρ.mat.trace.re - σ.mat.trace.re) = 0
        rw [hzero, ρ.trace_re, σ.trace_re, sub_self, sub_self]
      rw [← hid]
      exact heq0
    have heach_i : ∀ i ∈ Finset.univ, ∑ j : n, ‖W i j‖ ^ 2 *
        (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j) -
          (wρ.eigs i - wσ.eigs j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => klein_spectral_term_nonneg ρ.psd σ.psd hsupp wρ wσ i j).mp hsum
    have heach_ij : ∀ i j : n, ‖W i j‖ ^ 2 *
        (wρ.eigs i * Real.log (wρ.eigs i) - wρ.eigs i * Real.log (wσ.eigs j) -
          (wρ.eigs i - wσ.eigs j)) = 0 := fun i j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        klein_spectral_term_nonneg ρ.psd σ.psd hsupp wρ wσ i j').mp
        (heach_i i (Finset.mem_univ i)) j (Finset.mem_univ j)
    let Dρ : Matrix n n ℂ := Matrix.diagonal (fun i => (wρ.eigs i : ℂ))
    let Dσ : Matrix n n ℂ := Matrix.diagonal (fun j => (wσ.eigs j : ℂ))
    have hcomm : W * Dσ = Dρ * W := by
      ext i j
      dsimp only [Dσ, Dρ]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hW : W i j = 0
      · simp [hW]
      · have hnorm_ne : ‖W i j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hW)
        have hdiff0 := (mul_eq_zero.mp (heach_ij i j)).resolve_left hnorm_ne
        have heig : wρ.eigs i = wσ.eigs j := by
          by_cases hi : 0 < wρ.eigs i
          · have hj := eig_pos_of_overlap ρ.psd σ.psd hsupp wρ wσ hi hW
            exact (klein_scalar_eq_zero_iff (wρ.eigs i) (wσ.eigs j) hi hj).mp hdiff0
          · have hi0 : wρ.eigs i = 0 := le_antisymm (not_lt.mp hi) (wρ.eigs_nonneg ρ.psd i)
            simp only [hi0, zero_mul, sub_self, zero_sub, neg_neg] at hdiff0
            rw [hi0, hdiff0]
        rw [heig, mul_comm]
    have hmat : ρ.mat = σ.mat := by
      have hU : wρ.U * wρ.Uᴴ = 1 := wρ.unitary.2
      have hV : wσ.U * wσ.Uᴴ = 1 := wσ.unitary.2
      calc
        ρ.mat = ρ.mat * 1 := (Matrix.mul_one ρ.mat).symm
        _ = (wρ.U * Dρ * wρ.Uᴴ) * (wσ.U * wσ.Uᴴ) := by
          congr 1
          · exact wρ.decomp
          · exact hV.symm
        _ = wρ.U * (Dρ * W) * wσ.Uᴴ := by simp only [W, Matrix.mul_assoc]
        _ = wρ.U * (W * Dσ) * wσ.Uᴴ := by rw [hcomm]
        _ = (wρ.U * wρ.Uᴴ) * (wσ.U * Dσ * wσ.Uᴴ) := by simp only [W, Matrix.mul_assoc]
        _ = 1 * (wσ.U * Dσ * wσ.Uᴴ) := by rw [hU]
        _ = 1 * σ.mat := by rw [← wσ.decomp]
        _ = σ.mat := Matrix.one_mul σ.mat
    exact DensityState.ext hmat
  · intro h
    subst h
    exact umegakiRelEnt_self ρ

end KleinAndDefiniteness

/-! ## Section 2: Reversibility, Unitary Invariance, and Petz Exact Recovery -/

section ReversibilityAndPetz

theorem isUnitary_mul_compat {m : Type*} [Fintype m] [DecidableEq m]
    {U V : Matrix m m ℂ} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  constructor
  · calc
      (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hU.1, Matrix.mul_one]
      _ = 1 := hV.1
  · calc
      (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hV.2, Matrix.mul_one]
      _ = 1 := hU.2

/-- Any pair of CPTP channels `Φ, Ψ` inverting each other on `(ρ, σ)` preserves `D(ρ ‖ σ)` exactly. -/
theorem umegakiRelEnt_invariant_of_reversible {ι ι' m n : Type*} [Fintype ι] [Fintype ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (Ψ : KrausChannel ι' n m)
    (ρ σ : DensityState m) (hsupp : SupportLe ρ.mat σ.mat)
    (hrecρ : Ψ.apply (Φ.apply ρ.mat) = ρ.mat)
    (hrecσ : Ψ.apply (Φ.apply σ.mat) = σ.mat) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = umegakiRelEnt ρ σ := by
  have h1 : umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ :=
    umegakiRelEnt_dpi_kraus Φ ρ σ hsupp
  have hsupp' : SupportLe (Φ.applyDensity ρ).mat (Φ.applyDensity σ).mat :=
    supportLe_kraus_apply Φ ρ.psd σ.psd hsupp
  have h2 : umegakiRelEnt (Ψ.applyDensity (Φ.applyDensity ρ)) (Ψ.applyDensity (Φ.applyDensity σ)) ≤
      umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) :=
    umegakiRelEnt_dpi_kraus Ψ (Φ.applyDensity ρ) (Φ.applyDensity σ) hsupp'
  have hρ_eq : Ψ.applyDensity (Φ.applyDensity ρ) = ρ := DensityState.ext hrecρ
  have hσ_eq : Ψ.applyDensity (Φ.applyDensity σ) = σ := DensityState.ext hrecσ
  rw [hρ_eq, hσ_eq] at h2
  exact le_antisymm h1 h2

/-- Unitary invariance of `umegakiRelEnt` for all density states (no `SupportLe` assumption needed). -/
theorem umegakiRelEnt_unitary_invariant {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℂ) (hU : IsUnitary U) (ρ σ : DensityState m) :
    umegakiRelEnt ((QuantumOperatorLayer.unitaryChannel U hU).applyDensity ρ)
      ((QuantumOperatorLayer.unitaryChannel U hU).applyDensity σ) = umegakiRelEnt ρ σ := by
  let wρ := spectralWitnessOfHermitian ρ.isHermitian
  let wσ := spectralWitnessOfHermitian σ.isHermitian
  have hUρ : IsUnitary (U * wρ.U) := isUnitary_mul_compat hU wρ.unitary
  have hUσ : IsUnitary (U * wσ.U) := isUnitary_mul_compat hU wσ.unitary
  let ρ' := (QuantumOperatorLayer.unitaryChannel U hU).applyDensity ρ
  let σ' := (QuantumOperatorLayer.unitaryChannel U hU).applyDensity σ
  have hdecompρ : ρ'.mat = (U * wρ.U) * Matrix.diagonal (fun i => (wρ.eigs i : ℂ)) * (U * wρ.U)ᴴ := by
    change ∑ _ : Unit, U * ρ.mat * Uᴴ = _
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    conv_lhs => rw [wρ.decomp]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hdecompσ : σ'.mat = (U * wσ.U) * Matrix.diagonal (fun j => (wσ.eigs j : ℂ)) * (U * wσ.U)ᴴ := by
    change ∑ _ : Unit, U * σ.mat * Uᴴ = _
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    conv_lhs => rw [wσ.decomp]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  let wρ' : SpectralWitness ρ'.mat :=
    { U := U * wρ.U, unitary := hUρ, eigs := wρ.eigs, decomp := hdecompρ }
  let wσ' : SpectralWitness σ'.mat :=
    { U := U * wσ.U, unitary := hUσ, eigs := wσ.eigs, decomp := hdecompσ }
  change umegakiRelEntMat ρ'.isHermitian σ'.isHermitian =
    umegakiRelEntMat ρ.isHermitian σ.isHermitian
  rw [umegakiRelEntMat_spectral ρ'.isHermitian σ'.isHermitian wρ' wσ',
    umegakiRelEntMat_spectral ρ.isHermitian σ.isHermitian wρ wσ]
  have hW : wρ'.Uᴴ * wσ'.U = wρ.Uᴴ * wσ.U := by
    dsimp [wρ', wσ']
    rw [Matrix.conjTranspose_mul]
    calc
      (wρ.Uᴴ * Uᴴ) * (U * wσ.U) = wρ.Uᴴ * (Uᴴ * U) * wσ.U := by simp only [Matrix.mul_assoc]
      _ = wρ.Uᴴ * 1 * wσ.U := by rw [hU.1]
      _ = wρ.Uᴴ * wσ.U := by rw [Matrix.mul_one]
  rw [hW]

/-- **Petz Exact-Recovery Equality (`umegakiRelEnt_eq_of_petz_exact_recovery`):**
Whenever `QuantumOperatorLayer.petzChannel Φ σw τw` recovers `ρ` (`R_{σ,Φ}(Φ(ρ)) = ρ`),
relative entropy suffers zero information loss: `D(Φ(ρ) ‖ Φ(σ)) = D(ρ ‖ σ)`. -/
theorem umegakiRelEnt_eq_of_petz_exact_recovery {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m)
    (σw : PosSpectralWitness σ.mat) (τw : PosSpectralWitness (Φ.apply σ.mat))
    (hrecρ : (petzChannel Φ σw τw).apply (Φ.apply ρ.mat) = ρ.mat) :
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = umegakiRelEnt ρ σ :=
  umegakiRelEnt_invariant_of_reversible Φ (petzChannel Φ σw τw) ρ σ
    (supportLe_of_posDef ρ.mat σw.isPosDef) hrecρ (petz_fixes_reference Φ σw τw)

end ReversibilityAndPetz

/-! ## Section 3: Joint Convexity via Classical–Quantum Block Partial Trace -/

section JointConvexity

/-- Classical–quantum block-diagonal matrix `∑ k, w_k |k⟩⟨k| ⊗ A_k` on `κ × n`. -/
def cqBlockMat {κ n : Type*} [DecidableEq κ] (w : κ → ℝ) (A : κ → Matrix n n ℂ) :
    Matrix (κ × n) (κ × n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then (w p.1 : ℂ) * A p.1 p.2 q.2 else 0

theorem cqBlockMat_isHermitian {κ n : Type*} [DecidableEq κ] (w : κ → ℝ) (A : κ → Matrix n n ℂ)
    (hA : ∀ k, IsHermitian (A k)) :
    IsHermitian (cqBlockMat w A) := by
  ext p q
  rcases p with ⟨k₁, i₁⟩
  rcases q with ⟨k₂, i₂⟩
  simp only [Matrix.conjTranspose_apply, cqBlockMat, Matrix.of_apply]
  by_cases hk : k₂ = k₁
  · subst hk
    simp only [if_true, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hEntry : star (A k₂ i₂ i₁) = A k₂ i₁ i₂ := by
      have hc := congrArg star ((hA k₂).apply_conj i₁ i₂)
      simpa [Matrix.conjTranspose_apply, star_star] using hc
    rw [← Complex.star_def, hEntry, mul_comm]
  · have hk' : k₁ ≠ k₂ := Ne.symm hk
    simp [hk, hk']

theorem cqBlockMat_quadForm {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]
    (w : κ → ℝ) (A : κ → Matrix n n ℂ) (v : κ × n → ℂ) :
    star v ⬝ᵥ (cqBlockMat w A *ᵥ v) =
      ∑ k : κ, (w k : ℂ) * (star (fun i => v (k, i)) ⬝ᵥ (A k *ᵥ fun i => v (k, i))) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, cqBlockMat, Matrix.of_apply]
  calc
    ∑ k₁ : κ, ∑ i₁ : n, star (v (k₁, i₁)) *
        ∑ k₂ : κ, ∑ i₂ : n, (if k₁ = k₂ then (w k₁ : ℂ) * A k₁ i₁ i₂ else 0) * v (k₂, i₂)
        = ∑ k₁ : κ, ∑ i₁ : n, star (v (k₁, i₁)) *
            ∑ i₂ : n, ((w k₁ : ℂ) * A k₁ i₁ i₂) * v (k₁, i₂) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun i₁ _ => ?_
          congr 1
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hne; simp [hne.symm]
          · intro hk; exact absurd (Finset.mem_univ k₁) hk
    _ = ∑ k : κ, (w k : ℂ) * ∑ i₁ : n, star (v (k, i₁)) * ∑ i₂ : n, A k i₁ i₂ * v (k, i₂) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring

theorem cqBlockMat_isPosSemidef {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (A : κ → Matrix n n ℂ) (hA : ∀ k, IsPosSemidef (A k)) :
    IsPosSemidef (cqBlockMat w A) := by
  refine ⟨cqBlockMat_isHermitian w A (fun k => (hA k).1), fun v => ?_⟩
  rw [cqBlockMat_quadForm, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (hw k) ((hA k).2 _)

theorem cqBlockMat_supportLe {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n]
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (ρ σ : κ → Matrix n n ℂ)
    (hσ : ∀ k, IsPosSemidef (σ k))
    (hsupp : ∀ k, 0 < w k → SupportLe (ρ k) (σ k)) :
    SupportLe (cqBlockMat w ρ) (cqBlockMat w σ) := by
  intro v hv0
  have hvRe : ∑ k : κ, w k * (star (fun i => v (k, i)) ⬝ᵥ (σ k *ᵥ fun i => v (k, i))).re = 0 := by
    rw [cqBlockMat_quadForm, Complex.re_sum] at hv0
    simpa [Complex.re_ofReal_mul] using hv0
  have heach := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (hw k) ((hσ k).2 (fun i => v (k, i)))).mp hvRe
  rw [cqBlockMat_quadForm, Complex.re_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Complex.re_ofReal_mul]
  rcases mul_eq_zero.mp (heach k (Finset.mem_univ k)) with hwk | hσk
  · simp [hwk]
  · by_cases hpos : 0 < w k
    · rw [hsupp k hpos (fun i => v (k, i)) hσk, mul_zero]
    · have hzero : w k = 0 := le_antisymm (not_lt.mp hpos) (hw k)
      simp [hzero]

/-- Partial trace over `κ` as a CPTP `KrausChannel κ (κ × n) n`. -/
def partialTraceLeft {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] :
    KrausChannel κ (κ × n) n where
  kraus k := Matrix.of fun i p => if p.1 = k ∧ p.2 = i then 1 else 0
  tp := by
    ext p q
    rcases p with ⟨k₁, i₁⟩
    rcases q with ⟨k₂, i₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    by_cases h12 : k₁ = k₂ ∧ i₁ = i₂
    · have hpq : (k₁, i₁) = (k₂, i₂) := Prod.ext h12.1 h12.2
      rw [if_pos hpq]
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single i₁]
        · simp [h12.1, h12.2]
        · intro i _ hi; simp [Ne.symm hi]
        · intro hi; exact absurd (Finset.mem_univ i₁) hi
      · intro k _ hk; simp [Ne.symm hk]
      · intro hk; exact absurd (Finset.mem_univ k₁) hk
    · have hpq : (k₁, i₁) ≠ (k₂, i₂) := fun h => h12 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      rw [if_neg hpq]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : k₁ = k ∧ i₁ = i
      · have h2 : ¬ (k₂ = k ∧ i₂ = i) := fun h2 => h12 ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        simp [h1, h2]
      · simp [h1]

theorem partialTraceLeft_cqBlockMat {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] (w : κ → ℝ) (A : κ → Matrix n n ℂ) :
    (partialTraceLeft (κ := κ) (n := n)).apply (cqBlockMat w A) =
      ∑ k : κ, (w k : ℂ) • A k := by
  ext i₁ i₂
  simp only [KrausChannel.apply, partialTraceLeft, cqBlockMat, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (k, i₂)]
  · rw [Finset.sum_eq_single (k, i₁)]
    · simp
    · intro p _ hp
      have hp' : ¬ (p.1 = k ∧ p.2 = i₁) := fun h => hp (Prod.ext h.1 h.2)
      simp [hp']
    · intro hp; exact absurd (Finset.mem_univ _) hp
  · intro q _ hq
    have hq' : ¬ (q.1 = k ∧ q.2 = i₂) := fun h => hq (Prod.ext h.1 h.2)
    simp [hq']
  · intro hq; exact absurd (Finset.mem_univ _) hq

noncomputable def cqBlockSpectralWitness {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] (w : κ → ℝ) {A : κ → Matrix n n ℂ}
    (wA : ∀ k, SpectralWitness (A k)) :
    SpectralWitness (cqBlockMat w A) where
  U := Matrix.of fun p q => if p.1 = q.1 then (wA p.1).U p.2 q.2 else 0
  unitary := by
    constructor
    · ext p q
      rcases p with ⟨k₁, i₁⟩
      rcases q with ⟨k₂, i₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Finset.sum_eq_single k₁]
        · have hid : ((wA k₁).Uᴴ * (wA k₁).U) i₁ i₂ = (1 : Matrix n n ℂ) i₁ i₂ := by
            rw [(wA k₁).unitary.1]
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hid
        · intro k _ hk
          refine Finset.sum_eq_zero fun x _ => ?_
          simp [hk]
        · intro hk; exact absurd (Finset.mem_univ k₁) hk
      · have hpq : (k₁, i₁) ≠ (k₂, i₂) := fun h => hk (congrArg Prod.fst h)
        rw [if_neg hpq]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
        by_cases h1 : k = k₁
        · have h2 : k ≠ k₂ := by rw [h1]; exact hk
          simp [h2]
        · simp [h1]
    · ext p q
      rcases p with ⟨k₁, i₁⟩
      rcases q with ⟨k₂, i₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Finset.sum_eq_single k₁]
        · have hid : ((wA k₁).U * (wA k₁).Uᴴ) i₁ i₂ = (1 : Matrix n n ℂ) i₁ i₂ := by
            rw [(wA k₁).unitary.2]
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hid
        · intro k _ hk
          refine Finset.sum_eq_zero fun x _ => ?_
          have hneq : k₁ ≠ k := hk.symm
          simp [hneq]
        · intro hk; exact absurd (Finset.mem_univ k₁) hk
      · have hpq : (k₁, i₁) ≠ (k₂, i₂) := fun h => hk (congrArg Prod.fst h)
        rw [if_neg hpq]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
        by_cases h1 : k₁ = k
        · have h2 : k₂ ≠ k := by rw [← h1]; exact Ne.symm hk
          simp [h2]
        · simp [h1]
  eigs p := w p.1 * (wA p.1).eigs p.2
  decomp := by
    ext p q
    rcases p with ⟨k₁, i₁⟩
    rcases q with ⟨k₂, i₂⟩
    simp only [cqBlockMat, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single k₁]
      · simp only [if_true]
        have hEntry := congrFun (congrFun (wA k₁).decomp i₁) i₂
        rw [Matrix.mul_apply] at hEntry
        simp_rw [Matrix.mul_diagonal] at hEntry
        rw [hEntry, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hLHS : (∑ k : κ, ∑ i : n, (if k₁ = k then (wA k₁).U i₁ i else 0) *
              Matrix.diagonal (fun p : κ × n => ((w p.1 * (wA p.1).eigs p.2 : ℝ) : ℂ)) (k, i) (k₁, x)) =
            (w k₁ : ℂ) * ((wA k₁).U i₁ x * ((wA k₁).eigs x : ℂ)) := by
          rw [Finset.sum_eq_single k₁]
          · rw [Finset.sum_eq_single x]
            · simp [Complex.ofReal_mul]; ring
            · intro i _ hix
              have hne : (k₁, i) ≠ (k₁, x) := fun h => hix (Prod.mk.inj h).2
              rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
            · intro hx; exact absurd (Finset.mem_univ x) hx
          · intro k _ hk
            refine Finset.sum_eq_zero fun i _ => ?_
            have hneq : k₁ ≠ k := hk.symm
            simp [hneq]
          · intro hk; exact absurd (Finset.mem_univ k₁) hk
        rw [hLHS]
        simp only [Matrix.conjTranspose_apply]; ring
      · intro k _ hkne
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [hkne.symm]
      · intro hk; exact absurd (Finset.mem_univ k₁) hk
    · rw [if_neg hk]
      symm
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases h2 : k₂ = k
      · rw [if_pos h2]
        have hcol : ∑ k' : κ, ∑ i' : n,
            (if k₁ = k' then (wA k₁).U i₁ i' else 0) *
              Matrix.diagonal (fun p : κ × n => ((w p.1 * (wA p.1).eigs p.2 : ℝ) : ℂ)) (k', i') (k, x) = 0 := by
          refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun i' _ => ?_
          by_cases h1 : k₁ = k'
          · have hne : (k', i') ≠ (k, x) := by
              intro h
              have hfst : k' = k := (Prod.mk.inj h).1
              exact hk (h1.trans (hfst.trans h2.symm))
            rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
          · simp [h1]
        rw [hcol, zero_mul]
      · simp [h2]

theorem umegakiRelEntMat_cqBlockMat {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ρ σ : κ → DensityState n) (hsupp : ∀ k, 0 < w k → SupportLe (ρ k).mat (σ k).mat) :
    umegakiRelEntMat
        (cqBlockMat_isPosSemidef w hw (fun k => (ρ k).mat) (fun k => (ρ k).psd)).1
        (cqBlockMat_isPosSemidef w hw (fun k => (σ k).mat) (fun k => (σ k).psd)).1 =
      ∑ k : κ, w k * umegakiRelEnt (ρ k) (σ k) := by
  let wρ : ∀ k, SpectralWitness (ρ k).mat := fun k => spectralWitnessOfHermitian (ρ k).isHermitian
  let wσ : ∀ k, SpectralWitness (σ k).mat := fun k => spectralWitnessOfHermitian (σ k).isHermitian
  let wP := cqBlockSpectralWitness w wρ
  let wQ := cqBlockSpectralWitness w wσ
  have hP := cqBlockMat_isPosSemidef w hw (fun k => (ρ k).mat) (fun k => (ρ k).psd)
  have hQ := cqBlockMat_isPosSemidef w hw (fun k => (σ k).mat) (fun k => (σ k).psd)
  rw [umegakiRelEntMat_spectral hP.1 hQ.1 wP wQ, Fintype.sum_prod_type]
  have hW_entry : ∀ k₁ i k₂ j,
      (wP.Uᴴ * wQ.U) (k₁, i) (k₂, j) =
        if k₁ = k₂ then ((wρ k₁).Uᴴ * (wσ k₁).U) i j else 0 := fun k₁ i k₂ j => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, wP, wQ, cqBlockSpectralWitness,
      Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [if_pos rfl, Finset.sum_eq_single k₁]
      · simp
      · intro k _ hkne
        refine Finset.sum_eq_zero fun x _ => ?_
        have hneq : ¬ (k = k₁) := hkne
        simp [hneq]
      · intro hk; exact absurd (Finset.mem_univ k₁) hk
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : k = k₁
      · have h2 : k ≠ k₂ := by rw [h1]; exact hk
        simp [h2]
      · simp [h1]
  calc
    ∑ k₁ : κ, ∑ i : n, ∑ p : κ × n,
        ‖(wP.Uᴴ * wQ.U) (k₁, i) p‖ ^ 2 *
          (wP.eigs (k₁, i) * Real.log (wP.eigs (k₁, i)) -
            wP.eigs (k₁, i) * Real.log (wQ.eigs p))
        = ∑ k₁ : κ, ∑ i : n, ∑ j : n,
            ‖((wρ k₁).Uᴴ * (wσ k₁).U) i j‖ ^ 2 *
              ((w k₁ * (wρ k₁).eigs i) * Real.log (w k₁ * (wρ k₁).eigs i) -
                (w k₁ * (wρ k₁).eigs i) * Real.log (w k₁ * (wσ k₁).eigs j)) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single k₁]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hW_entry k₁ i k₁ j, if_pos rfl]; rfl
          · intro k₂ _ hkne
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hW_entry k₁ i k₂ j, if_neg hkne.symm]
            simp
          · intro hk; exact absurd (Finset.mem_univ k₁) hk
    _ = ∑ k : κ, w k * umegakiRelEnt (ρ k) (σ k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          change _ = w k * umegakiRelEntMat (ρ k).isHermitian (σ k).isHermitian
          rw [umegakiRelEntMat_spectral (ρ k).isHermitian (σ k).isHermitian (wρ k) (wσ k)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hwk : w k = 0
          · simp [hwk]
          · by_cases hW : ((wρ k).Uᴴ * (wσ k).U) i j = 0
            · simp [hW]
            · by_cases hi : (wρ k).eigs i = 0
              · simp [hi]
              · have hi_pos : 0 < (wρ k).eigs i :=
                  lt_of_le_of_ne ((wρ k).eigs_nonneg (ρ k).psd i) (Ne.symm hi)
                have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hwk)
                have hj_pos : 0 < (wσ k).eigs j :=
                  eig_pos_of_overlap (ρ k).psd (σ k).psd (hsupp k hwk_pos) (wρ k) (wσ k) hi_pos hW
                rw [Real.log_mul hwk (ne_of_gt hi_pos), Real.log_mul hwk (ne_of_gt hj_pos)]
                ring

theorem umegakiRelEntMat_eq_of_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B A' B' : Matrix n n ℂ}
    (hA : IsHermitian A) (hB : IsHermitian B) (hA' : IsHermitian A') (hB' : IsHermitian B')
    (eA : A = A') (eB : B = B') :
    umegakiRelEntMat hA hB = umegakiRelEntMat hA' hB' := by
  subst eA eB
  rfl

/-- **Joint Convexity of Umegaki Relative Entropy (`umegakiRelEnt_joint_convex`):**
`D(∑_k w_k ρ_k ‖ ∑_k w_k σ_k) ≤ ∑_k w_k D(ρ_k ‖ σ_k)`, proved directly via DPI on the
classical–quantum block partial-trace channel `partialTraceLeft`. -/
theorem umegakiRelEnt_joint_convex {κ n : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n]
    (w : κ → ℝ) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k, w k = 1)
    (ρ σ : κ → DensityState n) (hsupp : ∀ k, 0 < w k → SupportLe (ρ k).mat (σ k).mat) :
    umegakiRelEnt (DensityState.mix w hw_nonneg hw_sum ρ) (DensityState.mix w hw_nonneg hw_sum σ) ≤
      ∑ k : κ, w k * umegakiRelEnt (ρ k) (σ k) := by
  let P := cqBlockMat w (fun k => (ρ k).mat)
  let Q := cqBlockMat w (fun k => (σ k).mat)
  have hP := cqBlockMat_isPosSemidef w hw_nonneg (fun k => (ρ k).mat) (fun k => (ρ k).psd)
  have hQ := cqBlockMat_isPosSemidef w hw_nonneg (fun k => (σ k).mat) (fun k => (σ k).psd)
  have hsuppPQ : SupportLe P Q :=
    cqBlockMat_supportLe w hw_nonneg _ _ (fun k => (σ k).psd) hsupp
  have hdpi := umegakiRelEntMat_dpi_kraus (partialTraceLeft (κ := κ) (n := n)) hP hQ hsuppPQ
  have hmρ : (partialTraceLeft (κ := κ) (n := n)).apply P =
      (DensityState.mix w hw_nonneg hw_sum ρ).mat :=
    partialTraceLeft_cqBlockMat w (fun k => (ρ k).mat)
  have hmσ : (partialTraceLeft (κ := κ) (n := n)).apply Q =
      (DensityState.mix w hw_nonneg hw_sum σ).mat :=
    partialTraceLeft_cqBlockMat w (fun k => (σ k).mat)
  have heq_mix :
      umegakiRelEntMat (partialTraceLeft.apply_psd hP).1 (partialTraceLeft.apply_psd hQ).1 =
        umegakiRelEnt (DensityState.mix w hw_nonneg hw_sum ρ)
          (DensityState.mix w hw_nonneg hw_sum σ) :=
    umegakiRelEntMat_eq_of_eq (partialTraceLeft.apply_psd hP).1 (partialTraceLeft.apply_psd hQ).1
      (DensityState.mix w hw_nonneg hw_sum ρ).isHermitian
      (DensityState.mix w hw_nonneg hw_sum σ).isHermitian hmρ hmσ
  rw [heq_mix, umegakiRelEntMat_cqBlockMat w hw_nonneg ρ σ hsupp] at hdpi
  exact hdpi

/-- Binary joint convexity specialization on `t * ρ₀ + (1 - t) * ρ₁` vs `t * σ₀ + (1 - t) * σ₁`. -/
theorem umegakiRelEnt_joint_convex_two {n : Type*} [Fintype n] [DecidableEq n]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ρ₀ ρ₁ σ₀ σ₁ : DensityState n)
    (hsupp₀ : SupportLe ρ₀.mat σ₀.mat) (hsupp₁ : SupportLe ρ₁.mat σ₁.mat) :
    let w : Bool → ℝ := fun b => bif b then t else 1 - t
    let hw0 : ∀ b, 0 ≤ w b := fun b => by cases b <;> dsimp [w] <;> linarith
    let hw1 : ∑ b, w b = 1 := by simp [w]
    umegakiRelEnt (DensityState.mix w hw0 hw1 (fun b => bif b then ρ₀ else ρ₁))
        (DensityState.mix w hw0 hw1 (fun b => bif b then σ₀ else σ₁)) ≤
      t * umegakiRelEnt ρ₀ σ₀ + (1 - t) * umegakiRelEnt ρ₁ σ₁ := by
  intro w hw0 hw1
  have h := umegakiRelEnt_joint_convex w hw0 hw1
    (fun b => bif b then ρ₀ else ρ₁) (fun b => bif b then σ₀ else σ₁)
    (fun b _ => by cases b <;> simp [hsupp₀, hsupp₁])
  simpa [w, Fintype.sum_bool, add_comm] using h

end JointConvexity

/-! ## Section 4: Classical KL Downward Recovery & Quantum Pinsker Inequality -/

section ClassicalAndPinsker

noncomputable def diagSpectralWitness {U : Type*} [Fintype U] [DecidableEq U] (f : U → ℝ) :
    SpectralWitness (Matrix.diagonal (fun u : U => (f u : ℂ))) where
  U := 1
  unitary := isUnitary_one
  eigs := f
  decomp := by rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- **Classical KL Downward Recovery (`umegakiRelEnt_diagState_eq_klDiv`):**
On diagonal states `QuantumOperatorLayer.diagState`, Umegaki relative entropy
collapses identically to `QuantumOperatorLayer.klDiv`. -/
theorem umegakiRelEnt_diagState_eq_klDiv {U : Type*} [Fintype U] [DecidableEq U]
    (p q : ObservationalFidelity.FinDist U) (hac : ∀ u, 0 < p.w u → 0 < q.w u) :
    umegakiRelEnt (diagState p) (diagState q) = klDiv p q := by
  have hdp : (diagState p).mat = Matrix.diagonal (fun u => (p.w u : ℂ)) := diagState_mat p
  have hdq : (diagState q).mat = Matrix.diagonal (fun u => (q.w u : ℂ)) := diagState_mat q
  let wp' : SpectralWitness (diagState p).mat :=
    { U := 1, unitary := isUnitary_one, eigs := p.w,
      decomp := by rw [hdp, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] }
  let wq' : SpectralWitness (diagState q).mat :=
    { U := 1, unitary := isUnitary_one, eigs := q.w,
      decomp := by rw [hdq, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] }
  change umegakiRelEntMat (diagState p).isHermitian (diagState q).isHermitian = klDiv p q
  rw [umegakiRelEntMat_spectral (diagState p).isHermitian (diagState q).isHermitian wp' wq']
  unfold klDiv
  refine Finset.sum_congr rfl fun u _ => ?_
  have hW1 : (wp'.Uᴴ * wq'.U) = 1 := by simp [wp', wq']
  rw [hW1, Finset.sum_eq_single u]
  · simp only [Matrix.one_apply_eq, norm_one, one_pow, one_mul]
    by_cases hpu : p.w u = 0
    · change p.w u * Real.log (p.w u) - p.w u * Real.log (q.w u) = if p.w u = 0 then 0 else _
      simp [hpu]
    · rw [if_neg hpu]
      have hp_pos : 0 < p.w u := lt_of_le_of_ne (p.nonneg u) (Ne.symm hpu)
      have hq_pos : 0 < q.w u := hac u hp_pos
      rw [Real.log_div hpu (ne_of_gt hq_pos)]
      ring
  · intro v _ hvu
    simp [Matrix.one_apply_ne hvu.symm]
  · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Lifted `OperationalSpace` commutative recovery via `diagEmbedChannel`. -/
theorem umegakiRelEnt_diagEmbed_eq_klDiv {U : Type*} [Fintype U] [DecidableEq U]
    (p q : ObservationalFidelity.FinDist U) (hac : ∀ u, 0 < p.w u → 0 < q.w u) :
    umegakiRelEnt
        (Models.QuantumL3.stateToDensity
          ((Models.QuantumL3.diagEmbedChannel U).applyState (Models.ClassicalL2.finDistToState p)))
        (Models.QuantumL3.stateToDensity
          ((Models.QuantumL3.diagEmbedChannel U).applyState (Models.ClassicalL2.finDistToState q))) =
      klDiv p q := by
  have heq : ∀ r : ObservationalFidelity.FinDist U,
      Models.QuantumL3.stateToDensity
          ((Models.QuantumL3.diagEmbedChannel U).applyState (Models.ClassicalL2.finDistToState r)) =
        diagState r := fun r => by
    apply DensityState.ext
    simpa [Models.QuantumL3.stateToDensity, Models.QuantumL3.diagEmbedChannel] using
      (diagState_mat r).symm
  rw [heq p, heq q]
  exact umegakiRelEnt_diagState_eq_klDiv p q hac

/-- Eigenbasis 2-outcome Helstrom measurement channel `n → Bool` aligned with `ρ - σ`. -/
noncomputable def helstromMeasChannel {n : Type*} [Fintype n] [DecidableEq n]
    {Δ : Matrix n n ℂ} (w : SpectralWitness Δ) : KrausChannel (Bool × n) n Bool where
  kraus p b j := if b = p.1 ∧ p.1 = decide (0 ≤ w.eigs p.2) then w.Uᴴ p.2 j else 0
  tp := by
    ext j₁ j₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hU : (w.U * w.Uᴴ) j₁ j₂ = (1 : Matrix n n ℂ) j₁ j₂ := by rw [w.unitary.2]
    calc
      ∑ b : Bool, ∑ i : n, ∑ r : Bool,
          star (if r = b ∧ b = decide (0 ≤ w.eigs i) then w.Uᴴ i j₁ else 0) *
            (if r = b ∧ b = decide (0 ≤ w.eigs i) then w.Uᴴ i j₂ else 0)
          = ∑ i : n, w.U j₁ i * w.Uᴴ i j₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (decide (0 ≤ w.eigs i))]
            · rw [Finset.sum_eq_single (decide (0 ≤ w.eigs i))]
              · simp [Matrix.conjTranspose_apply]
              · intro r _ hr
                simp [hr]
              · intro hr; exact absurd (Finset.mem_univ _) hr
            · intro b _ hb
              refine Finset.sum_eq_zero fun r _ => ?_
              have hb' : ¬ (b = decide (0 ≤ w.eigs i)) := hb
              simp [hb']
            · intro hb; exact absurd (Finset.mem_univ _) hb
      _ = (w.U * w.Uᴴ) j₁ j₂ := by rw [Matrix.mul_apply]
      _ = if j₁ = j₂ then 1 else 0 := by
            simpa [Matrix.one_apply] using hU

theorem helstromMeasChannel_apply_diag {n : Type*} [Fintype n] [DecidableEq n]
    {Δ : Matrix n n ℂ} (w : SpectralWitness Δ) (X : Matrix n n ℂ) (b₁ b₂ : Bool) :
    (helstromMeasChannel w).apply X b₁ b₂ =
      if b₁ = b₂ then
        ∑ i : n, if decide (0 ≤ w.eigs i) = b₁ then (w.Uᴴ * X * w.U) i i else 0
      else 0 := by
  simp only [KrausChannel.apply, helstromMeasChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  by_cases h12 : b₁ = b₂
  · subst h12
    rw [if_pos rfl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single b₁]
    · by_cases hi : decide (0 ≤ w.eigs i) = b₁
      · rw [if_pos hi]
        calc
          ∑ j : n, (∑ k : n, (if b₁ = b₁ ∧ b₁ = decide (0 ≤ w.eigs i) then w.Uᴴ i k else 0) * X k j) *
              star (if b₁ = b₁ ∧ b₁ = decide (0 ≤ w.eigs i) then w.Uᴴ i j else 0)
              = ∑ j : n, (∑ k : n, w.Uᴴ i k * X k j) * w.U j i := by
                  simp [hi.symm, Matrix.conjTranspose_apply]
          _ = (w.Uᴴ * X * w.U) i i := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mul_apply]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi' : ¬ (b₁ = decide (0 ≤ w.eigs i)) := fun h => hi h.symm
        simp [hi']
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      have hb' : ¬ (b₁ = b) := hb.symm
      simp [hb']
    · intro hb; exact absurd (Finset.mem_univ b₁) hb
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : b₁ = b ∧ b = decide (0 ≤ w.eigs i)
    · have h2 : ¬ (b₂ = b ∧ b = decide (0 ≤ w.eigs i)) := fun h2 =>
        h12 (h1.1.trans h2.1.symm)
      simp [h2]
    · simp [h1]

theorem helstrom_posSplit_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Δ : Matrix n n ℂ} (w : SpectralWitness Δ) :
    Δ = w.funcApply (fun x => max x 0) - w.funcApply (fun x => max (-x) 0) := by
  have hid : Δ = w.funcApply id := w.funcApply_id.symm
  conv_lhs => rw [hid]
  simp only [SpectralWitness.funcApply]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 1; congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, id_eq]
    have hx : w.eigs i = max (w.eigs i) 0 - max (-(w.eigs i)) 0 := by
      rcases le_total 0 (w.eigs i) with h | h
      · have hneg : -(w.eigs i) ≤ 0 := by linarith
        simp [max_eq_left h, max_eq_right hneg]
      · have hneg : 0 ≤ -(w.eigs i) := by linarith
        simp [max_eq_right h, max_eq_left hneg]
    rw [← Complex.ofReal_sub]
    exact congrArg (fun r : ℝ => (r : ℂ)) hx
  · simp [Matrix.diagonal_apply_ne _ hij]

theorem traceDist_le_helstrom_pos_trace {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) :
    let w := spectralWitnessOfHermitian (ρ.sub_isHermitian σ)
    traceDist ρ σ ≤ ∑ i : n, max (w.eigs i) 0 := by
  intro w
  let Ppos := w.funcApply (fun x => max x 0)
  let Qneg := w.funcApply (fun x => max (-x) 0)
  have hP_psd : IsPosSemidef Ppos := w.funcApply_psd (fun i => le_max_right _ _)
  have hQ_psd : IsPosSemidef Qneg := w.funcApply_psd (fun i => le_max_right _ _)
  have hsplit : ρ.mat - σ.mat = Ppos - Qneg := helstrom_posSplit_eq w
  have htrP : Ppos.trace.re = ∑ i : n, max (w.eigs i) 0 := by
    rw [w.trace_funcApply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have htrQ : Qneg.trace.re = ∑ i : n, max (-(w.eigs i)) 0 := by
    rw [w.trace_funcApply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hPQ_eq : Ppos.trace.re = Qneg.trace.re := by
    have htr0 : (ρ.mat - σ.mat).trace.re = 0 := by
      rw [Matrix.trace_sub, Complex.sub_re, ρ.trace_re, σ.trace_re, sub_self]
    rw [hsplit, Matrix.trace_sub, Complex.sub_re] at htr0
    linarith
  have hnorm : traceNormSplit (ρ.mat - σ.mat) ≤ 2 * Ppos.trace.re := by
    have hle := traceNormSplit_le_of_split hP_psd hQ_psd hsplit
    linarith
  unfold traceDist
  linarith [htrP]

noncomputable def helstromMeas_finDist_support {n : Type*} [Fintype n] [DecidableEq n]
    {Δ : Matrix n n ℂ} (w : SpectralWitness Δ)
    (ρ : DensityState n) :
    ObservationalFidelity.FinDist Bool where
  w b := (((helstromMeasChannel w).apply ρ.mat) b b).re
  nonneg b := by
    have hpsd := (helstromMeasChannel w).apply_psd ρ.psd
    have hq := hpsd.2 (fun b' => if b' = b then 1 else 0)
    have hEq : star (fun b' => if b' = b then (1 : ℂ) else 0) ⬝ᵥ
        ((helstromMeasChannel w).apply ρ.mat *ᵥ (fun b' => if b' = b then 1 else 0)) =
        ((helstromMeasChannel w).apply ρ.mat) b b := by
      simp [dotProduct, Matrix.mulVec]
    simpa [hEq] using hq
  sum_eq_one := by
    have htr := (helstromMeasChannel w).apply_trace ρ.mat
    have hre := congrArg Complex.re htr
    rw [ρ.trace_re] at hre
    simpa [Matrix.trace, Complex.re_sum] using hre

theorem helstromMeas_applyDensity_eq_diagState {n : Type*} [Fintype n] [DecidableEq n]
    {Δ : Matrix n n ℂ} (w : SpectralWitness Δ) (ρ : DensityState n) :
    (helstromMeasChannel w).applyDensity ρ =
      diagState (helstromMeas_finDist_support w ρ) := by
  apply DensityState.ext
  rw [diagState_mat]
  ext b₁ b₂
  change ((helstromMeasChannel w).apply ρ.mat) b₁ b₂ =
    (Matrix.diagonal (fun b => ((((helstromMeasChannel w).apply ρ.mat) b b).re : ℂ))) b₁ b₂
  by_cases h12 : b₁ = b₂
  · subst h12
    simp only [Matrix.diagonal_apply_eq]
    have him : (((helstromMeasChannel w).apply ρ.mat) b₁ b₁).im = 0 := by
      have hh := (helstromMeasChannel w).apply_isHermitian ρ.isHermitian
      have hq := hh.quadForm_im_zero (fun b' => if b' = b₁ then 1 else 0)
      have hEq : star (fun b' => if b' = b₁ then (1 : ℂ) else 0) ⬝ᵥ
          ((helstromMeasChannel w).apply ρ.mat *ᵥ (fun b' => if b' = b₁ then 1 else 0)) =
          ((helstromMeasChannel w).apply ρ.mat) b₁ b₁ := by
        simp [dotProduct, Matrix.mulVec]
      simpa [hEq] using hq
    exact Complex.ext rfl him
  · rw [Matrix.diagonal_apply_ne _ h12, helstromMeasChannel_apply_diag, if_neg h12]

/-- **Quantum Pinsker Inequality (`two_mul_traceDist_sq_le_umegakiRelEnt`):**
`2 * traceDist ρ σ ^ 2 ≤ D(ρ ‖ σ)` for all density states with `SupportLe ρ.mat σ.mat`,
proved by Helstrom 2-outcome projective measurement DPI + classical `binary_pinsker`. -/
theorem two_mul_traceDist_sq_le_umegakiRelEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportLe ρ.mat σ.mat) :
    2 * traceDist ρ σ ^ 2 ≤ umegakiRelEnt ρ σ := by
  let w := spectralWitnessOfHermitian (ρ.sub_isHermitian σ)
  let Φ := helstromMeasChannel w
  have hDPI := umegakiRelEnt_dpi_kraus Φ ρ σ hsupp
  let p := helstromMeas_finDist_support w ρ
  let q := helstromMeas_finDist_support w σ
  have hp_eq : Φ.applyDensity ρ = diagState p := helstromMeas_applyDensity_eq_diagState w ρ
  have hq_eq : Φ.applyDensity σ = diagState q := helstromMeas_applyDensity_eq_diagState w σ
  have hsupp_pq : ∀ b : Bool, 0 < p.w b → 0 < q.w b := by
    intro b hb_pos
    by_contra hq_nonpos
    have hq0 : q.w b = 0 := le_antisymm (not_lt.mp hq_nonpos) (q.nonneg b)
    let v : Bool → ℂ := fun b' => if b' = b then 1 else 0
    have hv_σ : (star v ⬝ᵥ (Φ.apply σ.mat *ᵥ v)).re = 0 := by
      have hEq : star v ⬝ᵥ (Φ.apply σ.mat *ᵥ v) = (Φ.apply σ.mat) b b := by
        simp [v, dotProduct, Matrix.mulVec]
      rw [hEq]
      exact hq0
    have hsupp' : SupportLe (Φ.apply ρ.mat) (Φ.apply σ.mat) :=
      supportLe_kraus_apply Φ ρ.psd σ.psd hsupp
    have hv_ρ := hsupp' v hv_σ
    have hEqρ : star v ⬝ᵥ (Φ.apply ρ.mat *ᵥ v) = (Φ.apply ρ.mat) b b := by
      simp [v, dotProduct, Matrix.mulVec]
    have hp0 : p.w b = 0 := by
      change ((Φ.apply ρ.mat) b b).re = 0
      rw [← hEqρ]
      exact hv_ρ
    linarith
  have hkl : umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = klDiv p q := by
    rw [hp_eq, hq_eq]
    exact umegakiRelEnt_diagState_eq_klDiv p q hsupp_pq
  let a := p.w true
  let b := q.w true
  have ha_false : p.w false = 1 - a := by
    have hs := p.sum_eq_one
    rw [Fintype.sum_bool] at hs
    dsimp [a]; linarith
  have hb_false : q.w false = 1 - b := by
    have hs := q.sum_eq_one
    rw [Fintype.sum_bool] at hs
    dsimp [b]; linarith
  have hbin : 2 * (a - b) ^ 2 ≤ klDiv p q := by
    have hb_in : 2 * (a - b) ^ 2 ≤
        (if a = 0 then 0 else a * Real.log (a / b)) +
          (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) :=
      binary_pinsker a b (p.nonneg true)
        (by linarith [p.nonneg false, ha_false])
        (q.nonneg true)
        (by linarith [q.nonneg false, hb_false])
        (hsupp_pq true)
        (by rw [← ha_false, ← hb_false]; exact hsupp_pq false)
    have hkl_expand : klDiv p q =
        (if a = 0 then 0 else a * Real.log (a / b)) +
          (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
      unfold klDiv
      rw [Fintype.sum_bool, ha_false, hb_false]
    linarith
  have hdiff : a - b = ∑ i : n, max (w.eigs i) 0 := by
    have hsub : (Φ.apply (ρ.mat - σ.mat)) true true =
        (Φ.apply ρ.mat) true true - (Φ.apply σ.mat) true true := by
      have hlin := Φ.apply_sub ρ.mat σ.mat
      exact congrFun (congrFun hlin true) true
    have ha_b : a - b = ((Φ.apply (ρ.mat - σ.mat)) true true).re := by
      dsimp [a, b, p, q, helstromMeas_finDist_support]
      rw [hsub, Complex.sub_re]
    rw [ha_b, helstromMeasChannel_apply_diag, if_pos rfl]
    have hdiag_eigs : ∀ i : n, (w.Uᴴ * (ρ.mat - σ.mat) * w.U) i i = (w.eigs i : ℂ) := fun i => by
      have hd : w.Uᴴ * (ρ.mat - σ.mat) * w.U = Matrix.diagonal (fun k => (w.eigs k : ℂ)) := by
        calc
          w.Uᴴ * (ρ.mat - σ.mat) * w.U
              = w.Uᴴ * (w.U * Matrix.diagonal (fun k => (w.eigs k : ℂ)) * w.Uᴴ) * w.U := by
                  congr 1; congr 1; exact w.decomp
          _ = (w.Uᴴ * w.U) * Matrix.diagonal (fun k => (w.eigs k : ℂ)) * (w.Uᴴ * w.U) := by
                  simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun k => (w.eigs k : ℂ)) := by
                  rw [w.unitary.1, Matrix.one_mul, Matrix.mul_one]
      rw [hd, Matrix.diagonal_apply_eq]
    simp_rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 ≤ w.eigs i
    · simp [hi, hdiag_eigs i]
    · have hlt : w.eigs i < 0 := lt_of_not_ge hi
      simp [hi, max_eq_right (le_of_lt hlt)]
  have htd_le : traceDist ρ σ ≤ a - b := by
    rw [hdiff]
    exact traceDist_le_helstrom_pos_trace ρ σ
  have htd_nonneg : 0 ≤ traceDist ρ σ := by
    unfold traceDist
    exact mul_nonneg (by norm_num) (traceNormSplit_nonneg _)
  have hsq : traceDist ρ σ ^ 2 ≤ (a - b) ^ 2 :=
    pow_le_pow_left₀ htd_nonneg htd_le 2
  linarith

/-- **`OperationalSpace` Quantum Base-Norm Pinsker Bridge (`two_mul_baseDist_sq_le_umegakiRelEnt`):**
`2 * baseDist(ρ, σ)^2 ≤ D(ρ ‖ σ)` directly in `OperationalSpace.Models.QuantumL3.quantumBaseNormSpace n`. -/
theorem two_mul_baseDist_sq_le_umegakiRelEnt {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) (hsupp : SupportLe ρ.mat σ.mat) :
    2 * ((Models.QuantumL3.quantumBaseNormSpace n).baseDist
      (Models.QuantumL3.densityToState ρ).val (Models.QuantumL3.densityToState σ).val) ^ 2 ≤
      umegakiRelEnt ρ σ := by
  rw [Models.QuantumL3.quantum_baseDist_eq_traceDist]
  exact two_mul_traceDist_sq_le_umegakiRelEnt ρ σ hsupp

end ClassicalAndPinsker

/-! ## Section 5: Composition, Concrete Witnesses, Support-Domination Wall, & Firewall 2 -/

section WitnessesAndWalls

/-- **Composition DPI (`umegakiRelEnt_dpi_kraus_comp`):**
Data processing iterates under `KrausChannel.comp Ψ Φ`. -/
theorem umegakiRelEnt_dpi_kraus_comp {ι ι' m n p : Type*} [Fintype ι] [Fintype ι']
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (Ψ : KrausChannel ι' n p) (Φ : KrausChannel ι m n)
    (ρ σ : DensityState m) (hsupp : SupportLe ρ.mat σ.mat) :
    umegakiRelEnt ((Ψ.comp Φ).applyDensity ρ) ((Ψ.comp Φ).applyDensity σ) ≤ umegakiRelEnt ρ σ :=
  umegakiRelEnt_dpi_kraus (Ψ.comp Φ) ρ σ hsupp

theorem ket0Vec_norm : star (![(1 : ℂ), 0]) ⬝ᵥ ![(1 : ℂ), 0] = 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem ket1Vec_norm : star (![(0 : ℂ), 1]) ⬝ᵥ ![(0 : ℂ), 1] = 1 := by
  simp [dotProduct, Fin.sum_univ_two]

noncomputable def ket0Qubit : DensityState (Fin 2) :=
  DensityState.pure ![1, 0] ket0Vec_norm

noncomputable def ket1Qubit : DensityState (Fin 2) :=
  DensityState.pure ![0, 1] ket1Vec_norm

def qubitDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ObservationalFidelity.FinDist (Fin 2) where
  w := ![p, 1 - p]
  nonneg i := by fin_cases i <;> simp <;> linarith
  sum_eq_one := by simp [Fin.sum_univ_two]

noncomputable def biasedQubitDiag (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DensityState (Fin 2) :=
  diagState (qubitDist p hp0 hp1)

theorem biasedQubitDiag_isPosDef {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsPosDef (biasedQubitDiag p (le_of_lt hp0) (le_of_lt hp1)).mat := by
  have hpos : ∀ i : Fin 2, 0 < (qubitDist p (le_of_lt hp0) (le_of_lt hp1)).w i := by
    intro i; fin_cases i <;> simp [qubitDist, hp0, sub_pos.mpr hp1]
  rw [biasedQubitDiag, diagState_mat]
  exact IsPosDef.diagonal hpos

theorem inv_sqrt_two_sq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]

theorem inv_sqrt_two_sq_C :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, inv_sqrt_two_sq]
  norm_num

theorem inv_sqrt_two_inv_C :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← mul_inv, h]

/-- **Non-Commuting Positive Quantum Witness (`umegaki_noncommuting_qubit_pos`):**
`plusState` (`|+⟩⟨+|`) and `diag(3/4, 1/4)` do not commute, the reference state is positive definite,
and `0 < D(|+⟩⟨+| ‖ diag(3/4, 1/4))`. -/
theorem umegaki_noncommuting_qubit_pos :
    let σ := biasedQubitDiag (3 / 4 : ℝ) (by norm_num) (by norm_num)
    plusState.mat * σ.mat ≠ σ.mat * plusState.mat ∧
    IsPosDef σ.mat ∧
    0 < umegakiRelEnt plusState σ := by
  let σ := biasedQubitDiag (3 / 4 : ℝ) (by norm_num) (by norm_num)
  have hσ_pd : IsPosDef σ.mat := biasedQubitDiag_isPosDef (by norm_num) (by norm_num)
  have hσ_mat : σ.mat = Matrix.diagonal (fun i => ((qubitDist (3 / 4) (by norm_num) (by norm_num)).w i : ℂ)) :=
    diagState_mat _
  have hp01 : plusState.mat 0 1 = (1 / 2 : ℂ) := by
    rw [plusState_mat_eq, projXPlus]
    simp
  have hnc : plusState.mat * σ.mat ≠ σ.mat * plusState.mat := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hσ_mat] at h01
    have hpl : (plusState.mat * Matrix.diagonal (fun i => ((qubitDist (3 / 4) (by norm_num) (by norm_num)).w i : ℂ))) 0 1 =
        (1 / 8 : ℂ) := by
      rw [Matrix.mul_diagonal]
      simp [qubitDist, hp01]; norm_num
    have hpr : (Matrix.diagonal (fun i => ((qubitDist (3 / 4) (by norm_num) (by norm_num)).w i : ℂ)) * plusState.mat) 0 1 =
        (3 / 8 : ℂ) := by
      rw [Matrix.diagonal_mul]
      simp [qubitDist, hp01]; norm_num
    rw [hpl, hpr] at h01
    norm_num at h01
  have hne : plusState ≠ σ := by
    intro heq
    have h01 := congrArg (fun d : DensityState (Fin 2) => d.mat 0 1) heq
    dsimp only at h01
    have hs01 : σ.mat 0 1 = 0 := by
      rw [hσ_mat, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    rw [hp01, hs01] at h01
    norm_num at h01
  have hsupp := supportLe_of_posDef plusState.mat hσ_pd
  have hnonneg := umegakiRelEnt_nonneg plusState σ hsupp
  have hnz : umegakiRelEnt plusState σ ≠ 0 := by
    intro h0
    exact hne ((umegakiRelEnt_eq_zero_iff plusState σ hsupp).mp h0)
  exact ⟨hnc, hσ_pd, lt_of_le_of_ne hnonneg (Ne.symm hnz)⟩

/-- Complete depolarizing qubit Kraus channel `X ↦ (Tr X / 2) I_2`. -/
noncomputable def completeDepolarizingQubit : KrausChannel (Fin 2 × Fin 2) (Fin 2) (Fin 2) where
  kraus p := ((1 / Real.sqrt 2 : ℝ) : ℂ) • Models.QuantumL3.elemMat p.1 p.2
  tp := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Models.QuantumL3.elemMat, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, Complex.conj_ofReal, inv_sqrt_two_inv_C] <;>
      ring

theorem completeDepolarizingQubit_applyDensity (ρ : DensityState (Fin 2)) :
    completeDepolarizingQubit.applyDensity ρ = DensityState.maxMixed (Fin 2) := by
  apply DensityState.ext
  have htr : ρ.mat 0 0 + ρ.mat 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using ρ.trace_one
  ext a b
  change (completeDepolarizingQubit.apply ρ.mat) a b = (DensityState.maxMixed (Fin 2)).mat a b
  fin_cases a <;> fin_cases b <;>
    simp [KrausChannel.apply, completeDepolarizingQubit, DensityState.maxMixed,
      Models.QuantumL3.elemMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ.mat 0 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ.mat 1 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (ρ.mat 0 0 + ρ.mat 1 1) := by ring
      _ = (2 : ℂ)⁻¹ * 1 := by rw [inv_sqrt_two_inv_C, htr]
      _ = (2 : ℂ)⁻¹ := mul_one _
  · calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ.mat 0 0 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ.mat 1 1 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (ρ.mat 0 0 + ρ.mat 1 1) := by ring
      _ = (2 : ℂ)⁻¹ * 1 := by rw [inv_sqrt_two_inv_C, htr]
      _ = (2 : ℂ)⁻¹ := mul_one _

/-- **Strict-Contraction Witness (`umegaki_strict_contraction_witness`):**
`D(Φ_dep(|0⟩⟨0|) ‖ Φ_dep(I/2)) = 0 < log 2 = D(|0⟩⟨0| ‖ I/2)`. -/
theorem umegaki_strict_contraction_witness :
    let Φ := completeDepolarizingQubit
    let ρ := ket0Qubit
    let σ := DensityState.maxMixed (Fin 2)
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) < umegakiRelEnt ρ σ ∧
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = 0 ∧
    umegakiRelEnt ρ σ = Real.log 2 := by
  let Φ := completeDepolarizingQubit
  let ρ := ket0Qubit
  let σ := DensityState.maxMixed (Fin 2)
  have h1 : umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = 0 := by
    rw [completeDepolarizingQubit_applyDensity ρ, completeDepolarizingQubit_applyDensity σ]
    exact umegakiRelEnt_self σ
  have hρ_diag : ρ = diagState (qubitDist 1 (by norm_num) (by norm_num)) := by
    apply DensityState.ext
    rw [diagState_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, ket0Qubit, DensityState.pure, qubitDist]
  have hσ_diag : σ = diagState (qubitDist (1 / 2) (by norm_num) (by norm_num)) := by
    apply DensityState.ext
    rw [diagState_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [σ, DensityState.maxMixed, qubitDist]; try norm_num)
  have h2 : umegakiRelEnt ρ σ = Real.log 2 := by
    rw [hρ_diag, hσ_diag, umegakiRelEnt_diagState_eq_klDiv _ _ (fun i _ => by
      fin_cases i
      · simp [qubitDist]
      · simp [qubitDist]; norm_num)]
    unfold klDiv
    rw [Fin.sum_univ_two]
    simp [qubitDist]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨by linarith, h1, h2⟩

/-- Amplitude-damping qubit Kraus channel at damping parameter `p = 1/2`. -/
noncomputable def amplitudeDampingHalf : KrausChannel (Fin 2) (Fin 2) (Fin 2) where
  kraus k :=
    bif k == 0 then Matrix.diagonal ![1, ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    else ((1 / Real.sqrt 2 : ℝ) : ℂ) • Models.QuantumL3.elemMat 0 1
  tp := by
    ext i j
    rw [Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Models.QuantumL3.elemMat, Matrix.one_apply, cond_true, beq_self_eq_true]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
    · rw [inv_sqrt_two_inv_C]
      norm_num

theorem amplitudeDampingHalf_ket0 :
    amplitudeDampingHalf.applyDensity ket0Qubit = ket0Qubit := by
  apply DensityState.ext
  ext i j
  change (amplitudeDampingHalf.apply ket0Qubit.mat) i j = ket0Qubit.mat i j
  simp only [KrausChannel.apply, amplitudeDampingHalf, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [ket0Qubit, DensityState.pure, Models.QuantumL3.elemMat,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem amplitudeDampingHalf_ket1 :
    amplitudeDampingHalf.applyDensity ket1Qubit = DensityState.maxMixed (Fin 2) := by
  apply DensityState.ext
  ext i j
  change (amplitudeDampingHalf.apply ket1Qubit.mat) i j = (DensityState.maxMixed (Fin 2)).mat i j
  simp only [KrausChannel.apply, amplitudeDampingHalf, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [ket1Qubit, DensityState.pure, DensityState.maxMixed, Models.QuantumL3.elemMat,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    exact inv_sqrt_two_inv_C

/-- **Sharp Support-Domination Necessity Wall (`supportLe_necessary_countermodel`):**
Rule 2 hypothesis necessity: dropping `SupportLe ρ.mat σ.mat` breaks finite matrix `umegakiRelEnt`
DPI because Mathlib's totalized `Real.log 0 = 0` yields `D(|0⟩⟨0| ‖ |1⟩⟨1|) = 0 < log 2 = D(Φ_ad(|0⟩⟨0|) ‖ Φ_ad(|1⟩⟨1|))`
for the CPTP amplitude-damping channel `amplitudeDampingHalf`. -/
theorem supportLe_necessary_countermodel :
    let Φ := amplitudeDampingHalf
    let ρ := ket0Qubit
    let σ := ket1Qubit
    ¬ SupportLe ρ.mat σ.mat ∧
    umegakiRelEnt ρ σ = 0 ∧
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = Real.log 2 ∧
    umegakiRelEnt ρ σ < umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) := by
  let Φ := amplitudeDampingHalf
  let ρ := ket0Qubit
  let σ := ket1Qubit
  have hno : ¬ SupportLe ρ.mat σ.mat := by
    intro hsupp
    have hvσ : (star (![(1 : ℂ), 0]) ⬝ᵥ (σ.mat *ᵥ ![(1 : ℂ), 0])).re = 0 := by
      simp [σ, ket1Qubit, DensityState.pure, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hvρ := hsupp ![(1 : ℂ), 0] hvσ
    simp [ρ, ket0Qubit, DensityState.pure, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hvρ
  have hρ_diag : ρ = diagState (qubitDist 1 (by norm_num) (by norm_num)) := by
    apply DensityState.ext; rw [diagState_mat]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, ket0Qubit, DensityState.pure, qubitDist]
  have hσ_diag : σ = diagState (qubitDist 0 (by norm_num) (by norm_num)) := by
    apply DensityState.ext; rw [diagState_mat]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, ket1Qubit, DensityState.pure, qubitDist]
  have hbefore : umegakiRelEnt ρ σ = 0 := by
    let wρ : SpectralWitness ρ.mat :=
      { U := 1, unitary := isUnitary_one, eigs := ![1, 0],
        decomp := by
          rw [hρ_diag, diagState_mat, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
          ext i j; fin_cases i <;> fin_cases j <;> simp [qubitDist] }
    let wσ : SpectralWitness σ.mat :=
      { U := 1, unitary := isUnitary_one, eigs := ![0, 1],
        decomp := by
          rw [hσ_diag, diagState_mat, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
          ext i j; fin_cases i <;> fin_cases j <;> simp [qubitDist] }
    change umegakiRelEntMat ρ.isHermitian σ.isHermitian = 0
    rw [umegakiRelEntMat_spectral ρ.isHermitian σ.isHermitian wρ wσ]
    have hW : (wρ.Uᴴ * wσ.U) = 1 := by simp [wρ, wσ]
    rw [hW]
    simp [Fin.sum_univ_two, wρ, wσ, Real.log_zero, Real.log_one]
  have hafter : umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) = Real.log 2 := by
    rw [amplitudeDampingHalf_ket0, amplitudeDampingHalf_ket1]
    exact umegaki_strict_contraction_witness.2.2
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨hno, hbefore, hafter, by linarith⟩

/-- **Firewall 2 (`umegaki_dpi_firewall`):**
Even holding full finite-dimensional CPTP Umegaki DPI and Quantum Pinsker across all finite
spaces `(Fin m, Fin n)` and `SupportLe` pairs (unconditionally on `Unit` with no vacuous branch),
the formal dynamical law never entails `Becoming.Unrestricted`, instantiated via
`OperationalSpace.metaethical_firewall_universal`. -/
theorem umegaki_dpi_firewall {Pos F : Type} (p : Pos) (f : F)
    (adverse : Pos → Nat → F → Prop) (hadverse : ¬ Becoming.Unrestricted adverse) :
    ¬ (∀ (_ : Unit) (sig : Pos → Nat → F → Prop),
        ((∀ (ι m n : Nat) (Φ : KrausChannel (Fin ι) (Fin m) (Fin n))
            (ρ σ : DensityState (Fin m)),
            SupportLe ρ.mat σ.mat →
            umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ) ∧
          (∀ (n : Nat) (ρ σ : DensityState (Fin n)),
            SupportLe ρ.mat σ.mat → 2 * traceDist ρ σ ^ 2 ≤ umegakiRelEnt ρ σ)) →
        Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted adverse := by
  let w : MetaethicalFirewallWitness Pos F Unit :=
    { Law := fun _ =>
        (∀ (ι m n : Nat) (Φ : KrausChannel (Fin ι) (Fin m) (Fin n))
            (ρ σ : DensityState (Fin m)),
            SupportLe ρ.mat σ.mat →
            umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ) ∧
        (∀ (n : Nat) (ρ σ : DensityState (Fin n)),
            SupportLe ρ.mat σ.mat → 2 * traceDist ρ σ ^ 2 ≤ umegakiRelEnt ρ σ)
      d := ()
      holds := ⟨fun _ _ _ Φ ρ σ hsupp => umegakiRelEnt_dpi_kraus Φ ρ σ hsupp,
        fun _ ρ σ hsupp => two_mul_traceDist_sq_le_umegakiRelEnt ρ σ hsupp⟩
      p := p
      f := f
      adverseEval := adverse
      notUnrestricted := hadverse }
  exact OperationalSpace.metaethical_firewall_universal w

end WitnessesAndWalls

end UmegakiDPI
