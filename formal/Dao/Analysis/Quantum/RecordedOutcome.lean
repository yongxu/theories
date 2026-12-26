import Dao.Analysis.Quantum.QuantumRelativeEntropy

/-!
# Forgetting an outcome and conditioning on it

Regard a finite Kraus decomposition as an instrument with one operator per
recorded outcome. Different decompositions of the same unread channel can
give different records. The conditional state requires a positive weight.

This recovers the Lüders result of CFP2, ProjectionTaxonomy, stage 4. We
bound every binary test on the output. A surviving record attains the bound.
A reset can preserve all the outcome probabilities while erasing that record.

**Main theorem.** `ludersGap`: for any binary effect on the output of a Kraus instrument, the
difference between the unread output and the state conditioned on label `k` is at most
`1 - (law Φ ρ).w k`, and is attained when the record stays distinguishable.
-/

noncomputable section
namespace Dao.Analysis.Quantum.RecordedOutcome

open Dao.Analysis.Quantum.QuantumRelativeEntropy
open Dao.Analysis.Probability.Divergences
open scoped Matrix MatrixOrder ComplexOrder

variable {ι m n : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (Φ : KrausChannel ι m n) (ρ : DensityState m) (k : ι)

/-- The subnormalized output on seeing label `k`. -/
def block : Matrix n n ℂ := Φ.kraus k * ρ.mat * (Φ.kraus k)ᴴ

theorem blockPos : (block Φ ρ k).PosSemidef :=
  ρ.psd.mul_mul_conjTranspose_same _

/-- The trace of each block gives its outcome probability. -/
def law : FinDist ι where
  w i := (block Φ ρ i).trace.re
  nonneg i := (Complex.nonneg_iff.mp (blockPos Φ ρ i).trace_nonneg).1
  sumEqOne := by
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    change (Φ.applyDensity ρ).mat.trace.re = 1
    rw [(Φ.applyDensity ρ).traceOne, Complex.one_re]

theorem blockTrace : (block Φ ρ k).trace = ((law Φ ρ).w k : ℂ) :=
  (Complex.re_eq_ofReal_of_isSelfAdjoint (blockPos Φ ρ k).trace_nonneg.isSelfAdjoint).mp rfl

variable (hp : 0 < (law Φ ρ).w k)

/-- Normalization uses the observed label. -/
def given : DensityState n where
  mat := (((law Φ ρ).w k : ℂ)⁻¹) • block Φ ρ k
  psd := by
    rw [← Complex.ofReal_inv]
    exact (blockPos Φ ρ k).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hp.le))
  traceOne := by
    rw [Matrix.trace_smul, smul_eq_mul, blockTrace, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem weighted : ((law Φ ρ).w k : ℂ) • (given Φ ρ k hp).mat = block Φ ρ k := by
  simp only [given, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_smul]

private theorem remainder :
    ((Φ.applyDensity ρ).mat - block Φ ρ k).PosSemidef ∧
    ((Φ.applyDensity ρ).mat - block Φ ρ k).trace = ((1 - (law Φ ρ).w k : ℝ) : ℂ) := by
  constructor
  · exact Matrix.le_iff.mp (Finset.single_le_sum
      (f := block Φ ρ) (fun i _ => (blockPos Φ ρ i).nonneg) (Finset.mem_univ k))
  · rw [Matrix.trace_sub, (Φ.applyDensity ρ).traceOne, blockTrace,
      Complex.ofReal_sub, Complex.ofReal_one]

/-- Absolute gap in the yes probabilities for a test on the output. -/
def gap (σ τ : DensityState n) (M : Matrix n n ℂ) : ℝ :=
  |(M * σ.mat).trace.re - (M * τ.mat).trace.re|

/-- Every test is bounded by the probability of all the other labels,
whether or not the output keeps a readable record. -/
theorem gapLe (M : Matrix n n ℂ) (hM : M ∈ Set.Icc 0 1) :
    gap (Φ.applyDensity ρ) (given Φ ρ k hp) M ≤ 1 - (law Φ ρ).w k := by
  obtain ⟨hR, tr⟩ := remainder Φ ρ k
  have h := KrausChannel.readBounds hR hM
  rw [tr, Complex.ofReal_re, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    ← weighted Φ ρ k hp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at h
  have b := KrausChannel.readBounds (given Φ ρ k hp).psd hM
  rw [(given Φ ρ k hp).traceOne, Complex.one_re] at b
  have r := h.1.trans h.2
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg r (sub_nonneg.mpr b.2)],
    by nlinarith [mul_nonneg r b.1]⟩

/-- If the output can still flag this outcome, its flag is an optimal test.
The maximum is the operational trace distance. -/
theorem recorded (E : Matrix n n ℂ) (he : E ∈ Set.Icc 0 1)
    (keep : E * Φ.kraus k = Φ.kraus k) (erase : ∀ i, i ≠ k → E * Φ.kraus i = 0) :
    gap (Φ.applyDensity ρ) (given Φ ρ k hp) E = 1 - (law Φ ρ).w k ∧
    IsGreatest (gap (Φ.applyDensity ρ) (given Φ ρ k hp) '' Set.Icc 0 1) (1 - (law Φ ρ).w k) ∧
    (Φ.applyDensity ρ = given Φ ρ k hp ↔ (law Φ ρ).w k = 1) := by
  have e : E * block Φ ρ k = block Φ ρ k := by
    rw [block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, keep]
  have whole : E * (Φ.applyDensity ρ).mat = block Φ ρ k := by
    change E * (∑ i, block Φ ρ i) = _
    rw [Matrix.mul_sum, Finset.sum_eq_single k]
    · exact e
    · intro i _ hi
      rw [block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, erase i hi, Matrix.zero_mul, Matrix.zero_mul]
    · simp
  have selected : E * (given Φ ρ k hp).mat = (given Φ ρ k hp).mat := by
    simp only [given, Matrix.mul_smul, e]
  have hit : (E * (Φ.applyDensity ρ).mat).trace.re = (law Φ ρ).w k := by rw [whole]; rfl
  have certain : (E * (given Φ ρ k hp).mat).trace.re = 1 := by
    rw [selected, (given Φ ρ k hp).traceOne, Complex.one_re]
  have optimal : gap (Φ.applyDensity ρ) (given Φ ρ k hp) E = 1 - (law Φ ρ).w k := by
    have h := (KrausChannel.readBounds (Φ.applyDensity ρ).psd he).2
    rw [hit, (Φ.applyDensity ρ).traceOne, Complex.one_re] at h
    rw [gap, hit, certain, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  refine ⟨optimal, ⟨⟨E, he, optimal⟩, ?_⟩, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact gapLe Φ ρ k hp M hM
  · constructor
    · intro h
      rw [← hit, h, certain]
    · intro h
      obtain ⟨hR, tr⟩ := remainder Φ ρ k
      rw [h, sub_self, Complex.ofReal_zero] at tr
      apply DensityState.ext
      rw [sub_eq_zero.mp (hR.trace_eq_zero_iff.mp tr), ← weighted Φ ρ k hp, h,
        Complex.ofReal_one, one_smul]

variable (P : ι → Matrix n n ℂ) (proj : ∀ i, IsStarProjection (P i)) (complete : ∑ i, P i = 1)

/-- Each Kraus operator is the corresponding outcome projector. -/
def luders : KrausChannel ι n n where
  kraus := P
  tp := by
    refine Eq.trans (Finset.sum_congr rfl ?_) complete
    intro i _
    rw [← Matrix.star_eq_conjTranspose, (proj i).isSelfAdjoint.star_eq, (proj i).isIdempotentElem]

theorem ludersWeight (σ : DensityState n) (i : ι) :
    (law (luders P proj complete) σ).w i = (P i * σ.mat).trace.re := by
  change (P i * σ.mat * (P i)ᴴ).trace.re = _
  rw [← Matrix.star_eq_conjTranspose, (proj i).isSelfAdjoint.star_eq,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, (proj i).isIdempotentElem]

include proj complete in
/-- Completeness of the projections already forces orthogonality. -/
theorem orthogonal (i j : ι) (hne : j ≠ i) : P i * P j = 0 := by
  classical
  have hj : P j ≤ 1 - P i := by
    rw [← complete, ← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact Finset.single_le_sum (fun k _ => (proj k).nonneg)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  have h := star_right_conjugate_le_conjugate hj (P i)
  rw [(proj i).mul_one_sub_self, zero_mul] at h
  have hzero : P i * P j * star (P i * P j) = 0 := by
    refine le_antisymm ?_ (mul_star_self_nonneg _)
    rw [star_mul, (proj j).isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (P i) (P j) (P j),
      (proj j).isIdempotentElem]
    exact h
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [← Matrix.star_eq_conjTranspose, hzero, Matrix.trace_zero]

/-- For a complete family the very same projector reads the
surviving record, including for higher-rank projectors and mixed inputs. -/
theorem ludersGap (σ : DensityState n) (i : ι)
    (hi : 0 < (law (luders P proj complete) σ).w i) :
    let L := luders P proj complete
    gap (L.applyDensity σ) (given L σ i hi) (P i) = 1 - (law L σ).w i ∧
    IsGreatest (gap (L.applyDensity σ) (given L σ i hi) '' Set.Icc 0 1) (1 - (law L σ).w i) ∧
    (L.applyDensity σ = given L σ i hi ↔ (law L σ).w i = 1) :=
  recorded _ _ _ hi (P i) ⟨(proj i).nonneg, (proj i).le_one⟩ (proj i).isIdempotentElem
    (orthogonal P proj complete i)

/-- Measure a bit and leave a new bit `f i` in the apparatus. The outcome
label is still `i` even when the system has been reset. -/
def writeBit (f : Bool → Bool) : KrausChannel Bool Bool Bool where
  kraus i := Matrix.single (f i) i 1
  tp := by
    simp only [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
    exact Matrix.sum_single_one

theorem writeBitBlock (f : Bool → Bool) (σ : DensityState Bool) (i : Bool) :
    block (writeBit f) σ i = Matrix.single (f i) (f i) (σ.mat i i) := by
  simp only [block, writeBit, Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single,
    one_mul, mul_one]

theorem writeBitLaw (f : Bool → Bool) (σ : DensityState Bool) (i : Bool) :
    (law (writeBit f) σ).w i = (σ.mat i i).re := by
  change (block (writeBit f) σ i).trace.re = _
  rw [writeBitBlock, Matrix.trace_single_eq_same]

/-- Even with two equiprobable outcomes the gap can vanish. A reset
preserves the law of the instrument on every input (`writeBitLaw`). -/
theorem resetCounterexample (i : Bool) :
    let R := writeBit (fun _ => false)
    let σ := diagonalState fairBool
    (law R σ).w i = 1 / 2 ∧
      ∃ h : 0 < (law R σ).w i, R.applyDensity σ = given R σ i h := by
  dsimp only
  have prob : ∀ j, (law (writeBit (fun _ => false)) (diagonalState fairBool)).w j = 1 / 2 := by
    intro j
    rw [writeBitLaw]
    simp [diagonalState, fairBool]
  refine ⟨prob i, (by rw [prob]; norm_num), ?_⟩
  apply DensityState.ext
  change (∑ j, block (writeBit (fun _ => false)) (diagonalState fairBool) j) =
    (((law (writeBit (fun _ => false)) (diagonalState fairBool)).w i : ℂ)⁻¹) •
      block (writeBit (fun _ => false)) (diagonalState fairBool) i
  rw [Fintype.sum_bool, writeBitBlock, writeBitBlock, writeBitBlock, prob, Matrix.smul_single,
    smul_eq_mul, ← Matrix.single_add]
  norm_num [diagonalState, fairBool]

end Dao.Analysis.Quantum.RecordedOutcome
