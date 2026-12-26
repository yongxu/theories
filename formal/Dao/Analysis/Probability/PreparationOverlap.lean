import Dao.Analysis.Probability.Coding

/-!
# What does an exclusion measurement force on the preparation?

**Main theorem.** `nCopyBound`: any `n`-copy exclusion measurement within preparation TV `δ` and output TV `ε` forces `overlap (μ false) (μ true) ^ n ≤ card B * (δ + ε)`.

Finite version of the PBR argument in the archived `PBRTheorem`, `MeasurePBR` and
`RelaxedPBR` (CFP6–8). A single response kernel reads the joint state, without access
to the preparation label. For every outcome at least one preparation forbids it.
The proof separates two costs: deviation from product preparation and discrepancy
from the target output law. No input to this argument asserts quantum dynamics.
-/

namespace Dao.Analysis.Probability.PreparationOverlap

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Total mass common to both single preparations. -/
noncomputable def overlap (μ ν : FinDist A) : ℝ := ∑ a, min (μ.w a) (ν.w a)

theorem overlapEqOneSubTv (μ ν : FinDist A) : overlap μ ν = 1 - tvDist μ ν := by
  have h : ∀ a, 2 * min (μ.w a) (ν.w a) + |μ.w a - ν.w a| = μ.w a + ν.w a := by
    intro a
    rcases le_total (μ.w a) (ν.w a) with hl | hr
    · rw [min_eq_left hl, abs_of_nonpos (sub_nonpos.mpr hl)]
      ring
    · rw [min_eq_right hr, abs_of_nonneg (sub_nonneg.mpr hr)]
      ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => h a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    μ.sumEqOne, ν.sumEqOne] at hs
  unfold overlap tvDist
  linarith

/-- One extra measurement can rule out a proposed overlap even if the joint
exclusion test can be reproduced by correlated preparation. -/
theorem singleReadoutBound (μ ν : FinDist A) (K : FinKernel A B) :
    overlap μ ν ≤ 1 - tvDist (pushKernel K μ) (pushKernel K ν) := by
  rw [overlapEqOneSubTv]
  exact sub_le_sub_left (tvDistDpi K μ ν) _

private theorem cellLeTv (μ ν : FinDist A) (a : A) : μ.w a - ν.w a ≤ tvDist μ ν := by
  calc
    _ ≤ μ.w a - min (μ.w a) (ν.w a) := sub_le_sub_left (min_le_right _ _) _
    _ ≤ ∑ b, (μ.w b - min (μ.w b) (ν.w b)) :=
      Finset.single_le_sum (f := fun b => μ.w b - min (μ.w b) (ν.w b))
        (fun _ _ => sub_nonneg.mpr (min_le_left _ _)) (Finset.mem_univ a)
    _ = _ := by
      rw [Finset.sum_sub_distrib, μ.sumEqOne]
      change 1 - overlap μ ν = _
      rw [overlapEqOneSubTv, sub_sub_cancel]

/-- If each target outcome is forbidden somewhere, a common part of all the
reference laws must fit within the two errors, summed over the outcomes.
The joint laws need not have prescribed marginals. -/
theorem commonMassBound {X : Type*} (Q J : X → FinDist A) (K : FinKernel A B)
    (T : X → FinDist B) (g : A → ℝ) (hcommon : ∀ x a, g a ≤ (Q x).w a)
    {δ ε : ℝ} (hzero : ∀ b, ∃ x, (T x).w b = 0)
    (hprep : ∀ x, tvDist (J x) (Q x) ≤ δ)
    (hout : ∀ x, tvDist (pushKernel K (J x)) (T x) ≤ ε) :
    ∑ a, g a ≤ (Fintype.card B : ℝ) * (δ + ε) := by
  calc
    ∑ a, g a = ∑ b, ∑ a, g a * (K a).w b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, (K a).sumEqOne, mul_one]
    _ ≤ ∑ _b : B, (δ + ε) := by
      refine Finset.sum_le_sum fun b _ => ?_
      obtain ⟨x, hx⟩ := hzero b
      have hδ := (tvDistDpi K (Q x) (J x)).trans ((tvDistSymm _ _).le.trans (hprep x))
      calc
        _ ≤ (pushKernel K (Q x)).w b :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcommon x a) ((K a).nonneg b)
        _ = (pushKernel K (Q x)).w b - (T x).w b := by rw [hx, sub_zero]
        _ ≤ _ := (cellLeTv _ _ _).trans ((tvDistTriangle _ (pushKernel K (J x)) _).trans
          (add_le_add hδ (hout x)))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem commonLe (μ : Bool → FinDist A) (b : Bool) (a : A) :
    min ((μ false).w a) ((μ true).w a) ≤ (μ b).w a := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Product reference law for the choices made at each site. -/
noncomputable def independent {n : ℕ} (μ : Bool → FinDist A) (x : Fin n → Bool) :
    FinDist (Fin n → A) where
  w a := ∏ i, (μ (x i)).w (a i)
  nonneg _ := Finset.prod_nonneg fun _ _ => (μ _).nonneg _
  sumEqOne := by
    rw [← Fintype.prod_sum (fun i a => (μ (x i)).w a)]
    exact Finset.prod_eq_one fun i _ => (μ (x i)).sumEqOne

/-- Finite-state, arbitrary-copy version of relaxed PBR with output error.
The number of outcomes need not equal the number of input strings. -/
theorem nCopyBound {n : ℕ} (μ : Bool → FinDist A) (J : (Fin n → Bool) → FinDist (Fin n → A))
    (K : FinKernel (Fin n → A) B) (T : (Fin n → Bool) → FinDist B)
    {δ ε : ℝ} (hzero : ∀ b, ∃ x, (T x).w b = 0)
    (hprep : ∀ x, tvDist (J x) (independent μ x) ≤ δ)
    (hout : ∀ x, tvDist (pushKernel K (J x)) (T x) ≤ ε) :
    overlap (μ false) (μ true) ^ n ≤ (Fintype.card B : ℝ) * (δ + ε) := by
  rw [overlap, Fintype.sum_pow]
  refine commonMassBound (independent μ) J K T _ ?_ hzero hprep hout
  exact fun x a => Finset.prod_le_prod
    (fun _ _ => le_min ((μ false).nonneg _) ((μ true).nonneg _))
    (fun i _ => commonLe μ (x i) (a i))

/-- The two-copy form uses the same product and row conventions as the finite
information and coding library. Each of the four inputs excludes itself. -/
theorem twoCopyBound (μ : Bool → FinDist A) (J : Bool × Bool → FinDist (A × A))
    (K : FinKernel (A × A) (Bool × Bool)) (T : Bool × Bool → FinDist (Bool × Bool))
    {δ ε : ℝ} (hzero : ∀ x, (T x).w x = 0)
    (hprep : ∀ x, tvDist (J x) (prodDist (μ x.1) (μ x.2)) ≤ δ)
    (hout : ∀ x, tvDist (pushKernel K (J x)) (T x) ≤ ε) :
    overlap (μ false) (μ true) ^ 2 ≤ 4 * (δ + ε) := by
  let m := fun a => min ((μ false).w a) ((μ true).w a)
  have h := commonMassBound (fun x => prodDist (μ x.1) (μ x.2)) J K T
    (fun p => m p.1 * m p.2)
    (fun x p => mul_le_mul (commonLe μ x.1 p.1) (commonLe μ x.2 p.2)
      (le_min ((μ false).nonneg _) ((μ true).nonneg _)) ((μ x.1).nonneg _))
    (fun b => ⟨b, hzero b⟩) hprep hout
  rw [Fintype.sum_prod_type] at h
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [sq]
  norm_num [Fintype.card_prod] at h
  exact h

/-- Precise lower endpoint for overlap one half and exact reproduction. -/
theorem halfOverlapBound (μ : Bool → FinDist A) (J : Bool × Bool → FinDist (A × A))
    (K : FinKernel (A × A) (Bool × Bool)) (T : Bool × Bool → FinDist (Bool × Bool))
    {δ : ℝ} (hw : overlap (μ false) (μ true) = 1 / 2) (hzero : ∀ x, (T x).w x = 0)
    (hprep : ∀ x, tvDist (J x) (prodDist (μ x.1) (μ x.2)) ≤ δ)
    (hout : ∀ x, pushKernel K (J x) = T x) :
    1 / 16 ≤ δ := by
  have h := twoCopyBound μ J K T (ε := 0) hzero hprep
    (fun x => by rw [hout x, tvDistSelf])
  rw [hw] at h
  linarith

/-- If the prescribed marginal laws factorize for every input and each
forbidden outcome has zero probability, the two *alternative* single-site
preparations have disjoint support. -/
theorem independentExclusion (μ : Bool → FinDist A) (J : Bool × Bool → FinDist (A × A))
    (K : FinKernel (A × A) (Bool × Bool))
    (hfst : ∀ x, margFst (J x) = μ x.1) (hsnd : ∀ x, margSnd (J x) = μ x.2)
    (hind : ∀ x, mutualInfo (J x) = 0) (hzero : ∀ x, (pushKernel K (J x)).w x = 0) :
    overlap (μ false) (μ true) = 0 := by
  have h := twoCopyBound μ J K (fun x => pushKernel K (J x)) (δ := 0) (ε := 0) hzero
    (fun x => by
      have hprod := (mutualInfoEqZeroIff _).mp (hind x)
      rw [hfst x, hsnd x] at hprod
      rw [hprod, tvDistSelf])
    (fun x => by rw [tvDistSelf])
  nlinarith

end Dao.Analysis.Probability.PreparationOverlap
