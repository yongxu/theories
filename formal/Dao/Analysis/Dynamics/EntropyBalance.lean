import Dao.Analysis.Probability.Coding

/-!
# Finite classical entropy balance for a system and a bath

**Main theorem.** `correctedProductionEqKL`: for a joint permutation of system and bath under bath support inclusion, entropy production plus initial mutual information equals the KL divergence from the final joint law to the product of final system and initial bath marginals.

A permutation preserves joint Shannon entropy. The change in system entropy plus
the bath flow can still be negative when the two systems start correlated.
The correction is exactly the initial mutual information. The reference law in
the resulting KL uses the **final** system marginal and the **initial** bath.

All entropies use natural logarithms. Identifying a change in mean bath energy
with heat requires a physical choice of boundary and work convention. The model
makes no assumption about the energy cost of implementing a permutation.
-/

namespace Dao.Analysis.Dynamics.EntropyBalance

open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding

variable {S E : Type*} [Fintype S] [Fintype E]

/-- Change in cross-entropy with the initial bath law held fixed.
The finite-log convention needs `AbsCont ω' ω` for the usual interpretation. -/
noncomputable def bathEntropyFlow (ω' ω : FinDist E) : ℝ :=
  -(∑ e, ω'.w e * Real.log (ω.w e)) - shannonEntropy ω

/-- System entropy change plus bath flow. The two endpoint laws may be correlated. -/
noncomputable def entropyProduction (P Q : FinDist (S × E)) : ℝ :=
  shannonEntropy (margFst Q) - shannonEntropy (margFst P) +
    bathEntropyFlow (margSnd Q) (margSnd P)

/-- Algebraic identity for finite sums, even with the total real logarithm.
The bound below needs absolute continuity of the final bath law. -/
theorem entropyBalance (P : FinDist (S × E)) (u : Equiv.Perm (S × E)) :
    let Q := pushMap u P
    entropyProduction P Q = mutualInfo Q - mutualInfo P + klDiv (margSnd Q) (margSnd P) := by
  dsimp only
  rw [mutualInfoEqEntropySub, mutualInfoEqEntropySub,
    shannonEntropyPushMapEqOfInjective u u.injective P, klDivEqSubEntropy]
  unfold entropyProduction bathEntropyFlow
  ring

/-- Restoring the initial mutual information gives a single joint divergence. -/
theorem correctedProductionEqKL (P : FinDist (S × E)) (u : Equiv.Perm (S × E))
    (hE : AbsCont (margSnd (pushMap u P)) (margSnd P)) :
    let Q := pushMap u P
    entropyProduction P Q + mutualInfo P = klDiv Q (prodDist (margFst Q) (margSnd P)) := by
  dsimp only
  rw [entropyBalance, klDivProdDist _ _ _ (fun _ h => h) hE, klDivSelf]
  ring

/-- The *uncorrected* expression equals this KL exactly for product preparations. -/
theorem entropyProductionEqKLIff (P : FinDist (S × E)) (u : Equiv.Perm (S × E))
    (hE : AbsCont (margSnd (pushMap u P)) (margSnd P)) :
    let Q := pushMap u P
    entropyProduction P Q = klDiv Q (prodDist (margFst Q) (margSnd P)) ↔
      P = prodDist (margFst P) (margSnd P) := by
  dsimp only
  rw [← correctedProductionEqKL P u hE, ← mutualInfoEqZeroIff, eq_comm, add_eq_left]

/-- A product input gives nonnegative production. In general the most one can
subtract is the initial mutual information. Equality requires both a restored
bath marginal and absence of final correlations. -/
theorem entropyProductionLowerBound (P : FinDist (S × E)) (u : Equiv.Perm (S × E))
    (hE : AbsCont (margSnd (pushMap u P)) (margSnd P)) :
    let Q := pushMap u P
    (-mutualInfo P ≤ entropyProduction P Q) ∧
      (entropyProduction P Q = -mutualInfo P ↔ Q = prodDist (margFst Q) (margSnd P)) := by
  dsimp only
  have h := absContProdDist (pushMap u P) _ _ (fun _ h => h) hE
  rw [neg_le_iff_add_nonneg, eq_neg_iff_add_eq_zero,
    correctedProductionEqKL P u hE, klDivEqZeroIff _ _ h]
  exact ⟨klDivNonneg _ _ h, Iff.rfl⟩

/-! ## Gibbs preparation, Landauer's bound and free energy -/

/-- Expectation of a fixed energy function under a finite law. -/
noncomputable def meanEnergy (energy : E → ℝ) (μ : FinDist E) : ℝ :=
  ∑ e, μ.w e * energy e

variable [Nonempty E]

/-- Exponential tilt of counting measure, with weights proportional to `exp (-β E)`. -/
noncomputable def gibbsBath (energy : E → ℝ) (β : ℝ) : FinDist E :=
  tiltedLaw (uniformDist E) energy (-β)

theorem gibbsBathFullSupport (energy : E → ℝ) (β : ℝ) :
    IsFullSupport (gibbsBath energy β) :=
  tiltedLawFullSupport (uniformDistFullSupport E) energy (-β)

/-- A Gibbs reference changes the bath flow into β times the energy gained
by the bath. The common log normalizer cancels by conservation of mass. -/
theorem bathEntropyFlowGibbs (energy : E → ℝ) (β : ℝ) (ν : FinDist E) :
    bathEntropyFlow ν (gibbsBath energy β) =
      β * (meanEnergy energy ν - meanEnergy energy (gibbsBath energy β)) := by
  let Z := partitionFn (uniformDist E) energy (-β)
  let c := Real.log (Fintype.card E : ℝ)⁻¹ - Real.log Z
  have hlog (e : E) : Real.log ((gibbsBath energy β).w e) = c - β * energy e := by
    have hu := uniformDistFullSupport E e
    change Real.log ((uniformDist E).w e * Real.exp (-β * energy e) / Z) = _
    rw [Real.log_div (mul_pos hu (Real.exp_pos _)).ne' (partitionFnPos _ _ _).ne',
      Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [c, Z, uniformDist]
    ring
  have hsum (μ : FinDist E) :
      (∑ e, μ.w e * Real.log ((gibbsBath energy β).w e)) = c - β * meanEnergy energy μ := by
    simp_rw [hlog, mul_sub, mul_left_comm _ β, Finset.sum_sub_distrib,
      ← Finset.sum_mul, μ.sumEqOne, one_mul, ← Finset.mul_sum]
    rfl
  unfold bathEntropyFlow shannonEntropy
  rw [hsum, hsum]
  ring

/-- For a product input with a Gibbs bath, the excess over the Landauer bound
is exactly the sum of the final mutual information and the bath divergence. -/
theorem thermalLandauer (μ : FinDist S) (energy : E → ℝ) (β : ℝ) (u : Equiv.Perm (S × E)) :
    let ω := gibbsBath energy β
    let Q := pushMap u (prodDist μ ω)
    let gain := meanEnergy energy (margSnd Q) - meanEnergy energy ω
    β * gain = shannonEntropy μ - shannonEntropy (margFst Q) +
        mutualInfo Q + klDiv (margSnd Q) ω ∧
      shannonEntropy μ - shannonEntropy (margFst Q) ≤ β * gain := by
  let ω := gibbsBath energy β
  let Q := pushMap u (prodDist μ ω)
  have hi : mutualInfo (prodDist μ ω) = 0 := by
    rw [mutualInfoEqZeroIff, margFstProdDist, margSndProdDist]
  have h := entropyBalance (prodDist μ ω) u
  dsimp only at h ⊢
  unfold entropyProduction at h
  rw [hi, margFstProdDist, margSndProdDist, bathEntropyFlowGibbs] at h
  have hk := klDivNonneg (margSnd Q) ω ((gibbsBathFullSupport energy β).absCont _)
  constructor
  · linarith only [h]
  · linarith only [h, mutualInfoNonneg Q, hk]

/-- Free energy in energy units, with thermal energy scale `θ = k_B T`. -/
noncomputable def freeEnergy (energy : E → ℝ) (θ : ℝ) (μ : FinDist E) : ℝ :=
  meanEnergy energy μ - θ * shannonEntropy μ

/-- The equilibrium free-energy gap equals thermal energy times the KL. -/
theorem freeEnergyGap (energy : E → ℝ) {θ : ℝ} (hθ : 0 < θ) (μ : FinDist E) :
    let π := gibbsBath energy θ⁻¹
    freeEnergy energy θ μ - freeEnergy energy θ π = θ * klDiv μ π := by
  dsimp only
  rw [klDivEqSubEntropy]
  have h := congrArg (θ * ·) (bathEntropyFlowGibbs energy θ⁻¹ μ)
  dsimp only at h
  rw [← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul] at h
  unfold bathEntropyFlow at h
  unfold freeEnergy
  linarith only [h]

/-- A kernel preserving this same Gibbs law cannot increase this free energy. -/
theorem freeEnergyDpi (energy : E → ℝ) {θ : ℝ} (hθ : 0 < θ)
    (K : FinKernel E E) (hK : pushKernel K (gibbsBath energy θ⁻¹) = gibbsBath energy θ⁻¹)
    (μ : FinDist E) :
    freeEnergy energy θ (pushKernel K μ) ≤ freeEnergy energy θ μ := by
  have h := klDivDpi K μ _ ((gibbsBathFullSupport energy θ⁻¹).absCont μ)
  rw [hK] at h
  have h' := mul_le_mul_of_nonneg_left h hθ.le
  rw [← freeEnergyGap energy hθ, ← freeEnergyGap energy hθ] at h'
  exact (sub_le_sub_iff_right _).mp h'

/-! ## Independent tests of the preparation and support assumptions -/

/-- With the bath as control, XOR its bit into the system. This map is its own inverse. -/
def controlledFlip : Equiv.Perm (Bool × Bool) where
  toFun p := (xor p.1 p.2, p.2)
  invFun p := (xor p.1 p.2, p.2)
  left_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> rfl
  right_inv := by rintro ⟨x, y⟩; cases x <;> cases y <;> rfl

private theorem fairEntropy : shannonEntropy fairBool = Real.log 2 := by
  norm_num [shannonEntropy, fairBool, Real.log_div]
  ring

/-- The unchanged, full-support bath contains a copy of the system bit.
A reversible XOR consumes all their initial correlation and resets the system. -/
theorem sharedBitCounterexample :
    let P := diagLift fairBool
    let Q := pushMap controlledFlip P
    IsFullSupport (margSnd P) ∧ margSnd Q = margSnd P ∧
      margFst Q = diracDist false ∧ mutualInfo P = Real.log 2 ∧ mutualInfo Q = 0 ∧
      entropyProduction P Q = -Real.log 2 ∧ entropyProduction P Q < 0 := by
  dsimp only
  have h₀ : margSnd (diagLift fairBool) = fairBool := by
    refine FinDist.ext fun b => ?_
    cases b <;> simp [margSnd, diagLift]
  have h₁ : pushMap controlledFlip (diagLift fairBool) = prodDist (diracDist false) fairBool := by
    refine FinDist.ext ?_
    rintro ⟨x, y⟩
    cases x <;> cases y <;>
      simp [pushMap, Fintype.sum_prod_type, controlledFlip, prodDist, diagLift, diracDist]
  have hI : mutualInfo (diagLift fairBool) = Real.log 2 := by
    rw [mutualInfoEqEntropySub, h₀]
    have hdiag : shannonEntropy (diagLift fairBool) = shannonEntropy fairBool := by
      simp [shannonEntropy, diagLift, Fintype.sum_prod_type]
    have hfst : margFst (diagLift fairBool) = fairBool := by
      refine FinDist.ext fun b => ?_
      cases b <;> simp [margFst, diagLift]
    rw [hfst, hdiag, add_sub_cancel_right, fairEntropy]
  have hI' : mutualInfo (prodDist (diracDist false) fairBool) = 0 := by
    rw [mutualInfoEqZeroIff, margFstProdDist, margSndProdDist]
  have h := entropyBalance (diagLift fairBool) controlledFlip
  dsimp only at h
  rw [h₁, margSndProdDist, h₀, hI, hI', klDivSelf, add_zero, zero_sub] at h
  rw [h₁, margFstProdDist, margSndProdDist, h₀, h]
  exact ⟨fun _ => by norm_num [fairBool], rfl, rfl, hI, hI', rfl,
    neg_neg_of_pos (Real.log_pos (by norm_num))⟩

/-- The input is independent. Swapping the bits moves mass outside the initial
bath support. The negative value exposes the `Real.log 0 = 0` convention.
The usual extended-real bath divergence would be infinite. -/
theorem singularBathCounterexample :
    let P := prodDist fairBool (diracDist false)
    let Q := pushMap (Equiv.prodComm Bool Bool) P
    mutualInfo P = 0 ∧ ¬ AbsCont (margSnd Q) (margSnd P) ∧
      entropyProduction P Q = -Real.log 2 ∧ entropyProduction P Q < 0 := by
  dsimp only
  have h₁ : pushMap (Equiv.prodComm Bool Bool) (prodDist fairBool (diracDist false)) =
      prodDist (diracDist false) fairBool := by
    refine FinDist.ext ?_
    rintro ⟨x, y⟩
    cases x <;> cases y <;>
      simp [pushMap, Fintype.sum_prod_type, prodDist, diracDist]
  rw [h₁, margSndProdDist, margSndProdDist]
  refine ⟨?_, ?_, ?_⟩
  · rw [mutualInfoEqZeroIff, margFstProdDist, margSndProdDist]
  · intro h
    have hbad := h true (by simp [diracDist])
    norm_num [fairBool] at hbad
  · have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    rw [entropyProduction, margFstProdDist, margFstProdDist, margSndProdDist,
      margSndProdDist, fairEntropy]
    simp [bathEntropyFlow, shannonEntropy, diracDist, h]

end Dao.Analysis.Dynamics.EntropyBalance
