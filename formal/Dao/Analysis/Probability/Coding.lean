import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Finite entropy and coding with side information

**Main theorem.** `fanoInequality`: for a finite joint distribution with `2 ≤ card X` and any deterministic decoder `dec : Y → X`, conditional entropy is bounded by binary entropy of the error probability plus `error * log (card X - 1)`.

All logarithms are natural. The coding bounds concern a single deterministic encoding
and decoding step. The side information is available to the decoder.
-/

namespace Dao.Analysis.Probability.Coding

open Dao.Analysis.Probability.Divergences
open Classical

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]

/-- First marginal of a finite joint law. -/
noncomputable def margFst (P : FinDist (X × Y)) : FinDist X where
  w x := ∑ y, P.w (x, y)
  nonneg x := Finset.sum_nonneg fun y _ => P.nonneg (x, y)
  sumEqOne := by
    rw [← Fintype.sum_prod_type']
    exact P.sumEqOne

/-- Second marginal of a finite joint law. -/
noncomputable def margSnd (P : FinDist (X × Y)) : FinDist Y where
  w y := ∑ x, P.w (x, y)
  nonneg y := Finset.sum_nonneg fun x _ => P.nonneg (x, y)
  sumEqOne := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact P.sumEqOne

/-- Joint law of the source and the output of a finite channel. -/
noncomputable def jointOfKernel (μ : FinDist X) (K : FinKernel X Y) : FinDist (X × Y) where
  w p := μ.w p.1 * (K p.1).w p.2
  nonneg p := mul_nonneg (μ.nonneg p.1) ((K p.1).nonneg p.2)
  sumEqOne := by
    rw [Fintype.sum_prod_type_right]
    exact (pushKernel K μ).sumEqOne

theorem margFstJointOfKernel (μ : FinDist X) (K : FinKernel X Y) :
    margFst (jointOfKernel μ K) = μ := by
  refine FinDist.ext fun x => ?_
  change ∑ y, μ.w x * (K x).w y = μ.w x
  rw [← Finset.mul_sum, (K x).sumEqOne, mul_one]

theorem margSndJointOfKernel (μ : FinDist X) (K : FinKernel X Y) :
    margSnd (jointOfKernel μ K) = pushKernel K μ := rfl

theorem margFstEqPushMap (P : FinDist (X × Y)) : margFst P = pushMap Prod.fst P := by
  refine FinDist.ext fun x => ?_
  dsimp only [margFst, pushMap]
  rw [Fintype.sum_prod_type_right]
  simp

theorem margSndEqPushMap (P : FinDist (X × Y)) : margSnd P = pushMap Prod.snd P := by
  refine FinDist.ext fun y => ?_
  dsimp only [margSnd, pushMap]
  rw [Fintype.sum_prod_type]
  simp

/-- Shannon entropy, with zero contribution from zero-mass points. -/
noncomputable def shannonEntropy (μ : FinDist X) : ℝ :=
  -∑ x, μ.w x * Real.log (μ.w x)

/-- Conditional entropy of the first component given the second. -/
noncomputable def condEntropy (P : FinDist (X × Y)) : ℝ :=
  shannonEntropy P - shannonEntropy (margSnd P)

/-- Mutual information as relative entropy against the product of the marginals. -/
noncomputable def mutualInfo (P : FinDist (X × Y)) : ℝ :=
  klDiv P (prodDist (margFst P) (margSnd P))

/-- Algebraic identity for the total real logarithm. The cross-entropy interpretation
requires absolute continuity. -/
theorem klDivEqSubEntropy (μ ν : FinDist X) :
    klDiv μ ν = -(∑ x, μ.w x * Real.log (ν.w x)) - shannonEntropy μ := by
  unfold klDiv klDivFinset shannonEntropy
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

theorem weightLeMargFst (P : FinDist (X × Y)) (x : X) (y : Y) :
    P.w (x, y) ≤ (margFst P).w x :=
  Finset.single_le_sum (f := fun z => P.w (x, z)) (fun z _ => P.nonneg (x, z)) (Finset.mem_univ y)

theorem weightLeMargSnd (P : FinDist (X × Y)) (x : X) (y : Y) :
    P.w (x, y) ≤ (margSnd P).w y :=
  Finset.single_le_sum (f := fun z => P.w (z, y)) (fun z _ => P.nonneg (z, y)) (Finset.mem_univ x)

theorem margFstProdDist (μ : FinDist X) (ν : FinDist Y) : margFst (prodDist μ ν) = μ :=
  margFstJointOfKernel μ (fun _ => ν)

theorem margSndProdDist (μ : FinDist X) (ν : FinDist Y) : margSnd (prodDist μ ν) = ν := by
  refine FinDist.ext fun y => ?_
  change ∑ x, μ.w x * ν.w y = ν.w y
  rw [← Finset.sum_mul, μ.sumEqOne, one_mul]

theorem absContProdDist (P : FinDist (X × Y)) (μ : FinDist X) (ν : FinDist Y)
    (hx : AbsCont (margFst P) μ) (hy : AbsCont (margSnd P) ν) : AbsCont P (prodDist μ ν) := by
  intro p h
  rcases mul_eq_zero.mp h with h₁ | h₂
  · exact le_antisymm ((weightLeMargFst P p.1 p.2).trans (hx _ h₁).le) (P.nonneg p)
  · exact le_antisymm ((weightLeMargSnd P p.1 p.2).trans (hy _ h₂).le) (P.nonneg p)

/-- Positive joint mass forces both marginal weights to be positive. -/
theorem absContProdMarginals (P : FinDist (X × Y)) :
    AbsCont P (prodDist (margFst P) (margSnd P)) :=
  absContProdDist P _ _ (fun _ h => h) (fun _ h => h)

theorem mutualInfoNonneg (P : FinDist (X × Y)) : 0 ≤ mutualInfo P :=
  klDivNonneg _ _ (absContProdMarginals P)

theorem mutualInfoEqZeroIff (P : FinDist (X × Y)) :
    mutualInfo P = 0 ↔ P = prodDist (margFst P) (margSnd P) :=
  klDivEqZeroIff _ _ (absContProdMarginals P)

/-- The contribution of a product reference law splits into two marginal
cross-entropies. We only split the logarithm where the joint law has mass. -/
private theorem klDivProdDistExpand (P : FinDist (X × Y)) (μ : FinDist X) (ν : FinDist Y)
    (hx : AbsCont (margFst P) μ) (hy : AbsCont (margSnd P) ν) :
    klDiv P (prodDist μ ν) = shannonEntropy (margFst P) + shannonEntropy (margSnd P) -
      shannonEntropy P + klDiv (margFst P) μ + klDiv (margSnd P) ν := by
  have splitLog : ∀ p : X × Y, P.w p * Real.log ((prodDist μ ν).w p) =
      P.w p * Real.log (μ.w p.1) + P.w p * Real.log (ν.w p.2) := by
    intro p
    by_cases h : P.w p = 0
    · simp [h]
    have hprod := mt (absContProdDist P μ ν hx hy p) h
    obtain ⟨hμ, hν⟩ := mul_ne_zero_iff.mp hprod
    dsimp only [prodDist]
    rw [Real.log_mul hμ hν, mul_add]
  simp_rw [klDivEqSubEntropy, splitLog, Finset.sum_add_distrib]
  rw [margFstEqPushMap, margSndEqPushMap,
    sumPushMapMul Prod.fst P (fun x => Real.log (μ.w x)),
    sumPushMapMul Prod.snd P (fun y => Real.log (ν.w y))]
  ring

theorem mutualInfoEqEntropySub (P : FinDist (X × Y)) :
    mutualInfo P = shannonEntropy (margFst P) + shannonEntropy (margSnd P) -
      shannonEntropy P := by
  rw [mutualInfo, klDivProdDistExpand P _ _ (fun _ h => h) (fun _ h => h),
    klDivSelf, klDivSelf, add_zero, add_zero]

theorem mutualInfoEqSubCondEntropy (P : FinDist (X × Y)) :
    mutualInfo P = shannonEntropy (margFst P) - condEntropy P := by
  rw [mutualInfoEqEntropySub, condEntropy]
  ring

/-- A product reference charges mutual information and both marginal mismatches. -/
theorem klDivProdDist (P : FinDist (X × Y)) (μ : FinDist X) (ν : FinDist Y)
    (hx : AbsCont (margFst P) μ) (hy : AbsCont (margSnd P) ν) :
    klDiv P (prodDist μ ν) = mutualInfo P + klDiv (margFst P) μ + klDiv (margSnd P) ν := by
  rw [mutualInfoEqEntropySub, klDivProdDistExpand P μ ν hx hy]

/-- KL chain rule. Joint support inclusion suffices, even when rows at zero
mass fail to have matching support. -/
theorem klDivJointChain (p q : FinDist X) (K L : FinKernel X Y)
    (hAc : AbsCont (jointOfKernel p K) (jointOfKernel q L)) :
    klDiv (jointOfKernel p K) (jointOfKernel q L) =
      klDiv p q + ∑ x, p.w x * klDiv (K x) (L x) := by
  unfold klDiv klDivFinset
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [jointOfKernel]
  conv_rhs =>
    lhs
    rw [← mul_one (p.w x * _), ← (K x).sumEqOne, Finset.mul_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp : p.w x = 0
  · simp [hp]
  by_cases hk : (K x).w y = 0
  · simp [hk]
  have hq : q.w x * (L x).w y ≠ 0 := fun h => mul_ne_zero hp hk (hAc (x, y) h)
  rw [Real.log_mul hp hk, Real.log_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  ring

/-- For two channels fed by the same source, only positive-mass rows need
support inclusion. -/
theorem klDivJointCommonSource (μ : FinDist X) (W V : FinKernel X Y)
    (h : AbsCont (jointOfKernel μ W) (jointOfKernel μ V)) :
    klDiv (jointOfKernel μ W) (jointOfKernel μ V) = ∑ x, μ.w x * klDiv (W x) (V x) := by
  rw [klDivJointChain _ _ _ _ h, klDivSelf, zero_add]

/-- Using the actual output law as reference gives exactly the mutual information.
Zero-mass inputs contribute zero even if their rows put mass outside that law. -/
theorem rateMatched (μ : FinDist X) (W : FinKernel X Y) :
    (∑ x, μ.w x * klDiv (W x) (pushKernel W μ)) = mutualInfo (jointOfKernel μ W) := by
  have h := absContProdMarginals (jointOfKernel μ W)
  unfold mutualInfo
  rw [margFstJointOfKernel, margSndJointOfKernel] at h ⊢
  exact (klDivJointCommonSource μ W (fun _ => pushKernel W μ) h).symm

/-! ## Entropy and deterministic maps -/

noncomputable def uniformDist (X : Type*) [Fintype X] [Nonempty X] : FinDist X where
  w _ := (Fintype.card X : ℝ)⁻¹
  nonneg _ := by positivity
  sumEqOne := by simp [Fintype.card_ne_zero]

theorem uniformDistFullSupport (X : Type*) [Fintype X] [Nonempty X] :
    IsFullSupport (uniformDist X) := fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem klDivUniformDist [Nonempty X] (μ : FinDist X) :
    klDiv μ (uniformDist X) = Real.log (Fintype.card X) - shannonEntropy μ := by
  rw [klDivEqSubEntropy]
  dsimp only [uniformDist]
  rw [← Finset.sum_mul, μ.sumEqOne, one_mul, Real.log_inv, neg_neg]

theorem shannonEntropyUniformDist (X : Type*) [Fintype X] [Nonempty X] :
    shannonEntropy (uniformDist X) = Real.log (Fintype.card X) :=
  (sub_eq_zero.mp ((klDivUniformDist (uniformDist X)).symm.trans (klDivSelf _))).symm

theorem shannonEntropyLeLogCard (μ : FinDist X) :
    shannonEntropy μ ≤ Real.log (Fintype.card X) := by
  haveI : Nonempty X := by
    by_contra! h
    have := μ.sumEqOne
    simp at this
  have h := klDivNonneg μ _ ((uniformDistFullSupport X).absCont μ)
  rwa [klDivUniformDist, sub_nonneg] at h

theorem shannonEntropyNonneg (μ : FinDist X) : 0 ≤ shannonEntropy μ := by
  apply neg_nonneg.mpr
  refine Finset.sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (μ.nonneg x) ?_
  exact Real.log_nonpos (μ.nonneg x)
    ((Finset.single_le_sum (f := μ.w) (fun y _ => μ.nonneg y) hx).trans μ.sumEqOne.le)

/-- Coarsening the alphabet cannot increase entropy. -/
theorem shannonEntropyPushMapLe (f : X → Y) (μ : FinDist X) :
    shannonEntropy (pushMap f μ) ≤ shannonEntropy μ := by
  unfold shannonEntropy
  rw [sumPushMapMul f μ (fun y => Real.log ((pushMap f μ).w y)), neg_le_neg_iff]
  refine Finset.sum_le_sum fun x hx => ?_
  rcases (μ.nonneg x).eq_or_lt with h | h
  · simp [← h]
  apply mul_le_mul_of_nonneg_left _ h.le
  apply Real.log_le_log h
  dsimp only [pushMap]
  rw [← Finset.sum_filter]
  exact lePushWeightsSelf (f := f) (a := μ.w) (fun y _ => μ.nonneg y) hx

theorem shannonEntropyPushMapEqOfInjective (f : X → Y) (hf : Function.Injective f) (μ : FinDist X) :
    shannonEntropy (pushMap f μ) = shannonEntropy μ := by
  unfold shannonEntropy
  rw [sumPushMapMul f μ (fun y => Real.log ((pushMap f μ).w y))]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [pushMap, hf.eq_iff]

theorem condEntropyNonneg (P : FinDist (X × Y)) : 0 ≤ condEntropy P := by
  rw [condEntropy, margSndEqPushMap]
  exact sub_nonneg.mpr (shannonEntropyPushMapLe _ _)

theorem condEntropyLeEntropy (P : FinDist (X × Y)) :
    condEntropy P ≤ shannonEntropy (margFst P) := by
  have h := mutualInfoNonneg P
  rwa [mutualInfoEqSubCondEntropy, sub_nonneg] at h

theorem entropySubadditive (P : FinDist (X × Y)) :
    shannonEntropy P ≤ shannonEntropy (margFst P) + shannonEntropy (margSnd P) :=
  sub_le_iff_le_add.mp (condEntropyLeEntropy P)

/-! ## Fano's inequality -/

/-- Probability that the decoder is wrong under the given joint law. -/
noncomputable def decodeErrorProb (P : FinDist (X × Y)) (dec : Y → X) : ℝ :=
  ∑ p, if p.1 ≠ dec p.2 then P.w p else 0

private noncomputable def errorBit (dec : Y → X) (p : X × Y) : Bool :=
  decide (p.1 ≠ dec p.2)

private theorem errorBitWeight (P : FinDist (X × Y)) (dec : Y → X) :
    (pushMap (errorBit dec) P).w true = decodeErrorProb P dec := by
  simp [pushMap, errorBit, decodeErrorProb]

private theorem boolComplement (μ : FinDist Bool) : μ.w false = 1 - μ.w true := by
  have h := μ.sumEqOne
  rw [Fintype.sum_bool] at h
  linarith

theorem decodeErrorProbBounds (P : FinDist (X × Y)) (dec : Y → X) :
    0 ≤ decodeErrorProb P dec ∧ decodeErrorProb P dec ≤ 1 := by
  rw [← errorBitWeight]
  refine ⟨(pushMap (errorBit dec) P).nonneg true, sub_nonneg.mp ?_⟩
  rw [← boolComplement]
  exact (pushMap (errorBit dec) P).nonneg false

private theorem klDivBool (μ ν : FinDist Bool) :
    klDiv μ ν = binaryKl (μ.w true) (ν.w true) := by
  rw [klDiv, klDivFinset, Fintype.sum_bool, boolComplement, boolComplement, binaryKlEqSub]

/-- When the message is uniform and independent of the observation, the decoder
is right with probability exactly `1 / |X|`, whatever it does. -/
theorem decodeErrorProbUniform [Nonempty X] (ν : FinDist Y) (dec : Y → X) :
    decodeErrorProb (prodDist (uniformDist X) ν) dec = 1 - (Fintype.card X : ℝ)⁻¹ := by
  rw [← errorBitWeight]
  suffices (pushMap (errorBit dec) (prodDist (uniformDist X) ν)).w false =
      (Fintype.card X : ℝ)⁻¹ by rw [← this, boolComplement, sub_sub_cancel]
  dsimp only [pushMap]
  rw [Fintype.sum_prod_type_right]
  simp [errorBit, prodDist, uniformDist, ← Finset.mul_sum, ν.sumEqOne]

/-- The binary KL against blind guessing gives the entropy deficit in Fano's bound. -/
private theorem binaryKlGuess {n : ℝ} (hn : 1 < n) (p : ℝ) :
    binaryKl p (1 - n⁻¹) = Real.log n - (Real.binEntropy p + p * Real.log (n - 1)) := by
  have hn₀ : n ≠ 0 := (zero_lt_one.trans hn).ne'
  have h : 1 - n⁻¹ = (n - 1) / n := by rw [sub_div, div_self hn₀, one_div]
  rw [binaryKlEqSub, sub_sub_cancel, h, Real.log_div (sub_pos.mpr hn).ne' hn₀, Real.binEntropy]
  simp_rw [Real.log_inv]
  ring

/-- Fano's inequality in nats. Data processing retains just the error bit.
The reference keeps the observation law and replaces the message by a uniform,
independent draw. This includes error probabilities `0` and `1`. -/
theorem fanoInequality (hCard : 2 ≤ Fintype.card X) (P : FinDist (X × Y)) (dec : Y → X) :
    condEntropy P ≤ Real.binEntropy (decodeErrorProb P dec) +
      decodeErrorProb P dec * Real.log ((Fintype.card X : ℝ) - 1) := by
  haveI : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hn : (1 : ℝ) < Fintype.card X := by exact_mod_cast hCard
  have hx := (uniformDistFullSupport X).absCont (margFst P)
  have hy : AbsCont (margSnd P) (margSnd P) := fun _ h => h
  have h := klDivPushMapLe (errorBit dec) P _ (absContProdDist P _ _ hx hy)
  rw [klDivBool, errorBitWeight, errorBitWeight, decodeErrorProbUniform, binaryKlGuess hn,
    klDivProdDist P _ _ hx hy, klDivUniformDist, klDivSelf, mutualInfoEqSubCondEntropy] at h
  linarith

theorem condEntropyEqZeroOfDecode (hCard : 2 ≤ Fintype.card X) (P : FinDist (X × Y))
    (dec : Y → X) (h : decodeErrorProb P dec = 0) : condEntropy P = 0 := by
  exact le_antisymm (by simpa [h] using fanoInequality hCard P dec) (condEntropyNonneg P)

/-! ## One-shot converse with decoder side information -/

/-- Transmit `q x`. The decoder observes the pair `(q x, y)`. -/
noncomputable def encodeWithSideInfo (q : X → S) (P : FinDist (X × Y)) : FinDist (X × S × Y) :=
  pushMap (fun p => (p.1, q p.1, p.2)) P

/-- The symbol accounts for exactly its entropy conditional on the information
the decoder already has. -/
theorem sideInfoChainRule (q : X → S) (P : FinDist (X × Y)) :
    condEntropy P = condEntropy (encodeWithSideInfo q P) +
      condEntropy (margSnd (encodeWithSideInfo q P)) := by
  have hinj : Function.Injective (fun p : X × Y => (p.1, q p.1, p.2)) :=
    fun _ _ h => Prod.ext (congrArg (fun t : X × S × Y => t.1) h)
      (congrArg (fun t : X × S × Y => t.2.2) h)
  have hjoint : shannonEntropy (encodeWithSideInfo q P) = shannonEntropy P :=
    shannonEntropyPushMapEqOfInjective _ hinj P
  have hsnd : margSnd (margSnd (encodeWithSideInfo q P)) = margSnd P := by
    simp only [margSndEqPushMap, encodeWithSideInfo, ← pushMapComp]
    rfl
  unfold condEntropy
  rw [hjoint, hsnd]
  ring

theorem slepianWolfChainBound (q : X → S) (P : FinDist (X × Y)) :
    condEntropy P ≤ condEntropy (encodeWithSideInfo q P) + shannonEntropy (pushMap q (margFst P)) := by
  have hfst : margFst (margSnd (encodeWithSideInfo q P)) = pushMap q (margFst P) := by
    simp only [margFstEqPushMap, margSndEqPushMap, encodeWithSideInfo, ← pushMapComp]
    rfl
  rw [sideInfoChainRule q P, ← hfst]
  exact add_le_add_right (condEntropyLeEntropy _) _

/-- One-shot Slepian–Wolf converse for finite alphabets. This necessary bound
alone gives no construction achieving a limiting rate. -/
theorem slepianWolfConverseFano (hCard : 2 ≤ Fintype.card X) (q : X → S)
    (P : FinDist (X × Y)) (dec : S × Y → X) :
    condEntropy P ≤ Real.log (Fintype.card S) +
      Real.binEntropy (decodeErrorProb (encodeWithSideInfo q P) dec) +
      decodeErrorProb (encodeWithSideInfo q P) dec * Real.log ((Fintype.card X : ℝ) - 1) := by
  rw [add_assoc, add_comm]
  exact (slepianWolfChainBound q P).trans
    (add_le_add (fanoInequality hCard _ dec) (shannonEntropyLeLogCard _))

/-- At zero error, the symbol entropy itself must cover the remaining uncertainty. -/
theorem slepianWolfZeroErrorRateLowerBound (hCard : 2 ≤ Fintype.card X) (q : X → S)
    (P : FinDist (X × Y)) (dec : S × Y → X) (h : decodeErrorProb (encodeWithSideInfo q P) dec = 0) :
    condEntropy P ≤ shannonEntropy (pushMap q (margFst P)) ∧
      shannonEntropy (pushMap q (margFst P)) ≤ Real.log (Fintype.card S) := by
  have hc := slepianWolfChainBound q P
  rw [condEntropyEqZeroOfDecode hCard _ dec h, zero_add] at hc
  exact ⟨hc, shannonEntropyLeLogCard _⟩

end Dao.Analysis.Probability.Coding
