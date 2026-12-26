import Dao.Analysis.Probability.Recovery

/-!
# Counting hypotheses after one observation

**Main theorem.** `freeEnergyGapEqKl`: on any positive-mass observation under support inclusion, variational free energy exceeds exact surprisal by `klDiv q (posterior P y hy)`.

Adapted from `FreeEnergyReals.lean` (archive/v1-final, generative-basis/lean/free-energy).
We take a finite joint law, then specialize to a table of natural counts, each pair
indexed once. All logarithms are natural. The objective concerns variational inference
for that observation. Its gap and the logarithmic counting identity use finite KL.
-/

namespace Dao.Analysis.Probability.CountEvidence

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Probability.Recovery

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Restrict to the observed column and normalize. Impossible observations have no
posterior by this definition. -/
noncomputable def posterior (P : FinDist (X × Y)) (y : Y) (hy : 0 < (margSnd P).w y) :
    FinDist X where
  w x := P.w (x, y) / (margSnd P).w y
  nonneg x := div_nonneg (P.nonneg _) hy.le
  sumEqOne := by
    rw [← Finset.sum_div]
    exact div_self hy.ne'

/-- On positive-probability observations the reverse channel agrees with restriction. -/
theorem posteriorEqBayesRecover (μ : FinDist X) (K : FinKernel X Y) (y : Y)
    (hy : 0 < (pushKernel K μ).w y) :
    posterior (jointOfKernel μ K) y hy = bayesRecover μ K y :=
  FinDist.ext fun x => (bayesRecoverOfPos μ K hy x).symm

/-- A normalized candidate supported by the observed column exists exactly when
the observation has positive probability. -/
theorem observationPosIff (P : FinDist (X × Y)) (y : Y) :
    0 < (margSnd P).w y ↔ ∃ q : FinDist X, ∀ x, P.w (x, y) = 0 → q.w x = 0 := by
  constructor
  · intro hy
    exact ⟨posterior P y hy, fun x h => by simp [posterior, h]⟩
  · rintro ⟨q, h⟩
    refine lt_of_le_of_ne ((margSnd P).nonneg y) fun hzero => ?_
    have : ∑ x, q.w x = 0 := Finset.sum_eq_zero fun x _ =>
      h x (le_antisymm ((weightLeMargSnd P x y).trans hzero.ge) (P.nonneg _))
    exact one_ne_zero (q.sumEqOne.symm.trans this)

/-- Average log discrepancy against the unnormalized joint weights at `y`.
For finite variational free energy, the candidate must stay on their support. -/
noncomputable def freeEnergy (P : FinDist (X × Y)) (y : Y) (q : FinDist X) : ℝ :=
  klDivFinset Finset.univ q.w (fun x => P.w (x, y))

/-- Surprisal in nats, used only with evidence of positive probability. -/
noncomputable def surprisal (P : FinDist (X × Y)) (y : Y) : ℝ :=
  -Real.log ((margSnd P).w y)

theorem freeEnergyGapEqKl (P : FinDist (X × Y)) (y : Y) (hy : 0 < (margSnd P).w y)
    (q : FinDist X) (hs : AbsCont q (posterior P y hy)) :
    freeEnergy P y q - surprisal P y = klDiv q (posterior P y hy) := by
  unfold freeEnergy surprisal klDiv klDivFinset
  rw [sub_neg_eq_add, ← one_mul (Real.log _), ← q.sumEqOne, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : q.w x = 0
  · simp [h]
  have hp : P.w (x, y) ≠ 0 := fun hp => h (hs x (by simp [posterior, hp]))
  dsimp only [posterior]
  rw [Real.log_div hp hy.ne']
  ring

theorem surprisalLeFreeEnergy (P : FinDist (X × Y)) (y : Y) (hy : 0 < (margSnd P).w y)
    (q : FinDist X) (hs : AbsCont q (posterior P y hy)) :
    surprisal P y ≤ freeEnergy P y q := by
  rw [← sub_nonneg, freeEnergyGapEqKl P y hy q hs]
  exact klDivNonneg _ _ hs

theorem freeEnergyEqSurprisalIff (P : FinDist (X × Y)) (y : Y) (hy : 0 < (margSnd P).w y)
    (q : FinDist X) (hs : AbsCont q (posterior P y hy)) :
    freeEnergy P y q = surprisal P y ↔ q = posterior P y hy := by
  rw [← sub_eq_zero, freeEnergyGapEqKl P y hy q hs, klDivEqZeroIff _ _ hs]

/-- Among candidates on the observed support, the posterior is the unique minimizer. -/
theorem minimizesIffPosterior (P : FinDist (X × Y)) (y : Y) (hy : 0 < (margSnd P).w y)
    (q : FinDist X) (hs : AbsCont q (posterior P y hy)) :
    (∀ r : FinDist X, AbsCont r (posterior P y hy) → freeEnergy P y q ≤ freeEnergy P y r) ↔
      q = posterior P y hy := by
  rw [← freeEnergyEqSurprisalIff P y hy q hs]
  constructor
  · intro h
    have hself : AbsCont (posterior P y hy) (posterior P y hy) := fun _ h => h
    have hle := h _ hself
    rw [(freeEnergyEqSurprisalIff P y hy _ hself).mpr rfl] at hle
    exact le_antisymm hle (surprisalLeFreeEnergy P y hy q hs)
  · intro h r hr
    rw [h]
    exact surprisalLeFreeEnergy P y hy r hr

/-- With the total real logarithm, dropping support inclusion can reverse the bound.
The observation is certain but the candidate gives half its mass to a ruled-out cause. -/
theorem boundFailsOffSupport :
    freeEnergy (diracDist (true, true)) true fairBool <
      surprisal (diracDist (true, true)) true := by
  dsimp only [freeEnergy, klDivFinset, surprisal, margSnd]
  simp only [Fintype.sum_bool]
  simp [fairBool, diracDist, one_div]
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

/-! ## Natural counts -/

def countTotal (n : X → ℕ) : ℕ := ∑ x, n x

noncomputable def countLaw (n : X → ℕ) (hn : 0 < countTotal n) : FinDist X where
  w x := (n x : ℝ) / countTotal n
  nonneg _ := by positivity
  sumEqOne := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr hn.ne')

def column (a : X × Y → ℕ) (y : Y) (x : X) : ℕ := a (x, y)

theorem columnMass (a : X × Y → ℕ) (ha : 0 < countTotal a) (y : Y) :
    (margSnd (countLaw a ha)).w y = (countTotal (column a y) : ℝ) / countTotal a := by
  dsimp only [margSnd, countLaw]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  rfl

theorem columnMassPos (a : X × Y → ℕ) (ha : 0 < countTotal a)
    (y : Y) (hy : 0 < countTotal (column a y)) : 0 < (margSnd (countLaw a ha)).w y := by
  rw [columnMass]
  exact div_pos (Nat.cast_pos.mpr hy) (Nat.cast_pos.mpr ha)

/-- Conditioning a count table cancels its grand total. Only the counts in
the observed column matter. -/
theorem posteriorCountLaw (a : X × Y → ℕ) (ha : 0 < countTotal a)
    (y : Y) (hy : 0 < countTotal (column a y)) :
    posterior (countLaw a ha) y (columnMassPos a ha y hy) = countLaw (column a y) hy := by
  refine FinDist.ext fun x => ?_
  dsimp only [posterior]
  rw [columnMass]
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr ha.ne') _ _

theorem absContCountLaw (n a : X → ℕ) (hn : 0 < countTotal n) (ha : 0 < countTotal a)
    (hs : ∀ x, a x = 0 → n x = 0) : AbsCont (countLaw n hn) (countLaw a ha) := by
  intro x h
  have hx := (div_eq_zero_iff.mp h).resolve_right (Nat.cast_ne_zero.mpr ha.ne')
  simp [countLaw, hs x (Nat.cast_eq_zero.mp hx)]

theorem countLawEqIff (n a : X → ℕ) (hn : 0 < countTotal n) (ha : 0 < countTotal a) :
    countLaw n hn = countLaw a ha ↔ ∀ x, n x * countTotal a = a x * countTotal n := by
  have h (x : X) : (countLaw n hn).w x = (countLaw a ha).w x ↔
      n x * countTotal a = a x * countTotal n := by
    dsimp only [countLaw]
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr ha.ne')]
    norm_cast
  exact ⟨fun he x => (h x).mp (by rw [he]), fun he => FinDist.ext fun x => (h x).mpr (he x)⟩

theorem freeEnergyGapOfCounts (a : X × Y → ℕ) (ha : 0 < countTotal a)
    (y : Y) (hy : 0 < countTotal (column a y)) (n : X → ℕ) (hn : 0 < countTotal n)
    (hs : ∀ x, a (x, y) = 0 → n x = 0) :
    freeEnergy (countLaw a ha) y (countLaw n hn) - surprisal (countLaw a ha) y =
      klDiv (countLaw n hn) (countLaw (column a y) hy) := by
  rw [← posteriorCountLaw a ha y hy]
  apply freeEnergyGapEqKl
  rw [posteriorCountLaw a ha y hy]
  exact absContCountLaw _ _ hn hy hs

/-- Tightness is exactly proportionality of the candidate counts to the observed
column, even when their totals differ. -/
theorem freeEnergyEqSurprisalIffOfCounts (a : X × Y → ℕ) (ha : 0 < countTotal a)
    (y : Y) (hy : 0 < countTotal (column a y)) (n : X → ℕ) (hn : 0 < countTotal n)
    (hs : ∀ x, a (x, y) = 0 → n x = 0) :
    freeEnergy (countLaw a ha) y (countLaw n hn) = surprisal (countLaw a ha) y ↔
      ∀ x, n x * countTotal (column a y) = a (x, y) * countTotal n := by
  rw [← sub_eq_zero, freeEnergyGapOfCounts a ha y hy n hn hs,
    klDivEqZeroIff _ _ (absContCountLaw n (column a y) hn hy hs), countLawEqIff]
  rfl

/-! ## Reading the integer products through logarithms -/

private theorem logCountProduct (N : ℕ) (hN : 0 < N) (n a : X → ℕ)
    (hs : ∀ x, a x = 0 → n x = 0) :
    Real.log ((N ^ countTotal n * ∏ x, a x ^ n x : ℕ) : ℝ) =
      countTotal n * Real.log N + ∑ x, n x * Real.log (a x) := by
  have hp : ∀ x ∈ Finset.univ, (a x : ℝ) ^ n x ≠ 0 := by
    intro x _
    by_cases h : n x = 0
    · simp [h]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (mt (hs x) h))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) (Finset.prod_ne_zero_iff.mpr hp),
    Real.log_prod hp]
  simp_rw [Real.log_pow]

/-- The log difference between the two sides of the natural counting inequality
is the sample size times KL between the normalized count vectors. -/
theorem klCounts (n a : X → ℕ) (hn : 0 < countTotal n) (ha : 0 < countTotal a)
    (hs : ∀ x, a x = 0 → n x = 0) :
    (countTotal n : ℝ) * klDiv (countLaw n hn) (countLaw a ha) =
      Real.log ((countTotal a ^ countTotal n * ∏ x, n x ^ n x : ℕ) : ℝ) -
      Real.log ((countTotal n ^ countTotal n * ∏ x, a x ^ n x : ℕ) : ℝ) := by
  have hN : (countTotal n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA : (countTotal a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have term : ∀ x ∈ Finset.univ, countTotal n * ((countLaw n hn).w x *
      (Real.log ((countLaw n hn).w x) - Real.log ((countLaw a ha).w x))) =
      (n x * Real.log (countTotal a) + n x * Real.log (n x)) -
      (n x * Real.log (countTotal n) + n x * Real.log (a x)) := by
    intro x _
    dsimp only [countLaw]
    by_cases h : n x = 0
    · simp [h]
    rw [Real.log_div (Nat.cast_ne_zero.mpr h) hN,
      Real.log_div (Nat.cast_ne_zero.mpr (mt (hs x) h)) hA, ← mul_assoc, mul_div_cancel₀ _ hN]
    ring
  rw [logCountProduct _ ha n n (fun _ h => h), logCountProduct _ hn n a hs,
    klDiv, klDivFinset, Finset.mul_sum, Finset.sum_congr rfl term,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum]
  rfl

/-- The integer inequality itself holds even off support, when its left side
vanishes. The KL argument is confined to positive totals and compatible counts. -/
theorem countBound (n a : X → ℕ) :
    countTotal n ^ countTotal n * ∏ x, a x ^ n x ≤
      countTotal a ^ countTotal n * ∏ x, n x ^ n x := by
  by_cases hn : countTotal n = 0
  · have hz : ∀ x, n x = 0 := fun x => (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Nat.zero_le (n i))).mp hn x (Finset.mem_univ x)
    simp [hn, hz]
  by_cases hs : ∀ x, a x = 0 → n x = 0
  · obtain ⟨x, hx, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have ha : 0 < countTotal a := lt_of_lt_of_le (Nat.pos_of_ne_zero (mt (hs x) h))
      (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) hx)
    have hp (b : X → ℕ) (hb : ∀ i, b i = 0 → n i = 0) : 0 < ∏ i, b i ^ n i := by
      refine Finset.prod_pos fun i _ => ?_
      by_cases hi : n i = 0
      · simp [hi]
      exact pow_pos (Nat.pos_of_ne_zero (mt (hb i) hi)) _
    have hN := Nat.pos_of_ne_zero hn
    have hk := mul_nonneg (Nat.cast_nonneg (countTotal n) : (0 : ℝ) ≤ _)
      (klDivNonneg _ _ (absContCountLaw n a hN ha hs))
    rw [klCounts n a hN ha hs, sub_nonneg, Real.log_le_log_iff
      (Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hN _) (hp a hs)))
      (Nat.cast_pos.mpr (Nat.mul_pos (pow_pos ha _) (hp n (fun _ h => h))))] at hk
    exact Nat.cast_le.mp hk
  · push Not at hs
    obtain ⟨x, h, hx⟩ := hs
    have hz : ∏ i, a i ^ n i = 0 := Finset.prod_eq_zero (Finset.mem_univ x) (by rw [h, zero_pow hx])
    simp [hz]

/-- The count identity for an actual observation. Once restricted to this column,
no other entries of the joint table occur in the product ratio. -/
theorem gapCountsGivenRecord (a : X × Y → ℕ) (ha : 0 < countTotal a)
    (y : Y) (hy : 0 < countTotal (column a y)) (n : X → ℕ) (hn : 0 < countTotal n)
    (hs : ∀ x, a (x, y) = 0 → n x = 0) :
    (countTotal n : ℝ) * (freeEnergy (countLaw a ha) y (countLaw n hn) -
      surprisal (countLaw a ha) y) =
      Real.log ((countTotal (column a y) ^ countTotal n * ∏ x, n x ^ n x : ℕ) : ℝ) -
      Real.log ((countTotal n ^ countTotal n * ∏ x, a (x, y) ^ n x : ℕ) : ℝ) := by
  rw [freeEnergyGapOfCounts a ha y hy n hn hs]
  exact klCounts n (column a y) hn hy hs

end Dao.Analysis.Probability.CountEvidence
