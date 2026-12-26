import Dao.Analysis.Probability.Coding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite Bayesian recovery and the loss of relative entropy

**Main theorem.** `klLossEqPosterior`: under `AbsCont p q`, KL divergence lost through a finite Markov kernel equals the average posterior KL divergence under `bayesRecover`.

The reverse kernel uses the reference law alone. Under `AbsCont p q`, the loss of
KL under a channel is exactly the average discrepancy between the two posteriors.
It bounds the error of recovering the law `p`. This says nothing about recovering
the particular input that produced an output.
-/

namespace Dao.Analysis.Probability.Recovery

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Bayesian reverse kernel for the reference law `q`. On an impossible output
use `q` itself, matching the convention of the rational implementation. -/
noncomputable def bayesRecover (q : FinDist X) (K : FinKernel X Y) : FinKernel Y X :=
  fun y =>
    if h : (pushKernel K q).w y = 0 then q
    else
      { w := fun x => q.w x * (K x).w y / (pushKernel K q).w y
        nonneg := fun x =>
          div_nonneg (mul_nonneg (q.nonneg x) ((K x).nonneg y)) ((pushKernel K q).nonneg y)
        sumEqOne := by
          rw [← Finset.sum_div]
          exact div_self h }

theorem bayesRecoverOfPos (q : FinDist X) (K : FinKernel X Y) {y : Y}
    (hy : 0 < (pushKernel K q).w y) (x : X) :
    (bayesRecover q K y).w x = q.w x * (K x).w y / (pushKernel K q).w y := by
  simp [bayesRecover, hy.ne']

/-- Bayes' identity also holds at zero-mass outputs. -/
theorem bayesRecoverJointIdentity (q : FinDist X) (K : FinKernel X Y) (x : X) (y : Y) :
    (pushKernel K q).w y * (bayesRecover q K y).w x = q.w x * (K x).w y := by
  by_cases h : (pushKernel K q).w y = 0
  · rw [h, zero_mul]
    exact ((Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => mul_nonneg (q.nonneg z) ((K z).nonneg y))).mp h x (Finset.mem_univ x)).symm
  · have hy := lt_of_le_of_ne ((pushKernel K q).nonneg y) (Ne.symm h)
    rw [bayesRecoverOfPos q K hy, mul_div_cancel₀ _ h]

/-- The given reference law always comes back exactly. -/
theorem bayesRecoverPriorFixed (q : FinDist X) (K : FinKernel X Y) :
    pushKernel (bayesRecover q K) (pushKernel K q) = q := by
  refine FinDist.ext fun x => ?_
  change ∑ y, (pushKernel K q).w y * (bayesRecover q K y).w x = q.w x
  simp_rw [bayesRecoverJointIdentity, ← Finset.mul_sum, (K x).sumEqOne, mul_one]

/-! ## Pinsker's inequality for the normalized total variation distance -/

/-- A sharp quadratic minorant at `t = 1`. The derivative of the difference
changes sign there. This avoids any logarithm at a zero probability. -/
private theorem logMinorant {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 / (2 * (1 + 2 * t)) ≤ t - 1 - Real.log t := by
  let f (x : ℝ) := x - 1 - Real.log x - 3 * (x - 1) ^ 2 / (2 * (1 + 2 * x))
  let g (x : ℝ) := (x - 1) ^ 3 / (x * (1 + 2 * x) ^ 2)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have d := (hasDerivAt_id' x).sub_const 1
    have e := (((hasDerivAt_id' x).const_mul 2).const_add 1).const_mul 2
    have hn : 2 * (1 + 2 * x) ≠ 0 := by positivity
    convert (d.sub (Real.hasDerivAt_log hx.ne')).sub
      (((d.pow 2).const_mul 3).div e hn) using 1
    dsimp [g]
    field_simp
    ring
  have hmin : f 1 ≤ f t := by
    rcases le_total t 1 with h | h
    · have ha : AntitoneOn f (Set.Ioc 0 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ioc _ _)
        · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
        · exact fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt
        · intro x hx
          have hx' := interior_subset hx
          exact div_nonpos_of_nonpos_of_nonneg
            ((show Odd 3 from ⟨1, rfl⟩).pow_nonpos_iff.mpr (sub_nonpos.mpr hx'.2))
            (mul_nonneg hx'.1.le (sq_nonneg _))
      exact ha ⟨ht, h⟩ ⟨zero_lt_one, le_rfl⟩ h
    · have hm : MonotoneOn f (Set.Ici 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _)
        · exact fun x hx => (hd x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
        · exact fun x hx => (hd x (zero_lt_one.trans_le (interior_subset hx))).hasDerivWithinAt
        · intro x hx
          have hx' : 1 ≤ x := interior_subset hx
          exact div_nonneg (pow_nonneg (sub_nonneg.mpr hx') _)
            (mul_nonneg (zero_le_one.trans hx') (sq_nonneg _))
      exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  have h1 : f 1 = 0 := by simp [f]
  rw [h1] at hmin
  exact sub_nonneg.mp hmin

/-- Linearize the quadratic minorant before summing over the alphabet. -/
private theorem pinskerTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hAc : q = 0 → p = 0) (a : ℝ) :
    a * |p - q| ≤ p * (Real.log p - Real.log q) - p + q + a ^ 2 / 6 * (p + 2 * q) := by
  rcases hp.eq_or_lt with h | h
  · rw [← h, zero_sub, abs_neg, abs_of_nonneg hq]
    have hs : a ≤ 1 + a ^ 2 / 3 := by nlinarith [sq_nonneg (a - 3 / 2)]
    linarith only [mul_le_mul_of_nonneg_right hs hq]
  have hq' := lt_of_le_of_ne hq (fun he => h.ne' (hAc he.symm))
  let t := q / p
  have ht : 0 < t := div_pos hq' h
  have hlin : a * |1 - t| ≤ t - 1 - Real.log t + a ^ 2 / 6 * (1 + 2 * t) := by
    refine le_trans ?_ (add_le_add_left (logMinorant ht) _)
    rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (a * (1 + 2 * t) - 3 * |1 - t|)
    rw [sub_sq, mul_pow 3, sq_abs] at hs
    linarith only [hs]
  have habs : p * |1 - t| = |p - q| := by
    rw [← abs_of_pos h, ← abs_mul]
    simp [t, abs_of_pos h, mul_sub, mul_div_cancel₀ _ h.ne']
  have hs := mul_le_mul_of_nonneg_left hlin h.le
  rw [mul_left_comm p a, habs, Real.log_div hq'.ne' h.ne'] at hs
  have he : p * t = q := mul_div_cancel₀ q h.ne'
  linarith only [hs, he, congrArg (fun u : ℝ => a ^ 2 * u) he]

/-- Pinsker's inequality, in nats. The factor two corresponds to `tvDist = ‖p-q‖₁/2`. -/
theorem pinsker (p q : FinDist X) (hAc : AbsCont p q) :
    2 * (tvDist p q) ^ 2 ≤ klDiv p q := by
  let a := 2 * tvDist p q
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    pinskerTerm (p.nonneg x) (q.nonneg x) (hAc x) a
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    p.sumEqOne, q.sumEqOne] at h
  unfold a tvDist at h
  unfold tvDist klDiv klDivFinset
  linarith only [h]

/-- Binary Pinsker, with the two support conditions at the endpoints. -/
theorem binaryPinsker {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (h₀ : b = 0 → a = 0) (h₁ : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤ binaryKl a b := by
  have hAc : AbsCont (bernDist a ha ha') (bernDist b hb hb') := by
    intro z
    cases z
    · change 1 - b = 0 → 1 - a = 0
      exact fun h => sub_eq_zero.mpr (h₁ (sub_eq_zero.mp h).symm).symm
    · exact h₀
  have h := pinsker _ _ hAc
  have he : tvDist (bernDist a ha ha') (bernDist b hb hb') = |a - b| := by
    simp [tvDist, bernDist, bernWeight, sub_sub_sub_cancel_left, abs_sub_comm b a]
    ring
  rw [he, sq_abs] at h
  exact h

/-- Pearson's χ² divergence, used with `AbsCont p q` since division by zero
is totalized over the reals. -/
noncomputable def chi2Div (p q : FinDist X) : ℝ :=
  ∑ x, (p.w x - q.w x) ^ 2 / q.w x

/-- Cauchy–Schwarz on the support of the reference law. -/
theorem l1SqLeChi2 (p q : FinDist X) (hAc : AbsCont p q) :
    (∑ x, |p.w x - q.w x|) ^ 2 ≤ chi2Div p q := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x => |p.w x - q.w x| / Real.sqrt (q.w x)) (fun x => Real.sqrt (q.w x))
  have he (x : X) : |p.w x - q.w x| / Real.sqrt (q.w x) * Real.sqrt (q.w x) =
      |p.w x - q.w x| := by
    by_cases hx : q.w x = 0
    · simp [hAc x hx, hx]
    exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (q.nonneg x) (Ne.symm hx)))
  simp_rw [he, div_pow, sq_abs, Real.sq_sqrt (q.nonneg _), q.sumEqOne, mul_one] at h
  exact h

/-! ## The chain rule and the statistical meaning of the KL loss -/

theorem absContPushKernel (K : FinKernel X Y) {p q : FinDist X} (hAc : AbsCont p q) :
    AbsCont (pushKernel K p) (pushKernel K q) := by
  intro y hy
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_nonneg (q.nonneg z) ((K z).nonneg y))).mp hy x (Finset.mem_univ x)
  exact mul_eq_zero.mpr ((mul_eq_zero.mp h).imp (hAc x) id)

/-- Reversing both joints by their own posteriors just exchanges the coordinates. -/
theorem klDivBayesJoint (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv (jointOfKernel (pushKernel K p) (bayesRecover p K))
        (jointOfKernel (pushKernel K q) (bayesRecover q K)) = klDiv p q := by
  have h : AbsCont (jointOfKernel p K) (jointOfKernel q K) :=
    fun z hz => mul_eq_zero.mpr ((mul_eq_zero.mp hz).imp (hAc z.1) id)
  calc
    _ = klDiv (jointOfKernel p K) (jointOfKernel q K) := by
      unfold klDiv klDivFinset
      rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
      simp only [jointOfKernel, bayesRecoverJointIdentity]
    _ = _ := by simp [klDivJointChain p q K K h, klDivSelf]

/-- Either output law may be paired with the reference posterior. -/
theorem absContBayesJoint (p q : FinDist X) (K : FinKernel X Y)
    (hAc : AbsCont p q) {r : FinDist Y} (hr : AbsCont (pushKernel K p) r) :
    AbsCont (jointOfKernel (pushKernel K p) (bayesRecover p K))
      (jointOfKernel r (bayesRecover q K)) := by
  rintro ⟨y, x⟩ h
  change (pushKernel K p).w y * (bayesRecover p K y).w x = 0
  rcases mul_eq_zero.mp h with hy | hx
  · rw [hr y hy, zero_mul]
  · rw [bayesRecoverJointIdentity]
    have hq : q.w x * (K x).w y = 0 := by
      rw [← bayesRecoverJointIdentity, hx, mul_zero]
    exact mul_eq_zero.mpr ((mul_eq_zero.mp hq).imp (hAc x) id)

/-- The expected posterior KL, weighting each message by its law under `p`. -/
theorem klLossEqPosterior (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) =
      ∑ y, (pushKernel K p).w y * klDiv (bayesRecover p K y) (bayesRecover q K y) := by
  rw [← klDivBayesJoint p q K hAc, klDivJointChain _ _ _ _
    (absContBayesJoint p q K hAc (absContPushKernel K hAc)), add_sub_cancel_left]

/-- Keep the output law fixed at `K p` and replace just the posterior.
The resulting joint KL is exactly the amount lost by the channel. -/
theorem klLossEqJoint (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) =
      klDiv (jointOfKernel (pushKernel K p) (bayesRecover p K))
        (jointOfKernel (pushKernel K p) (bayesRecover q K)) := by
  rw [klLossEqPosterior p q K hAc, klDivJointCommonSource _ _ _
    (absContBayesJoint p q K hAc (r := pushKernel K p) (fun _ h => h))]

/-! ## Recovering the input law -/

/-- The real-valued KL error below has the required support inclusion. -/
theorem absContRecovery (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    AbsCont p (pushKernel (bayesRecover q K) (pushKernel K p)) := by
  have h := absContPushKernel (fun z : Y × X => diracDist z.2)
    (absContBayesJoint p q K hAc (r := pushKernel K p) (fun _ hz => hz))
  rwa [← pushMapEqPushKernelDirac Prod.snd, ← pushMapEqPushKernelDirac Prod.snd,
    ← margSndEqPushMap, ← margSndEqPushMap, margSndJointOfKernel, margSndJointOfKernel,
    bayesRecoverPriorFixed] at h

/-- Forgetting the message from the two joints gives the recovery bound. -/
theorem klRecoveryLeLoss (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p (pushKernel (bayesRecover q K) (pushKernel K p)) ≤
      klDiv p q - klDiv (pushKernel K p) (pushKernel K q) := by
  rw [klLossEqJoint p q K hAc]
  have h := klDivPushMapLe Prod.snd _ _
    (absContBayesJoint p q K hAc (r := pushKernel K p) (fun _ hz => hz))
  rwa [← margSndEqPushMap, ← margSndEqPushMap, margSndJointOfKernel, margSndJointOfKernel,
    bayesRecoverPriorFixed] at h

/-- Small KL loss implies small error in the recovered distribution. -/
theorem tvRecoveryLeSqrt (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q)
    {ε : ℝ} (hLoss : klDiv p q - klDiv (pushKernel K p) (pushKernel K q) ≤ ε) :
    tvDist p (pushKernel (bayesRecover q K) (pushKernel K p)) ≤ Real.sqrt (ε / 2) := by
  have h := (pinsker _ _ (absContRecovery p q K hAc)).trans
    ((klRecoveryLeLoss p q K hAc).trans hLoss)
  exact Real.le_sqrt_of_sq_le (by linarith only [h])

/-- The same estimate for the unnormalized ℓ¹ error. -/
theorem l1RecoveryLeSqrt (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q)
    {ε : ℝ} (hLoss : klDiv p q - klDiv (pushKernel K p) (pushKernel K q) ≤ ε) :
    (∑ x, |p.w x - (pushKernel (bayesRecover q K) (pushKernel K p)).w x|) ≤
      Real.sqrt (2 * ε) := by
  have h := (pinsker _ _ (absContRecovery p q K hAc)).trans
    ((klRecoveryLeLoss p q K hAc).trans hLoss)
  unfold tvDist at h
  exact Real.le_sqrt_of_sq_le (by linarith only [h])

/-- Two small KL losses against a common reference bound the decline in
total variation between the two inputs, even if they have disjoint supports. -/
theorem tvLossLeSqrtSum (p q π : FinDist X) (K : FinKernel X Y)
    (hp : AbsCont p π) (hq : AbsCont q π) {ε δ : ℝ}
    (h₁ : klDiv p π - klDiv (pushKernel K p) (pushKernel K π) ≤ ε)
    (h₂ : klDiv q π - klDiv (pushKernel K q) (pushKernel K π) ≤ δ) :
    tvDist p q - tvDist (pushKernel K p) (pushKernel K q) ≤
      Real.sqrt (ε / 2) + Real.sqrt (δ / 2) := by
  let R := bayesRecover π K
  let p' := pushKernel R (pushKernel K p)
  let q' := pushKernel R (pushKernel K q)
  have h := tvDistTriangle p' q' q
  rw [tvDistSymm q' q] at h
  linarith only [h, tvDistTriangle p p' q, tvDistDpi R (pushKernel K p) (pushKernel K q),
    tvRecoveryLeSqrt p π K hp h₁, tvRecoveryLeSqrt q π K hq h₂]

/-! ## Equality in data processing -/

/-- KL is preserved iff the posteriors agree at every message of positive mass under `p`. -/
theorem klLossZeroIffPosterior (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) = 0 ↔
      ∀ y, 0 < (pushKernel K p).w y → bayesRecover p K y = bayesRecover q K y := by
  rw [klLossEqJoint p q K hAc, klDivEqZeroIff _ _
    (absContBayesJoint p q K hAc (r := pushKernel K p) (fun _ hz => hz))]
  constructor
  · intro h y hy
    refine FinDist.ext fun x => mul_left_cancel₀ hy.ne' ?_
    exact congrArg (fun μ : FinDist (Y × X) => μ.w (y, x)) h
  · intro h
    refine FinDist.ext fun ⟨y, x⟩ => ?_
    dsimp only [jointOfKernel]
    rcases ((pushKernel K p).nonneg y).eq_or_lt with hy | hy
    · simp [← hy]
    · rw [h y hy]

/-- Likelihood ratios agree along every active edge of the channel.
Cross multiplication keeps this criterion meaningful even when `q.w x = 0`. -/
theorem klLossZeroIffSufficient (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) = 0 ↔
      ∀ x y, 0 < (K x).w y →
        p.w x * (pushKernel K q).w y = q.w x * (pushKernel K p).w y := by
  have he (x : X) (y : Y) (hy : 0 < (pushKernel K p).w y) :
      (bayesRecover p K y).w x = (bayesRecover q K y).w x ↔
        p.w x * (pushKernel K q).w y * (K x).w y =
          q.w x * (pushKernel K p).w y * (K x).w y := by
    have hq := lt_of_le_of_ne ((pushKernel K q).nonneg y)
      (fun h => hy.ne' (absContPushKernel K hAc y h.symm))
    rw [bayesRecoverOfPos p K hy, bayesRecoverOfPos q K hq, div_eq_div_iff hy.ne' hq.ne',
      mul_right_comm (p.w x) ((K x).w y), mul_right_comm (q.w x) ((K x).w y)]
  rw [klLossZeroIffPosterior p q K hAc]
  constructor
  · intro h x y hk
    rcases ((pushKernel K p).nonneg y).eq_or_lt with hy | hy
    · have hz := bayesRecoverJointIdentity p K x y
      rw [← hy, zero_mul] at hz
      rw [eq_zero_of_ne_zero_of_mul_right_eq_zero hk.ne' hz.symm, ← hy, zero_mul, mul_zero]
    · exact mul_right_cancel₀ hk.ne' ((he x y hy).mp (by rw [h y hy]))
  · intro h y hy
    refine FinDist.ext fun x => (he x y hy).mpr ?_
    rcases ((K x).nonneg y).eq_or_lt with hk | hk
    · simp [← hk]
    · rw [h x y hk]

/-- Any single channel recovering both laws rules out a strict KL drop. -/
theorem klLossZeroOfCommonRecovery (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q)
    (R : FinKernel Y X) (hp : pushKernel R (pushKernel K p) = p)
    (hq : pushKernel R (pushKernel K q) = q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) = 0 := by
  have h := klDivDpi R _ _ (absContPushKernel K hAc)
  rw [hp, hq] at h
  exact sub_eq_zero.mpr (le_antisymm h (klDivDpi K p q hAc))

/-- The specific reverse kernel constructed from `q` already suffices. -/
theorem klLossZeroIffRecovery (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) = 0 ↔
      pushKernel (bayesRecover q K) (pushKernel K p) = p := by
  constructor
  · intro h
    have hr := absContRecovery p q K hAc
    exact ((klDivEqZeroIff _ _ hr).mp
      (le_antisymm ((klRecoveryLeLoss p q K hAc).trans h.le) (klDivNonneg _ _ hr))).symm
  · exact fun hp => klLossZeroOfCommonRecovery p q K hAc _ hp (bayesRecoverPriorFixed q K)

/-- Zero loss characterizes simultaneous recovery. The same reverse kernel
must work under either hypothesis without knowing which one is true. -/
theorem klLossZeroIffCommonRecovery (p q : FinDist X) (K : FinKernel X Y) (hAc : AbsCont p q) :
    klDiv p q - klDiv (pushKernel K p) (pushKernel K q) = 0 ↔
      ∃ R : FinKernel Y X, pushKernel R (pushKernel K p) = p ∧
        pushKernel R (pushKernel K q) = q :=
  ⟨fun h => ⟨bayesRecover q K, (klLossZeroIffRecovery p q K hAc).mp h, bayesRecoverPriorFixed q K⟩,
    fun ⟨R, hp, hq⟩ => klLossZeroOfCommonRecovery p q K hAc R hp hq⟩

end Dao.Analysis.Probability.Recovery
