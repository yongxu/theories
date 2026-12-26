import Dao.Analysis.Probability.Coding
import Mathlib.Analysis.Fourier.ZMod

/-!
# Cyclic Fourier support and reading a pulse in time

**Main theorem.** `supportProduct`: any nonzero signal on `ZMod N` satisfies the finite uncertainty bound `N ≤ (slots f).card * (slots (ZMod.dft f)).card`.

The support bound adapts the finite Fourier section of `InevitableLaws.UncertaintyAndFourier`
at `archive/v1-final`. We work on `ZMod N` throughout, with mathlib's counting measure.
A cyclic shift preserves power, but the observer has a fixed clock and a fixed deadline.
Inversion uses the whole record and does not give early access to future samples.
-/

noncomputable section
namespace Dao.Analysis.Dynamics.FourierReadout

open scoped BigOperators ComplexConjugate
open Dao.Analysis.Probability.Divergences Dao.Analysis.Probability.Coding

variable {N : ℕ} [NeZero N]

private theorem conjStdAddChar (j : ZMod N) :
    conj (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Parseval with mathlib's unnormalized forward transform. -/
theorem parseval (f : ZMod N → ℂ) :
    ∑ k, ‖ZMod.dft f k‖ ^ 2 = (N : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have hc (k : ZMod N) : conj (ZMod.dft f k) =
      ∑ x, ZMod.stdAddChar (x * k) * conj (f x) := by
    simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul,
      conjStdAddChar, neg_neg]
  have hi (x : ZMod N) :
      ∑ k, ZMod.stdAddChar (x * k) * ZMod.dft f k = (N : ℂ) * f x := by
    have h := congrFun (ZMod.dft_dft f) (-x)
    change (∑ k, ZMod.stdAddChar (-(k * -x)) * ZMod.dft f k) =
      (N : ℂ) * f (- -x) at h
    simpa only [mul_neg, neg_neg, mul_comm] using h
  have he : (∑ k, conj (ZMod.dft f k) * ZMod.dft f k) =
      (N : ℂ) * ∑ x, conj (f x) * f x := by
    simp_rw [hc, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x, conj (f x) * (∑ k, ZMod.stdAddChar (x * k) * ZMod.dft f k) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        simp_rw [hi]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  simp_rw [← Complex.normSq_eq_conj_mul_self] at he
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, zero_mul, sub_zero, Complex.normSq_eq_norm_sq] using hr

private theorem normStdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- Power at each frequency before normalization. -/
def power (f : ZMod N → ℂ) (k : ZMod N) : ℝ := ‖ZMod.dft f k‖ ^ 2

/-- The nonzero slots of a time or frequency record. -/
def slots (f : ZMod N → ℂ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ 0

private theorem sumSlots (f : ZMod N → ℂ) (g : ZMod N → ℝ) (h : ∀ x, f x = 0 → g x = 0) :
    ∑ x ∈ slots f, g x = ∑ x, g x := by
  classical
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => h x ?_
  simpa [slots] using hx

/-- Bound each frequency using Cauchy–Schwarz on the time support. -/
theorem powerLe (f : ZMod N → ℂ) (k : ZMod N) :
    power f k ≤ (slots f).card * ∑ x, ‖f x‖ ^ 2 := by
  have h := norm_sum_le Finset.univ
    (fun x => ZMod.stdAddChar (-(x * k)) * f x)
  simp_rw [norm_mul, normStdAddChar, one_mul] at h
  have h₁ : ‖ZMod.dft f k‖ ≤ ∑ x ∈ slots f, ‖f x‖ := by
    rw [sumSlots f _ (fun x hx => by simp [hx]), ZMod.dft_apply]
    simpa only [smul_eq_mul] using h
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq (slots f) (fun _ => (1 : ℝ)) (fun x => ‖f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h₂
  rw [sumSlots f (fun x => ‖f x‖ ^ 2) (fun x hx => by simp [hx])] at h₂
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans h₂

private theorem energyPos {f : ZMod N → ℂ} (hf : f ≠ 0) : 0 < ∑ x, ‖f x‖ ^ 2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  exact Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, Finset.mem_univ x,
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)⟩

/-- A probability law over frequencies obtained by normalizing the power of a nonzero signal. -/
def powerLaw (f : ZMod N → ℂ) (hf : f ≠ 0) : FinDist (ZMod N) where
  w k := power f k / ∑ j, power f j
  nonneg k := div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  sumEqOne := by
    rw [← Finset.sum_div]
    have hn : ZMod.dft f ≠ 0 := by simpa using hf
    exact div_self (energyPos hn).ne'

theorem powerLawLe (f : ZMod N → ℂ) (hf : f ≠ 0) (k : ZMod N) :
    (powerLaw f hf).w k ≤ (slots f).card / (N : ℝ) := by
  change power f k / (∑ j, ‖ZMod.dft f j‖ ^ 2) ≤ _
  rw [parseval]
  exact (div_le_div_of_nonneg_right (powerLe f k)
    (mul_nonneg (Nat.cast_nonneg _) (energyPos hf).le)).trans_eq
    (mul_div_mul_right _ _ (energyPos hf).ne')

/-- Donoho–Stark uncertainty. The sizes of the two supports have product at least `N`. -/
theorem supportProduct (f : ZMod N → ℂ) (hf : f ≠ 0) :
    N ≤ (slots f).card * (slots (ZMod.dft f)).card := by
  have h := Finset.sum_le_sum (s := slots (ZMod.dft f)) fun k _ => powerLawLe f hf k
  rw [sumSlots _ _ (fun k hk => by simp [powerLaw, power, hk]), (powerLaw f hf).sumEqOne,
    Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm] at h
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [le_div_iff₀ hn, one_mul] at h
  exact_mod_cast h

/-! ## What remains after discarding phase -/

/-- Every readout of a full record can also be made from its complex coefficients. -/
theorem complexReadout {A : Type*} (read : (ZMod N → ℂ) → A) :
    ∃ D : (ZMod N → ℂ) → A, ∀ f, D (ZMod.dft f) = read f :=
  ⟨fun F => read (ZMod.dft.symm F), fun f => by simp⟩

/-- Positive displacement delays a sample, with wraparound modulo `N`. -/
def shift (d : ZMod N) (f : ZMod N → ℂ) (t : ZMod N) : ℂ := f (t - d)

/-- The phase multiplier is `exp(-2π i d k / N)`. -/
theorem dftShift (d : ZMod N) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (shift d f) k = ZMod.stdAddChar (-(d * k)) * ZMod.dft f k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
  rw [show Equiv.addRight d x = x + d from rfl]
  simp only [shift, add_sub_cancel_right, add_mul, neg_add,
    AddChar.map_add_eq_mul, smul_eq_mul]
  ring

theorem powerShift (d : ZMod N) (f : ZMod N → ℂ) : power (shift d f) = power f := by
  funext k
  rw [power, power, dftShift, norm_mul, normStdAddChar, one_mul]

/-- A single pulse at a specified slot, with complex payload `a`. -/
def pulse (s : ZMod N) (a : ℂ) (t : ZMod N) : ℂ := if t = s then a else 0

omit [NeZero N] in
theorem pulseNeZero (s : ZMod N) {a : ℂ} (ha : a ≠ 0) : pulse s a ≠ 0 := by
  intro h
  exact ha (by simpa [pulse] using congrFun h s)

theorem dftPulse (s : ZMod N) (a : ℂ) (k : ZMod N) :
    ZMod.dft (pulse s a) k = ZMod.stdAddChar (-(s * k)) * a := by
  simp [ZMod.dft_apply, smul_eq_mul, pulse]

theorem powerPulse (s : ZMod N) (a : ℂ) : power (pulse s a) = fun _ => ‖a‖ ^ 2 := by
  funext k
  rw [power, dftPulse, norm_mul, normStdAddChar, one_mul]

/-- A pulse attains the support bound, at any time and any nonzero amplitude. -/
theorem pulseSaturates (s : ZMod N) {a : ℂ} (ha : a ≠ 0) :
    (slots (pulse s a)).card = 1 ∧ (slots (ZMod.dft (pulse s a))).card = N := by
  have ht : slots (pulse s a) = {s} := by
    ext t
    simp [slots, pulse, ha]
  have hk : slots (ZMod.dft (pulse s a)) = Finset.univ := by
    ext k
    have hn : ZMod.stdAddChar (-(s * k)) ≠ 0 := norm_ne_zero_iff.mp (by rw [normStdAddChar]; norm_num)
    simp [slots, dftPulse, hn, ha]
  simp [ht, hk, ZMod.card]

/-- Every nonzero pulse gives the same uniform probability law over frequencies. -/
theorem pulsePowerLaw (s : ZMod N) {a : ℂ} (ha : a ≠ 0) :
    powerLaw (pulse s a) (pulseNeZero s ha) = uniformDist (ZMod N) := by
  refine FinDist.ext fun k => ?_
  dsimp only [powerLaw, uniformDist]
  rw [powerPulse, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  rw [← one_div, ← mul_div_mul_right 1 _ h, one_mul]

/-- Keep exactly the slots observed through the end of slot `d`.
Here the clock uses the fixed representatives `0, …, N - 1`. -/
def through (d : ℕ) (f : ZMod N → ℂ) (t : ZMod N) : ℂ := if t.val ≤ d then f t else 0

omit [NeZero N] in
theorem lateSilence {s : ZMod N} {d : ℕ} (h : d < s.val) (a : ℂ) :
    through d (pulse s a) = 0 := by
  funext t
  by_cases ht : t = s
  · simp [through, ht, not_le.mpr h]
  · simp [through, pulse, ht]

/-- The arrival slot is fixed. A single decoder must return the payload for every amplitude. -/
def ReadableBy (s : ZMod N) (d : ℕ) : Prop :=
  ∃ D : (ZMod N → ℂ) → ℂ, ∀ a, D (through d (pulse s a)) = a

omit [NeZero N] in
theorem readableByIff (s : ZMod N) (d : ℕ) : ReadableBy s d ↔ s.val ≤ d := by
  constructor
  · rintro ⟨D, hD⟩
    by_contra! h
    have hp := hD 1
    have hm := hD (-1)
    rw [lateSilence h] at hp hm
    norm_num [hp] at hm
  · exact fun h => ⟨fun f => f s, fun a => by simp [through, pulse, h]⟩

/-- In the eight-slot example, power agrees for every payload. The same
deadline separates the two channels. Allowing slot 5 removes the split. -/
theorem eightSlots :
    (∀ a, power (pulse (1 : ZMod 8) a) = power (pulse (5 : ZMod 8) a)) ∧
    ReadableBy (1 : ZMod 8) 3 ∧ ¬ ReadableBy (5 : ZMod 8) 3 ∧ ReadableBy (5 : ZMod 8) 5 := by
  refine ⟨fun a => by rw [powerPulse, powerPulse], ?_⟩
  simp only [readableByIff]
  decide

/-- Even the full power spectrum of a unit pulse cannot certify whether the
arrival slot permits reading its payload by the deadline. -/
theorem noPowerDecoder {s t : ZMod N} {d : ℕ} (hs : s.val ≤ d) (ht : d < t.val) :
    ¬ ∃ D : (ZMod N → ℝ) → Prop, ∀ u : ZMod N, D (power (pulse u 1)) ↔ ReadableBy u d := by
  rintro ⟨D, hD⟩
  have h := (hD s).mpr ((readableByIff s d).mpr hs)
  rw [powerPulse, ← powerPulse t] at h
  exact (not_le.mpr ht) ((readableByIff t d).mp ((hD t).mp h))

end Dao.Analysis.Dynamics.FourierReadout
