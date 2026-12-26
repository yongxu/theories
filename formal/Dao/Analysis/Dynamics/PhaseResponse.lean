import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.PNat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# What a bank of linear oscillators misses about a squared signal

**Main theorem.** `sameEnergyIff`: driving the oscillator at frequency `m` by the square of three tones `n, n+m, n+2m` yields the same final energy iff `cos (a - 2 * b + c)` agrees.

Time is measured in radians of a 1 Hz clock. Each undamped oscillator starts
at rest at zero. The sources are prescribed and receive no back reaction.
For unit tones at integer frequencies n, n+m, n+2m with 0 < m < n,
`sameEnergyIff` identifies the exact phase statistic for the final energy of
the oscillator at m driven by their squared sum. The readout is twice the
normalized mechanical energy.
`noPowerDecoder` compares this to measuring the original sum at every
positive integer frequency over the same window.

The single-frequency solutions and uniqueness argument adapt the archived
Resonance and AfterSound calculations. No damping, partial windows or
empirical coupling law are inferred here.
-/

noncomputable section
namespace Dao.Analysis.Dynamics.PhaseResponse

open Real

/-- The drive is applied up to the reading at one second, i.e. `t = 2π`.
Use solutions on the real line for the specified, continuously extended drive. -/
def Finish (m : ℕ) (F : ℝ → ℝ) (r k : ℝ) : Prop :=
  ∃ x v : ℝ → ℝ, (∀ t, HasDerivAt x (v t) t ∧
    HasDerivAt v (F t - (m : ℝ) ^ 2 * x t) t) ∧
    x 0 = 0 ∧ v 0 = 0 ∧ x (2 * π) = r ∧ v (2 * π) = k

/-- Twice the normalized mechanical energy at position `r` and velocity `k`. -/
def energy2 (m : ℕ) (r k : ℝ) := k ^ 2 + (m * r) ^ 2

variable {m n : ℕ} {F G : ℝ → ℝ} {r s k z : ℝ}

/-- The difference of two solutions has constant energy and starts at zero. -/
theorem Finish.unique (p : Finish m F r k) (q : Finish m F s z) (hm : 0 < m) :
    r = s ∧ k = z := by
  obtain ⟨x, v, h, hx, hv, rfl, rfl⟩ := p
  obtain ⟨y, w, g, hy, hw, rfl, rfl⟩ := q
  let E := fun t => (v t - w t) ^ 2 + ((m : ℝ) * (x t - y t)) ^ 2
  have flat (t : ℝ) : HasDerivAt E 0 t := by
    have dx := ((h t).1.sub (g t).1).const_mul (m : ℝ)
    have dv := (h t).2.sub (g t).2
    convert (dv.pow 2).add (dx.pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  have he := is_const_of_deriv_eq_zero (fun t => (flat t).differentiableAt)
    (fun t => (flat t).deriv) (2 * π) 0
  simp [E, hx, hy, hv, hw] at he
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨dv, dx⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp dx)).resolve_left pos.ne'),
    sub_eq_zero.mp (sq_eq_zero_iff.mp dv)⟩

private theorem Finish.add (p : Finish m F r k) (q : Finish m G s z) :
    Finish m (fun t => F t + G t) (r + s) (k + z) := by
  obtain ⟨x, v, h, x₀, v₀, x₁, v₁⟩ := p
  obtain ⟨y, w, g, y₀, w₀, y₁, w₁⟩ := q
  refine ⟨fun t => x t + y t, fun t => v t + w t, ?_, by simp [x₀, y₀],
    by simp [v₀, w₀], by simp [x₁, y₁], by simp [v₁, w₁]⟩
  intro t
  refine ⟨(h t).1.add (g t).1, ?_⟩
  convert (h t).2.add (g t).2 using 1
  ring

private theorem Finish.scale (p : Finish m F r k) (c : ℝ) :
    Finish m (fun t => c * F t) (c * r) (c * k) := by
  obtain ⟨x, v, h, x₀, v₀, x₁, v₁⟩ := p
  refine ⟨fun t => c * x t, fun t => c * v t, ?_, by simp [x₀], by simp [v₀],
    by simp [x₁], by simp [v₁]⟩
  intro t
  refine ⟨(h t).1.const_mul c, ?_⟩
  convert (h t).2.const_mul c using 1
  ring

def wave (n : ℕ) (a t : ℝ) := cos (a + n * t)

private theorem angle (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
  simpa using (hasDerivAt_id' t).const_mul (n : ℝ)

private theorem sinEnd (n : ℕ) : sin (n * (2 * π)) = 0 := by
  simpa using sin_add_nat_mul_two_pi 0 n

/-- The free oscillation enforcing the initial conditions returns with the drive. -/
private theorem off (hm : 0 < m) (hne : n ≠ m) (a : ℝ) :
    Finish m (wave n a) 0 0 := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have sq : (m : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := by
    have ne : (n : ℝ) ≠ m := by exact_mod_cast hne
    intro e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e) with e | e
    · exact ne e.symm
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  let D := ((m : ℝ) ^ 2 - (n : ℝ) ^ 2) * m
  refine ⟨fun t => (cos (a + n * t) * m - cos (m * t) * (m * cos a) +
      sin (m * t) * (n * sin a)) / D,
    fun t => (-sin (a + n * t) * n * m - -sin (m * t) * m * (m * cos a) +
      cos (m * t) * m * (n * sin a)) / D, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have dn := (angle n t).const_add a
    have dm := angle m t
    constructor
    · exact (((dn.cos.mul_const _).sub (dm.cos.mul_const _)).add
        (dm.sin.mul_const _)).div_const D
    · convert ((((dn.sin.neg.mul_const (n : ℝ)).mul_const (m : ℝ)).sub
        ((dm.sin.neg.mul_const (m : ℝ)).mul_const (m * cos a))).add
        ((dm.cos.mul_const (m : ℝ)).mul_const (n * sin a))).div_const D using 1
      unfold D wave
      field_simp
      ring
  all_goals
    simp [sinEnd, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi,
      show D ≠ 0 from mul_ne_zero sq pos.ne']
    ring

/-- At resonance the phase controls both final coordinates. -/
private theorem on (hm : 0 < m) (a : ℝ) :
    Finish m (wave m a) (π * sin a / m) (π * cos a) := by
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨fun t => (t * sin (a + m * t) * m - sin (m * t) * sin a) / (2 * (m : ℝ) ^ 2),
    fun t => (sin (a + m * t) + t * (cos (a + m * t) * m) - cos (m * t) * sin a) /
      (2 * (m : ℝ)), ?_, by simp, by simp, ?_, ?_⟩
  · intro t
    have dm := angle m t
    have da := dm.const_add a
    constructor
    · convert ((((hasDerivAt_id' t).mul da.sin).mul_const (m : ℝ)).sub
        (dm.sin.mul_const (sin a))).div_const (2 * (m : ℝ) ^ 2) using 1
      field_simp
    · convert ((da.sin.add ((hasDerivAt_id' t).mul (da.cos.mul_const (m : ℝ)))).sub
        (dm.cos.mul_const (sin a))).div_const (2 * (m : ℝ)) using 1
      unfold wave
      field_simp
      ring
  all_goals
    simp only [sinEnd, cos_nat_mul_two_pi, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    field_simp
    ring

/-- In a cross term the sum frequency is above the receiver. The difference
frequency contributes exactly the endpoint of its own phase-shifted drive. -/
private theorem cross (hm : 0 < m) (hn : m < n) (d : ℕ) (a b : ℝ)
    (low : Finish m (wave d (b - a)) r k) :
    Finish m (fun t => 2 * wave n a t * wave (n + d) b t) r k := by
  have h := low.add (off (n := n + d + n) hm (by omega) (b + a))
  simp only [add_zero] at h
  convert h using 1
  funext t
  unfold wave
  rw [show b + a + (↑(n + d + n) : ℝ) * t = (b + ↑(n + d) * t) + (a + n * t)
        by push_cast; ring,
      show b - a + (d : ℝ) * t = (b + ↑(n + d) * t) - (a + n * t)
        by push_cast; ring,
      cos_sub (b + ↑(n + d) * t) (a + n * t), cos_add (b + ↑(n + d) * t) (a + n * t)]
  ring

private theorem squareOff (hm : 0 < m) (hn : m < n) (a : ℝ) :
    Finish m (fun t => (wave n a t) ^ 2) 0 0 := by
  have h := (cross hm hn 0 a a (off hm (by omega) _)).scale (1 / 2)
  simp only [Nat.add_zero, mul_zero] at h
  convert h using 1
  funext t
  ring

/-- Three externally maintained tones at frequencies `n, n + m, n + 2m`. -/
def signal (n m : ℕ) (a b c t : ℝ) :=
  wave n a t + wave (n + m) b t + wave (n + m + m) c t

def drive (n m : ℕ) (a b c t : ℝ) := signal n m a b c t ^ 2

/-- Only the two adjacent pairs resonate. Their signed coordinates add. -/
theorem tripleFinish (hm : 0 < m) (hn : m < n) (a b c : ℝ) :
    Finish m (drive n m a b c) (π * (sin (b - a) + sin (c - b)) / m)
      (π * (cos (b - a) + cos (c - b))) := by
  have hn' : m < n + m := by omega
  have squares := ((squareOff hm hn a).add (squareOff hm hn' b)).add
    (squareOff (n := n + m + m) hm (by omega) c)
  have outer := cross hm hn (m + m) a c (off hm (by omega) _)
  have pairs := (cross hm hn m a b (on hm _)).add (cross hm hn' m b c (on hm _))
  have h := (squares.add outer).add pairs
  simp only [zero_add, ← Nat.add_assoc] at h
  convert h using 1
  · funext t
    unfold drive signal
    ring
  · ring
  · ring

/-- Any solution has this energy. The second phase difference survives
the superposition of the two resonant contributions. -/
theorem tripleEnergy (hm : 0 < m) (hn : m < n) {a b c : ℝ}
    (h : Finish m (drive n m a b c) r k) :
    energy2 m r k = 2 * π ^ 2 * (1 + cos (a - 2 * b + c)) := by
  obtain ⟨rfl, rfl⟩ := h.unique (tripleFinish hm hn a b c) hm
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have sum : (cos (b - a) + cos (c - b)) ^ 2 + (sin (b - a) + sin (c - b)) ^ 2 =
      2 * (1 + cos (a - 2 * b + c)) := by
    rw [show a - 2 * b + c = (c - b) - (b - a) by ring, cos_sub (c - b) (b - a)]
    linarith only [cos_sq_add_sin_sq (b - a), cos_sq_add_sin_sq (c - b)]
  unfold energy2
  rw [mul_div_cancel₀ _ pos.ne', mul_pow, mul_pow, ← mul_add, sum]
  ring

theorem sameEnergyIff (hm : 0 < m) (hn : m < n) {a b c a' b' c' : ℝ}
    (h : Finish m (drive n m a b c) r k) (g : Finish m (drive n m a' b' c') s z) :
    energy2 m r k = energy2 m s z ↔ cos (a - 2 * b + c) = cos (a' - 2 * b' + c') := by
  rw [tripleEnergy hm hn h, tripleEnergy hm hn g]
  have pos : 0 < 2 * π ^ 2 := mul_pos zero_lt_two (pow_pos pi_pos _)
  exact ⟨fun e => add_left_cancel (mul_left_cancel₀ pos.ne' e), fun e => by rw [e]⟩

/-- Moving the clock origin shifts each phase by its own frequency times the offset. -/
theorem timeShift (n m : ℕ) (a b c t : ℝ) :
    cos ((a + n * t) - 2 * (b + ↑(n + m) * t) + (c + ↑(n + m + m) * t)) =
      cos (a - 2 * b + c) := by
  push_cast
  congr 1
  ring

/-- Reversing only the highest tone leaves both coordinates zero. -/
theorem flipCancels (hm : 0 < m) (hn : m < n) :
    Finish m (drive n m 0 0 0) 0 (2 * π) ∧ Finish m (drive n m 0 0 π) 0 0 := by
  constructor
  · simpa [mul_add, two_mul] using tripleFinish hm hn 0 0 0
  · simpa using tripleFinish hm hn 0 0 π

/-- Zero velocity alone could also mean all remaining energy is potential. -/
theorem turningPoint (hm : 0 < m) (hn : m < n) :
    Finish m (drive n m 0 (π / 2) π) (2 * π / m) 0 := by
  simpa [show π - π / 2 = π / 2 by ring, mul_add, two_mul] using
    tripleFinish hm hn 0 (π / 2) π

/-- Read the endpoint energy of the original signal at each positive integer
frequency, using the same linear equation and duration for every measurement. -/
def Reads (F : ℝ → ℝ) (P : ℕ+ → ℝ) : Prop :=
  ∀ i : ℕ+, ∃ r k, Finish i F r k ∧ energy2 i r k = P i

/-- There is no further choice of readings from other solutions. -/
theorem Reads.unique {P Q : ℕ+ → ℝ} (p : Reads F P) (q : Reads F Q) : P = Q := by
  funext i
  obtain ⟨r, k, h, e⟩ := p i
  obtain ⟨s, z, g, d⟩ := q i
  obtain ⟨rfl, rfl⟩ := h.unique g i.2
  exact e.symm.trans d

/-- For the chosen duration and units, an isolated unit tone leaves `π²`
at its own frequency. This is an oscillator reading, in twice-energy units. -/
def linePower (n m : ℕ) (i : ℕ+) : ℝ :=
  if n = i.val ∨ n + m = i.val ∨ n + m + m = i.val then π ^ 2 else 0

/-- All readings are independent of the three initial phases. -/
theorem linearReadings (hm : 0 < m) (n : ℕ) (a b c : ℝ) :
    Reads (signal n m a b c) (linePower n m) := by
  rintro ⟨i, hi⟩
  have sol (j : ℕ) (u : ℝ) :
      Finish i (wave j u) (if j = i then π * sin u / i else 0)
        (if j = i then π * cos u else 0) := by
    split
    · subst j
      exact on hi u
    · exact off hi (by assumption) u
  have one (u : ℝ) : energy2 i (π * sin u / i) (π * cos u) = π ^ 2 := by
    have pos : 0 < (i : ℝ) := Nat.cast_pos.mpr hi
    unfold energy2
    rw [mul_div_cancel₀ _ pos.ne', mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have h := ((sol n a).add (sol (n + m) b)).add (sol (n + m + m) c)
  refine ⟨_, _, h, ?_⟩
  by_cases ha : n = i
  · subst i
    simpa [linePower, hm.ne', show n + m + m ≠ n by omega] using one a
  by_cases hb : n + m = i
  · subst i
    simpa [linePower, hm.ne'] using one b
  by_cases hc : n + m + m = i
  · subst i
    simpa [linePower, ha, hm.ne'] using one c
  simp [linePower, ha, hb, hc, energy2]

/-- Even with fixed, known frequencies, no function of the entire bank of
linear energy readings recovers the energy after joint squaring for all phases. -/
theorem noPowerDecoder (hm : 0 < m) (hn : m < n) :
    ¬ ∃ f : (ℕ+ → ℝ) → ℝ, ∀ a b c r k P, Reads (signal n m a b c) P →
      Finish m (drive n m a b c) r k → f P = energy2 m r k := by
  rintro ⟨f, h⟩
  obtain ⟨p, q⟩ := flipCancels hm hn
  have first := h 0 0 0 _ _ _ (linearReadings hm n 0 0 0) p
  have second := h 0 0 π _ _ _ (linearReadings hm n 0 0 π) q
  have pos : 0 < (2 * π) ^ 2 := pow_pos (mul_pos zero_lt_two pi_pos) _
  exact pos.ne' (by simpa [energy2] using first.symm.trans second)

end Dao.Analysis.Dynamics.PhaseResponse
