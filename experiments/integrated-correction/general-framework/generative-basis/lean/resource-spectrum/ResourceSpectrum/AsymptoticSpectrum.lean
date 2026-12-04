import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Becoming.Kernel.DissipativeOpen
import OperationalSpace.DonskerVaradhan
import OperationalSpace.WillemsDissipative

/-!
# Ordered-Semiring Resource Spectrum & Strassen–Fritz Positivstellensatz (`ResourceSpectrum.AsymptoticSpectrum`)

Joins Core Kernel I (`Becoming.Kernel.DissipativeOpen.OrderedScale`) and Core Kernel II
(`OperationalSpace.DonskerVaradhan`, `OperationalSpace.Willems`) with an instance-free
formalization of ordered-semiring asymptotic spectra and a 4-stage Strassen–Fritz
Positivstellensatz for **cancellative, difference-product-compatible Archimedean ordered semirings**:

1. **Ordered-Semiring Resource Order (`ResourceOrder`):**
   `ResourceOrder`, `ResourceOrder.NonCollapsing`, `ResourceOrder.toMulOrderedScale`
   (an instance of `Becoming.Kernel.DissipativeOpen.OrderedScale`), and
   `toMulOrderedScale_interchange`.
   *Scope note:* `ResourceOrder` assumes additive order cancellation (`add_le_cancel`),
   difference-product compatibility (`mul_diff_le`), and an Archimedean integer unit bound
   (`archimedean`), so localization (`LocFrac R`) uses positive integer denominators `ℕ+` rather
   than arbitrary nonzero semiring elements as in Strassen's non-cancellative tensor semiring and
   Fritz (2021, Def. 2.4 / Cor. 2.18). Under these hypotheses, strict spectral separation yields
   the stronger intermediate integer-multiple certificate `strict_comparison_integer_multiple`
   (`∃ k > 0, k • X ≤ k • Y`), from which the power-level Strassen–Fritz comparison follows.
2. **Spectral Points & Asymptotic Preorder:**
   `SpectralPoint`, `natLogRate`, `logRate`, `AsymptoticLe`,
   `asymptoticLe_implies_spectral_le`, `spectralSet`, and `isCompact_spectralSet`.
3. **Strassen–Fritz Positivstellensatz (4-stage instance-free proof):**
   - Stage 1: localized `ℚ`-space `LocFrac R` (with `ℕ+` denominators) and positive cone `locCone R`,
   - Stage 2: instance-free `riesz_extension_rat` via `zorn_le_nonempty₀`,
   - Stage 3: Tychonoff compactness (`isCompact_univ_pi`) + minimal extreme face via
     `zorn_superset` + multiplicative decomposition `u = s / (1 + s), v = 1 / (1 + s)`,
   - Stage 4: compactness + denominator clearing, yielding `spectrum_nonempty_iff`,
     `strict_comparison_integer_multiple` (`k • X ≤ k • Y`), and `strassen_fritz_strict_comparison`
     (`X^m ≤ K • Y^m` and `AsymptoticLe R X Y`).
4. **Donsker–Varadhan & Willems Proof-Term Joins:**
   - `unifPrior`, `unifPrior_isFullSupportPrior`, `scaled_logSumExp_eq_dv_add_log_card`,
     `spectral_sum_branch_bound` (via `OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup`),
     `resourceSum`, `spectral_directSum_branch_bound` (resource-level Eq. 2.3 direct-sum bound),
     and `scaled_logSumExp_variational_sSup` (via `OperationalSpace.DonskerVaradhan.donsker_varadhan_sSup`).
   - `spectralReductionToWillems` and `spectralReduction_sublevel_certifies_kernel` (via
     `OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel`).
5. **Concrete Non-Vacuous Model (`Fin n → ℕ`):**
   `finNatResourceOrder`, `finNatCoordSpectralPoint`, `finNatResourceOrder_nonCollapsing`,
   and `finNatResourceOrder_strict_witness`.

All declarations are named and non-private, contain zero `lemma`, `class`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide`, `implemented_by`, or unnamed `instance`, and use
zero forbidden market words.
-/

namespace ResourceSpectrum.AsymptoticSpectrum

universe u v w

/-! ## 1. Ordered-Semiring Resource Order & Kernel Scale Join -/

/-- Instance-free **cancellative, difference-product-compatible Archimedean ordered semiring**:
ordered commutative semiring with zero lower bound (`zero_le`), additive order cancellation
(`add_le_cancel : a + c ≤ b + c → a ≤ b`), difference-product compatibility
(`mul_diff_le : a ≤ b → d ≤ c → ac + bd ≤ ad + bc`), and Archimedean unit bound
(`archimedean : ∀ a, ∃ n, a ≤ n • 1`).

Unlike Strassen's non-cancellative tensor semiring and Fritz (2021, Def. 2.4 / Cor. 2.18) where
localization is taken at arbitrary nonzero elements, `ResourceOrder` supports localization at
positive integer denominators `ℕ+` (`LocFrac R`), yielding the integer-multiple comparison
certificate `strict_comparison_integer_multiple` (`∃ k > 0, k • X ≤ k • Y`). -/
structure ResourceOrder (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  le : α → α → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  zero_le : ∀ a, le zero a
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  mul_le_mul : ∀ {a b c d}, le a b → le c d → le (mul a c) (mul b d)
  mul_diff_le : ∀ {a b c d}, le a b → le d c →
    le (add (mul a c) (mul b d)) (add (mul a d) (mul b c))
  add_le_cancel : ∀ {a b c}, le (add a c) (add b c) → le a b
  archimedean : ∀ a, ∃ n : ℕ, le a (Nat.rec zero (fun _ acc => add acc one) n)

/-- Natural-number scalar multiplication on a `ResourceOrder`. -/
def ResourceOrder.nsmul {α : Type u} (R : ResourceOrder α) : ℕ → α → α
  | 0, _ => R.zero
  | n + 1, a => R.add (R.nsmul n a) a

/-- Canonical embedding of `ℕ` into a `ResourceOrder` via repeated addition of `R.one`. -/
def ResourceOrder.ofNat {α : Type u} (R : ResourceOrder α) (n : ℕ) : α :=
  R.nsmul n R.one

/-- Natural-number power on a `ResourceOrder`. -/
def ResourceOrder.npow {α : Type u} (R : ResourceOrder α) : α → ℕ → α
  | _, 0 => R.one
  | a, n + 1 => R.mul (R.npow a n) a

theorem ResourceOrder.le_of_eq {α : Type u} (R : ResourceOrder α) {a b : α} (h : a = b) :
    R.le a b :=
  h ▸ R.le_refl a

theorem ResourceOrder.add_left_comm {α : Type u} (R : ResourceOrder α) (a b c : α) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

theorem ResourceOrder.add_four {α : Type u} (R : ResourceOrder α) (a b c d : α) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, R.add_assoc, R.add_left_comm b c d]

theorem ResourceOrder.ofNat_eq_rec {α : Type u} (R : ResourceOrder α) :
    ∀ n : ℕ, R.ofNat n = Nat.rec R.zero (fun _ acc => R.add acc R.one) n
  | 0 => rfl
  | n + 1 => congrArg (fun x => R.add x R.one) (R.ofNat_eq_rec n)

theorem ResourceOrder.nsmul_zero {α : Type u} (R : ResourceOrder α) :
    ∀ n : ℕ, R.nsmul n R.zero = R.zero
  | 0 => rfl
  | n + 1 => by simp [ResourceOrder.nsmul, R.nsmul_zero n, R.add_zero]

theorem ResourceOrder.nsmul_add {α : Type u} (R : ResourceOrder α) (m : ℕ) :
    ∀ n (a : α), R.nsmul (m + n) a = R.add (R.nsmul m a) (R.nsmul n a)
  | 0, a => by simp [ResourceOrder.nsmul, R.add_zero]
  | n + 1, a => by
    rw [← Nat.add_assoc, ResourceOrder.nsmul, ResourceOrder.nsmul, R.nsmul_add m n a, R.add_assoc]

theorem ResourceOrder.nsmul_add_arg {α : Type u} (R : ResourceOrder α) :
    ∀ (n : ℕ) (a b : α), R.nsmul n (R.add a b) = R.add (R.nsmul n a) (R.nsmul n b)
  | 0, _, _ => (R.zero_add R.zero).symm
  | n + 1, a, b => by
    simp only [ResourceOrder.nsmul]
    rw [R.nsmul_add_arg n a b, R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc (R.nsmul n b) a b, R.add_comm (R.nsmul n b) a, R.add_assoc]

theorem ResourceOrder.nsmul_mul {α : Type u} (R : ResourceOrder α) (m : ℕ) :
    ∀ (n : ℕ) (a : α), R.nsmul (m * n) a = R.nsmul m (R.nsmul n a)
  | 0, a => by simp [ResourceOrder.nsmul, R.nsmul_zero]
  | n + 1, a => by
    rw [Nat.mul_succ, R.nsmul_add, R.nsmul_mul m n a, ← R.nsmul_add_arg]
    rfl

theorem ResourceOrder.mul_nsmul {α : Type u} (R : ResourceOrder α) :
    ∀ (n : ℕ) (a b : α), R.mul a (R.nsmul n b) = R.nsmul n (R.mul a b)
  | 0, a, _ => R.mul_zero a
  | n + 1, a, b => by
    simp only [ResourceOrder.nsmul]
    rw [R.left_distrib, R.mul_nsmul n a b]

theorem ResourceOrder.nsmul_mul_left {α : Type u} (R : ResourceOrder α) (n : ℕ) (a b : α) :
    R.mul (R.nsmul n a) b = R.nsmul n (R.mul a b) := by
  rw [R.mul_comm, R.mul_nsmul, R.mul_comm]

theorem ResourceOrder.nsmul_eq_mul_ofNat {α : Type u} (R : ResourceOrder α) (n : ℕ) (a : α) :
    R.nsmul n a = R.mul (R.ofNat n) a := by
  rw [ResourceOrder.ofNat, R.nsmul_mul_left, R.one_mul]

theorem ResourceOrder.nsmul_le_nsmul {α : Type u} (R : ResourceOrder α) {a b : α} (h : R.le a b) :
    ∀ n : ℕ, R.le (R.nsmul n a) (R.nsmul n b)
  | 0 => R.le_refl R.zero
  | n + 1 => R.add_le_add (R.nsmul_le_nsmul h n) h

theorem ResourceOrder.nsmul_le_nsmul_of_le {α : Type u} (R : ResourceOrder α) (a : α) :
    ∀ {m n : ℕ}, m ≤ n → R.le (R.nsmul m a) (R.nsmul n a)
  | 0, _, _ => R.zero_le _
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | _ + 1, _ + 1, h =>
    R.add_le_add (R.nsmul_le_nsmul_of_le a (Nat.le_of_succ_le_succ h)) (R.le_refl a)

theorem ResourceOrder.le_nsmul {α : Type u} (R : ResourceOrder α) (a : α) {n : ℕ} (hn : 0 < n) :
    R.le a (R.nsmul n a) := by
  have h1 : R.nsmul 1 a = a := by simp [ResourceOrder.nsmul, R.zero_add]
  simpa [h1] using R.nsmul_le_nsmul_of_le a hn

/-- Non-collapsing resource order: `1 ≰ 0` (the trivial order where `1 ≤ 0` collapses all
elements to equivalent). -/
def ResourceOrder.NonCollapsing {α : Type u} (R : ResourceOrder α) : Prop :=
  ¬ R.le R.one R.zero

theorem ResourceOrder.collapsing_le_all {α : Type u} (R : ResourceOrder α) (h : R.le R.one R.zero)
    (a b : α) : R.le a b := by
  obtain ⟨N, hN⟩ := R.archimedean a
  rw [← R.ofNat_eq_rec N] at hN
  have hN0 : R.le (R.ofNat N) R.zero := by
    clear hN
    induction N with
    | zero => exact R.le_refl R.zero
    | succ n ih =>
      change R.le (R.add (R.ofNat n) R.one) R.zero
      rw [← R.zero_add R.zero]
      exact R.add_le_add ih h
  exact R.le_trans hN (R.le_trans hN0 (R.zero_le b))

theorem ResourceOrder.nonCollapsing_ofNat_add {α : Type u} (R : ResourceOrder α)
    (hNC : R.NonCollapsing) {k : ℕ} (hk : 0 < k) (e : α) :
    ¬ R.le (R.add (R.ofNat k) e) e := by
  intro h
  have h0 : R.le (R.add (R.ofNat k) e) (R.add R.zero e) := by simpa [R.zero_add] using h
  have hk0 : R.le (R.ofNat k) R.zero := R.add_le_cancel h0
  have h1k : R.le R.one (R.ofNat k) := by
    simpa [ResourceOrder.ofNat, ResourceOrder.nsmul, R.zero_add] using
      R.nsmul_le_nsmul_of_le R.one hk
  exact hNC (R.le_trans h1k hk0)

/-- Multiplicative `Becoming.Kernel.DissipativeOpen.OrderedScale` induced by `ResourceOrder`,
with `zero := R.one` and `add := R.mul`. -/
def ResourceOrder.toMulOrderedScale {α : Type u} (R : ResourceOrder α) :
    Becoming.Kernel.DissipativeOpen.OrderedScale α where
  zero := R.one
  add := R.mul
  le := R.le
  le_refl := R.le_refl
  le_trans := fun h₁ h₂ => R.le_trans h₁ h₂
  zero_add := R.one_mul
  add_zero := R.mul_one
  add_le_add := fun h₁ h₂ => R.mul_le_mul h₁ h₂

/-- `R.toMulOrderedScale` satisfies four-term `Interchange`. -/
theorem toMulOrderedScale_interchange {α : Type u} (R : ResourceOrder α) :
    Becoming.Kernel.DissipativeOpen.Interchange R.toMulOrderedScale := by
  intro a b c d
  change R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d)
  rw [R.mul_assoc, R.mul_assoc]
  congr 1
  rw [← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d]

/-! ## 2. Spectral Points, Log-Rates, Asymptotic Preorder & Compactness -/

/-- A point in the asymptotic spectrum of `R`: a monotone semiring homomorphism `α → ℝ`. -/
structure SpectralPoint {α : Type u} (R : ResourceOrder α) where
  eval : α → ℝ
  map_zero : eval R.zero = 0
  map_one : eval R.one = 1
  map_add : ∀ a b, eval (R.add a b) = eval a + eval b
  map_mul : ∀ a b, eval (R.mul a b) = eval a * eval b
  mono : ∀ {a b}, R.le a b → eval a ≤ eval b

theorem SpectralPoint.ext {α : Type u} {R : ResourceOrder α} {Φ Ψ : SpectralPoint R}
    (h : Φ.eval = Ψ.eval) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

theorem SpectralPoint.eval_nonneg {α : Type u} {R : ResourceOrder α} (Φ : SpectralPoint R)
    (a : α) : 0 ≤ Φ.eval a := by
  rw [← Φ.map_zero]
  exact Φ.mono (R.zero_le a)

theorem SpectralPoint.eval_nsmul {α : Type u} {R : ResourceOrder α} (Φ : SpectralPoint R) :
    ∀ (n : ℕ) (a : α), Φ.eval (R.nsmul n a) = (n : ℝ) * Φ.eval a
  | 0, _ => by simp [ResourceOrder.nsmul, Φ.map_zero]
  | n + 1, a => by
    simp only [ResourceOrder.nsmul, Φ.map_add, Φ.eval_nsmul n a, Nat.cast_succ]
    ring

theorem SpectralPoint.eval_ofNat {α : Type u} {R : ResourceOrder α} (Φ : SpectralPoint R)
    (n : ℕ) : Φ.eval (R.ofNat n) = (n : ℝ) := by
  rw [ResourceOrder.ofNat, Φ.eval_nsmul, Φ.map_one, mul_one]

theorem SpectralPoint.eval_npow {α : Type u} {R : ResourceOrder α} (Φ : SpectralPoint R) :
    ∀ (a : α) (n : ℕ), Φ.eval (R.npow a n) = (Φ.eval a) ^ n
  | _, 0 => by simp [ResourceOrder.npow, Φ.map_one]
  | a, n + 1 => by
    simp only [ResourceOrder.npow, Φ.map_mul, Φ.eval_npow a n, pow_succ]

/-- Natural log-rate `log k / n`. -/
noncomputable def natLogRate (k n : ℕ) : ℝ :=
  Real.log (k : ℝ) / (n : ℝ)

/-- Real log-rate `log x / n`. -/
noncomputable def logRate (x : ℝ) (n : ℕ) : ℝ :=
  Real.log x / (n : ℝ)

/-- Asymptotic resource preorder `X ≲ Y`: there exists a subexponential natural sequence
`c : ℕ → ℕ` (`c n > 0`, `natLogRate (c n) n → 0`) such that `X ^ n ≤ c n • Y ^ n` for all
`n ≥ 1`. -/
def AsymptoticLe {α : Type u} (R : ResourceOrder α) (X Y : α) : Prop :=
  ∃ c : ℕ → ℕ, (∀ n, 0 < c n) ∧
    Filter.Tendsto (fun n => natLogRate (c n) n) Filter.atTop (nhds 0) ∧
    ∀ n : ℕ, 1 ≤ n → R.le (R.npow X n) (R.nsmul (c n) (R.npow Y n))

/-- Every asymptotic inequality `X ≲ Y` implies `Φ(X) ≤ Φ(Y)` at every spectral point `Φ`. -/
theorem asymptoticLe_implies_spectral_le {α : Type u} {R : ResourceOrder α} {X Y : α}
    (h : AsymptoticLe R X Y) (Φ : SpectralPoint R) : Φ.eval X ≤ Φ.eval Y := by
  rcases eq_or_lt_of_le (Φ.eval_nonneg X) with hX0 | hXpos
  · rw [← hX0]
    exact Φ.eval_nonneg Y
  · obtain ⟨c, hcPos, hcLim, hcLe⟩ := h
    have hYpos : 0 < Φ.eval Y := by
      by_contra hYle
      have hY0 : Φ.eval Y = 0 := le_antisymm (not_lt.mp hYle) (Φ.eval_nonneg Y)
      have h1 := Φ.mono (hcLe 1 le_rfl)
      rw [Φ.eval_npow, pow_one, Φ.eval_nsmul, Φ.eval_npow, pow_one, hY0, mul_zero] at h1
      linarith
    have hLogBound : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (Φ.eval X) ≤ natLogRate (c n) n + Real.log (Φ.eval Y) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hEval := Φ.mono (hcLe n hn)
      rw [Φ.eval_npow, Φ.eval_nsmul, Φ.eval_npow] at hEval
      have hXnpow : 0 < (Φ.eval X) ^ n := pow_pos hXpos n
      have hcReal : 0 < (c n : ℝ) := Nat.cast_pos.mpr (hcPos n)
      have hYnpow : 0 < (Φ.eval Y) ^ n := pow_pos hYpos n
      have hLog := Real.log_le_log hXnpow hEval
      rw [Real.log_pow, Real.log_mul hcReal.ne' hYnpow.ne', Real.log_pow] at hLog
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hDiv := div_le_div_of_nonneg_right hLog hnPos.le
      have hnNe : (n : ℝ) ≠ 0 := hnPos.ne'
      calc
        Real.log (Φ.eval X) = ((n : ℝ) * Real.log (Φ.eval X)) / (n : ℝ) := by
          field_simp [hnNe]
        _ ≤ (Real.log (c n : ℝ) + (n : ℝ) * Real.log (Φ.eval Y)) / (n : ℝ) := hDiv
        _ = natLogRate (c n) n + Real.log (Φ.eval Y) := by
          unfold natLogRate
          field_simp [hnNe]
    have hLimRHS : Filter.Tendsto (fun n : ℕ => natLogRate (c n) n + Real.log (Φ.eval Y))
        Filter.atTop (nhds (0 + Real.log (Φ.eval Y))) :=
      hcLim.add tendsto_const_nhds
    rw [zero_add] at hLimRHS
    have hLogLe : Real.log (Φ.eval X) ≤ Real.log (Φ.eval Y) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hLimRHS hLogBound
    exact (Real.log_le_log_iff hXpos hYpos).mp hLogLe

/-- The spectral set embedded in `α → ℝ` with the product topology. -/
def spectralSet {α : Type u} (R : ResourceOrder α) : Set (α → ℝ) :=
  { f : α → ℝ |
    f R.zero = 0 ∧ f R.one = 1 ∧
    (∀ a b, f (R.add a b) = f a + f b) ∧
    (∀ a b, f (R.mul a b) = f a * f b) ∧
    (∀ a b, R.le a b → f a ≤ f b) }

/-- Convert a `SpectralPoint` to an element of `spectralSet`. -/
theorem SpectralPoint.eval_mem_spectralSet {α : Type u} {R : ResourceOrder α}
    (Φ : SpectralPoint R) : Φ.eval ∈ spectralSet R :=
  ⟨Φ.map_zero, Φ.map_one, Φ.map_add, Φ.map_mul, fun _ _ h => Φ.mono h⟩

/-- Reconstruct a `SpectralPoint` from membership in `spectralSet`. -/
def SpectralPoint.ofMem {α : Type u} {R : ResourceOrder α} {f : α → ℝ}
    (hf : f ∈ spectralSet R) : SpectralPoint R where
  eval := f
  map_zero := hf.1
  map_one := hf.2.1
  map_add := hf.2.2.1
  map_mul := hf.2.2.2.1
  mono := fun h => hf.2.2.2.2 _ _ h

/-- Tychonoff compactness of `spectralSet R` inside `α → ℝ`. -/
theorem isCompact_spectralSet {α : Type u} (R : ResourceOrder α) :
    IsCompact (spectralSet R) := by
  let bound : α → ℕ := fun a => Classical.choose (R.archimedean a)
  have hBound : ∀ a : α, R.le a (R.ofNat (bound a)) := fun a => by
    rw [R.ofNat_eq_rec]
    exact Classical.choose_spec (R.archimedean a)
  let box : Set (α → ℝ) := Set.univ.pi (fun a => Set.Icc (0 : ℝ) (bound a : ℝ))
  have hBoxCompact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hSub : spectralSet R ⊆ box := by
    intro f hf a _
    let hPhi := SpectralPoint.ofMem hf
    have hNonneg : 0 ≤ f a := hPhi.eval_nonneg a
    have hLe : f a ≤ (bound a : ℝ) := by
      have hM := hPhi.mono (hBound a)
      rw [hPhi.eval_ofNat] at hM
      exact hM
    exact ⟨hNonneg, hLe⟩
  have hClosed : IsClosed (spectralSet R) := by
    have h0 : IsClosed { f : α → ℝ | f R.zero = 0 } :=
      isClosed_eq (continuous_apply R.zero) continuous_const
    have h1 : IsClosed { f : α → ℝ | f R.one = 1 } :=
      isClosed_eq (continuous_apply R.one) continuous_const
    have hAdd : IsClosed { f : α → ℝ | ∀ a b, f (R.add a b) = f a + f b } := by
      rw [show { f : α → ℝ | ∀ a b, f (R.add a b) = f a + f b } =
          ⋂ a : α, ⋂ b : α, { f : α → ℝ | f (R.add a b) = f a + f b } by ext; simp]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (R.add a b))
          ((continuous_apply a).add (continuous_apply b))
    have hMul : IsClosed { f : α → ℝ | ∀ a b, f (R.mul a b) = f a * f b } := by
      rw [show { f : α → ℝ | ∀ a b, f (R.mul a b) = f a * f b } =
          ⋂ a : α, ⋂ b : α, { f : α → ℝ | f (R.mul a b) = f a * f b } by ext; simp]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (R.mul a b))
          ((continuous_apply a).mul (continuous_apply b))
    have hMono : IsClosed { f : α → ℝ | ∀ a b, R.le a b → f a ≤ f b } := by
      rw [show { f : α → ℝ | ∀ a b, R.le a b → f a ≤ f b } =
          ⋂ a : α, ⋂ b : α, ⋂ (_ : R.le a b), { f : α → ℝ | f a ≤ f b } by ext; simp]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply a) (continuous_apply b)
    exact h0.inter (h1.inter (hAdd.inter (hMul.inter hMono)))
  exact hBoxCompact.of_isClosed_subset hClosed hSub

/-! ## 3. Stage 1 — Localized `ℚ`-Space `LocFrac R` & Positive Cone `locCone R` -/

/-- Raw fraction triples `(a, b, k)` representing `(a - b) / k`. -/
def LocRaw (α : Type u) : Type u := α × α × ℕ+

/-- Preorder on raw fraction triples `(a - b)/k ≤ (c - d)/m`. -/
def locRawLe {α : Type u} (R : ResourceOrder α) (x y : LocRaw α) : Prop :=
  ∃ r : ℕ+,
    R.le (R.add (R.nsmul (r.1 * y.2.2.1) x.1) (R.nsmul (r.1 * x.2.2.1) y.2.1))
         (R.add (R.nsmul (r.1 * y.2.2.1) x.2.1) (R.nsmul (r.1 * x.2.2.1) y.1))

theorem locRawLe_refl {α : Type u} (R : ResourceOrder α) (x : LocRaw α) :
    locRawLe R x x := by
  refine ⟨1, ?_⟩
  rw [R.add_comm (R.nsmul ((1 : ℕ+).1 * x.2.2.1) x.2.1)]
  exact R.le_refl _

theorem locRawLe_trans {α : Type u} (R : ResourceOrder α) {x y z : LocRaw α}
    (h1 : locRawLe R x y) (h2 : locRawLe R y z) : locRawLe R x z := by
  rcases x with ⟨a, b, k⟩
  rcases y with ⟨c, d, m⟩
  rcases z with ⟨f, g, p⟩
  obtain ⟨r₁, hr₁⟩ := h1
  obtain ⟨r₂, hr₂⟩ := h2
  have hs1 := R.nsmul_le_nsmul hr₁ (r₂.1 * p.1)
  have hs2 := R.nsmul_le_nsmul hr₂ (r₁.1 * k.1)
  simp only [R.nsmul_add_arg, ← R.nsmul_mul] at hs1 hs2
  have hsum := R.add_le_add hs1 hs2
  let r₃ : ℕ+ := r₁ * r₂ * m
  have hr₃_val : r₃.1 = r₁.1 * r₂.1 * m.1 := rfl
  have hm1 : (r₂.1 * p.1) * (r₁.1 * m.1) = r₃.1 * p.1 := by rw [hr₃_val]; ring
  have hk1 : (r₂.1 * p.1) * (r₁.1 * k.1) = (r₁.1 * k.1) * (r₂.1 * p.1) := by ring
  have hm2 : (r₁.1 * k.1) * (r₂.1 * m.1) = r₃.1 * k.1 := by rw [hr₃_val]; ring
  rw [hm1, hk1, hm2] at hsum
  let C := R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) (R.add c d)
  have hRearrangeL :
      R.add (R.add (R.nsmul (r₃.1 * p.1) a) (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) d))
            (R.add (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) c) (R.nsmul (r₃.1 * k.1) g)) =
      R.add (R.add (R.nsmul (r₃.1 * p.1) a) (R.nsmul (r₃.1 * k.1) g)) C := by
    simp only [C, R.nsmul_add_arg]
    rw [R.add_comm (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) c) (R.nsmul (r₃.1 * k.1) g)]
    rw [R.add_four, R.add_comm (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) d)]
  have hRearrangeR :
      R.add (R.add (R.nsmul (r₃.1 * p.1) b) (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) c))
            (R.add (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) d) (R.nsmul (r₃.1 * k.1) f)) =
      R.add (R.add (R.nsmul (r₃.1 * p.1) b) (R.nsmul (r₃.1 * k.1) f)) C := by
    simp only [C, R.nsmul_add_arg]
    rw [R.add_comm (R.nsmul ((r₁.1 * k.1) * (r₂.1 * p.1)) d) (R.nsmul (r₃.1 * k.1) f)]
    exact R.add_four _ _ _ _
  rw [hRearrangeL, hRearrangeR] at hsum
  exact ⟨r₃, R.add_le_cancel hsum⟩

/-- Equivalence on raw fraction triples via antisymmetrization of `locRawLe`. -/
def locRawEquiv {α : Type u} (R : ResourceOrder α) (x y : LocRaw α) : Prop :=
  locRawLe R x y ∧ locRawLe R y x

/-- Explicit named `Setoid` for localized fraction triples. -/
def locSetoid {α : Type u} (R : ResourceOrder α) : Setoid (LocRaw α) where
  r := locRawEquiv R
  iseqv :=
    { refl := fun x => ⟨locRawLe_refl R x, locRawLe_refl R x⟩
      symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
      trans := fun ⟨h12, h21⟩ ⟨h23, h32⟩ =>
        ⟨locRawLe_trans R h12 h23, locRawLe_trans R h32 h21⟩ }

/-- Localized `ℚ`-algebra `LocFrac R`. -/
def LocFrac {α : Type u} (R : ResourceOrder α) : Type u :=
  Quotient (locSetoid R)

/-- Canonical embedding of `R` into `LocFrac R`. -/
def locOf {α : Type u} (R : ResourceOrder α) (a : α) : LocFrac R :=
  Quotient.mk (locSetoid R) (a, R.zero, 1)

/-- Zero in `LocFrac R`. -/
def locZero {α : Type u} (R : ResourceOrder α) : LocFrac R :=
  locOf R R.zero

/-- One in `LocFrac R`. -/
def locOne {α : Type u} (R : ResourceOrder α) : LocFrac R :=
  locOf R R.one

theorem locRawLe_add {α : Type u} (R : ResourceOrder α) {x₁ x₂ y₁ y₂ : LocRaw α}
    (hx : locRawLe R x₁ x₂) (hy : locRawLe R y₁ y₂) :
    locRawLe R
      (R.add (R.nsmul y₁.2.2.1 x₁.1) (R.nsmul x₁.2.2.1 y₁.1),
       R.add (R.nsmul y₁.2.2.1 x₁.2.1) (R.nsmul x₁.2.2.1 y₁.2.1),
       x₁.2.2 * y₁.2.2)
      (R.add (R.nsmul y₂.2.2.1 x₂.1) (R.nsmul x₂.2.2.1 y₂.1),
       R.add (R.nsmul y₂.2.2.1 x₂.2.1) (R.nsmul x₂.2.2.1 y₂.2.1),
       x₂.2.2 * y₂.2.2) := by
  rcases x₁ with ⟨a₁, b₁, k₁⟩
  rcases x₂ with ⟨a₂, b₂, k₂⟩
  rcases y₁ with ⟨c₁, d₁, m₁⟩
  rcases y₂ with ⟨c₂, d₂, m₂⟩
  obtain ⟨r₁, hr₁⟩ := hx
  obtain ⟨r₂, hr₂⟩ := hy
  have hs1 := R.nsmul_le_nsmul hr₁ (r₂.1 * m₁.1 * m₂.1)
  have hs2 := R.nsmul_le_nsmul hr₂ (r₁.1 * k₁.1 * k₂.1)
  simp only [R.nsmul_add_arg, ← R.nsmul_mul] at hs1 hs2
  have hsum := R.add_le_add hs1 hs2
  let r₃ : ℕ+ := r₁ * r₂
  refine ⟨r₃, ?_⟩
  dsimp only
  simp only [R.nsmul_add_arg, ← R.nsmul_mul]
  have e1 : (r₂.1 * m₁.1 * m₂.1) * (r₁.1 * k₂.1) = r₃.1 * (k₂.1 * m₂.1) * m₁.1 := by
    change (r₂.1 * m₁.1 * m₂.1) * (r₁.1 * k₂.1) = (r₁.1 * r₂.1) * (k₂.1 * m₂.1) * m₁.1; ring
  have e2 : (r₂.1 * m₁.1 * m₂.1) * (r₁.1 * k₁.1) = r₃.1 * (k₁.1 * m₁.1) * m₂.1 := by
    change (r₂.1 * m₁.1 * m₂.1) * (r₁.1 * k₁.1) = (r₁.1 * r₂.1) * (k₁.1 * m₁.1) * m₂.1; ring
  have e3 : (r₁.1 * k₁.1 * k₂.1) * (r₂.1 * m₂.1) = r₃.1 * (k₂.1 * m₂.1) * k₁.1 := by
    change (r₁.1 * k₁.1 * k₂.1) * (r₂.1 * m₂.1) = (r₁.1 * r₂.1) * (k₂.1 * m₂.1) * k₁.1; ring
  have e4 : (r₁.1 * k₁.1 * k₂.1) * (r₂.1 * m₁.1) = r₃.1 * (k₁.1 * m₁.1) * k₂.1 := by
    change (r₁.1 * k₁.1 * k₂.1) * (r₂.1 * m₁.1) = (r₁.1 * r₂.1) * (k₁.1 * m₁.1) * k₂.1; ring
  rw [e1, e2, e3, e4] at hsum
  have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
  simp only [hk_coe, ← Nat.mul_assoc] at hsum ⊢
  rw [R.add_four (R.nsmul _ a₁), R.add_four (R.nsmul _ b₁)]
  exact hsum

/-- Addition on `LocFrac R`. -/
def locAdd {α : Type u} (R : ResourceOrder α) : LocFrac R → LocFrac R → LocFrac R :=
  Quotient.lift₂
    (fun x y => Quotient.mk (locSetoid R)
      (R.add (R.nsmul y.2.2.1 x.1) (R.nsmul x.2.2.1 y.1),
       R.add (R.nsmul y.2.2.1 x.2.1) (R.nsmul x.2.2.1 y.2.1),
       x.2.2 * y.2.2))
    (fun _ _ _ _ hx hy => Quotient.sound
      ⟨locRawLe_add R hx.1 hy.1, locRawLe_add R hx.2 hy.2⟩)

theorem locRawLe_neg {α : Type u} (R : ResourceOrder α) {x y : LocRaw α}
    (h : locRawLe R x y) :
    locRawLe R (y.2.1, y.1, y.2.2) (x.2.1, x.1, x.2.2) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  dsimp only
  rw [R.add_comm (R.nsmul (r.1 * x.2.2.1) y.2.1), R.add_comm (R.nsmul (r.1 * x.2.2.1) y.1)]
  exact hr

/-- Negation on `LocFrac R`. -/
def locNeg {α : Type u} (R : ResourceOrder α) : LocFrac R → LocFrac R :=
  Quotient.lift
    (fun x => Quotient.mk (locSetoid R) (x.2.1, x.1, x.2.2))
    (fun _ _ h => Quotient.sound ⟨locRawLe_neg R h.2, locRawLe_neg R h.1⟩)

/-- Subtraction on `LocFrac R`. -/
def locSub {α : Type u} (R : ResourceOrder α) (x y : LocFrac R) : LocFrac R :=
  locAdd R x (locNeg R y)

theorem locRawLe_smulNat {α : Type u} (R : ResourceOrder α) (n : ℕ) {x y : LocRaw α}
    (h : locRawLe R x y) :
    locRawLe R (R.nsmul n x.1, R.nsmul n x.2.1, x.2.2)
               (R.nsmul n y.1, R.nsmul n y.2.1, y.2.2) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  have hns := R.nsmul_le_nsmul hr n
  simp only [R.nsmul_add_arg, ← R.nsmul_mul] at hns
  dsimp only
  rw [← R.nsmul_mul, ← R.nsmul_mul, ← R.nsmul_mul, ← R.nsmul_mul]
  simpa [Nat.mul_comm] using hns

/-- Rational scalar multiplication on `LocFrac R`. -/
def locSmul {α : Type u} (R : ResourceOrder α) (q : ℚ) : LocFrac R → LocFrac R :=
  Quotient.lift
    (fun x =>
      let denPos : ℕ+ := ⟨q.den, q.den_pos⟩
      if 0 ≤ q.num then
        Quotient.mk (locSetoid R) (R.nsmul q.num.natAbs x.1, R.nsmul q.num.natAbs x.2.1, denPos * x.2.2)
      else
        Quotient.mk (locSetoid R) (R.nsmul q.num.natAbs x.2.1, R.nsmul q.num.natAbs x.1, denPos * x.2.2))
    (fun x y ⟨h1, h2⟩ => by
      dsimp only
      have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
      split_ifs
      · apply Quotient.sound
        constructor
        · obtain ⟨r, hr⟩ := locRawLe_smulNat R q.num.natAbs h1
          refine ⟨r, ?_⟩
          dsimp only at hr ⊢
          have hden := R.nsmul_le_nsmul hr q.den
          simp only [R.nsmul_add_arg, ← R.nsmul_mul, hk_coe] at hden ⊢
          have eL1 : q.den * (r.1 * y.2.2.1 * q.num.natAbs) = r.1 * (q.den * y.2.2.1) * q.num.natAbs := by ring
          have eL2 : q.den * (r.1 * x.2.2.1 * q.num.natAbs) = r.1 * (q.den * x.2.2.1) * q.num.natAbs := by ring
          rw [eL1, eL2] at hden
          exact hden
        · obtain ⟨r, hr⟩ := locRawLe_smulNat R q.num.natAbs h2
          refine ⟨r, ?_⟩
          dsimp only at hr ⊢
          have hden := R.nsmul_le_nsmul hr q.den
          simp only [R.nsmul_add_arg, ← R.nsmul_mul, hk_coe] at hden ⊢
          have eL1 : q.den * (r.1 * x.2.2.1 * q.num.natAbs) = r.1 * (q.den * x.2.2.1) * q.num.natAbs := by ring
          have eL2 : q.den * (r.1 * y.2.2.1 * q.num.natAbs) = r.1 * (q.den * y.2.2.1) * q.num.natAbs := by ring
          rw [eL1, eL2] at hden
          exact hden
      · apply Quotient.sound
        constructor
        · obtain ⟨r, hr⟩ := locRawLe_smulNat R q.num.natAbs (locRawLe_neg R h2)
          refine ⟨r, ?_⟩
          dsimp only at hr ⊢
          have hden := R.nsmul_le_nsmul hr q.den
          simp only [R.nsmul_add_arg, ← R.nsmul_mul, hk_coe] at hden ⊢
          have eL1 : q.den * (r.1 * y.2.2.1 * q.num.natAbs) = r.1 * (q.den * y.2.2.1) * q.num.natAbs := by ring
          have eL2 : q.den * (r.1 * x.2.2.1 * q.num.natAbs) = r.1 * (q.den * x.2.2.1) * q.num.natAbs := by ring
          rw [eL1, eL2] at hden
          exact hden
        · obtain ⟨r, hr⟩ := locRawLe_smulNat R q.num.natAbs (locRawLe_neg R h1)
          refine ⟨r, ?_⟩
          dsimp only at hr ⊢
          have hden := R.nsmul_le_nsmul hr q.den
          simp only [R.nsmul_add_arg, ← R.nsmul_mul, hk_coe] at hden ⊢
          have eL1 : q.den * (r.1 * x.2.2.1 * q.num.natAbs) = r.1 * (q.den * x.2.2.1) * q.num.natAbs := by ring
          have eL2 : q.den * (r.1 * y.2.2.1 * q.num.natAbs) = r.1 * (q.den * y.2.2.1) * q.num.natAbs := by ring
          rw [eL1, eL2] at hden
          exact hden)

theorem locRawLe_mul_left {α : Type u} (R : ResourceOrder α) {c d : α} {k : ℕ+}
    (x y : LocRaw α) (hcd : R.le d c) (hxy : locRawLe R x y) :
    locRawLe R
      (R.add (R.mul c x.1) (R.mul d x.2.1), R.add (R.mul c x.2.1) (R.mul d x.1), k * x.2.2)
      (R.add (R.mul c y.1) (R.mul d y.2.1), R.add (R.mul c y.2.1) (R.mul d y.1), k * y.2.2) := by
  rcases x with ⟨a₁, b₁, m₁⟩
  rcases y with ⟨a₂, b₂, m₂⟩
  obtain ⟨r, hr⟩ := hxy
  refine ⟨r, ?_⟩
  let A := R.add (R.nsmul (r.1 * m₂.1) a₁) (R.nsmul (r.1 * m₁.1) b₂)
  let B := R.add (R.nsmul (r.1 * m₂.1) b₁) (R.nsmul (r.1 * m₁.1) a₂)
  have hDiff := R.mul_diff_le hcd hr
  have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
  dsimp only
  simp only [R.nsmul_add_arg, hk_coe]
  have e1 : r.1 * (k.1 * m₂.1) = k.1 * (r.1 * m₂.1) := by ring
  have e2 : r.1 * (k.1 * m₁.1) = k.1 * (r.1 * m₁.1) := by ring
  rw [e1, e2]
  have hkDiff := R.nsmul_le_nsmul hDiff k.1
  simp only [R.left_distrib, R.mul_nsmul, R.nsmul_add_arg, ← R.nsmul_mul] at hkDiff
  rw [R.add_four (R.nsmul _ (R.mul c a₁)),
      R.add_comm (R.add (R.nsmul _ (R.mul c a₁)) (R.nsmul _ (R.mul c b₂))),
      R.add_four (R.nsmul _ (R.mul c b₁)),
      R.add_comm (R.add (R.nsmul _ (R.mul c b₁)) (R.nsmul _ (R.mul c a₂)))]
  exact hkDiff

theorem locRawLe_mul {α : Type u} (R : ResourceOrder α) {x₁ x₂ y₁ y₂ : LocRaw α}
    (hx : locRawEquiv R x₁ x₂) (hy : locRawEquiv R y₁ y₂) :
    locRawEquiv R
      (R.add (R.mul x₁.1 y₁.1) (R.mul x₁.2.1 y₁.2.1),
       R.add (R.mul x₁.1 y₁.2.1) (R.mul x₁.2.1 y₁.1),
       x₁.2.2 * y₁.2.2)
      (R.add (R.mul x₂.1 y₂.1) (R.mul x₂.2.1 y₂.2.1),
       R.add (R.mul x₂.1 y₂.2.1) (R.mul x₂.2.1 y₂.1),
       x₂.2.2 * y₂.2.2) := by
  have step1 : ∀ (p q r : LocRaw α), locRawEquiv R q r →
      locRawLe R
        (R.add (R.mul p.1 q.1) (R.mul p.2.1 q.2.1),
         R.add (R.mul p.1 q.2.1) (R.mul p.2.1 q.1),
         p.2.2 * q.2.2)
        (R.add (R.mul p.1 r.1) (R.mul p.2.1 r.2.1),
         R.add (R.mul p.1 r.2.1) (R.mul p.2.1 r.1),
         p.2.2 * r.2.2) := by
    intro p q r hqr
    have hA := locRawLe_mul_left R (k := p.2.2) q r (R.zero_le p.1) hqr.1
    have hB := locRawLe_mul_left R (k := p.2.2) r q (R.zero_le p.2.1) hqr.2
    simp only [R.zero_mul, R.add_zero] at hA hB
    obtain ⟨r₁, hr₁⟩ := hA
    obtain ⟨r₂, hr₂⟩ := hB
    refine ⟨r₁ * r₂, ?_⟩
    have s1 := R.nsmul_le_nsmul hr₁ r₂.1
    have s2 := R.nsmul_le_nsmul hr₂ r₁.1
    have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
    simp only [R.nsmul_add_arg, ← R.nsmul_mul, hk_coe] at s1 s2 ⊢
    have hsum := R.add_le_add s1 s2
    have f1 : r₂.1 * (r₁.1 * (p.2.2.1 * r.2.2.1)) = r₁.1 * r₂.1 * (p.2.2.1 * r.2.2.1) := by ring
    have f2 : r₂.1 * (r₁.1 * (p.2.2.1 * q.2.2.1)) = r₁.1 * r₂.1 * (p.2.2.1 * q.2.2.1) := by ring
    have f3 : r₁.1 * (r₂.1 * (p.2.2.1 * q.2.2.1)) = r₁.1 * r₂.1 * (p.2.2.1 * q.2.2.1) := by ring
    have f4 : r₁.1 * (r₂.1 * (p.2.2.1 * r.2.2.1)) = r₁.1 * r₂.1 * (p.2.2.1 * r.2.2.1) := by ring
    rw [f1, f2, f3, f4] at hsum
    rw [R.add_four (R.nsmul _ (R.mul p.1 q.1)),
        R.add_comm (R.nsmul _ (R.mul p.2.1 q.2.1)) (R.nsmul _ (R.mul p.2.1 r.1)),
        R.add_four (R.nsmul _ (R.mul p.1 q.2.1)),
        R.add_comm (R.nsmul _ (R.mul p.2.1 q.1)) (R.nsmul _ (R.mul p.2.1 r.2.1))]
    exact hsum
  have hL := step1 x₁ y₁ y₂ hy
  have hR_aux := step1 y₂ x₁ x₂ hx
  have hR : locRawLe R
      (R.add (R.mul x₁.1 y₂.1) (R.mul x₁.2.1 y₂.2.1),
       R.add (R.mul x₁.1 y₂.2.1) (R.mul x₁.2.1 y₂.1),
       x₁.2.2 * y₂.2.2)
      (R.add (R.mul x₂.1 y₂.1) (R.mul x₂.2.1 y₂.2.1),
       R.add (R.mul x₂.1 y₂.2.1) (R.mul x₂.2.1 y₂.1),
       x₂.2.2 * y₂.2.2) := by
    simpa [R.mul_comm, R.add_comm, mul_comm] using hR_aux
  have hL2 := step1 x₂ y₂ y₁ ⟨hy.2, hy.1⟩
  have hR2_aux := step1 y₁ x₂ x₁ ⟨hx.2, hx.1⟩
  have hR2 : locRawLe R
      (R.add (R.mul x₂.1 y₁.1) (R.mul x₂.2.1 y₁.2.1),
       R.add (R.mul x₂.1 y₁.2.1) (R.mul x₂.2.1 y₁.1),
       x₂.2.2 * y₁.2.2)
      (R.add (R.mul x₁.1 y₁.1) (R.mul x₁.2.1 y₁.2.1),
       R.add (R.mul x₁.1 y₁.2.1) (R.mul x₁.2.1 y₁.1),
       x₁.2.2 * y₁.2.2) := by
    simpa [R.mul_comm, R.add_comm, mul_comm] using hR2_aux
  exact ⟨locRawLe_trans R hL hR, locRawLe_trans R hL2 hR2⟩

/-- Multiplication on `LocFrac R`. -/
def locMul {α : Type u} (R : ResourceOrder α) : LocFrac R → LocFrac R → LocFrac R :=
  Quotient.lift₂
    (fun x y => Quotient.mk (locSetoid R)
      (R.add (R.mul x.1 y.1) (R.mul x.2.1 y.2.1),
       R.add (R.mul x.1 y.2.1) (R.mul x.2.1 y.1),
       x.2.2 * y.2.2))
    (fun _ _ _ _ hx hy => Quotient.sound (locRawLe_mul R hx hy))

/-- Order relation on `LocFrac R`. -/
def locLe {α : Type u} (R : ResourceOrder α) : LocFrac R → LocFrac R → Prop :=
  Quotient.lift₂ (locRawLe R)
    (fun _ _ _ _ hx hy => propext
      ⟨fun h => locRawLe_trans R hx.2 (locRawLe_trans R h hy.1),
       fun h => locRawLe_trans R hx.1 (locRawLe_trans R h hy.2)⟩)

/-- Positive cone `locCone R := { x | 0 ≤ x }` in `LocFrac R`. -/
def locCone {α : Type u} (R : ResourceOrder α) : Set (LocFrac R) :=
  { x | locLe R (locZero R) x }

theorem locAdd_comm {α : Type u} (R : ResourceOrder α) (x y : LocFrac R) :
    locAdd R x y = locAdd R y x := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      dsimp only
      simp only [R.add_comm, mul_comm]
      exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩

theorem locAdd_assoc {α : Type u} (R : ResourceOrder α) (x y z : LocFrac R) :
    locAdd R (locAdd R x y) z = locAdd R x (locAdd R y z) := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      induction z using Quotient.ind with
      | _ z =>
        apply Quotient.sound
        have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
        dsimp only
        simp only [hk_coe, mul_assoc]
        have heq1 :
            R.add (R.add (R.nsmul (z.2.2.1 * y.2.2.1) x.1) (R.nsmul (z.2.2.1 * x.2.2.1) y.1))
                  (R.nsmul (x.2.2.1 * y.2.2.1) z.1) =
            R.add (R.nsmul (y.2.2.1 * z.2.2.1) x.1)
                  (R.nsmul x.2.2.1 (R.add (R.nsmul z.2.2.1 y.1) (R.nsmul y.2.2.1 z.1))) := by
          simp only [R.nsmul_add_arg, ← R.nsmul_mul]
          have c1 : z.2.2.1 * y.2.2.1 = y.2.2.1 * z.2.2.1 := by ring
          have c2 : z.2.2.1 * x.2.2.1 = x.2.2.1 * z.2.2.1 := by ring
          rw [c1, c2, R.add_assoc]
        have heq2 :
            R.add (R.add (R.nsmul (z.2.2.1 * y.2.2.1) x.2.1) (R.nsmul (z.2.2.1 * x.2.2.1) y.2.1))
                  (R.nsmul (x.2.2.1 * y.2.2.1) z.2.1) =
            R.add (R.nsmul (y.2.2.1 * z.2.2.1) x.2.1)
                  (R.nsmul x.2.2.1 (R.add (R.nsmul z.2.2.1 y.2.1) (R.nsmul y.2.2.1 z.2.1))) := by
          simp only [R.nsmul_add_arg, ← R.nsmul_mul]
          have c1 : z.2.2.1 * y.2.2.1 = y.2.2.1 * z.2.2.1 := by ring
          have c2 : z.2.2.1 * x.2.2.1 = x.2.2.1 * z.2.2.1 := by ring
          rw [c1, c2, R.add_assoc]
        simp only [R.nsmul_add_arg, ← R.nsmul_mul] at heq1 heq2
        have hLHS1 :
            R.add (R.nsmul x.2.2.1 (R.add (R.nsmul z.2.2.1 y.1) (R.nsmul y.2.2.1 z.1))) (R.nsmul (y.2.2.1 * z.2.2.1) x.1) =
            R.add (R.nsmul (y.2.2.1 * z.2.2.1) x.1) (R.nsmul x.2.2.1 (R.add (R.nsmul z.2.2.1 y.1) (R.nsmul y.2.2.1 z.1))) :=
          R.add_comm _ _
        clear hLHS1
        have heq1' :
            R.add (R.add (R.nsmul (z.2.2.1 * y.2.2.1) x.1) (R.nsmul (z.2.2.1 * x.2.2.1) y.1))
                  (R.nsmul (x.2.2.1 * y.2.2.1) z.1) =
            R.add (R.nsmul (y.2.2.1 * z.2.2.1) x.1)
                  (R.nsmul x.2.2.1 (R.add (R.nsmul z.2.2.1 y.1) (R.nsmul y.2.2.1 z.1))) := by
          simp only [R.nsmul_add_arg, ← R.nsmul_mul]
          have c1 : z.2.2.1 * y.2.2.1 = y.2.2.1 * z.2.2.1 := by ring
          have c2 : z.2.2.1 * x.2.2.1 = x.2.2.1 * z.2.2.1 := by ring
          rw [c1, c2, R.add_assoc]
        have heq2' :
            R.add (R.add (R.nsmul (z.2.2.1 * y.2.2.1) x.2.1) (R.nsmul (z.2.2.1 * x.2.2.1) y.2.1))
                  (R.nsmul (x.2.2.1 * y.2.2.1) z.2.1) =
            R.add (R.nsmul (y.2.2.1 * z.2.2.1) x.2.1)
                  (R.nsmul x.2.2.1 (R.add (R.nsmul z.2.2.1 y.2.1) (R.nsmul y.2.2.1 z.2.1))) := by
          simp only [R.nsmul_add_arg, ← R.nsmul_mul]
          have c1 : z.2.2.1 * y.2.2.1 = y.2.2.1 * z.2.2.1 := by ring
          have c2 : z.2.2.1 * x.2.2.1 = x.2.2.1 * z.2.2.1 := by ring
          rw [c1, c2, R.add_assoc]
        have hSimp1 :
            R.add (R.nsmul (z.2.2.1 * y.2.2.1) x.1) (R.nsmul (z.2.2.1 * x.2.2.1) y.1) =
              R.nsmul z.2.2.1 (R.add (R.nsmul y.2.2.1 x.1) (R.nsmul x.2.2.1 y.1)) := by
          simp only [R.nsmul_add_arg, ← R.nsmul_mul]
        have hSimp2 :
            R.add (R.nsmul (z.2.2.1 * y.2.2.1) x.2.1) (R.nsmul (z.2.2.1 * x.2.2.1) y.2.1) =
              R.nsmul z.2.2.1 (R.add (R.nsmul y.2.2.1 x.2.1) (R.nsmul x.2.2.1 y.2.1)) := by
          simp only [R.nsmul_add_arg, ← R.nsmul_mul]
        rw [← hSimp1, ← hSimp2, heq1', heq2']

theorem locZero_add {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locAdd R (locZero R) x = x := by
  induction x using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    dsimp only
    simp [ResourceOrder.nsmul, R.zero_add, R.nsmul_zero]

theorem locAdd_zero {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locAdd R x (locZero R) = x := by
  rw [locAdd_comm, locZero_add]

theorem locAdd_neg {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locAdd R x (locNeg R x) = locZero R := by
  induction x using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    dsimp only
    constructor <;> refine ⟨1, ?_⟩
    · dsimp only
      simp only [ResourceOrder.nsmul, R.zero_add]
      rw [R.add_comm (R.nsmul x.2.2.1 x.2.1)]
      exact R.le_refl _
    · dsimp only
      simp only [ResourceOrder.nsmul, R.zero_add]
      rw [R.add_comm (R.nsmul x.2.2.1 x.2.1)]
      exact R.le_refl _

theorem locNeg_add {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locAdd R (locNeg R x) x = locZero R := by
  rw [locAdd_comm, locAdd_neg]

theorem locSub_self {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locSub R x x = locZero R :=
  locAdd_neg R x

theorem locNeg_neg {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locNeg R (locNeg R x) = x := by
  induction x using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩

theorem locNeg_add_distrib {α : Type u} (R : ResourceOrder α) (x y : LocFrac R) :
    locNeg R (locAdd R x y) = locAdd R (locNeg R x) (locNeg R y) := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩

theorem locOf_add {α : Type u} (R : ResourceOrder α) (a b : α) :
    locOf R (R.add a b) = locAdd R (locOf R a) (locOf R b) := by
  apply Quotient.sound
  dsimp only
  simp [ResourceOrder.nsmul, R.zero_add]

theorem locOf_mul {α : Type u} (R : ResourceOrder α) (a b : α) :
    locOf R (R.mul a b) = locMul R (locOf R a) (locOf R b) := by
  apply Quotient.sound
  dsimp only
  simp [R.mul_zero, R.zero_mul, R.add_zero]

theorem locMul_comm {α : Type u} (R : ResourceOrder α) (x y : LocFrac R) :
    locMul R x y = locMul R y x := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      dsimp only
      simp only [R.mul_comm, R.add_comm, mul_comm]
      exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩

theorem locMul_one {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locMul R x (locOne R) = x := by
  induction x using Quotient.ind with
  | _ x =>
    apply Quotient.sound
    dsimp only
    simp [R.mul_one, R.mul_zero, R.add_zero, R.zero_add]

theorem locOne_mul {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locMul R (locOne R) x = x := by
  rw [locMul_comm, locMul_one]

theorem locMul_add {α : Type u} (R : ResourceOrder α) (x y z : LocFrac R) :
    locMul R x (locAdd R y z) = locAdd R (locMul R x y) (locMul R x z) := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      induction z using Quotient.ind with
      | _ z =>
        apply Quotient.sound
        have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
        have hOneP : (1 : ℕ+).1 = 1 := rfl
        constructor <;> refine ⟨1, ?_⟩ <;> dsimp only <;>
          simp only [R.left_distrib, R.mul_nsmul, R.nsmul_add_arg, ← R.nsmul_mul, hk_coe, hOneP, one_mul]
        · have hC1 : (x.2.2.1 * y.2.2.1 * (x.2.2.1 * z.2.2.1)) * z.2.2.1 =
              (x.2.2.1 * (y.2.2.1 * z.2.2.1)) * (x.2.2.1 * z.2.2.1) := by ring
          have hC2 : (x.2.2.1 * y.2.2.1 * (x.2.2.1 * z.2.2.1)) * y.2.2.1 =
              (x.2.2.1 * (y.2.2.1 * z.2.2.1)) * (x.2.2.1 * y.2.2.1) := by ring
          rw [hC1, hC2]
          exact R.le_of_eq (by
            conv_lhs => rw [R.add_comm]
            congr 1
            · exact R.add_four _ _ _ _
            · exact R.add_four _ _ _ _)
        · have hC1 : (x.2.2.1 * y.2.2.1 * (x.2.2.1 * z.2.2.1)) * z.2.2.1 =
              (x.2.2.1 * (y.2.2.1 * z.2.2.1)) * (x.2.2.1 * z.2.2.1) := by ring
          have hC2 : (x.2.2.1 * y.2.2.1 * (x.2.2.1 * z.2.2.1)) * y.2.2.1 =
              (x.2.2.1 * (y.2.2.1 * z.2.2.1)) * (x.2.2.1 * y.2.2.1) := by ring
          rw [hC1, hC2]
          exact R.le_of_eq (by
            conv_lhs => rw [R.add_comm]
            congr 1
            · exact R.add_four _ _ _ _
            · exact (R.add_four _ _ _ _).symm)

theorem locSmul_nat_div {α : Type u} (R : ResourceOrder α) (n : ℕ) (d : ℕ+) (x : LocRaw α) :
    locSmul R ((n : ℚ) / (d.1 : ℚ)) (Quotient.mk (locSetoid R) x) =
      Quotient.mk (locSetoid R) (R.nsmul n x.1, R.nsmul n x.2.1, d * x.2.2) := by
  let q : ℚ := (n : ℚ) / (d.1 : ℚ)
  have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d.1)
  have hq_num : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
  have hEqZ : q.num * (d.1 : ℤ) = (n : ℤ) * (q.den : ℤ) := by
    have hd0 : (d.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
    have hq_den0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hq_eq : (q.num : ℚ) * (d.1 : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      have h1 : q * (q.den : ℚ) = (q.num : ℚ) := by
        calc q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den q]
          _ = (q.num : ℚ) := by field_simp [hq_den0]
      calc (q.num : ℚ) * (d.1 : ℚ)
          = (q * (q.den : ℚ)) * (d.1 : ℚ) := by rw [h1]
        _ = (q * (d.1 : ℚ)) * (q.den : ℚ) := by ring
        _ = (n : ℚ) * (q.den : ℚ) := by simp [q, hd0]
    exact_mod_cast hq_eq
  have hEqN : q.num.natAbs * d.1 = n * q.den := by
    have hNatAbs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hq_num
    exact_mod_cast (by rw [hNatAbs]; exact hEqZ : (q.num.natAbs : ℤ) * (d.1 : ℤ) = (n : ℤ) * (q.den : ℤ))
  dsimp only [locSmul]
  change (if 0 ≤ q.num then
      Quotient.mk (locSetoid R) (R.nsmul q.num.natAbs x.1, R.nsmul q.num.natAbs x.2.1, ⟨q.den, q.den_pos⟩ * x.2.2)
    else
      Quotient.mk (locSetoid R) (R.nsmul q.num.natAbs x.2.1, R.nsmul q.num.natAbs x.1, ⟨q.den, q.den_pos⟩ * x.2.2)) = _
  rw [if_pos hq_num]
  apply Quotient.sound
  have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
  constructor <;> refine ⟨1, ?_⟩ <;> dsimp only <;>
    simp only [← R.nsmul_mul, hk_coe]
  · have e1 : (1 : ℕ+).1 * (d.1 * x.2.2.1) * q.num.natAbs =
        (1 : ℕ+).1 * (q.den * x.2.2.1) * n := by
      calc (1 : ℕ+).1 * (d.1 * x.2.2.1) * q.num.natAbs
          = (1 : ℕ+).1 * ((q.num.natAbs * d.1) * x.2.2.1) := by ring
        _ = (1 : ℕ+).1 * ((n * q.den) * x.2.2.1) := by rw [hEqN]
        _ = (1 : ℕ+).1 * (q.den * x.2.2.1) * n := by ring
    rw [e1, R.add_comm (R.nsmul _ x.2.1)]
    exact R.le_refl _
  · have e1 : (1 : ℕ+).1 * (q.den * x.2.2.1) * n =
        (1 : ℕ+).1 * (d.1 * x.2.2.1) * q.num.natAbs := by
      calc (1 : ℕ+).1 * (q.den * x.2.2.1) * n
          = (1 : ℕ+).1 * ((n * q.den) * x.2.2.1) := by ring
        _ = (1 : ℕ+).1 * ((q.num.natAbs * d.1) * x.2.2.1) := by rw [← hEqN]
        _ = (1 : ℕ+).1 * (d.1 * x.2.2.1) * q.num.natAbs := by ring
    rw [e1, R.add_comm (R.nsmul _ x.2.1)]
    exact R.le_refl _

theorem locSmul_zero {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locSmul R 0 x = locZero R := by
  induction x using Quotient.ind with
  | _ x =>
    have h1P : ((1 : ℕ+).1 : ℚ) = 1 := rfl
    have h0 : (0 : ℚ) = ((0 : ℕ) : ℚ) / (((1 : ℕ+).1) : ℚ) := by rw [h1P]; norm_num
    rw [h0, locSmul_nat_div R 0 1 x]
    apply Quotient.sound
    constructor <;> refine ⟨1, ?_⟩ <;> simp [ResourceOrder.nsmul, R.zero_add, R.add_zero] <;>
      exact R.le_refl _

theorem locSmul_right_zero {α : Type u} (R : ResourceOrder α) (q : ℚ) :
    locSmul R q (locZero R) = locZero R := by
  unfold locZero locOf
  dsimp only [locSmul]
  split_ifs <;> apply Quotient.sound <;> constructor <;> refine ⟨1, ?_⟩ <;>
    simp [R.nsmul_zero, R.zero_add] <;> exact R.le_refl _

theorem locSmul_one {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    locSmul R 1 x = x := by
  induction x using Quotient.ind with
  | _ x =>
    have h1P : ((1 : ℕ+).1 : ℚ) = 1 := rfl
    have h1 : (1 : ℚ) = ((1 : ℕ) : ℚ) / (((1 : ℕ+).1) : ℚ) := by rw [h1P]; norm_num
    rw [h1, locSmul_nat_div R 1 1 x]
    apply Quotient.sound
    simp [ResourceOrder.nsmul, R.zero_add]

theorem locSmul_neg {α : Type u} (R : ResourceOrder α) (q : ℚ) (x : LocFrac R) :
    locSmul R (-q) x = locNeg R (locSmul R q x) := by
  induction x using Quotient.ind with
  | _ x =>
    rw [locSmul, locSmul, Quotient.lift_mk, Quotient.lift_mk]
    have hNegNum : (-q).num = -q.num := Rat.neg_num q
    have hNegDen : (-q).den = q.den := Rat.neg_den q
    rcases lt_trichotomy q.num 0 with hlt | heq | hgt
    · have h1 : ¬ (0 ≤ q.num) := not_le.mpr hlt
      have h2 : 0 ≤ (-q).num := by rw [hNegNum]; omega
      dsimp only
      rw [if_neg h1, if_pos h2, locNeg, Quotient.lift_mk]
      apply Quotient.sound
      dsimp only
      simp only [hNegNum, hNegDen, Int.natAbs_neg]
      exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩
    · have hq0 : q = 0 := Rat.num_eq_zero.mp heq
      subst hq0
      dsimp only
      rw [if_pos (by simp), if_pos (by simp), locNeg, Quotient.lift_mk]
      apply Quotient.sound
      constructor <;> refine ⟨1, ?_⟩ <;>
        simp [ResourceOrder.nsmul] <;> exact R.le_refl _
    · have h1 : 0 ≤ q.num := le_of_lt hgt
      have h2 : ¬ (0 ≤ (-q).num) := by rw [hNegNum]; omega
      dsimp only
      rw [if_pos h1, if_neg h2, locNeg, Quotient.lift_mk]
      apply Quotient.sound
      dsimp only
      simp only [hNegNum, hNegDen, Int.natAbs_neg]
      exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩

theorem locSmul_nat_div_add {α : Type u} (R : ResourceOrder α) (a b : ℕ) (d : ℕ+) (x : LocFrac R) :
    locSmul R (((a + b : ℕ) : ℚ) / (d.1 : ℚ)) x =
      locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x) (locSmul R ((b : ℚ) / (d.1 : ℚ)) x) := by
  induction x using Quotient.ind with
  | _ x =>
    rw [locSmul_nat_div, locSmul_nat_div, locSmul_nat_div]
    apply Quotient.sound
    have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
    have hOneP : (1 : ℕ+).1 = 1 := rfl
    constructor <;> refine ⟨1, ?_⟩ <;> dsimp only <;>
      simp only [R.nsmul_add, R.nsmul_add_arg, ← R.nsmul_mul, hk_coe, hOneP, one_mul]
    · have e1 : d.1 * x.2.2.1 * (d.1 * x.2.2.1) * a =
          d.1 * x.2.2.1 * (d.1 * x.2.2.1 * a) := by ring
      have e2 : d.1 * x.2.2.1 * (d.1 * x.2.2.1) * b =
          d.1 * x.2.2.1 * (d.1 * x.2.2.1 * b) := by ring
      rw [e1, e2]
      exact R.le_of_eq (R.add_comm _ _)
    · have e1 : d.1 * x.2.2.1 * (d.1 * x.2.2.1) * a =
          d.1 * x.2.2.1 * (d.1 * x.2.2.1 * a) := by ring
      have e2 : d.1 * x.2.2.1 * (d.1 * x.2.2.1) * b =
          d.1 * x.2.2.1 * (d.1 * x.2.2.1 * b) := by ring
      rw [e1, e2]
      exact R.le_of_eq (R.add_comm _ _)

theorem locSmul_sub_nat_div {α : Type u} (R : ResourceOrder α) (a b : ℕ) (d : ℕ+) (x : LocFrac R) :
    locSmul R (((a : ℚ) - (b : ℚ)) / (d.1 : ℚ)) x =
      locSub R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x) (locSmul R ((b : ℚ) / (d.1 : ℚ)) x) := by
  rcases le_total b a with hba | hab
  · have hEq : ((a : ℚ) - (b : ℚ)) / (d.1 : ℚ) = (((a - b : ℕ) : ℚ) / (d.1 : ℚ)) := by
      rw [Nat.cast_sub hba]
    have hAdd : locSmul R ((a : ℚ) / (d.1 : ℚ)) x =
        locAdd R (locSmul R (((a - b : ℕ) : ℚ) / (d.1 : ℚ)) x)
                 (locSmul R ((b : ℚ) / (d.1 : ℚ)) x) := by
      have ha : a = (a - b) + b := (Nat.sub_add_cancel hba).symm
      conv_lhs => rw [ha]
      exact locSmul_nat_div_add R (a - b) b d x
    rw [hEq]
    unfold locSub
    calc
      locSmul R (((a - b : ℕ) : ℚ) / (d.1 : ℚ)) x
          = locAdd R (locSmul R (((a - b : ℕ) : ℚ) / (d.1 : ℚ)) x) (locZero R) :=
            (locAdd_zero R _).symm
      _ = locAdd R (locSmul R (((a - b : ℕ) : ℚ) / (d.1 : ℚ)) x)
            (locAdd R (locSmul R ((b : ℚ) / (d.1 : ℚ)) x)
                      (locNeg R (locSmul R ((b : ℚ) / (d.1 : ℚ)) x))) := by
            rw [locAdd_neg]
      _ = locAdd R (locAdd R (locSmul R (((a - b : ℕ) : ℚ) / (d.1 : ℚ)) x)
                             (locSmul R ((b : ℚ) / (d.1 : ℚ)) x))
                   (locNeg R (locSmul R ((b : ℚ) / (d.1 : ℚ)) x)) :=
            (locAdd_assoc R _ _ _).symm
      _ = locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x)
                   (locNeg R (locSmul R ((b : ℚ) / (d.1 : ℚ)) x)) := by
            rw [← hAdd]
  · have hEq : ((a : ℚ) - (b : ℚ)) / (d.1 : ℚ) = -(((b - a : ℕ) : ℚ) / (d.1 : ℚ)) := by
      rw [Nat.cast_sub hab]; ring
    have hAdd : locSmul R ((b : ℚ) / (d.1 : ℚ)) x =
        locAdd R (locSmul R (((b - a : ℕ) : ℚ) / (d.1 : ℚ)) x)
                 (locSmul R ((a : ℚ) / (d.1 : ℚ)) x) := by
      have hb : b = (b - a) + a := (Nat.sub_add_cancel hab).symm
      conv_lhs => rw [hb]
      exact locSmul_nat_div_add R (b - a) a d x
    rw [hEq, locSmul_neg]
    unfold locSub
    calc
      locNeg R (locSmul R (((b - a : ℕ) : ℚ) / (d.1 : ℚ)) x)
          = locAdd R (locZero R) (locNeg R (locSmul R (((b - a : ℕ) : ℚ) / (d.1 : ℚ)) x)) :=
            (locZero_add R _).symm
      _ = locAdd R (locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x)
                             (locNeg R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x)))
                   (locNeg R (locSmul R (((b - a : ℕ) : ℚ) / (d.1 : ℚ)) x)) := by
            rw [locAdd_neg]
      _ = locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x)
            (locAdd R (locNeg R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x))
                      (locNeg R (locSmul R (((b - a : ℕ) : ℚ) / (d.1 : ℚ)) x))) :=
            locAdd_assoc R _ _ _
      _ = locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x)
            (locNeg R (locAdd R (locSmul R (((b - a : ℕ) : ℚ) / (d.1 : ℚ)) x)
                                (locSmul R ((a : ℚ) / (d.1 : ℚ)) x))) := by
            rw [locNeg_add_distrib, locAdd_comm R (locNeg R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x))]
      _ = locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) x)
                   (locNeg R (locSmul R ((b : ℚ) / (d.1 : ℚ)) x)) := by
            rw [← hAdd]

theorem locSmul_add_left {α : Type u} (R : ResourceOrder α) (q₁ q₂ : ℚ) (x : LocFrac R) :
    locSmul R (q₁ + q₂) x = locAdd R (locSmul R q₁ x) (locSmul R q₂ x) := by
  let d₁ : ℕ+ := ⟨q₁.den, q₁.den_pos⟩
  let d₂ : ℕ+ := ⟨q₂.den, q₂.den_pos⟩
  let D : ℕ+ := d₁ * d₂
  let a₁ : ℕ := q₁.num.toNat * d₂.1
  let b₁ : ℕ := (-q₁.num).toNat * d₂.1
  let a₂ : ℕ := q₂.num.toNat * d₁.1
  let b₂ : ℕ := (-q₂.num).toNat * d₁.1
  have hZ : ∀ z : ℤ, (z.toNat : ℚ) - ((-z).toNat : ℚ) = (z : ℚ) := fun z => by
    rcases le_or_gt 0 z with hz | hz
    · have h1 : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
      have h2 : ((-z).toNat : ℤ) = 0 := by rw [Int.toNat_of_nonpos (by omega)]; rfl
      exact_mod_cast (by omega : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z)
    · have h1 : (z.toNat : ℤ) = 0 := by rw [Int.toNat_of_nonpos hz.le]; rfl
      have h2 : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      exact_mod_cast (by omega : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z)
  have hD_cast : (D.1 : ℚ) = (d₁.1 : ℚ) * (d₂.1 : ℚ) := by
    change ((d₁.1 * d₂.1 : ℕ) : ℚ) = (d₁.1 : ℚ) * (d₂.1 : ℚ)
    push_cast; ring
  have hq1 : q₁ = ((a₁ : ℚ) - (b₁ : ℚ)) / (D.1 : ℚ) := by
    have hq : q₁ = (q₁.num : ℚ) / (d₁.1 : ℚ) := (Rat.num_div_den q₁).symm
    have hd₂ : (d₂.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d₂.pos.ne'
    calc q₁ = (q₁.num : ℚ) / (d₁.1 : ℚ) := hq
      _ = ((q₁.num : ℚ) * (d₂.1 : ℚ)) / ((d₁.1 : ℚ) * (d₂.1 : ℚ)) := by
          field_simp [hd₂]
      _ = ((a₁ : ℚ) - (b₁ : ℚ)) / (D.1 : ℚ) := by
          rw [hD_cast]
          simp only [a₁, b₁, Nat.cast_mul]
          rw [← hZ q₁.num]; ring
  have hq2 : q₂ = ((a₂ : ℚ) - (b₂ : ℚ)) / (D.1 : ℚ) := by
    have hq : q₂ = (q₂.num : ℚ) / (d₂.1 : ℚ) := (Rat.num_div_den q₂).symm
    have hd₁ : (d₁.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d₁.pos.ne'
    calc q₂ = (q₂.num : ℚ) / (d₂.1 : ℚ) := hq
      _ = ((q₂.num : ℚ) * (d₁.1 : ℚ)) / ((d₁.1 : ℚ) * (d₂.1 : ℚ)) := by
          field_simp [hd₁]
      _ = ((a₂ : ℚ) - (b₂ : ℚ)) / (D.1 : ℚ) := by
          rw [hD_cast]
          simp only [a₂, b₂, Nat.cast_mul]
          rw [← hZ q₂.num]; ring
  have hq12 : q₁ + q₂ = (((a₁ + a₂ : ℕ) : ℚ) - ((b₁ + b₂ : ℕ) : ℚ)) / (D.1 : ℚ) := by
    rw [hq1, hq2]; push_cast; ring
  rw [hq12, hq1, hq2]
  rw [locSmul_sub_nat_div, locSmul_sub_nat_div, locSmul_sub_nat_div]
  rw [locSmul_nat_div_add, locSmul_nat_div_add]
  unfold locSub
  rw [locNeg_add_distrib, locAdd_assoc, locAdd_assoc]
  congr 1
  rw [← locAdd_assoc R (locSmul R ((a₂ : ℚ) / (D.1 : ℚ)) x),
      locAdd_comm R (locSmul R ((a₂ : ℚ) / (D.1 : ℚ)) x),
      locAdd_assoc]

theorem locSmul_add_right {α : Type u} (R : ResourceOrder α) (q : ℚ) (x y : LocFrac R) :
    locSmul R q (locAdd R x y) = locAdd R (locSmul R q x) (locSmul R q y) := by
  have hPos : ∀ (a : ℕ) (d : ℕ+) (u v : LocFrac R),
      locSmul R ((a : ℚ) / (d.1 : ℚ)) (locAdd R u v) =
        locAdd R (locSmul R ((a : ℚ) / (d.1 : ℚ)) u) (locSmul R ((a : ℚ) / (d.1 : ℚ)) v) := by
    intro a d u v
    induction u using Quotient.ind with
    | _ u =>
      induction v using Quotient.ind with
      | _ v =>
        rw [locSmul_nat_div, locSmul_nat_div]
        have hLHS : locSmul R ((a : ℚ) / (d.1 : ℚ))
            (locAdd R (Quotient.mk (locSetoid R) u) (Quotient.mk (locSetoid R) v)) =
            Quotient.mk (locSetoid R)
              (R.nsmul a (R.add (R.nsmul v.2.2.1 u.1) (R.nsmul u.2.2.1 v.1)),
               R.nsmul a (R.add (R.nsmul v.2.2.1 u.2.1) (R.nsmul u.2.2.1 v.2.1)),
               d * (u.2.2 * v.2.2)) :=
          locSmul_nat_div R a d _
        rw [hLHS]
        apply Quotient.sound
        have hk_coe : ∀ s t : ℕ+, (s * t).1 = s.1 * t.1 := fun _ _ => rfl
        have hOneP : (1 : ℕ+).1 = 1 := rfl
        constructor <;> refine ⟨1, ?_⟩ <;> dsimp only <;>
          simp only [R.nsmul_add_arg, ← R.nsmul_mul, hk_coe, hOneP, one_mul]
        · have e1 : d.1 * u.2.2.1 * (d.1 * v.2.2.1) * (a * v.2.2.1) =
              d.1 * (u.2.2.1 * v.2.2.1) * (d.1 * v.2.2.1 * a) := by ring
          have e2 : d.1 * u.2.2.1 * (d.1 * v.2.2.1) * (a * u.2.2.1) =
              d.1 * (u.2.2.1 * v.2.2.1) * (d.1 * u.2.2.1 * a) := by ring
          rw [e1, e2]
          exact R.le_of_eq (R.add_comm _ _)
        · have e1 : d.1 * (u.2.2.1 * v.2.2.1) * (d.1 * v.2.2.1 * a) =
              d.1 * u.2.2.1 * (d.1 * v.2.2.1) * (a * v.2.2.1) := by ring
          have e2 : d.1 * (u.2.2.1 * v.2.2.1) * (d.1 * u.2.2.1 * a) =
              d.1 * u.2.2.1 * (d.1 * v.2.2.1) * (a * u.2.2.1) := by ring
          rw [e1, e2]
          exact R.le_of_eq (R.add_comm _ _)
  let d : ℕ+ := ⟨q.den, q.den_pos⟩
  rcases le_or_gt 0 q.num with hq | hq
  · have hEq : q = ((q.num.natAbs : ℚ) / (d.1 : ℚ)) := by
      have h1 : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hq)
      rw [h1]
      exact (Rat.num_div_den q).symm
    rw [hEq]
    exact hPos q.num.natAbs d x y
  · have hEq : q = -((q.num.natAbs : ℚ) / (d.1 : ℚ)) := by
      have h1 : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos hq.le)
      rw [h1]
      have h2 := (Rat.num_div_den q).symm
      calc q = (q.num : ℚ) / (d.1 : ℚ) := h2
        _ = -(-(q.num : ℚ) / (d.1 : ℚ)) := by ring
    rw [hEq, locSmul_neg, locSmul_neg, locSmul_neg, hPos q.num.natAbs d x y, locNeg_add_distrib]

theorem locSmul_mul {α : Type u} (R : ResourceOrder α) (q₁ q₂ : ℚ) (x : LocFrac R) :
    locSmul R (q₁ * q₂) x = locSmul R q₁ (locSmul R q₂ x) := by
  have hPos : ∀ (a₁ a₂ : ℕ) (d₁ d₂ : ℕ+) (u : LocFrac R),
      locSmul R (((a₁ : ℚ) / (d₁.1 : ℚ)) * ((a₂ : ℚ) / (d₂.1 : ℚ))) u =
        locSmul R ((a₁ : ℚ) / (d₁.1 : ℚ)) (locSmul R ((a₂ : ℚ) / (d₂.1 : ℚ)) u) := by
    intro a₁ a₂ d₁ d₂ u
    induction u using Quotient.ind with
    | _ u =>
      have hMul : ((a₁ : ℚ) / (d₁.1 : ℚ)) * ((a₂ : ℚ) / (d₂.1 : ℚ)) =
          ((a₁ * a₂ : ℕ) : ℚ) / ((d₁ * d₂).1 : ℚ) := by
        change ((a₁ : ℚ) / (d₁.1 : ℚ)) * ((a₂ : ℚ) / (d₂.1 : ℚ)) =
          ((a₁ * a₂ : ℕ) : ℚ) / ((d₁.1 * d₂.1 : ℕ) : ℚ)
        push_cast; ring
      rw [hMul, locSmul_nat_div, locSmul_nat_div, locSmul_nat_div]
      apply Quotient.sound
      simp only [← R.nsmul_mul, mul_assoc]
      exact ⟨locRawLe_refl R _, locRawLe_refl R _⟩
  let d₁ : ℕ+ := ⟨q₁.den, q₁.den_pos⟩
  let d₂ : ℕ+ := ⟨q₂.den, q₂.den_pos⟩
  have hNegSmul : ∀ (r : ℚ) (u : LocFrac R),
      locSmul R r (locNeg R u) = locNeg R (locSmul R r u) := by
    intro r u
    have h0 : locAdd R (locSmul R r u) (locSmul R r (locNeg R u)) = locZero R := by
      rw [← locSmul_add_right, locAdd_neg, locSmul_right_zero]
    calc locSmul R r (locNeg R u)
        = locAdd R (locZero R) (locSmul R r (locNeg R u)) := (locZero_add R _).symm
      _ = locAdd R (locAdd R (locNeg R (locSmul R r u)) (locSmul R r u))
                   (locSmul R r (locNeg R u)) := by rw [locNeg_add]
      _ = locAdd R (locNeg R (locSmul R r u))
                   (locAdd R (locSmul R r u) (locSmul R r (locNeg R u))) := locAdd_assoc R _ _ _
      _ = locAdd R (locNeg R (locSmul R r u)) (locZero R) := by rw [h0]
      _ = locNeg R (locSmul R r u) := locAdd_zero R _
  rcases le_or_gt 0 q₁.num with h1 | h1 <;> rcases le_or_gt 0 q₂.num with h2 | h2
  · have e1 : q₁ = (q₁.num.natAbs : ℚ) / (d₁.1 : ℚ) := by
      have : (q₁.num.natAbs : ℚ) = (q₁.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg h1)
      rw [this]; exact (Rat.num_div_den q₁).symm
    have e2 : q₂ = (q₂.num.natAbs : ℚ) / (d₂.1 : ℚ) := by
      have : (q₂.num.natAbs : ℚ) = (q₂.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg h2)
      rw [this]; exact (Rat.num_div_den q₂).symm
    rw [e1, e2]; exact hPos q₁.num.natAbs q₂.num.natAbs d₁ d₂ x
  · have e1 : q₁ = (q₁.num.natAbs : ℚ) / (d₁.1 : ℚ) := by
      have : (q₁.num.natAbs : ℚ) = (q₁.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg h1)
      rw [this]; exact (Rat.num_div_den q₁).symm
    have e2 : q₂ = -((q₂.num.natAbs : ℚ) / (d₂.1 : ℚ)) := by
      have hq : (q₂.num.natAbs : ℚ) = -(q₂.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos h2.le)
      rw [hq]
      have hDen := (Rat.num_div_den q₂).symm
      calc q₂ = (q₂.num : ℚ) / (d₂.1 : ℚ) := hDen
        _ = -(-(q₂.num : ℚ) / (d₂.1 : ℚ)) := by ring
    rw [e1, e2, mul_neg, locSmul_neg, locSmul_neg, hNegSmul, hPos]
  · have e1 : q₁ = -((q₁.num.natAbs : ℚ) / (d₁.1 : ℚ)) := by
      have hq : (q₁.num.natAbs : ℚ) = -(q₁.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos h1.le)
      rw [hq]
      have hDen := (Rat.num_div_den q₁).symm
      calc q₁ = (q₁.num : ℚ) / (d₁.1 : ℚ) := hDen
        _ = -(-(q₁.num : ℚ) / (d₁.1 : ℚ)) := by ring
    have e2 : q₂ = (q₂.num.natAbs : ℚ) / (d₂.1 : ℚ) := by
      have : (q₂.num.natAbs : ℚ) = (q₂.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg h2)
      rw [this]; exact (Rat.num_div_den q₂).symm
    rw [e1, e2, neg_mul, locSmul_neg, locSmul_neg, hPos]
  · have e1 : q₁ = -((q₁.num.natAbs : ℚ) / (d₁.1 : ℚ)) := by
      have hq : (q₁.num.natAbs : ℚ) = -(q₁.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos h1.le)
      rw [hq]
      have hDen := (Rat.num_div_den q₁).symm
      calc q₁ = (q₁.num : ℚ) / (d₁.1 : ℚ) := hDen
        _ = -(-(q₁.num : ℚ) / (d₁.1 : ℚ)) := by ring
    have e2 : q₂ = -((q₂.num.natAbs : ℚ) / (d₂.1 : ℚ)) := by
      have hq : (q₂.num.natAbs : ℚ) = -(q₂.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos h2.le)
      rw [hq]
      have hDen := (Rat.num_div_den q₂).symm
      calc q₂ = (q₂.num : ℚ) / (d₂.1 : ℚ) := hDen
        _ = -(-(q₂.num : ℚ) / (d₂.1 : ℚ)) := by ring
    rw [e1, e2, neg_mul_neg, locSmul_neg, locSmul_neg, hNegSmul, locNeg_neg, hPos]

theorem locMul_smul_right {α : Type u} (R : ResourceOrder α) (q : ℚ) (x y : LocFrac R) :
    locMul R x (locSmul R q y) = locSmul R q (locMul R x y) := by
  have hPos : ∀ (a : ℕ) (d : ℕ+) (u v : LocFrac R),
      locMul R u (locSmul R ((a : ℚ) / (d.1 : ℚ)) v) =
        locSmul R ((a : ℚ) / (d.1 : ℚ)) (locMul R u v) := by
    intro a d u v
    induction u using Quotient.ind with
    | _ u =>
      induction v using Quotient.ind with
      | _ v =>
        rw [locSmul_nat_div]
        have hRHS := locSmul_nat_div R a d
          (R.add (R.mul u.1 v.1) (R.mul u.2.1 v.2.1),
           R.add (R.mul u.1 v.2.1) (R.mul u.2.1 v.1),
           u.2.2 * v.2.2)
        change Quotient.mk (locSetoid R) _ = locSmul R ((a : ℚ) / (d.1 : ℚ)) (Quotient.mk (locSetoid R) _)
        rw [hRHS]
        apply Quotient.sound
        simp only [R.mul_nsmul, R.nsmul_add_arg]
        have hd : u.2.2 * (d * v.2.2) = d * (u.2.2 * v.2.2) :=
          PNat.eq (by change u.2.2.1 * (d.1 * v.2.2.1) = d.1 * (u.2.2.1 * v.2.2.1); ring)
        rw [hd]
  let d : ℕ+ := ⟨q.den, q.den_pos⟩
  have hMulNeg : ∀ u v : LocFrac R, locMul R u (locNeg R v) = locNeg R (locMul R u v) := by
    intro u v
    have h0 : locAdd R (locMul R u v) (locMul R u (locNeg R v)) = locZero R := by
      rw [← locMul_add, locAdd_neg]
      induction u using Quotient.ind with
      | _ u =>
        apply Quotient.sound
        constructor <;> refine ⟨1, ?_⟩ <;> simp [R.mul_zero, R.nsmul_zero, R.add_zero] <;>
          exact R.le_refl R.zero
    calc locMul R u (locNeg R v)
        = locAdd R (locZero R) (locMul R u (locNeg R v)) := (locZero_add R _).symm
      _ = locAdd R (locAdd R (locNeg R (locMul R u v)) (locMul R u v))
                   (locMul R u (locNeg R v)) := by rw [locNeg_add]
      _ = locAdd R (locNeg R (locMul R u v))
                   (locAdd R (locMul R u v) (locMul R u (locNeg R v))) := locAdd_assoc R _ _ _
      _ = locAdd R (locNeg R (locMul R u v)) (locZero R) := by rw [h0]
      _ = locNeg R (locMul R u v) := locAdd_zero R _
  rcases le_or_gt 0 q.num with hq | hq
  · have hEq : q = (q.num.natAbs : ℚ) / (d.1 : ℚ) := by
      have h1 : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hq)
      rw [h1]; exact (Rat.num_div_den q).symm
    rw [hEq]; exact hPos q.num.natAbs d x y
  · have hEq : q = -((q.num.natAbs : ℚ) / (d.1 : ℚ)) := by
      have h1 : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
        simpa using congrArg (Int.cast : ℤ → ℚ) (Int.ofNat_natAbs_of_nonpos hq.le)
      rw [h1]; have := (Rat.num_div_den q).symm
      calc q = (q.num : ℚ) / (d.1 : ℚ) := this
        _ = -(-(q.num : ℚ) / (d.1 : ℚ)) := by ring
    rw [hEq, locSmul_neg, locSmul_neg, hMulNeg, hPos]

theorem locSmul_ofNat_one {α : Type u} (R : ResourceOrder α) (n : ℕ) :
    locSmul R (n : ℚ) (locOne R) = locOf R (R.ofNat n) := by
  have h1P : ((1 : ℕ+).1 : ℚ) = 1 := rfl
  have hEq : (n : ℚ) = ((n : ℚ) / (((1 : ℕ+).1) : ℚ)) := by rw [h1P]; norm_num
  rw [hEq]
  unfold locOne locOf
  rw [locSmul_nat_div R n 1 (R.one, R.zero, 1)]
  apply Quotient.sound
  simp [R.nsmul_zero, ResourceOrder.ofNat]

theorem locCone_zero {α : Type u} (R : ResourceOrder α) :
    locZero R ∈ locCone R :=
  locRawLe_refl R _

theorem locCone_one {α : Type u} (R : ResourceOrder α) :
    locOne R ∈ locCone R := by
  refine ⟨1, ?_⟩
  simp [ResourceOrder.nsmul, R.zero_add]
  exact R.zero_le R.one

theorem locCone_add {α : Type u} (R : ResourceOrder α) {x y : LocFrac R}
    (hx : x ∈ locCone R) (hy : y ∈ locCone R) :
    locAdd R x y ∈ locCone R := by
  change locLe R (locZero R) (locAdd R x y)
  rw [← locZero_add R (locZero R)]
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      exact locRawLe_add R hx hy

theorem locCone_smul_nonneg {α : Type u} (R : ResourceOrder α) {q : ℚ} (hq : 0 ≤ q)
    {x : LocFrac R} (hx : x ∈ locCone R) :
    locSmul R q x ∈ locCone R := by
  let d : ℕ+ := ⟨q.den, q.den_pos⟩
  have hqnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hEq : q = (q.num.natAbs : ℚ) / (d.1 : ℚ) := by
    have : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hqnum)
    rw [this]; exact (Rat.num_div_den q).symm
  rw [hEq]
  induction x using Quotient.ind with
  | _ x =>
    rw [locSmul_nat_div]
    obtain ⟨r, hr⟩ := hx
    refine ⟨r, ?_⟩
    have hOneP : (1 : ℕ+).1 = 1 := rfl
    dsimp only at hr ⊢
    simp only [R.zero_add, R.nsmul_zero, hOneP, Nat.mul_one] at hr ⊢
    have h1 := R.nsmul_le_nsmul hr q.num.natAbs
    simp only [← R.nsmul_mul] at h1
    rw [Nat.mul_comm q.num.natAbs r.1] at h1
    simpa [R.nsmul_mul] using h1

theorem locCone_mul {α : Type u} (R : ResourceOrder α) {x y : LocFrac R}
    (hx : x ∈ locCone R) (hy : y ∈ locCone R) :
    locMul R x y ∈ locCone R := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      have hOneP : (1 : ℕ+).1 = 1 := rfl
      have hk_coe : ∀ u v : ℕ+, (u * v).1 = u.1 * v.1 := fun _ _ => rfl
      dsimp only at hr hs
      simp only [R.zero_add, R.nsmul_zero, hOneP, Nat.mul_one] at hr hs
      have hDiff := R.mul_diff_le hr hs
      refine ⟨r * s, ?_⟩
      dsimp only
      simp only [R.zero_add, R.nsmul_zero, hk_coe, hOneP, Nat.mul_one]
      simp only [R.mul_nsmul, R.nsmul_mul_left, ← R.nsmul_mul, R.nsmul_add_arg] at hDiff ⊢
      have e1 : r.1 * s.1 = s.1 * r.1 := by ring
      rw [e1]
      rw [R.add_comm (R.nsmul _ (R.mul x.1 y.2.1)), R.add_comm (R.nsmul _ (R.mul x.1 y.1))]
      exact hDiff

theorem locLe_iff_sub_mem_locCone {α : Type u} (R : ResourceOrder α) (x y : LocFrac R) :
    locLe R x y ↔ locSub R y x ∈ locCone R := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      have hOneP : (1 : ℕ+).1 = 1 := rfl
      constructor
      · intro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        dsimp only at hr ⊢
        simp only [R.zero_add, R.nsmul_zero, R.nsmul_add_arg, ← R.nsmul_mul, hOneP, Nat.mul_one]
        rw [R.add_comm (R.nsmul (r.1 * x.2.2.1) y.2.1),
            R.add_comm (R.nsmul (r.1 * x.2.2.1) y.1)]
        exact hr
      · intro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        dsimp only at hr ⊢
        simp only [R.zero_add, R.nsmul_zero, R.nsmul_add_arg, ← R.nsmul_mul, hOneP, Nat.mul_one] at hr
        rw [R.add_comm (R.nsmul (r.1 * y.2.2.1) x.1), R.add_comm (R.nsmul (r.1 * y.2.2.1) x.2.1)]
        exact hr

theorem locOf_mono {α : Type u} (R : ResourceOrder α) {a b : α} (h : R.le a b) :
    locSub R (locOf R b) (locOf R a) ∈ locCone R := by
  rw [← locLe_iff_sub_mem_locCone]
  refine ⟨1, ?_⟩
  simpa [ResourceOrder.nsmul, R.zero_add, R.add_zero] using h

theorem locCone_not_neg_one {α : Type u} (R : ResourceOrder α) (hNC : R.NonCollapsing) :
    locNeg R (locOne R) ∉ locCone R := by
  intro ⟨r, hr⟩
  have hOneP : (1 : ℕ+).1 = 1 := rfl
  dsimp only at hr
  simp only [R.zero_add, R.nsmul_zero, hOneP, Nat.mul_one] at hr
  have h1 : R.le R.one (R.nsmul r.1 R.one) := R.le_nsmul R.one r.pos
  exact hNC (R.le_trans h1 hr)

theorem locFrac_archimedean {α : Type u} (R : ResourceOrder α) (x : LocFrac R) :
    ∃ N : ℕ, locSub R (locSmul R (N : ℚ) (locOne R)) x ∈ locCone R := by
  induction x using Quotient.ind with
  | _ x =>
    obtain ⟨N, hN⟩ := R.archimedean x.1
    rw [← R.ofNat_eq_rec N] at hN
    refine ⟨N, ?_⟩
    rw [locSmul_ofNat_one, ← locLe_iff_sub_mem_locCone]
    refine ⟨1, ?_⟩
    have hOneP : (1 : ℕ+).1 = 1 := rfl
    dsimp only
    simp only [R.nsmul_zero, R.add_zero, hOneP, Nat.one_mul, Nat.mul_one]
    have h1 : R.le (R.nsmul 1 x.1) (R.ofNat N) := by
      simpa [ResourceOrder.nsmul, R.zero_add] using hN
    have h2 : R.le (R.ofNat N) (R.nsmul x.2.2.1 (R.ofNat N)) := R.le_nsmul _ x.2.2.pos
    have h3 : R.le (R.nsmul x.2.2.1 (R.ofNat N)) (R.add (R.nsmul 1 x.2.1) (R.nsmul x.2.2.1 (R.ofNat N))) := by
      have h0 : R.add R.zero (R.nsmul x.2.2.1 (R.ofNat N)) = R.nsmul x.2.2.1 (R.ofNat N) := R.zero_add _
      nth_rw 1 [← h0]
      exact R.add_le_add (R.zero_le _) (R.le_refl (R.nsmul x.2.2.1 (R.ofNat N)))
    exact R.le_trans h1 (R.le_trans h2 h3)

/-! ## 4. Stage 2 — Instance-Free `riesz_extension_rat` via `zorn_le_nonempty₀` -/

/-- Partial `ℚ`-linear functional defined on a `ℚ`-subspace `dom ⊆ LocFrac R` and nonnegative
on `dom ∩ locCone R`. -/
structure PartialRatFun {α : Type u} (R : ResourceOrder α) where
  dom : Set (LocFrac R)
  zero_mem : locZero R ∈ dom
  add_mem : ∀ {x y}, x ∈ dom → y ∈ dom → locAdd R x y ∈ dom
  smul_mem : ∀ (q : ℚ) {x}, x ∈ dom → locSmul R q x ∈ dom
  val : LocFrac R → ℝ
  val_add : ∀ {x y}, x ∈ dom → y ∈ dom → val (locAdd R x y) = val x + val y
  val_smul : ∀ (q : ℚ) {x}, x ∈ dom → val (locSmul R q x) = (q : ℝ) * val x
  val_nonneg : ∀ {x}, x ∈ dom → x ∈ locCone R → 0 ≤ val x

theorem PartialRatFun.val_zero {α : Type u} {R : ResourceOrder α} (P : PartialRatFun R) :
    P.val (locZero R) = 0 := by
  have h := P.val_smul 0 P.zero_mem
  rw [locSmul_zero, Rat.cast_zero, zero_mul] at h
  exact h

theorem PartialRatFun.val_neg {α : Type u} {R : ResourceOrder α} (P : PartialRatFun R)
    {x : LocFrac R} (hx : x ∈ P.dom) : P.val (locNeg R x) = -P.val x := by
  have h := P.val_smul (-1) hx
  rw [locSmul_neg, locSmul_one] at h
  simpa using h

theorem PartialRatFun.neg_mem {α : Type u} {R : ResourceOrder α} (P : PartialRatFun R)
    {x : LocFrac R} (hx : x ∈ P.dom) : locNeg R x ∈ P.dom := by
  simpa [locSmul_neg, locSmul_one] using P.smul_mem (-1) hx

theorem PartialRatFun.sub_mem {α : Type u} {R : ResourceOrder α} (P : PartialRatFun R)
    {x y : LocFrac R} (hx : x ∈ P.dom) (hy : y ∈ P.dom) : locSub R x y ∈ P.dom :=
  P.add_mem hx (P.neg_mem hy)

theorem PartialRatFun.val_sub {α : Type u} {R : ResourceOrder α} (P : PartialRatFun R)
    {x y : LocFrac R} (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    P.val (locSub R x y) = P.val x - P.val y := by
  unfold locSub
  rw [P.val_add hx (P.neg_mem hy), P.val_neg hy]
  ring

theorem PartialRatFun.val_mono {α : Type u} {R : ResourceOrder α} (P : PartialRatFun R)
    {x y : LocFrac R} (hx : x ∈ P.dom) (hy : y ∈ P.dom) (hxy : locLe R x y) :
    P.val x ≤ P.val y := by
  have hSub : locSub R y x ∈ locCone R := (locLe_iff_sub_mem_locCone R x y).mp hxy
  have hNonneg := P.val_nonneg (P.sub_mem hy hx) hSub
  rw [P.val_sub hy hx] at hNonneg
  linarith

open Classical in
/-- One-step Riesz extension of a partial `ℚ`-linear functional `P` (with `locOne R ∈ P.dom`)
by adjoining a new element `v : LocFrac R` with value `sSup { P.val x | x ∈ P.dom, x ≤ v }`. -/
noncomputable def partialRatFun_extend_step {α : Type u} (R : ResourceOrder α)
    (P : PartialRatFun R) (hOne : locOne R ∈ P.dom) (v : LocFrac R) (hv : v ∉ P.dom) :
    PartialRatFun R :=
  let lowSet : Set ℝ := { r : ℝ | ∃ x ∈ P.dom, locSub R v x ∈ locCone R ∧ r = P.val x }
  let highSet : Set ℝ := { r : ℝ | ∃ y ∈ P.dom, locSub R y v ∈ locCone R ∧ r = P.val y }
  let c : ℝ := sSup lowSet
  let dom' : Set (LocFrac R) := { z | ∃ x ∈ P.dom, ∃ q : ℚ, z = locAdd R x (locSmul R q v) }
  let val' : LocFrac R → ℝ := fun z =>
    if hz : z ∈ dom' then
      P.val (Classical.choose hz) + (Rat.cast (Classical.choose (Classical.choose_spec hz).2) : ℝ) * c
    else 0
  have hLowNe : lowSet.Nonempty := by
    obtain ⟨N₂, hN₂⟩ := locFrac_archimedean R (locNeg R v)
    refine ⟨P.val (locSmul R (-(N₂ : ℚ)) (locOne R)),
      locSmul R (-(N₂ : ℚ)) (locOne R), P.smul_mem _ hOne, ?_, rfl⟩
    have hEq : locSub R v (locSmul R (-(N₂ : ℚ)) (locOne R)) =
        locSub R (locSmul R (N₂ : ℚ) (locOne R)) (locNeg R v) := by
      unfold locSub
      rw [locSmul_neg, locNeg_neg, locNeg_neg, locAdd_comm]
    rw [hEq]
    exact hN₂
  have hHighNe : highSet.Nonempty := by
    obtain ⟨N₁, hN₁⟩ := locFrac_archimedean R v
    exact ⟨P.val (locSmul R (N₁ : ℚ) (locOne R)),
      locSmul R (N₁ : ℚ) (locOne R), P.smul_mem _ hOne, hN₁, rfl⟩
  have hLowLeHigh : ∀ a ∈ lowSet, ∀ b ∈ highSet, a ≤ b := by
    rintro a ⟨x, hx, hvx, rfl⟩ b ⟨y, hy, hyv, rfl⟩
    have hSum : locSub R y x ∈ locCone R := by
      have hEq : locSub R y x = locAdd R (locSub R y v) (locSub R v x) := by
        unfold locSub
        rw [locAdd_assoc]
        congr 1
        rw [← locAdd_assoc R (locNeg R v) v, locNeg_add, locZero_add]
      rw [hEq]
      exact locCone_add R hyv hvx
    exact P.val_mono hx hy ((locLe_iff_sub_mem_locCone R x y).mpr hSum)
  have hLowBdd : BddAbove lowSet := by
    obtain ⟨b, hb⟩ := hHighNe
    exact ⟨b, fun a ha => hLowLeHigh a ha b hb⟩
  have hLowLeC : ∀ x ∈ P.dom, locSub R v x ∈ locCone R → P.val x ≤ c := fun x hx hvx =>
    le_csSup hLowBdd ⟨x, hx, hvx, rfl⟩
  have hCLeHigh : ∀ y ∈ P.dom, locSub R y v ∈ locCone R → c ≤ P.val y := fun y hy hyv =>
    csSup_le hLowNe fun a ha => hLowLeHigh a ha (P.val y) ⟨y, hy, hyv, rfl⟩
  have hUnique : ∀ {x₁ x₂ : LocFrac R} {q₁ q₂ : ℚ},
      x₁ ∈ P.dom → x₂ ∈ P.dom →
      locAdd R x₁ (locSmul R q₁ v) = locAdd R x₂ (locSmul R q₂ v) →
      x₁ = x₂ ∧ q₁ = q₂ := by
    intro x₁ x₂ q₁ q₂ hx₁ hx₂ hEq
    by_cases hq : q₁ = q₂
    · subst hq
      refine ⟨?_, rfl⟩
      calc x₁ = locAdd R x₁ (locZero R) := (locAdd_zero R _).symm
        _ = locAdd R x₁ (locAdd R (locSmul R q₁ v) (locNeg R (locSmul R q₁ v))) := by
            rw [locAdd_neg]
        _ = locAdd R (locAdd R x₁ (locSmul R q₁ v)) (locNeg R (locSmul R q₁ v)) :=
            (locAdd_assoc R _ _ _).symm
        _ = locAdd R (locAdd R x₂ (locSmul R q₁ v)) (locNeg R (locSmul R q₁ v)) := by rw [hEq]
        _ = locAdd R x₂ (locAdd R (locSmul R q₁ v) (locNeg R (locSmul R q₁ v))) :=
            locAdd_assoc R _ _ _
        _ = x₂ := by rw [locAdd_neg, locAdd_zero]
    · exfalso
      apply hv
      have hSub : locSmul R (q₁ - q₂) v = locSub R x₂ x₁ := by
        rw [sub_eq_add_neg, locSmul_add_left, locSmul_neg]
        unfold locSub
        calc locAdd R (locSmul R q₁ v) (locNeg R (locSmul R q₂ v))
            = locAdd R (locAdd R (locNeg R x₁) x₁)
                       (locAdd R (locSmul R q₁ v) (locNeg R (locSmul R q₂ v))) := by
              rw [locNeg_add, locZero_add]
          _ = locAdd R (locNeg R x₁)
                       (locAdd R x₁ (locAdd R (locSmul R q₁ v) (locNeg R (locSmul R q₂ v)))) :=
              locAdd_assoc R _ _ _
          _ = locAdd R (locNeg R x₁)
                       (locAdd R (locAdd R x₁ (locSmul R q₁ v)) (locNeg R (locSmul R q₂ v))) := by
              rw [locAdd_assoc R x₁]
          _ = locAdd R (locNeg R x₁)
                       (locAdd R (locAdd R x₂ (locSmul R q₂ v)) (locNeg R (locSmul R q₂ v))) := by
              rw [hEq]
          _ = locAdd R (locNeg R x₁) x₂ := by
              rw [locAdd_assoc R x₂, locAdd_neg, locAdd_zero]
          _ = locAdd R x₂ (locNeg R x₁) := locAdd_comm R _ _
      have hMem : locSmul R (q₁ - q₂) v ∈ P.dom := hSub ▸ P.sub_mem hx₂ hx₁
      have hInv := P.smul_mem (q₁ - q₂)⁻¹ hMem
      rw [← locSmul_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hq), locSmul_one] at hInv
      exact hInv
  have hVal'_eq : ∀ {x : LocFrac R} (hx : x ∈ P.dom) (q : ℚ),
      val' (locAdd R x (locSmul R q v)) = P.val x + (q : ℝ) * c := by
    intro x hx q
    have hz : locAdd R x (locSmul R q v) ∈ dom' := ⟨x, hx, q, rfl⟩
    dsimp only [val']
    rw [dif_pos hz]
    have hspec := Classical.choose_spec hz
    have hqspec := Classical.choose_spec hspec.2
    obtain ⟨hxEq, hqEq⟩ := hUnique hspec.1 hx hqspec.symm
    rw [hqEq]
    exact congrArg (· + (q : ℝ) * c) (congrArg P.val hxEq)
  { dom := dom'
    zero_mem := ⟨locZero R, P.zero_mem, 0, by rw [locSmul_zero, locAdd_zero]⟩
    add_mem := by
      rintro _ _ ⟨x₁, hx₁, q₁, rfl⟩ ⟨x₂, hx₂, q₂, rfl⟩
      refine ⟨locAdd R x₁ x₂, P.add_mem hx₁ hx₂, q₁ + q₂, ?_⟩
      rw [locSmul_add_left, locAdd_assoc, locAdd_assoc]
      congr 1
      rw [← locAdd_assoc R (locSmul R q₁ v), locAdd_comm R (locSmul R q₁ v) x₂, locAdd_assoc]
    smul_mem := by
      rintro r _ ⟨x, hx, q, rfl⟩
      refine ⟨locSmul R r x, P.smul_mem r hx, r * q, ?_⟩
      rw [locSmul_add_right, locSmul_mul]
    val := val'
    val_add := by
      rintro _ _ ⟨x₁, hx₁, q₁, rfl⟩ ⟨x₂, hx₂, q₂, rfl⟩
      have hRearr : locAdd R (locAdd R x₁ (locSmul R q₁ v)) (locAdd R x₂ (locSmul R q₂ v)) =
          locAdd R (locAdd R x₁ x₂) (locSmul R (q₁ + q₂) v) := by
        rw [locSmul_add_left, locAdd_assoc, locAdd_assoc]
        congr 1
        rw [← locAdd_assoc R (locSmul R q₁ v), locAdd_comm R (locSmul R q₁ v) x₂, locAdd_assoc]
      rw [hRearr, hVal'_eq (P.add_mem hx₁ hx₂) (q₁ + q₂), hVal'_eq hx₁ q₁, hVal'_eq hx₂ q₂,
          P.val_add hx₁ hx₂, Rat.cast_add]
      ring
    val_smul := by
      rintro r _ ⟨x, hx, q, rfl⟩
      rw [locSmul_add_right, ← locSmul_mul, hVal'_eq (P.smul_mem r hx) (r * q),
          hVal'_eq hx q, P.val_smul r hx, Rat.cast_mul]
      ring
    val_nonneg := by
      rintro _ ⟨x, hx, q, rfl⟩ hCone
      rw [hVal'_eq hx q]
      rcases lt_trichotomy q 0 with hqNeg | hqZero | hqPos
      · have hInvPos : 0 < (-q)⁻¹ := inv_pos.mpr (neg_pos.mpr hqNeg)
        have hScaled : locSub R (locSmul R (-q)⁻¹ x) v ∈ locCone R := by
          have hS := locCone_smul_nonneg R hInvPos.le hCone
          rw [locSmul_add_right, ← locSmul_mul] at hS
          have hEq : locSub R (locSmul R (-q)⁻¹ x) v =
              locAdd R (locSmul R (-q)⁻¹ x) (locSmul R ((-q)⁻¹ * q) v) := by
            have hqNe : q ≠ 0 := hqNeg.ne
            have hMul : (-q)⁻¹ * q = -1 := by field_simp [hqNe]
            rw [hMul, locSmul_neg, locSmul_one]
            rfl
          rwa [hEq]
        have hLe : c ≤ P.val (locSmul R (-q)⁻¹ x) := hCLeHigh _ (P.smul_mem _ hx) hScaled
        rw [P.val_smul (-q)⁻¹ hx, Rat.cast_inv, Rat.cast_neg] at hLe
        have hqReal : (q : ℝ) < 0 := by simpa using Rat.cast_lt.mpr hqNeg
        have hNegQ : 0 < -(q : ℝ) := neg_pos.mpr hqReal
        have hMul := mul_le_mul_of_nonneg_left hLe hNegQ.le
        have hCancel : -(q : ℝ) * ((-(q : ℝ))⁻¹ * P.val x) = P.val x := by
          rw [← mul_assoc, mul_inv_cancel₀ hNegQ.ne', one_mul]
        rw [hCancel] at hMul
        linarith
      · subst hqZero
        rw [locSmul_zero, locAdd_zero] at hCone
        simpa using P.val_nonneg hx hCone
      · have hInvPos : 0 < q⁻¹ := inv_pos.mpr hqPos
        have hScaled : locSub R v (locSmul R (-q⁻¹) x) ∈ locCone R := by
          have hS := locCone_smul_nonneg R hInvPos.le hCone
          rw [locSmul_add_right, ← locSmul_mul, inv_mul_cancel₀ hqPos.ne', locSmul_one] at hS
          have hEq : locSub R v (locSmul R (-q⁻¹) x) =
              locAdd R (locSmul R q⁻¹ x) v := by
            unfold locSub
            rw [locSmul_neg, locNeg_neg, locAdd_comm]
          rwa [hEq]
        have hLe : P.val (locSmul R (-q⁻¹) x) ≤ c := hLowLeC _ (P.smul_mem _ hx) hScaled
        rw [P.val_smul (-q⁻¹) hx, Rat.cast_neg, Rat.cast_inv] at hLe
        have hqReal : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hqPos
        have hMul := mul_le_mul_of_nonneg_left hLe hqReal.le
        have hCancel : (q : ℝ) * (-(q : ℝ)⁻¹ * P.val x) = -P.val x := by
          field_simp [hqReal.ne']
        rw [hCancel] at hMul
        linarith }

/-- Stage 2 (Instance-Free Riesz Extension Theorem via `zorn_le_nonempty₀`):
any partial positive `ℚ`-linear functional defined on a subspace containing `locOne R` extends
to a total positive `ℚ`-linear functional `LocFrac R → ℝ`. -/
theorem riesz_extension_rat {α : Type u} (R : ResourceOrder α)
    (P₀ : PartialRatFun R) (hOne : locOne R ∈ P₀.dom) :
    ∃ φ : LocFrac R → ℝ,
      (∀ x ∈ P₀.dom, φ x = P₀.val x) ∧
      (∀ x y, φ (locAdd R x y) = φ x + φ y) ∧
      (∀ (q : ℚ) (x : LocFrac R), φ (locSmul R q x) = (q : ℝ) * φ x) ∧
      (∀ x ∈ locCone R, 0 ≤ φ x) := by
  classical
  let instPre : Preorder (PartialRatFun R) :=
    { le := fun A B => A.dom ⊆ B.dom ∧ ∀ x ∈ A.dom, A.val x = B.val x
      le_refl := fun _ => ⟨Set.Subset.rfl, fun _ _ => rfl⟩
      le_trans := fun _ _ _ h12 h23 =>
        ⟨h12.1.trans h23.1, fun x hx => (h12.2 x hx).trans (h23.2 x (h12.1 hx))⟩ }
  letI := instPre
  have hZorn := zorn_le_nonempty₀ (Set.univ : Set (PartialRatFun R))
    (fun c _ hc y hyc => by
      let uDom : Set (LocFrac R) := ⋃ P ∈ c, P.dom
      let uVal : LocFrac R → ℝ := fun x =>
        if hx : ∃ P ∈ c, x ∈ P.dom then (Classical.choose hx).val x else 0
      have hChainAgree : ∀ {P₁ P₂ : PartialRatFun R}, P₁ ∈ c → P₂ ∈ c →
          ∀ x, x ∈ P₁.dom → x ∈ P₂.dom → P₁.val x = P₂.val x := by
        intro P₁ P₂ hP₁ hP₂ x hx₁ hx₂
        rcases hc.total hP₁ hP₂ with h12 | h21
        · exact h12.2 x hx₁
        · exact (h21.2 x hx₂).symm
      have hValEq : ∀ {P : PartialRatFun R}, P ∈ c → ∀ x ∈ P.dom, uVal x = P.val x := by
        intro P hP x hx
        have hEx : ∃ Q ∈ c, x ∈ Q.dom := ⟨P, hP, hx⟩
        dsimp only [uVal]
        rw [dif_pos hEx]
        have hSpec := Classical.choose_spec hEx
        exact hChainAgree hSpec.1 hP x hSpec.2 hx
      let ub : PartialRatFun R :=
        { dom := uDom
          zero_mem := Set.mem_biUnion hyc y.zero_mem
          add_mem := by
            rintro x₁ x₂ hx₁ hx₂
            rw [Set.mem_iUnion₂] at hx₁ hx₂
            obtain ⟨P₁, hP₁, hx₁P⟩ := hx₁
            obtain ⟨P₂, hP₂, hx₂P⟩ := hx₂
            rcases hc.total hP₁ hP₂ with h12 | h21
            · exact Set.mem_biUnion hP₂ (P₂.add_mem (h12.1 hx₁P) hx₂P)
            · exact Set.mem_biUnion hP₁ (P₁.add_mem hx₁P (h21.1 hx₂P))
          smul_mem := by
            intro q x hx
            rw [Set.mem_iUnion₂] at hx
            obtain ⟨P, hP, hxP⟩ := hx
            exact Set.mem_biUnion hP (P.smul_mem q hxP)
          val := uVal
          val_add := by
            rintro x₁ x₂ hx₁ hx₂
            rw [Set.mem_iUnion₂] at hx₁ hx₂
            obtain ⟨P₁, hP₁, hx₁P⟩ := hx₁
            obtain ⟨P₂, hP₂, hx₂P⟩ := hx₂
            rcases hc.total hP₁ hP₂ with h12 | h21
            · rw [hValEq hP₂ _ (P₂.add_mem (h12.1 hx₁P) hx₂P),
                  hValEq hP₂ x₁ (h12.1 hx₁P), hValEq hP₂ x₂ hx₂P]
              exact P₂.val_add (h12.1 hx₁P) hx₂P
            · rw [hValEq hP₁ _ (P₁.add_mem hx₁P (h21.1 hx₂P)),
                  hValEq hP₁ x₁ hx₁P, hValEq hP₁ x₂ (h21.1 hx₂P)]
              exact P₁.val_add hx₁P (h21.1 hx₂P)
          val_smul := by
            intro q x hx
            rw [Set.mem_iUnion₂] at hx
            obtain ⟨P, hP, hxP⟩ := hx
            rw [hValEq hP _ (P.smul_mem q hxP), hValEq hP x hxP]
            exact P.val_smul q hxP
          val_nonneg := by
            intro x hx hCone
            rw [Set.mem_iUnion₂] at hx
            obtain ⟨P, hP, hxP⟩ := hx
            rw [hValEq hP x hxP]
            exact P.val_nonneg hxP hCone }
      refine ⟨ub, Set.mem_univ ub, fun P hP => ⟨fun x hx => Set.mem_biUnion hP hx,
        fun x hx => (hValEq hP x hx).symm⟩⟩)
    P₀ (Set.mem_univ P₀)
  obtain ⟨M, hP₀M, _, hMax⟩ := hZorn
  have hDomAll : ∀ v : LocFrac R, v ∈ M.dom := by
    intro v
    by_contra hv
    let M' := partialRatFun_extend_step R M (hP₀M.1 hOne) v hv
    have hMM' : M ≤ M' := by
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · change x ∈ { z | ∃ y ∈ M.dom, ∃ q : ℚ, z = locAdd R y (locSmul R q v) }
        exact ⟨x, hx, 0, by rw [locSmul_zero, locAdd_zero]⟩
      · have hEq : x = locAdd R x (locSmul R 0 v) := by rw [locSmul_zero, locAdd_zero]
        dsimp only [M', partialRatFun_extend_step]
        have hz' : x ∈ { z | ∃ y ∈ M.dom, ∃ q : ℚ, z = locAdd R y (locSmul R q v) } :=
          ⟨x, hx, 0, hEq⟩
        rw [dif_pos hz']
        have hspec := Classical.choose_spec hz'
        have hqspec := Classical.choose_spec hspec.2
        by_cases hq0 : Classical.choose hspec.2 = 0
        · have hxEq : Classical.choose hz' = x := by
            have h2 := hqspec
            rw [hq0, locSmul_zero, locAdd_zero] at h2
            exact h2.symm
          rw [hq0, Rat.cast_zero, zero_mul, add_zero]
          exact congrArg M.val hxEq.symm
        · exfalso
          apply hv
          have hSub : locSmul R (Classical.choose hspec.2) v = locSub R x (Classical.choose hz') := by
            unfold locSub
            calc locSmul R (Classical.choose hspec.2) v
                = locAdd R (locAdd R (locNeg R (Classical.choose hz')) (Classical.choose hz'))
                           (locSmul R (Classical.choose hspec.2) v) := by
                  rw [locNeg_add, locZero_add]
              _ = locAdd R (locNeg R (Classical.choose hz')) x := by
                  rw [locAdd_assoc, ← hqspec]
              _ = locAdd R x (locNeg R (Classical.choose hz')) := locAdd_comm R _ _
          have hMem : locSmul R (Classical.choose hspec.2) v ∈ M.dom :=
            hSub ▸ M.sub_mem hx hspec.1
          have hInv := M.smul_mem (Classical.choose hspec.2)⁻¹ hMem
          rw [← locSmul_mul, inv_mul_cancel₀ hq0, locSmul_one] at hInv
          exact hInv
    have hM'M := hMax (Set.mem_univ M') hMM'
    have hvM' : v ∈ M'.dom := by
      change v ∈ { z | ∃ y ∈ M.dom, ∃ q : ℚ, z = locAdd R y (locSmul R q v) }
      exact ⟨locZero R, M.zero_mem, 1, by rw [locSmul_one, locZero_add]⟩
    exact hv (hM'M.1 hvM')
  refine ⟨M.val, fun x hx => (hP₀M.2 x hx).symm, fun x y => M.val_add (hDomAll x) (hDomAll y),
    fun q x => M.val_smul q (hDomAll x), fun x hx => M.val_nonneg (hDomAll x) hx⟩

/-! ## 5. Stage 3 — Tychonoff Compactness, Minimal Extreme Face & Multiplicativity -/

/-- Dual cone of normalized nonnegative `ℚ`-linear functionals on `LocFrac R`. -/
def dualConeSet {α : Type u} (R : ResourceOrder α) : Set (LocFrac R → ℝ) :=
  { φ | φ (locOne R) = 1 ∧
    (∀ x y, φ (locAdd R x y) = φ x + φ y) ∧
    (∀ (q : ℚ) (x : LocFrac R), φ (locSmul R q x) = (q : ℝ) * φ x) ∧
    (∀ x ∈ locCone R, 0 ≤ φ x) }

theorem dualConeSet_mono {α : Type u} {R : ResourceOrder α} {φ : LocFrac R → ℝ}
    (hφ : φ ∈ dualConeSet R) {x y : LocFrac R} (hxy : locLe R x y) :
    φ x ≤ φ y := by
  have hSub : locSub R y x ∈ locCone R := (locLe_iff_sub_mem_locCone R x y).mp hxy
  have h0 := hφ.2.2.2 _ hSub
  have hNeg : φ (locNeg R x) = -φ x := by
    have h := hφ.2.2.1 (-1) x
    rw [locSmul_neg, locSmul_one] at h
    simpa using h
  unfold locSub at h0
  rw [hφ.2.1, hNeg] at h0
  linarith

/-- Tychonoff compactness of `dualConeSet R` inside `LocFrac R → ℝ`. -/
theorem isCompact_dualConeSet {α : Type u} (R : ResourceOrder α) :
    IsCompact (dualConeSet R) := by
  let upBound : LocFrac R → ℕ := fun x => Classical.choose (locFrac_archimedean R x)
  let lowBound : LocFrac R → ℕ := fun x => Classical.choose (locFrac_archimedean R (locNeg R x))
  have hUp : ∀ x, locSub R (locSmul R (upBound x : ℚ) (locOne R)) x ∈ locCone R :=
    fun x => Classical.choose_spec (locFrac_archimedean R x)
  have hLow : ∀ x, locSub R (locSmul R (lowBound x : ℚ) (locOne R)) (locNeg R x) ∈ locCone R :=
    fun x => Classical.choose_spec (locFrac_archimedean R (locNeg R x))
  let box : Set (LocFrac R → ℝ) :=
    Set.univ.pi (fun x => Set.Icc (-(lowBound x : ℝ)) (upBound x : ℝ))
  have hBoxCompact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hSub : dualConeSet R ⊆ box := by
    intro φ hφ x _
    have h1 := hφ.2.2.2 _ (hUp x)
    have h2 := hφ.2.2.2 _ (hLow x)
    have hNeg : φ (locNeg R x) = -φ x := by
      have h := hφ.2.2.1 (-1) x
      rw [locSmul_neg, locSmul_one] at h
      simpa using h
    have hNeg2 : φ (locNeg R (locNeg R x)) = φ x := by rw [locNeg_neg]
    unfold locSub at h1 h2
    rw [hφ.2.1, hφ.2.2.1, hφ.1, Rat.cast_natCast, mul_one] at h1 h2
    rw [hNeg] at h1
    rw [hNeg2] at h2
    constructor <;> linarith
  have hClosed : IsClosed (dualConeSet R) := by
    have h1 : IsClosed { φ : LocFrac R → ℝ | φ (locOne R) = 1 } :=
      isClosed_eq (continuous_apply (locOne R)) continuous_const
    have hAdd : IsClosed { φ : LocFrac R → ℝ | ∀ x y, φ (locAdd R x y) = φ x + φ y } := by
      rw [show { φ : LocFrac R → ℝ | ∀ x y, φ (locAdd R x y) = φ x + φ y } =
          ⋂ x, ⋂ y, { φ : LocFrac R → ℝ | φ (locAdd R x y) = φ x + φ y } by ext; simp]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_apply (locAdd R x y)) ((continuous_apply x).add (continuous_apply y))
    have hSmul : IsClosed { φ : LocFrac R → ℝ | ∀ (q : ℚ) (x : LocFrac R), φ (locSmul R q x) = (q : ℝ) * φ x } := by
      rw [show { φ : LocFrac R → ℝ | ∀ (q : ℚ) (x : LocFrac R), φ (locSmul R q x) = (q : ℝ) * φ x } =
          ⋂ q : ℚ, ⋂ x : LocFrac R, { φ : LocFrac R → ℝ | φ (locSmul R q x) = (q : ℝ) * φ x } by
        ext; simp]
      exact isClosed_iInter fun q => isClosed_iInter fun x =>
        isClosed_eq (continuous_apply (locSmul R q x)) (continuous_const.mul (continuous_apply x))
    have hCone : IsClosed { φ : LocFrac R → ℝ | ∀ x ∈ locCone R, 0 ≤ φ x } := by
      rw [show { φ : LocFrac R → ℝ | ∀ x ∈ locCone R, 0 ≤ φ x } =
          ⋂ x : LocFrac R, ⋂ (_ : x ∈ locCone R), { φ : LocFrac R → ℝ | 0 ≤ φ x } by ext; simp]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply x)
    exact h1.inter (hAdd.inter (hSmul.inter hCone))
  exact hBoxCompact.of_isClosed_subset hClosed hSub

/-- Nonempty closed convex extreme face of `dualConeSet R`. -/
def IsExtremeFace {α : Type u} (R : ResourceOrder α) (F : Set (LocFrac R → ℝ)) : Prop :=
  F.Nonempty ∧ F ⊆ dualConeSet R ∧ IsClosed F ∧
  (∀ φ₁ ∈ F, ∀ φ₂ ∈ F, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    (fun x => t * φ₁ x + (1 - t) * φ₂ x) ∈ F) ∧
  (∀ φ₁ ∈ dualConeSet R, ∀ φ₂ ∈ dualConeSet R, ∀ t : ℝ, 0 < t → t < 1 →
    (fun x => t * φ₁ x + (1 - t) * φ₂ x) ∈ F → φ₁ ∈ F ∧ φ₂ ∈ F)

theorem exists_multiplicative_in_face {α : Type u} (R : ResourceOrder α)
    {F₀ : Set (LocFrac R → ℝ)} (hF₀ : IsExtremeFace R F₀) :
    ∃ φ₀ ∈ F₀, φ₀ ∈ dualConeSet R ∧
      ∀ a b : α, φ₀ (locOf R (R.mul a b)) = φ₀ (locOf R a) * φ₀ (locOf R b) := by
  let S : Set (Set (LocFrac R → ℝ)) := { F | F ⊆ F₀ ∧ IsExtremeFace R F }
  have hZorn := zorn_superset S fun c hcs hc => by
    rcases c.eq_empty_or_nonempty with rfl | hNe
    · exact ⟨F₀, ⟨Set.Subset.rfl, hF₀⟩, fun _ h => h.elim⟩
    · have hDir : DirectedOn (· ⊇ ·) c := fun A hA B hB => by
        rcases hc.total hA hB with hAB | hBA
        · exact ⟨A, hA, Set.Subset.rfl, hAB⟩
        · exact ⟨B, hB, hBA, Set.Subset.rfl⟩
      haveI : Nonempty c := ⟨⟨hNe.some, hNe.some_mem⟩⟩
      have hCompact : ∀ F ∈ c, IsCompact F := fun F hF =>
        (isCompact_dualConeSet R).of_isClosed_subset (hcs hF).2.2.2.1 (hcs hF).2.2.1
      have hInterNe : (⋂₀ c).Nonempty :=
        IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
          hDir (fun F hF => (hcs hF).2.1) hCompact (fun F hF => (hcs hF).2.2.2.1)
      have hSubF₀ : ⋂₀ c ⊆ F₀ :=
        (Set.sInter_subset_of_mem hNe.some_mem).trans (hcs hNe.some_mem).1
      have hSubDual : ⋂₀ c ⊆ dualConeSet R :=
        hSubF₀.trans hF₀.2.1
      have hClosed : IsClosed (⋂₀ c) :=
        isClosed_sInter fun F hF => (hcs hF).2.2.2.1
      have hConv : ∀ φ₁ ∈ ⋂₀ c, ∀ φ₂ ∈ ⋂₀ c, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (fun x => t * φ₁ x + (1 - t) * φ₂ x) ∈ ⋂₀ c := by
        intro φ₁ h1 φ₂ h2 t ht0 ht1 F hF
        exact (hcs hF).2.2.2.2.1 φ₁ (h1 F hF) φ₂ (h2 F hF) t ht0 ht1
      have hExt : ∀ φ₁ ∈ dualConeSet R, ∀ φ₂ ∈ dualConeSet R, ∀ t : ℝ, 0 < t → t < 1 →
          (fun x => t * φ₁ x + (1 - t) * φ₂ x) ∈ ⋂₀ c → φ₁ ∈ ⋂₀ c ∧ φ₂ ∈ ⋂₀ c := by
        intro φ₁ h1 φ₂ h2 t ht0 ht1 hMix
        refine ⟨fun F hF => ?_, fun F hF => ?_⟩
        · exact ((hcs hF).2.2.2.2.2 φ₁ h1 φ₂ h2 t ht0 ht1 (hMix F hF)).1
        · exact ((hcs hF).2.2.2.2.2 φ₁ h1 φ₂ h2 t ht0 ht1 (hMix F hF)).2
      exact ⟨⋂₀ c, ⟨hSubF₀, hInterNe, hSubDual, hClosed, hConv, hExt⟩,
        fun F hF => Set.sInter_subset_of_mem hF⟩
  obtain ⟨Fmin, ⟨hFminSubF₀, hFmin⟩, hMin⟩ := hZorn
  obtain ⟨φ₀, hφ₀Fmin⟩ := hFmin.1
  have hSingleton : ∀ ψ ∈ Fmin, ψ = φ₀ := by
    intro ψ hψ
    by_contra hNe
    have hDiff : ∃ x : LocFrac R, ψ x ≠ φ₀ x := by
      by_contra hAll
      push Not at hAll
      exact hNe (funext hAll)
    obtain ⟨x, hx⟩ := hDiff
    have hFminComp : IsCompact Fmin :=
      (isCompact_dualConeSet R).of_isClosed_subset hFmin.2.2.1 hFmin.2.1
    have hEvalCont : Continuous (fun f : LocFrac R → ℝ => f x) := continuous_apply x
    obtain ⟨fMin, hfMinMem, hfMinLe⟩ := hFminComp.exists_isMinOn hFmin.1 hEvalCont.continuousOn
    let G : Set (LocFrac R → ℝ) := { f ∈ Fmin | f x = fMin x }
    have hGSubFmin : G ⊆ Fmin := fun _ hf => hf.1
    have hGFace : IsExtremeFace R G := by
      refine ⟨⟨fMin, hfMinMem, rfl⟩, hGSubFmin.trans hFmin.2.1, ?_, ?_, ?_⟩
      · exact hFmin.2.2.1.inter (isClosed_eq hEvalCont continuous_const)
      · intro φ₁ h1 φ₂ h2 t ht0 ht1
        refine ⟨hFmin.2.2.2.1 φ₁ h1.1 φ₂ h2.1 t ht0 ht1, ?_⟩
        dsimp only
        rw [h1.2, h2.2]
        ring
      · intro φ₁ h1 φ₂ h2 t ht0 ht1 hMix
        have hF := hFmin.2.2.2.2 φ₁ h1 φ₂ h2 t ht0 ht1 hMix.1
        have hm1 : fMin x ≤ φ₁ x := hfMinLe hF.1
        have hm2 : fMin x ≤ φ₂ x := hfMinLe hF.2
        have hEqMix : t * φ₁ x + (1 - t) * φ₂ x = fMin x := hMix.2
        have ht1' : 0 < 1 - t := sub_pos.mpr ht1
        have heq1 : φ₁ x = fMin x := by nlinarith
        have heq2 : φ₂ x = fMin x := by nlinarith
        exact ⟨⟨hF.1, heq1⟩, ⟨hF.2, heq2⟩⟩
    have hGInS : G ∈ S := ⟨hGSubFmin.trans hFminSubF₀, hGFace⟩
    have hFminSubG := hMin hGInS hGSubFmin
    have h1 := (hFminSubG hφ₀Fmin).2
    have h2 := (hFminSubG hψ).2
    exact hx (h2.trans h1.symm)
  have hφ₀Dual : φ₀ ∈ dualConeSet R := hFmin.2.1 hφ₀Fmin
  refine ⟨φ₀, hFminSubF₀ hφ₀Fmin, hφ₀Dual, ?_⟩
  intro a b
  obtain ⟨N₀, hN₀⟩ := R.archimedean a
  rw [← R.ofNat_eq_rec N₀] at hN₀
  let M : ℕ := max 1 N₀
  have hMPos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀)
  have hAM : R.le a (R.ofNat M) :=
    R.le_trans hN₀ (by
      simpa [ResourceOrder.ofNat] using R.nsmul_le_nsmul_of_le R.one (le_max_right 1 N₀))
  let u₁ : LocFrac R := locOf R a
  let u₂ : LocFrac R := locSub R (locSmul R (M : ℚ) (locOne R)) u₁
  have hu₁Cone : u₁ ∈ locCone R := by
    refine ⟨1, ?_⟩
    simpa [ResourceOrder.nsmul, R.zero_add, R.add_zero] using R.zero_le a
  have hu₂Cone : u₂ ∈ locCone R := by
    change locSub R (locSmul R (M : ℚ) (locOne R)) (locOf R a) ∈ locCone R
    rw [locSmul_ofNat_one]
    exact locOf_mono R hAM
  have hSumU : locAdd R u₁ u₂ = locSmul R (M : ℚ) (locOne R) := by
    unfold u₂ locSub
    rw [locAdd_comm R u₁, locAdd_assoc, locNeg_add, locAdd_zero]
  have hPhiSum : φ₀ u₁ + φ₀ u₂ = (M : ℝ) := by
    rw [← hφ₀Dual.2.1, hSumU, hφ₀Dual.2.2.1, hφ₀Dual.1, Rat.cast_natCast, mul_one]
  have hu₁Nonneg : 0 ≤ φ₀ u₁ := hφ₀Dual.2.2.2 u₁ hu₁Cone
  have hu₂Nonneg : 0 ≤ φ₀ u₂ := hφ₀Dual.2.2.2 u₂ hu₂Cone
  rcases eq_or_lt_of_le hu₁Nonneg with hu₁Zero | hu₁Pos
  · obtain ⟨Nb, hNb⟩ := R.archimedean b
    rw [← R.ofNat_eq_rec Nb] at hNb
    have hMulLe : R.le (R.mul a b) (R.nsmul Nb a) := by
      rw [R.nsmul_eq_mul_ofNat, R.mul_comm (R.ofNat Nb) a]
      exact R.mul_le_mul (R.le_refl a) hNb
    have hConeDiff : locSub R (locSmul R (Nb : ℚ) u₁) (locOf R (R.mul a b)) ∈ locCone R := by
      have h1 := locOf_mono R hMulLe
      have hEq : locOf R (R.nsmul Nb a) = locSmul R (Nb : ℚ) u₁ := by
        have h1P : ((1 : ℕ+).1 : ℚ) = 1 := rfl
        have hEqQ : (Nb : ℚ) = ((Nb : ℚ) / (((1 : ℕ+).1) : ℚ)) := by rw [h1P]; norm_num
        unfold u₁ locOf
        rw [hEqQ, locSmul_nat_div R Nb 1 (a, R.zero, 1)]
        apply Quotient.sound
        simp [R.nsmul_zero]
      rwa [hEq] at h1
    have h0 : 0 ≤ φ₀ (locOf R (R.mul a b)) := by
      apply hφ₀Dual.2.2.2
      refine ⟨1, ?_⟩
      simpa [ResourceOrder.nsmul, R.zero_add, R.add_zero] using R.zero_le (R.mul a b)
    have h1 := hφ₀Dual.2.2.2 _ hConeDiff
    have hNeg : φ₀ (locNeg R (locOf R (R.mul a b))) = -φ₀ (locOf R (R.mul a b)) := by
      have h := hφ₀Dual.2.2.1 (-1) (locOf R (R.mul a b))
      rw [locSmul_neg, locSmul_one] at h
      simpa using h
    unfold locSub at h1
    rw [hφ₀Dual.2.1, hφ₀Dual.2.2.1, hNeg, ← hu₁Zero, mul_zero] at h1
    have hZero : φ₀ (locOf R (R.mul a b)) = 0 := by linarith
    rw [hZero, ← hu₁Zero, zero_mul]
  · rcases eq_or_lt_of_le hu₂Nonneg with hu₂Zero | hu₂Pos
    · have hu₁EqM : φ₀ u₁ = (M : ℝ) := by linarith
      obtain ⟨Nb, hNb⟩ := R.archimedean b
      rw [← R.ofNat_eq_rec Nb] at hNb
      have hLocLeB : locLe R (locOf R b) (locSmul R (Nb : ℚ) (locOne R)) := by
        rw [locSmul_ofNat_one, locLe_iff_sub_mem_locCone]
        exact locOf_mono R hNb
      have hConeB : locSub R (locSmul R (Nb : ℚ) (locOne R)) (locOf R b) ∈ locCone R :=
        (locLe_iff_sub_mem_locCone R _ _).mp hLocLeB
      have hProdCone : locMul R u₂ (locSub R (locSmul R (Nb : ℚ) (locOne R)) (locOf R b)) ∈ locCone R :=
        locCone_mul R hu₂Cone hConeB
      have hZeroProd : φ₀ (locMul R u₂ (locOf R b)) = 0 := by
        have h0 : 0 ≤ φ₀ (locMul R u₂ (locOf R b)) :=
          hφ₀Dual.2.2.2 _ (locCone_mul R hu₂Cone (by
            refine ⟨1, ?_⟩; simpa [ResourceOrder.nsmul, R.zero_add, R.add_zero] using R.zero_le b))
        have h1 := hφ₀Dual.2.2.2 _ hProdCone
        have hNeg : ∀ z, φ₀ (locNeg R z) = -φ₀ z := fun z => by
          have h := hφ₀Dual.2.2.1 (-1) z
          rw [locSmul_neg, locSmul_one] at h
          simpa using h
        unfold locSub at h1
        rw [locMul_add, locMul_smul_right, locMul_one] at h1
        have hMulNeg : locMul R u₂ (locNeg R (locOf R b)) = locNeg R (locMul R u₂ (locOf R b)) := by
          have h := locMul_smul_right R (-1) u₂ (locOf R b)
          simp only [locSmul_neg, locSmul_one] at h
          exact h
        rw [hMulNeg, hφ₀Dual.2.1, hφ₀Dual.2.2.1, hNeg, ← hu₂Zero, mul_zero] at h1
        linarith
      have hDecomp : locAdd R (locMul R u₁ (locOf R b)) (locMul R u₂ (locOf R b)) =
          locSmul R (M : ℚ) (locOf R b) := by
        rw [locMul_comm R u₁, locMul_comm R u₂, ← locMul_add, locAdd_comm R u₁,
            locAdd_comm R u₂, hSumU, locMul_smul_right, locMul_one]
      have hPhiEq := congrArg φ₀ hDecomp
      rw [hφ₀Dual.2.1, hZeroProd, add_zero, hφ₀Dual.2.2.1, Rat.cast_natCast,
          ← locOf_mul, ← hu₁EqM] at hPhiEq
      exact hPhiEq
    · let s : ℝ := φ₀ u₁ / φ₀ u₂
      have hsPos : 0 < s := div_pos hu₁Pos hu₂Pos
      let u : ℝ := s / (1 + s)
      let v : ℝ := 1 / (1 + s)
      have hMPosR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMPos
      have huEq : u = φ₀ u₁ / (M : ℝ) := by
        dsimp only [u, s]
        have hne2 : φ₀ u₂ ≠ 0 := hu₂Pos.ne'
        have hneM : (M : ℝ) ≠ 0 := hMPosR.ne'
        have h1s : 1 + φ₀ u₁ / φ₀ u₂ = (M : ℝ) / φ₀ u₂ := by
          field_simp [hne2]; linarith
        rw [h1s]
        field_simp [hne2, hneM]
      have hvEq : v = φ₀ u₂ / (M : ℝ) := by
        dsimp only [v, s]
        have hne2 : φ₀ u₂ ≠ 0 := hu₂Pos.ne'
        have hneM : (M : ℝ) ≠ 0 := hMPosR.ne'
        have h1s : 1 + φ₀ u₁ / φ₀ u₂ = (M : ℝ) / φ₀ u₂ := by
          field_simp [hne2]; linarith
        rw [h1s]
        field_simp [hne2, hneM]
      have huPos : 0 < u := div_pos hsPos (by positivity)
      have hvPos : 0 < v := div_pos zero_lt_one (by positivity)
      have huvSum : u + v = 1 := by
        rw [huEq, hvEq, ← add_div, hPhiSum, div_self hMPosR.ne']
      have huLt1 : u < 1 := by linarith
      let φ₁ : LocFrac R → ℝ := fun x => φ₀ (locMul R u₁ x) / φ₀ u₁
      let φ₂ : LocFrac R → ℝ := fun x => φ₀ (locMul R u₂ x) / φ₀ u₂
      have hφ₁Dual : φ₁ ∈ dualConeSet R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [φ₁]
          rw [locMul_one, div_self hu₁Pos.ne']
        · intro x y
          dsimp only [φ₁]
          rw [locMul_add, hφ₀Dual.2.1, add_div]
        · intro q x
          dsimp only [φ₁]
          rw [locMul_smul_right, hφ₀Dual.2.2.1]
          ring
        · intro x hx
          exact div_nonneg (hφ₀Dual.2.2.2 _ (locCone_mul R hu₁Cone hx)) hu₁Pos.le
      have hφ₂Dual : φ₂ ∈ dualConeSet R := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [φ₂]
          rw [locMul_one, div_self hu₂Pos.ne']
        · intro x y
          dsimp only [φ₂]
          rw [locMul_add, hφ₀Dual.2.1, add_div]
        · intro q x
          dsimp only [φ₂]
          rw [locMul_smul_right, hφ₀Dual.2.2.1]
          ring
        · intro x hx
          exact div_nonneg (hφ₀Dual.2.2.2 _ (locCone_mul R hu₂Cone hx)) hu₂Pos.le
      have hMixEq : (fun x => u * φ₁ x + (1 - u) * φ₂ x) = φ₀ := by
        ext x
        have h1u : 1 - u = v := by linarith
        rw [h1u, huEq, hvEq]
        dsimp only [φ₁, φ₂]
        have hne1 : φ₀ u₁ ≠ 0 := hu₁Pos.ne'
        have hne2 : φ₀ u₂ ≠ 0 := hu₂Pos.ne'
        have hDecomp : locAdd R (locMul R u₁ x) (locMul R u₂ x) =
            locSmul R (M : ℚ) x := by
          rw [locMul_comm R u₁, locMul_comm R u₂, ← locMul_add, hSumU,
              locMul_smul_right, locMul_one]
        have hSumX := congrArg φ₀ hDecomp
        rw [hφ₀Dual.2.1, hφ₀Dual.2.2.1, Rat.cast_natCast] at hSumX
        calc (φ₀ u₁ / (M : ℝ)) * (φ₀ (locMul R u₁ x) / φ₀ u₁) +
              (φ₀ u₂ / (M : ℝ)) * (φ₀ (locMul R u₂ x) / φ₀ u₂)
            = (φ₀ (locMul R u₁ x) + φ₀ (locMul R u₂ x)) / (M : ℝ) := by
              field_simp [hne1, hne2]
          _ = ((M : ℝ) * φ₀ x) / (M : ℝ) := by rw [hSumX]
          _ = φ₀ x := by field_simp [hMPosR.ne']
      have hInFace := hFmin.2.2.2.2 φ₁ hφ₁Dual φ₂ hφ₂Dual u huPos huLt1
        (hMixEq.symm ▸ hφ₀Fmin)
      have hφ₁Eq := hSingleton φ₁ hInFace.1
      have hAtB := congrFun hφ₁Eq (locOf R b)
      dsimp only [φ₁] at hAtB
      rw [← locOf_mul] at hAtB
      exact (div_eq_iff hu₁Pos.ne').mp hAtB |>.trans (mul_comm _ _)

/-! ## 6. Stage 4 — Spectrum Non-Emptiness & Strassen–Fritz Strict Comparison -/

open Classical in
/-- Partial `ℚ`-linear functional `q • 1 ↦ q` on the rational line spanned by `locOne R`. -/
noncomputable def partialRatFunOne {α : Type u} (R : ResourceOrder α) (hNC : R.NonCollapsing) :
    PartialRatFun R :=
  let dom₀ : Set (LocFrac R) := { x | ∃ q : ℚ, x = locSmul R q (locOne R) }
  have hRatUnique : ∀ {q₁ q₂ : ℚ},
      locSmul R q₁ (locOne R) = locSmul R q₂ (locOne R) → q₁ = q₂ := by
    intro q₁ q₂ hEq
    by_contra hNe
    have hSubZero : locSmul R (q₁ - q₂) (locOne R) = locZero R := by
      rw [sub_eq_add_neg, locSmul_add_left, locSmul_neg, hEq, locAdd_neg]
    have hNegOne : locNeg R (locOne R) ∈ locCone R := by
      rcases lt_or_gt_of_ne hNe with hlt | hgt
      · have hPos : 0 < q₂ - q₁ := sub_pos.mpr hlt
        have hZero : locSmul R (q₂ - q₁) (locOne R) = locZero R := by
          rw [sub_eq_add_neg, locSmul_add_left, locSmul_neg, hEq, locAdd_neg]
        have h1 : locNeg R (locOne R) = locZero R := by
          have := congrArg (locSmul R (-(q₂ - q₁)⁻¹)) hZero
          rw [← locSmul_mul, locSmul_right_zero] at this
          have hCancel : -(q₂ - q₁)⁻¹ * (q₂ - q₁) = -1 := by field_simp [hPos.ne']
          rw [hCancel, locSmul_neg, locSmul_one] at this
          exact this
        rw [h1]
        exact locCone_zero R
      · have hPos : 0 < q₁ - q₂ := sub_pos.mpr hgt
        have h1 : locNeg R (locOne R) = locZero R := by
          have := congrArg (locSmul R (-(q₁ - q₂)⁻¹)) hSubZero
          rw [← locSmul_mul, locSmul_right_zero] at this
          have hCancel : -(q₁ - q₂)⁻¹ * (q₁ - q₂) = -1 := by field_simp [hPos.ne']
          rw [hCancel, locSmul_neg, locSmul_one] at this
          exact this
        rw [h1]
        exact locCone_zero R
    exact locCone_not_neg_one R hNC hNegOne
  let val₀ : LocFrac R → ℝ := fun x =>
    if hx : ∃ q : ℚ, x = locSmul R q (locOne R) then (Rat.cast (Classical.choose hx) : ℝ) else 0
  have hVal₀ : ∀ q : ℚ, val₀ (locSmul R q (locOne R)) = (q : ℝ) := by
    intro q
    have hx : ∃ q' : ℚ, locSmul R q (locOne R) = locSmul R q' (locOne R) := ⟨q, rfl⟩
    dsimp only [val₀]
    rw [dif_pos hx, hRatUnique (Classical.choose_spec hx).symm]
  { dom := dom₀
    zero_mem := ⟨0, (locSmul_zero R _).symm⟩
    add_mem := by
      rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
      exact ⟨q₁ + q₂, (locSmul_add_left R q₁ q₂ _).symm⟩
    smul_mem := by
      rintro r _ ⟨q, rfl⟩
      exact ⟨r * q, (locSmul_mul R r q _).symm⟩
    val := val₀
    val_add := by
      rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
      rw [← locSmul_add_left, hVal₀ (q₁ + q₂), hVal₀ q₁, hVal₀ q₂, Rat.cast_add]
    val_smul := by
      rintro r _ ⟨q, rfl⟩
      rw [← locSmul_mul, hVal₀ (r * q), hVal₀ q, Rat.cast_mul]
    val_nonneg := by
      rintro _ ⟨q, rfl⟩ hCone
      rw [hVal₀ q]
      by_contra hNeg
      push Not at hNeg
      have hqNeg : q < 0 := Rat.cast_lt.mp (by simpa using hNeg)
      have hPos : 0 < (-q)⁻¹ := inv_pos.mpr (neg_pos.mpr hqNeg)
      have hS := locCone_smul_nonneg R hPos.le hCone
      rw [← locSmul_mul] at hS
      have hCancel : (-q)⁻¹ * q = -1 := by field_simp [hqNeg.ne]
      rw [hCancel, locSmul_neg, locSmul_one] at hS
      exact locCone_not_neg_one R hNC hS }

theorem partialRatFunOne_one_mem {α : Type u} (R : ResourceOrder α) (hNC : R.NonCollapsing) :
    locOne R ∈ (partialRatFunOne R hNC).dom :=
  ⟨1, (locSmul_one R _).symm⟩

theorem partialRatFunOne_val_one {α : Type u} (R : ResourceOrder α) (hNC : R.NonCollapsing) :
    (partialRatFunOne R hNC).val (locOne R) = 1 := by
  classical
  dsimp only [partialRatFunOne]
  have hx : ∃ q' : ℚ, locOne R = locSmul R q' (locOne R) := ⟨1, (locSmul_one R _).symm⟩
  rw [dif_pos hx]
  have hEq : Classical.choose hx = 1 := by
    by_contra hNe
    have hSpec : locSmul R 1 (locOne R) = locSmul R (Classical.choose hx) (locOne R) :=
      (locSmul_one R (locOne R)).trans (Classical.choose_spec hx)
    have hSub : locSmul R (Classical.choose hx - 1) (locOne R) = locZero R := by
      rw [sub_eq_add_neg, locSmul_add_left, locSmul_neg, ← hSpec, locSmul_one, locAdd_neg]
    have hInv := congrArg (locSmul R (-(Classical.choose hx - 1)⁻¹)) hSub
    rw [← locSmul_mul, locSmul_right_zero] at hInv
    have hCancel : -(Classical.choose hx - 1)⁻¹ * (Classical.choose hx - 1) = -1 := by
      field_simp [sub_ne_zero.mpr hNe]
    rw [hCancel, locSmul_neg, locSmul_one] at hInv
    exact locCone_not_neg_one R hNC (hInv ▸ locCone_zero R)
  rw [hEq, Rat.cast_one]

theorem partialRatFunOne_val_smul_one {α : Type u} (R : ResourceOrder α)
    (hNC : R.NonCollapsing) (q : ℚ) :
    (partialRatFunOne R hNC).val (locSmul R q (locOne R)) = (q : ℝ) := by
  rw [(partialRatFunOne R hNC).val_smul q (partialRatFunOne_one_mem R hNC),
      partialRatFunOne_val_one R hNC, mul_one]

/-- **Spectrum Non-Emptiness (`spectrum_nonempty_iff`):**
`spectralSet R` is nonempty if and only if `R` is `NonCollapsing` (`1 ≰ 0`). -/
theorem spectrum_nonempty_iff {α : Type u} (R : ResourceOrder α) :
    (spectralSet R).Nonempty ↔ R.NonCollapsing := by
  constructor
  · rintro ⟨f, hf⟩ hCollapse
    have hPhi := SpectralPoint.ofMem hf
    have hLe := hPhi.mono hCollapse
    rw [hPhi.map_one, hPhi.map_zero] at hLe
    linarith
  · intro hNC
    let P₀ := partialRatFunOne R hNC
    have hOneP₀ : locOne R ∈ P₀.dom := partialRatFunOne_one_mem R hNC
    obtain ⟨φ, hExt, hAdd, hSmul, hCone⟩ := riesz_extension_rat R P₀ hOneP₀
    have hDualNonempty : (dualConeSet R).Nonempty := by
      refine ⟨φ, ?_, hAdd, hSmul, hCone⟩
      rw [hExt (locOne R) hOneP₀, partialRatFunOne_val_one R hNC]
    have hDualClosed : IsClosed (dualConeSet R) :=
      (isCompact_dualConeSet R).isClosed
    have hDualFace : IsExtremeFace R (dualConeSet R) :=
      ⟨hDualNonempty, Set.Subset.rfl, hDualClosed,
       fun φ₁ h1 φ₂ h2 t ht0 ht1 =>
         ⟨by dsimp only; rw [h1.1, h2.1]; ring,
          fun x y => by dsimp only; rw [h1.2.1, h2.2.1]; ring,
          fun q x => by dsimp only; rw [h1.2.2.1, h2.2.2.1]; ring,
          fun x hx => add_nonneg (mul_nonneg ht0 (h1.2.2.2 x hx))
            (mul_nonneg (sub_nonneg.mpr ht1) (h2.2.2.2 x hx))⟩,
       fun _ h1 _ h2 _ _ _ _ => ⟨h1, h2⟩⟩
    obtain ⟨φ₀, _, hφ₀Dual, hφ₀Mul⟩ := exists_multiplicative_in_face R hDualFace
    refine ⟨fun a => φ₀ (locOf R a), ?_, hφ₀Dual.1, fun a b => ?_, hφ₀Mul, fun a b hab => ?_⟩
    · have h0 : φ₀ (locZero R) = 0 := by
        have h := hφ₀Dual.2.2.1 0 (locZero R)
        rwa [locSmul_zero, Rat.cast_zero, zero_mul] at h
      exact h0
    · dsimp only
      rw [locOf_add, hφ₀Dual.2.1]
    · exact dualConeSet_mono hφ₀Dual ((locLe_iff_sub_mem_locCone R _ _).mpr (locOf_mono R hab))

/-- **Collapsing Spectrum Empty (`collapsing_spectrum_empty`):**
if `R` collapses (`¬ R.NonCollapsing`, i.e., `1 ≤ 0`), then `spectralSet R = ∅`. -/
theorem collapsing_spectrum_empty {α : Type u} (R : ResourceOrder α) (hCol : ¬ R.NonCollapsing) :
    spectralSet R = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro f hf
  have hPhi := SpectralPoint.ofMem hf
  have hLe := hPhi.mono (not_not.mp hCol)
  rw [hPhi.map_one, hPhi.map_zero] at hLe
  linarith

theorem ResourceOrder.nsmul_npow_le_of_nsmul_le {α : Type u} (R : ResourceOrder α)
    {k : ℕ} {X Y : α} (h : R.le (R.nsmul k X) (R.nsmul k Y)) :
    ∀ m : ℕ, 1 ≤ m → R.le (R.nsmul k (R.npow X m)) (R.nsmul k (R.npow Y m))
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simpa [ResourceOrder.npow, R.one_mul] using h
  | m + 2, _ => by
    have ih := R.nsmul_npow_le_of_nsmul_le h (m + 1) (by omega)
    change R.le (R.nsmul k (R.mul (R.npow X (m + 1)) X))
                (R.nsmul k (R.mul (R.npow Y (m + 1)) Y))
    rw [← R.nsmul_mul_left, ← R.nsmul_mul_left]
    have hStep1 : R.le (R.mul (R.nsmul k (R.npow X (m + 1))) X)
                       (R.mul (R.nsmul k (R.npow Y (m + 1))) X) :=
      R.mul_le_mul ih (R.le_refl X)
    have hStep2 : R.le (R.mul (R.nsmul k (R.npow Y (m + 1))) X)
                       (R.mul (R.nsmul k (R.npow Y (m + 1))) Y) := by
      have hM := R.mul_le_mul (R.le_refl (R.npow Y (m + 1))) h
      rw [R.mul_nsmul, R.mul_nsmul] at hM
      rw [R.nsmul_mul_left, R.nsmul_mul_left]
      exact hM
    exact R.le_trans hStep1 hStep2

/-- **Integer-Multiple Strict Comparison Certificate (`strict_comparison_integer_multiple`):**
if `f X < f Y` at every spectral point `f ∈ spectralSet R`, then there exists a positive integer
`k > 0` such that `k • X ≤ k • Y` (without passing to powers `X^m ≤ K • Y^m`; when `¬ R.NonCollapsing`,
`k = 1` holds directly by collapse). -/
theorem strict_comparison_integer_multiple {α : Type u} (R : ResourceOrder α) (X Y : α)
    (hStrict : ∀ f ∈ spectralSet R, f X < f Y) :
    ∃ k : ℕ, 0 < k ∧ R.le (R.nsmul k X) (R.nsmul k Y) := by
  classical
  by_cases hNC : R.NonCollapsing
  case neg => exact ⟨1, Nat.zero_lt_one, R.collapsing_le_all (not_not.mp hNC) _ _⟩
  let P₀ := partialRatFunOne R hNC
  have hOneP₀ : locOne R ∈ P₀.dom := partialRatFunOne_one_mem R hNC
  obtain ⟨φInit, hInitExt, hInitAdd, hInitSmul, hInitCone⟩ :=
    riesz_extension_rat R P₀ hOneP₀
  have hDualNe : (dualConeSet R).Nonempty := by
    refine ⟨φInit, ?_, hInitAdd, hInitSmul, hInitCone⟩
    rw [hInitExt (locOne R) hOneP₀, partialRatFunOne_val_one R hNC]
  let z : LocFrac R := locSub R (locOf R Y) (locOf R X)
  have hContZ : Continuous (fun φ : LocFrac R → ℝ => φ z) := continuous_apply z
  obtain ⟨φMin, hφMinDual, hφMinLe⟩ :=
    (isCompact_dualConeSet R).exists_isMinOn hDualNe hContZ.continuousOn
  let F₀ : Set (LocFrac R → ℝ) := { φ ∈ dualConeSet R | φ z = φMin z }
  have hF₀Face : IsExtremeFace R F₀ := by
    refine ⟨⟨φMin, hφMinDual, rfl⟩, fun _ h => h.1,
      (isCompact_dualConeSet R).isClosed.inter (isClosed_eq hContZ continuous_const),
      ?_, ?_⟩
    · intro φ₁ h1 φ₂ h2 t ht0 ht1
      refine ⟨⟨by dsimp only; rw [h1.1.1, h2.1.1]; ring,
        fun x y => by dsimp only; rw [h1.1.2.1, h2.1.2.1]; ring,
        fun q x => by dsimp only; rw [h1.1.2.2.1, h2.1.2.2.1]; ring,
        fun x hx => add_nonneg (mul_nonneg ht0 (h1.1.2.2.2 x hx))
          (mul_nonneg (sub_nonneg.mpr ht1) (h2.1.2.2.2 x hx))⟩, ?_⟩
      dsimp only; rw [h1.2, h2.2]; ring
    · intro φ₁ h1 φ₂ h2 t ht0 ht1 hMix
      have hm1 : φMin z ≤ φ₁ z := hφMinLe h1
      have hm2 : φMin z ≤ φ₂ z := hφMinLe h2
      have hEqMix : t * φ₁ z + (1 - t) * φ₂ z = φMin z := hMix.2
      have ht1' : 0 < 1 - t := sub_pos.mpr ht1
      exact ⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩⟩
  obtain ⟨φExt, hφExtF₀, hφExtDual, hφExtMul⟩ := exists_multiplicative_in_face R hF₀Face
  have hSpecMem : (fun a => φExt (locOf R a)) ∈ spectralSet R := by
    refine ⟨?_, hφExtDual.1, fun a b => ?_, hφExtMul, fun a b hab => ?_⟩
    · have h := hφExtDual.2.2.1 0 (locZero R)
      rwa [locSmul_zero, Rat.cast_zero, zero_mul] at h
    · dsimp only
      rw [locOf_add, hφExtDual.2.1]
    · exact dualConeSet_mono hφExtDual ((locLe_iff_sub_mem_locCone R _ _).mpr (locOf_mono R hab))
  have hStrictAt : φExt (locOf R X) < φExt (locOf R Y) := hStrict _ hSpecMem
  have hMuPos : 0 < φMin z := by
    have hNeg : φExt (locNeg R (locOf R X)) = -φExt (locOf R X) := by
      have h := hφExtDual.2.2.1 (-1) (locOf R X)
      rw [locSmul_neg, locSmul_one] at h
      simpa using h
    have hEq : φExt z = φExt (locOf R Y) - φExt (locOf R X) := by
      change φExt (locAdd R (locOf R Y) (locNeg R (locOf R X))) = _
      rw [hφExtDual.2.1, hNeg]
      ring
    rw [← hφExtF₀.2, hEq]
    linarith
  have hZCone : z ∈ locCone R := by
    by_cases hz : z ∈ P₀.dom
    · obtain ⟨q, hq⟩ := hz
      have hqEq : (q : ℝ) = φMin z := by
        have h1 : φMin z = φMin (locSmul R q (locOne R)) := by rw [← hq]
        rw [h1, hφMinDual.2.2.1, hφMinDual.1, mul_one]
      have hqNonneg : 0 ≤ q := Rat.cast_nonneg.mp (hqEq ▸ hMuPos.le)
      rw [hq]
      exact locCone_smul_nonneg R hqNonneg (locCone_one R)
    · let P₁ := partialRatFun_extend_step R P₀ hOneP₀ z hz
      have hOneP₁ : locOne R ∈ P₁.dom :=
        ⟨locOne R, hOneP₀, 0, by rw [locSmul_zero, locAdd_zero]⟩
      obtain ⟨ψ, hψExt, hψAdd, hψSmul, hψCone⟩ := riesz_extension_rat R P₁ hOneP₁
      have hψDual : ψ ∈ dualConeSet R := by
        refine ⟨?_, hψAdd, hψSmul, hψCone⟩
        have h1 := hψExt (locOne R) hOneP₁
        have hP1One : P₁.val (locOne R) = 1 := by
          dsimp only [P₁, partialRatFun_extend_step]
          have hz1 : locOne R ∈ { w | ∃ x ∈ P₀.dom, ∃ q : ℚ, w = locAdd R x (locSmul R q z) } :=
            ⟨locOne R, hOneP₀, 0, by rw [locSmul_zero, locAdd_zero]⟩
          rw [dif_pos hz1]
          have hspec := Classical.choose_spec hz1
          have hqspec := Classical.choose_spec hspec.2
          by_cases hq0 : Classical.choose hspec.2 = 0
          · have hxEq : Classical.choose hz1 = locOne R := by
              have h2 := hqspec
              rw [hq0, locSmul_zero, locAdd_zero] at h2
              exact h2.symm
            rw [hq0, Rat.cast_zero, zero_mul, add_zero]
            exact (congrArg P₀.val hxEq).trans (partialRatFunOne_val_one R hNC)
          · exfalso
            apply hz
            have hSub : locSmul R (Classical.choose hspec.2) z =
                locSub R (locOne R) (Classical.choose hz1) := by
              unfold locSub
              calc locSmul R (Classical.choose hspec.2) z
                  = locAdd R (locAdd R (locNeg R (Classical.choose hz1)) (Classical.choose hz1))
                             (locSmul R (Classical.choose hspec.2) z) := by
                    rw [locNeg_add, locZero_add]
                _ = locAdd R (locNeg R (Classical.choose hz1)) (locOne R) := by
                    rw [locAdd_assoc, ← hqspec]
                _ = locAdd R (locOne R) (locNeg R (Classical.choose hz1)) := locAdd_comm R _ _
            have hMem := P₀.smul_mem (Classical.choose hspec.2)⁻¹
              (hSub ▸ P₀.sub_mem hOneP₀ hspec.1)
            rwa [← locSmul_mul, inv_mul_cancel₀ hq0, locSmul_one] at hMem
        linarith
      have hMinLe : φMin z ≤ ψ z := hφMinLe hψDual
      have hzP₁ : z ∈ P₁.dom :=
        ⟨locZero R, P₀.zero_mem, 1, by rw [locSmul_one, locZero_add]⟩
      rw [hψExt z hzP₁] at hMinLe
      let lowSet : Set ℝ := { r : ℝ | ∃ x ∈ P₀.dom, locSub R z x ∈ locCone R ∧ r = P₀.val x }
      have hLowNe : lowSet.Nonempty := by
        obtain ⟨N₂, hN₂⟩ := locFrac_archimedean R (locNeg R z)
        refine ⟨P₀.val (locSmul R (-(N₂ : ℚ)) (locOne R)),
          locSmul R (-(N₂ : ℚ)) (locOne R), ⟨-(N₂ : ℚ), rfl⟩, ?_, rfl⟩
        have hEq : locSub R z (locSmul R (-(N₂ : ℚ)) (locOne R)) =
            locSub R (locSmul R (N₂ : ℚ) (locOne R)) (locNeg R z) := by
          unfold locSub; rw [locSmul_neg, locNeg_neg, locNeg_neg, locAdd_comm]
        rwa [hEq]
      have hP1Z : P₁.val z = sSup lowSet := by
        dsimp only [P₁, partialRatFun_extend_step]
        have hzMem : z ∈ { w | ∃ x ∈ P₀.dom, ∃ q : ℚ, w = locAdd R x (locSmul R q z) } :=
          ⟨locZero R, P₀.zero_mem, 1, by rw [locSmul_one, locZero_add]⟩
        rw [dif_pos hzMem]
        have hspec := Classical.choose_spec hzMem
        have hqspec := Classical.choose_spec hspec.2
        have hqEq : Classical.choose hspec.2 = 1 := by
          by_contra hqNe
          apply hz
          have hSub : locSmul R (Classical.choose hspec.2 - 1) z =
              locNeg R (Classical.choose hzMem) := by
            rw [sub_eq_add_neg, locSmul_add_left, locSmul_neg, locSmul_one]
            calc locAdd R (locSmul R (Classical.choose hspec.2) z) (locNeg R z)
                = locAdd R (locAdd R (locNeg R (Classical.choose hzMem)) (Classical.choose hzMem))
                           (locAdd R (locSmul R (Classical.choose hspec.2) z) (locNeg R z)) := by
                  rw [locNeg_add, locZero_add]
              _ = locAdd R (locNeg R (Classical.choose hzMem))
                           (locAdd R (locAdd R (Classical.choose hzMem) (locSmul R (Classical.choose hspec.2) z))
                                     (locNeg R z)) := by
                  rw [locAdd_assoc, locAdd_assoc]
              _ = locAdd R (locNeg R (Classical.choose hzMem)) (locAdd R z (locNeg R z)) := by
                  rw [← hqspec]
              _ = locNeg R (Classical.choose hzMem) := by rw [locAdd_neg, locAdd_zero]
          have hMem := P₀.smul_mem (Classical.choose hspec.2 - 1)⁻¹
            (hSub ▸ P₀.neg_mem hspec.1)
          rwa [← locSmul_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hqNe), locSmul_one] at hMem
        have hxEq : Classical.choose hzMem = locZero R := by
          have h2 := hqspec
          rw [hqEq, locSmul_one] at h2
          calc Classical.choose hzMem
              = locAdd R (Classical.choose hzMem) (locZero R) := (locAdd_zero R _).symm
            _ = locAdd R (Classical.choose hzMem) (locAdd R z (locNeg R z)) := by rw [locAdd_neg]
            _ = locAdd R (locAdd R (Classical.choose hzMem) z) (locNeg R z) :=
                (locAdd_assoc R _ _ _).symm
            _ = locAdd R z (locNeg R z) := by rw [← h2]
            _ = locZero R := locAdd_neg R z
        rw [hqEq, Rat.cast_one, one_mul]
        have hZeroVal : P₀.val (Classical.choose hzMem) = 0 :=
          (congrArg P₀.val hxEq).trans P₀.val_zero
        rw [hZeroVal, zero_add]
      rw [hP1Z] at hMinLe
      have hLt : 0 < sSup lowSet := lt_of_lt_of_le hMuPos hMinLe
      have hEx := exists_lt_of_lt_csSup hLowNe hLt
      rcases hEx with ⟨r, ⟨x, ⟨q, rfl⟩, hzxCone, rfl⟩, hrPos⟩
      have hqPos : 0 < q := by
        have hEq : P₀.val (locSmul R q (locOne R)) = (q : ℝ) :=
          partialRatFunOne_val_smul_one R hNC q
        rw [hEq] at hrPos
        exact Rat.cast_pos.mp hrPos
      have hDecomp : z = locAdd R (locSub R z (locSmul R q (locOne R))) (locSmul R q (locOne R)) := by
        unfold locSub
        rw [locAdd_assoc, locNeg_add, locAdd_zero]
      rw [hDecomp]
      exact locCone_add R hzxCone (locCone_smul_nonneg R hqPos.le (locCone_one R))
  have hLocLeXY : locLe R (locOf R X) (locOf R Y) :=
    (locLe_iff_sub_mem_locCone R _ _).mpr hZCone
  obtain ⟨r, hr⟩ := hLocLeXY
  have hOneP : (1 : ℕ+).1 = 1 := rfl
  dsimp only at hr
  simp only [hOneP, Nat.mul_one, ResourceOrder.nsmul_zero, R.add_zero, R.zero_add] at hr
  exact ⟨r.1, r.pos, hr⟩

/-- **Strassen–Fritz Positivstellensatz (Strict Comparison, OpenAI Lemma 2.2):**
if `Φ(X) < Φ(Y)` at every spectral point `Φ ∈ spectralSet R`, then (via
`strict_comparison_integer_multiple`) there exists a positive integer multiplier `K > 0`
such that `X^m ≤ K • Y^m` for all `m ≥ 1`, and in particular `AsymptoticLe R X Y`. -/
theorem strassen_fritz_strict_comparison {α : Type u} (R : ResourceOrder α) (X Y : α)
    (hStrict : ∀ f ∈ spectralSet R, f X < f Y) :
    (∃ K : ℕ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → R.le (R.npow X m) (R.nsmul K (R.npow Y m))) ∧
      AsymptoticLe R X Y := by
  obtain ⟨k, hkPos, hkLe⟩ := strict_comparison_integer_multiple R X Y hStrict
  have hBound : ∀ m : ℕ, 1 ≤ m → R.le (R.npow X m) (R.nsmul k (R.npow Y m)) := fun m hm =>
    R.le_trans (R.le_nsmul (R.npow X m) hkPos) (R.nsmul_npow_le_of_nsmul_le hkLe m hm)
  refine ⟨⟨k, hkPos, hBound⟩, fun _ => k, fun _ => hkPos, ?_, hBound⟩
  have hDiv : Filter.Tendsto (fun n : ℕ => Real.log (k : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [natLogRate] using hDiv

/-! ## 7. Donsker–Varadhan & Willems Proof-Term Joins -/

/-- Uniform probability prior `1 / |S|` on a finite set `S`. -/
noncomputable def unifPrior {U : Type*} (S : Finset U) : U → ℝ :=
  fun _ => (1 : ℝ) / (S.card : ℝ)

/-- On any nonempty finite set `S`, `unifPrior S` is an `OperationalSpace.DonskerVaradhan.IsFullSupportPrior`. -/
theorem unifPrior_isFullSupportPrior {U : Type*} (S : Finset U) (hNe : S.Nonempty) :
    OperationalSpace.DonskerVaradhan.IsFullSupportPrior S (unifPrior S) := by
  have hCardPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hNe.card_pos
  refine ⟨fun _ _ => div_pos zero_lt_one hCardPos, ?_⟩
  unfold unifPrior
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hCardPos.ne']

/-- **OpenAI Eq. (2.3) Donsker–Varadhan Identity:**
the risk-sensitive scaled log-sum-exp `(1 / θ) * log (∑ u ∈ S, exp (θ * ℓ u))` equals
`OperationalSpace.DonskerVaradhan.riskSensitiveValue S (unifPrior S) ℓ θ + (1 / θ) * log |S|`. -/
theorem scaled_logSumExp_eq_dv_add_log_card {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (ℓ : U → ℝ) {θ : ℝ} (_hθ : 0 < θ) :
    (1 / θ) * Real.log (∑ u ∈ S, Real.exp (θ * ℓ u)) =
      OperationalSpace.DonskerVaradhan.riskSensitiveValue S (unifPrior S) ℓ θ +
        (1 / θ) * Real.log (S.card : ℝ) := by
  have hCardPos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hNe.card_pos
  have hπ := unifPrior_isFullSupportPrior S hNe
  have hZPos : 0 < OperationalSpace.DonskerVaradhan.partitionFn S (unifPrior S) ℓ θ :=
    OperationalSpace.DonskerVaradhan.partitionFn_pos S (unifPrior S) ℓ θ hπ
  have hSumEq : (∑ u ∈ S, Real.exp (θ * ℓ u)) =
      (S.card : ℝ) * OperationalSpace.DonskerVaradhan.partitionFn S (unifPrior S) ℓ θ := by
    unfold OperationalSpace.DonskerVaradhan.partitionFn unifPrior
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp [hCardPos.ne']
  rw [hSumEq, Real.log_mul hCardPos.ne' hZPos.ne']
  unfold OperationalSpace.DonskerVaradhan.riskSensitiveValue
  ring

/-- **Spectral-Sum Branch Bound (via `OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup`):**
the scaled log-sum-exp over `S` is bounded above by the supremum branch `S.sup' hNe ℓ` plus
the `(1 / θ) * log |S|` multiplicity term. -/
theorem spectral_sum_branch_bound {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (ℓ : U → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (1 / θ) * Real.log (∑ u ∈ S, Real.exp (θ * ℓ u)) ≤
      S.sup' hNe ℓ + (1 / θ) * Real.log (S.card : ℝ) := by
  rw [scaled_logSumExp_eq_dv_add_log_card S hNe ℓ hθ]
  have hBound := OperationalSpace.DonskerVaradhan.riskSensitiveValue_le_sup S hNe (unifPrior S) ℓ
    (unifPrior_isFullSupportPrior S hNe) hθ
  linarith

/-- Finite direct sum `⊕_{u ∈ S} T u` in a `ResourceOrder`, formed via `Finset.fold R.add R.zero`
using `R.add_comm` and `R.add_assoc` (instance-free). -/
def resourceSum {α : Type u} {U : Type*} (R : ResourceOrder α) (S : Finset U) (T : U → α) : α :=
  @Finset.fold U α R.add ⟨R.add_comm⟩ ⟨R.add_assoc⟩ R.zero T S

theorem SpectralPoint.eval_resourceSum {α : Type u} {U : Type*} {R : ResourceOrder α}
    (Φ : SpectralPoint R) (S : Finset U) (T : U → α) :
    Φ.eval (resourceSum R S T) = ∑ u ∈ S, Φ.eval (T u) := by
  letI : Std.Commutative R.add := ⟨R.add_comm⟩
  letI : Std.Associative R.add := ⟨R.add_assoc⟩
  induction S using Finset.cons_induction with
  | empty =>
    simp [resourceSum, Finset.fold_empty, Φ.map_zero]
  | cons a s ha ih =>
    unfold resourceSum at ih ⊢
    rw [Finset.fold_cons ha, Φ.map_add, ih, Finset.sum_cons]

/-- **Resource-Level Eq. (2.3) Direct-Sum Branch Bound (`spectral_directSum_branch_bound`):**
for any `Φ : SpectralPoint R`, nonempty finite branch set `S : Finset U`, branch family `T : U → α`,
and resource `sumT ≤ ⊕_{u ∈ S} T u` with positive spectral evaluations,
`(1 / θ) * log (Φ sumT) ≤ sup'_{u ∈ S} ((1 / θ) * log (Φ (T u))) + (1 / θ) * log |S|`. -/
theorem spectral_directSum_branch_bound {α : Type u} {U : Type*}
    (R : ResourceOrder α) (Φ : SpectralPoint R)
    (S : Finset U) (hNe : S.Nonempty) (T : U → α) (sumT : α)
    (hSub : R.le sumT (resourceSum R S T))
    (hPos : ∀ u ∈ S, 0 < Φ.eval (T u))
    (hSumPos : 0 < Φ.eval sumT)
    {θ : ℝ} (hθ : 0 < θ) :
    (1 / θ) * Real.log (Φ.eval sumT) ≤
      S.sup' hNe (fun u => (1 / θ) * Real.log (Φ.eval (T u))) +
        (1 / θ) * Real.log (S.card : ℝ) := by
  let ℓ : U → ℝ := fun u => (1 / θ) * Real.log (Φ.eval (T u))
  have hExpSum : ∑ u ∈ S, Real.exp (θ * ℓ u) = Φ.eval (resourceSum R S T) := by
    rw [Φ.eval_resourceSum]
    refine Finset.sum_congr rfl fun u hu => ?_
    dsimp only [ℓ]
    have hMul : θ * ((1 / θ) * Real.log (Φ.eval (T u))) = Real.log (Φ.eval (T u)) := by
      field_simp [hθ.ne']
    rw [hMul, Real.exp_log (hPos u hu)]
  have hMono : Φ.eval sumT ≤ ∑ u ∈ S, Real.exp (θ * ℓ u) := by
    rw [hExpSum]
    exact Φ.mono hSub
  have hLogLe : Real.log (Φ.eval sumT) ≤ Real.log (∑ u ∈ S, Real.exp (θ * ℓ u)) :=
    Real.log_le_log hSumPos hMono
  have hInvNonneg : 0 ≤ (1 / θ : ℝ) := (div_pos one_pos hθ).le
  have hScaled : (1 / θ) * Real.log (Φ.eval sumT) ≤
      (1 / θ) * Real.log (∑ u ∈ S, Real.exp (θ * ℓ u)) :=
    mul_le_mul_of_nonneg_left hLogLe hInvNonneg
  exact hScaled.trans (spectral_sum_branch_bound S hNe ℓ hθ)

/-- **Variational `sSup` Join (via `OperationalSpace.DonskerVaradhan.donsker_varadhan_sSup`):**
the scaled log-sum-exp equals the Donsker–Varadhan supremum over the simplex plus `(1 / θ) * log |S|`. -/
theorem scaled_logSumExp_variational_sSup {U : Type*} (S : Finset U) (hNe : S.Nonempty)
    (ℓ : U → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    sSup { r : ℝ | ∃ q : U → ℝ,
      OperationalSpace.DonskerVaradhan.IsSimplexDist S q ∧
      r = OperationalSpace.DonskerVaradhan.dvObjective S (unifPrior S) ℓ θ q } +
      (1 / θ) * Real.log (S.card : ℝ) =
      (1 / θ) * Real.log (∑ u ∈ S, Real.exp (θ * ℓ u)) := by
  rw [OperationalSpace.DonskerVaradhan.donsker_varadhan_sSup S (unifPrior S) ℓ
    (unifPrior_isFullSupportPrior S hNe) hθ]
  exact (scaled_logSumExp_eq_dv_add_log_card S hNe ℓ hθ).symm

/-- **Willems Proof-Term Join (`spectralReductionToWillems`):**
every `Becoming.Kernel.DissipativeOpen.DiscreteDissipative` component over `R.toMulOrderedScale`
(with strictly positive spectral values at `Φ : SpectralPoint R`) lowers to an
`OperationalSpace.Willems.RelDissipative` component with logarithmic storage `log (Φ(storage x))`
and logarithmic supply rate `log (Φ(draw u y)) - log (Φ(supply u y))`. -/
noncomputable def spectralReductionToWillems {α : Type u} {X : Type v} {U : Type w} {Y : Type*}
    (R : ResourceOrder α) (Φ : SpectralPoint R)
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative α R.toMulOrderedScale X U Y)
    (hStorPos : ∀ x, 0 < Φ.eval (D.storage x))
    (hDrawPos : ∀ u y, 0 < Φ.eval (D.inRate u y))
    (hSupPos : ∀ u y, 0 < Φ.eval (D.outRate u y)) :
    OperationalSpace.Willems.RelDissipative X U Y where
  step := D.step
  out := D.out
  storage := fun x => Real.log (Φ.eval (D.storage x))
  supplyRate := fun u y => Real.log (Φ.eval (D.inRate u y)) - Real.log (Φ.eval (D.outRate u y))
  dissipative := fun x u x' hstep => by
    have hD := Φ.mono (D.dissipative x u x' hstep)
    change Φ.eval (R.mul (D.storage x') (D.outRate u (D.out x u))) ≤
      Φ.eval (R.mul (D.storage x) (D.inRate u (D.out x u))) at hD
    rw [Φ.map_mul, Φ.map_mul] at hD
    have hLPos : 0 < Φ.eval (D.storage x') * Φ.eval (D.outRate u (D.out x u)) :=
      mul_pos (hStorPos x') (hSupPos u (D.out x u))
    have hLog := Real.log_le_log hLPos hD
    rw [Real.log_mul (hStorPos x').ne' (hSupPos u (D.out x u)).ne',
        Real.log_mul (hStorPos x).ne' (hDrawPos u (D.out x u)).ne'] at hLog
    linarith

/-- **Kernel Viability Certification from Resource Reduction (`spectralReduction_sublevel_certifies_kernel`):**
under resource neutrality `inRate ≤ outRate` on allowed inputs, every guarded logarithmic storage
sublevel certifies eternal `Becoming.Viability.Kernel` via
`OperationalSpace.Willems.RelDissipative.sublevel_certifies_kernel`. -/
theorem spectralReduction_sublevel_certifies_kernel
    {α : Type u} {X : Type v} {U : Type w} {Y : Type*}
    (R : ResourceOrder α) (Φ : SpectralPoint R)
    (D : Becoming.Kernel.DissipativeOpen.DiscreteDissipative α R.toMulOrderedScale X U Y)
    (hStorPos : ∀ x, 0 < Φ.eval (D.storage x))
    (hDrawPos : ∀ u y, 0 < Φ.eval (D.inRate u y))
    (hSupPos : ∀ u y, 0 < Φ.eval (D.outRate u y))
    {Allowed : X → U → Prop}
    (hNeutral : ∀ x u, Allowed x u → R.le (D.inRate u (D.out x u)) (D.outRate u (D.out x u)))
    (Bound : ℝ) {guard : X → Prop}
    (hGuard : ∀ x, Real.log (Φ.eval (D.storage x)) ≤ Bound → guard x)
    {x : X} (hx : Real.log (Φ.eval (D.storage x)) ≤ Bound) :
    Becoming.Viability.Kernel
      ((spectralReductionToWillems R Φ D hStorPos hDrawPos hSupPos).toProcess Allowed)
      guard x := by
  let W := spectralReductionToWillems R Φ D hStorPos hDrawPos hSupPos
  have hSupply : ∀ x₀ u, Allowed x₀ u → W.supplyRate u (W.out x₀ u) ≤ 0 := by
    intro x₀ u hA
    change Real.log (Φ.eval (D.inRate u (D.out x₀ u))) -
        Real.log (Φ.eval (D.outRate u (D.out x₀ u))) ≤ 0
    have hLe := Φ.mono (hNeutral x₀ u hA)
    have hLog := Real.log_le_log (hDrawPos u (D.out x₀ u)) hLe
    linarith
  exact W.sublevel_certifies_kernel Bound hSupply hGuard hx

/-! ## 8. Concrete Non-Vacuous Model on `Fin n → ℕ` -/

/-- Concrete `ResourceOrder` on `Fin n → ℕ` with pointwise addition, multiplication, and `≤`. -/
def finNatResourceOrder (n : ℕ) : ResourceOrder (Fin n → ℕ) where
  zero := fun _ => 0
  one := fun _ => 1
  add := fun f g i => f i + g i
  mul := fun f g i => f i * g i
  le := fun f g => ∀ i, f i ≤ g i
  add_assoc := fun a b c => funext fun i => Nat.add_assoc (a i) (b i) (c i)
  zero_add := fun a => funext fun i => Nat.zero_add (a i)
  add_zero := fun a => funext fun i => Nat.add_zero (a i)
  add_comm := fun a b => funext fun i => Nat.add_comm (a i) (b i)
  mul_assoc := fun a b c => funext fun i => Nat.mul_assoc (a i) (b i) (c i)
  one_mul := fun a => funext fun i => Nat.one_mul (a i)
  mul_one := fun a => funext fun i => Nat.mul_one (a i)
  mul_comm := fun a b => funext fun i => Nat.mul_comm (a i) (b i)
  zero_mul := fun a => funext fun i => Nat.zero_mul (a i)
  mul_zero := fun a => funext fun i => Nat.mul_zero (a i)
  left_distrib := fun a b c => funext fun i => Nat.left_distrib (a i) (b i) (c i)
  right_distrib := fun a b c => funext fun i => Nat.right_distrib (a i) (b i) (c i)
  le_refl := fun _ _ => Nat.le_refl _
  le_trans := fun h₁ h₂ i => Nat.le_trans (h₁ i) (h₂ i)
  zero_le := fun _ _ => Nat.zero_le _
  add_le_add := fun h₁ h₂ i => Nat.add_le_add (h₁ i) (h₂ i)
  mul_le_mul := fun h₁ h₂ i => Nat.mul_le_mul (h₁ i) (h₂ i)
  mul_diff_le := fun h₁ h₂ i => by
    have ha : ( _ : ℕ ) ≤ _ := h₁ i
    have hd : ( _ : ℕ ) ≤ _ := h₂ i
    zify at ha hd ⊢
    nlinarith
  add_le_cancel := fun h i => Nat.le_of_add_le_add_right (h i)
  archimedean := fun a => by
    refine ⟨∑ i : Fin n, a i, fun i => ?_⟩
    have hRec : ∀ k : ℕ, (Nat.rec (fun _ => (0 : ℕ))
        (fun _ acc j => acc j + 1) k : Fin n → ℕ) i = k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (fun _ => (0 : ℕ)) (fun _ acc j => acc j + 1) k : Fin n → ℕ) i + 1 = k + 1
        exact congrArg (· + 1) ih
    rw [hRec]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Coordinate projection `f ↦ (f i : ℝ)` as a `SpectralPoint` of `finNatResourceOrder n`. -/
def finNatCoordSpectralPoint {n : ℕ} (i : Fin n) :
    SpectralPoint (finNatResourceOrder n) where
  eval := fun f => (f i : ℝ)
  map_zero := by simp [finNatResourceOrder]
  map_one := by simp [finNatResourceOrder]
  map_add := fun a b => by simp [finNatResourceOrder]
  map_mul := fun a b => by simp [finNatResourceOrder]
  mono := fun h => Nat.cast_le.mpr (h i)

/-- For every `n > 0`, `finNatResourceOrder n` is `NonCollapsing`. -/
theorem finNatResourceOrder_nonCollapsing {n : ℕ} (hn : 0 < n) :
    (finNatResourceOrder n).NonCollapsing := by
  intro h
  have h10 := h ⟨0, hn⟩
  change 1 ≤ 0 at h10
  omega

/-- Concrete non-vacuous strict comparison witness on `Fin 2 → ℕ`:
`X = ![1, 2]` and `Y = ![2, 3]` satisfy `f X < f Y` at every spectral point `f ∈ spectralSet`,
witnessing `AsymptoticLe` and `strassen_fritz_strict_comparison`. -/
theorem finNatResourceOrder_strict_witness :
    let R := finNatResourceOrder 2
    let X : Fin 2 → ℕ := ![1, 2]
    let Y : Fin 2 → ℕ := ![2, 3]
    R.NonCollapsing ∧
      (∀ f ∈ spectralSet R, f X < f Y) ∧
      AsymptoticLe R X Y := by
  intro R X Y
  have hNC : R.NonCollapsing := finNatResourceOrder_nonCollapsing (by omega)
  have hStrict : ∀ f ∈ spectralSet R, f X < f Y := by
    intro f hf
    let hPhi := SpectralPoint.ofMem hf
    have h1 : R.le (R.add X R.one) Y := fun i => by fin_cases i <;> decide
    have hLe := hPhi.mono h1
    rw [hPhi.map_add, hPhi.map_one] at hLe
    exact lt_of_lt_of_le (by linarith : f X < f X + 1) hLe
  exact ⟨hNC, hStrict, (strassen_fritz_strict_comparison R X Y hStrict).2⟩

end ResourceSpectrum.AsymptoticSpectrum
