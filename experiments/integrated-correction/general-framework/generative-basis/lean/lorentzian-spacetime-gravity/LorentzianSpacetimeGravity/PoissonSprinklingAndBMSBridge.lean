import LorentzianSpacetimeGravity.LorentzianLengthAndRadar
import LorentzianSpacetimeGravity.NonlinearStrongFieldAndNullCone
import LorentzianSpacetimeGravity.FourDimAndSyntheticTCD
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

/-!
# Poisson Sprinkling Concentration (`B03` Peel) & Infinite-Dim BMS Edge-Mode QRF Bridge (`LorentzianSpacetimeGravity.PoissonSprinklingAndBMSBridge`)

Heavy Mathlib analytic module (`["Classical.choice", "Quot.sound", "propext"]`; zero
`UniversalKernel` or `DiscreteCausalSpacetime` imports):

1. **`B03` Peel — Poisson Sprinkling Concentration -> Uniform Continuum Limit:**
   Derives Borel–Cantelli summable finite-net Poisson void failure decay
   `∑_n M(n) exp(-λ(n)) < ∞` (`poisson_void_union_bound_summable`) and routes
   post-cutoff concentration distortion `η_net(n) + ε_void(n) → 0` directly through
   `LorentzianLengthAndRadar.discrete_sprinkling_converges_to_lorentzian_limit` and
   `limitLorentzianSpace` (`poisson_sprinkling_concentration_converges_to_limit`,
   `limitSpaceFromSprinklingConcentration`), instantiated on a concrete non-vacuous
   1D/product witness (`sprinkling_concrete_witness`) plus a sharp bounded-density
   non-convergence wall (`sprinkling_bounded_density_void_wall`).
2. **Infinite-Dimensional BMS / Supertranslation Edge-Mode QRF Bridge:**
   Formalizes `ℓ¹`-summable infinite-mode asymptotic Bondi supertranslation frames
   `BMSFrame` with non-Abelian Lorentz-boost semidirect group composition
   (`bmsCompose`, `bms_semidirect_nonabelian`), bounded-detector charge pairings
   (`bms_charge_pairing_summable_and_bound`), gravitational-memory Bondi-news holonomy
   shifts (`bms_memory_holonomy_shift`) bridged directly to `bondiMassLossRate`
   (`bms_truncation_matches_finite_bondi_news`), a sharp `FiberSplit` blind spot under
   every finite-`ℓ` multipole cutoff (`bms_finite_cutoff_fiber_split`,
   `bms_finite_cutoff_cannot_certify`, `验 ⊭`), and evaluative independence (`独 ⊭`,
   `bms_bridge_not_entails_normative`).

Scope & Limitations (`Not proved`): derives continuum proper-time convergence from
summable finite-net Poisson concentration bounds rather than proving raw manifold
sprinkling measure concentration on arbitrary curved Lorentzian spacetimes from scratch;
and infinite-dimensional BMS supertranslation frames do not resolve full interacting
4D non-perturbative quantum gravity or entail normative orientation (`独 ⊭`).
-/

namespace LorentzianSpacetimeGravity

open scoped BigOperators Topology
open Filter Real
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall

noncomputable section

/-! ## Section 1: `B03` Peel — Poisson Sprinkling Concentration -> Uniform Limit -/

/-- Poisson void probability `exp(-lam)` for a causal Alexandrov cell of expected count `lam`. -/
def poissonVoidProb (lam : ℝ) : ℝ :=
  Real.exp (-lam)

theorem poisson_void_prob_bounds {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < poissonVoidProb lam ∧ poissonVoidProb lam ≤ 1 := by
  unfold poissonVoidProb
  exact ⟨Real.exp_pos (-lam), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlam)⟩

/-- **Borel–Cantelli Poisson Net Union Bound (`poisson_void_union_bound_summable`):**
Whenever `M n > 0` covering cells each carry expected Poisson count
`lam n ≥ Real.log (M n) + (n : ℝ) * Real.log 2`, the union-bound void failure probability
`M n * poissonVoidProb (lam n)` is bounded by `(1 / 2) ^ n`, summable (`< ∞`), and
converges to `0` as `n → ∞`. -/
theorem poisson_void_union_bound_summable {M lam : ℕ → ℝ}
    (hM : ∀ n, 0 < M n)
    (hLam : ∀ n, Real.log (M n) + (n : ℝ) * Real.log 2 ≤ lam n) :
    (∀ n, 0 ≤ M n * poissonVoidProb (lam n)) ∧
    Summable (fun n => M n * poissonVoidProb (lam n)) ∧
    Tendsto (fun n => M n * poissonVoidProb (lam n)) atTop (𝓝 0) := by
  have hNonneg : ∀ n, 0 ≤ M n * poissonVoidProb (lam n) := fun n =>
    mul_nonneg (hM n).le (Real.exp_pos _).le
  have hLe : ∀ n, M n * poissonVoidProb (lam n) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    unfold poissonVoidProb
    have hExpLe : Real.exp (-lam n) ≤ Real.exp (-(Real.log (M n) + (n : ℝ) * Real.log 2)) :=
      Real.exp_le_exp.mpr (neg_le_neg (hLam n))
    have hSplit :
        Real.exp (-(Real.log (M n) + (n : ℝ) * Real.log 2)) =
          (M n)⁻¹ * (1 / 2 : ℝ) ^ n := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (hM n), Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
    calc M n * Real.exp (-lam n)
        ≤ M n * ((M n)⁻¹ * (1 / 2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (hSplit ▸ hExpLe) (hM n).le
      _ = (M n * (M n)⁻¹) * (1 / 2 : ℝ) ^ n := by ring
      _ = (1 / 2 : ℝ) ^ n := by rw [mul_inv_cancel₀ (hM n).ne', one_mul]
  have hSum : Summable (fun n => M n * poissonVoidProb (lam n)) :=
    Summable.of_nonneg_of_le hNonneg hLe summable_geometric_two
  exact ⟨hNonneg, hSum, hSum.tendsto_atTop_zero⟩

/-- Named `Prop`-valued certificate packaging the continuum limit obtained from
`discrete_sprinkling_converges_to_lorentzian_limit`. -/
structure SprinklingConvergenceCertificate {X : Type*}
    (prec : X → X → Prop) (τ_n : ℕ → X → X → ℝ) (τ_lim : X → X → ℝ) : Prop where
  converges : ∀ x y, Tendsto (fun n => τ_n n x y) atTop (𝓝 (τ_lim x y))
  nonneg : ∀ x y, 0 ≤ τ_lim x y
  selfZero : ∀ x, τ_lim x x = 0
  reverseTriangle : ∀ {x y z}, prec x y → prec y z → τ_lim x y + τ_lim y z ≤ τ_lim x z

/-- **`B03` Peel — Concentration-to-Uniform-Limit Reduction (`poisson_sprinkling_concentration_converges_to_limit`):**
From finite-net quantization distortion `η_net → 0` and statistical Poisson void fluctuation
`ε_void → 0` holding for all `n ≥ N₀` past the Borel–Cantelli failure tail, shifts the sequence
and invokes `LorentzianSpacetimeGravity.discrete_sprinkling_converges_to_lorentzian_limit`
directly (Rule 9: derive below, not beside). -/
theorem poisson_sprinkling_concentration_converges_to_limit {X : Type*}
    (prec : X → X → Prop) (τ_n : ℕ → X → X → ℝ) (τ_lim : X → X → ℝ)
    (η_net ε_void : ℕ → ℝ)
    (hEta : Tendsto η_net atTop (𝓝 0))
    (hEps : Tendsto ε_void atTop (𝓝 0))
    (N₀ : ℕ)
    (hApproxTail : ∀ n, N₀ ≤ n → ∀ x y, |τ_n n x y - τ_lim x y| ≤ η_net n + ε_void n)
    (hNonnegTail : ∀ n, N₀ ≤ n → ∀ x y, 0 ≤ τ_n n x y + (η_net n + ε_void n))
    (hSelfTail : ∀ n, N₀ ≤ n → ∀ x, |τ_n n x x| ≤ η_net n + ε_void n)
    (hTriTail : ∀ n, N₀ ≤ n → ∀ {x y z}, prec x y → prec y z →
      τ_n n x y + τ_n n y z ≤ τ_n n x z + (η_net n + ε_void n)) :
    SprinklingConvergenceCertificate prec τ_n τ_lim := by
  let δ : ℕ → ℝ := fun n => η_net (n + N₀) + ε_void (n + N₀)
  have hDelta : Tendsto δ atTop (𝓝 0) := by
    have hEtaS : Tendsto (fun n => η_net (n + N₀)) atTop (𝓝 0) :=
      hEta.comp (tendsto_add_atTop_nat N₀)
    have hEpsS : Tendsto (fun n => ε_void (n + N₀)) atTop (𝓝 0) :=
      hEps.comp (tendsto_add_atTop_nat N₀)
    simpa only [add_zero] using hEtaS.add hEpsS
  have hConv := discrete_sprinkling_converges_to_lorentzian_limit
    prec (fun n => τ_n (n + N₀)) τ_lim δ hDelta
    (fun n x y => hApproxTail (n + N₀) (Nat.le_add_left N₀ n) x y)
    (fun n x y => hNonnegTail (n + N₀) (Nat.le_add_left N₀ n) x y)
    (fun n x => hSelfTail (n + N₀) (Nat.le_add_left N₀ n) x)
    (fun n {_ _ _} hxy hyz => hTriTail (n + N₀) (Nat.le_add_left N₀ n) hxy hyz)
  exact {
    converges := fun x y => (tendsto_add_atTop_iff_nat N₀).mp (hConv.1 x y)
    nonneg := hConv.2.1
    selfZero := hConv.2.2.1
    reverseTriangle := hConv.2.2.2
  }

/-- Package the post-cutoff Poisson concentration continuum limit directly as a canonical
`LorentzianLengthSpace` via `limitLorentzianSpace`. -/
def limitSpaceFromSprinklingConcentration {X : Type*}
    (prec : X → X → Prop) (hRefl : ∀ x, prec x x)
    (hTrans : ∀ {x y z}, prec x y → prec y z → prec x z)
    (τ_n : ℕ → X → X → ℝ) (τ_lim : X → X → ℝ)
    (η_net ε_void : ℕ → ℝ)
    (hEta : Tendsto η_net atTop (𝓝 0))
    (hEps : Tendsto ε_void atTop (𝓝 0))
    (N₀ : ℕ)
    (hApproxTail : ∀ n, N₀ ≤ n → ∀ x y, |τ_n n x y - τ_lim x y| ≤ η_net n + ε_void n)
    (hNonnegTail : ∀ n, N₀ ≤ n → ∀ x y, 0 ≤ τ_n n x y + (η_net n + ε_void n))
    (hSelfTail : ∀ n, N₀ ≤ n → ∀ x, |τ_n n x x| ≤ η_net n + ε_void n)
    (hTriTail : ∀ n, N₀ ≤ n → ∀ {x y z}, prec x y → prec y z →
      τ_n n x y + τ_n n y z ≤ τ_n n x z + (η_net n + ε_void n)) :
    LorentzianLengthSpace X :=
  limitLorentzianSpace prec hRefl hTrans (fun n => τ_n (n + N₀)) τ_lim
    (fun n => η_net (n + N₀) + ε_void (n + N₀))
    (by
      have h1 := hEta.comp (tendsto_add_atTop_nat N₀)
      have h2 := hEps.comp (tendsto_add_atTop_nat N₀)
      simpa only [add_zero] using h1.add h2)
    (fun n x y => hApproxTail (n + N₀) (Nat.le_add_left N₀ n) x y)
    (fun n x y => hNonnegTail (n + N₀) (Nat.le_add_left N₀ n) x y)
    (fun n x => hSelfTail (n + N₀) (Nat.le_add_left N₀ n) x)
    (fun n {_ _ _} hxy hyz => hTriTail (n + N₀) (Nat.le_add_left N₀ n) hxy hyz)

/-- **Concrete Non-Vacuous Poisson Sprinkling Witness (`sprinkling_concrete_witness`):**
Explicitly realizes both the summable Borel–Cantelli net union bound (`M n = n + 1`,
`lam n = log (n + 1) + n * log 2`) and the `SprinklingConvergenceCertificate` on
`τ_lim a b = max 0 (b - a)` with `η_net n = 1 / (n + 1)`. -/
theorem sprinkling_concrete_witness :
    let M : ℕ → ℝ := fun n => (n : ℝ) + 1
    let lam : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log 2
    let τ_n : ℕ → ℝ → ℝ → ℝ := fun n a b => max 0 (b - a) + 1 / ((n : ℝ) + 1)
    let τ_lim : ℝ → ℝ → ℝ := fun a b => max 0 (b - a)
    Summable (fun n => M n * poissonVoidProb (lam n)) ∧
    SprinklingConvergenceCertificate (fun a b : ℝ => a ≤ b) τ_n τ_lim := by
  intro M lam τ_n τ_lim
  have hVoid := poisson_void_union_bound_summable (M := M) (lam := lam)
    (fun n => by positivity) (fun _ => le_rfl)
  have hEta : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hCert := poisson_sprinkling_concentration_converges_to_limit
    (prec := fun a b : ℝ => a ≤ b) τ_n τ_lim
    (fun n => 1 / ((n : ℝ) + 1)) (fun _ => 0)
    hEta tendsto_const_nhds 0
    (fun n _ x y => by
      dsimp [τ_n, τ_lim]
      have hPos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [add_sub_cancel_left, add_zero, abs_of_nonneg hPos])
    (fun n _ x y => by
      dsimp [τ_n]
      have hMax : (0 : ℝ) ≤ max 0 (y - x) := le_max_left 0 _
      have hInv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    (fun n _ x => by
      dsimp [τ_n]
      have hPos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [sub_self, max_self, zero_add, add_zero, abs_of_nonneg hPos])
    (fun n _ {x y z} hxy hyz => by
      dsimp [τ_n]
      have h1 : 0 ≤ y - x := sub_nonneg.mpr hxy
      have h2 : 0 ≤ z - y := sub_nonneg.mpr hyz
      have h3 : 0 ≤ z - x := sub_nonneg.mpr (hxy.trans hyz)
      rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
      have hInv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  exact ⟨hVoid.2.1, hCert⟩

/-- **Sparse / Bounded-Density Non-Convergence Wall (`sprinkling_bounded_density_void_wall`):**
Whenever cell Poisson intensity stays bounded (`lam n ≤ C`), void probability stays uniformly
bounded below by `exp(-C) > 0` and cannot vanish. -/
theorem sprinkling_bounded_density_void_wall {lam : ℕ → ℝ} {C : ℝ}
    (hBound : ∀ n, lam n ≤ C) :
    (∀ n, Real.exp (-C) ≤ poissonVoidProb (lam n)) ∧
    ¬ Tendsto (fun n => poissonVoidProb (lam n)) atTop (𝓝 0) := by
  have hGe : ∀ n, Real.exp (-C) ≤ poissonVoidProb (lam n) := fun n =>
    Real.exp_le_exp.mpr (neg_le_neg (hBound n))
  refine ⟨hGe, fun hTend => ?_⟩
  have hLe : Real.exp (-C) ≤ 0 := ge_of_tendsto hTend (Eventually.of_forall hGe)
  exact not_le_of_gt (Real.exp_pos (-C)) hLe

/-! ## Section 2: Infinite-Dimensional BMS / Supertranslation Edge-Mode QRF Bridge -/

/-- `ℓ¹`-summability condition on infinite-dimensional asymptotic BMS supertranslation modes. -/
def BMSSummable (f : ℕ → ℝ) : Prop :=
  Summable (fun k : ℕ => |f k|)

/-- `ℓ¹` total supertranslation amplitude norm `∑' k, |f k|`. -/
def bmsL1Norm (f : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, |f k|

/-- Asymptotic Bondi observer frame carrying Lorentz boost rapidity `eta` and infinitely many
spherical-harmonic supertranslation charge modes `alpha : ℕ → ℝ` (`BMSSummable`). -/
structure BMSFrame where
  eta : ℝ
  alpha : ℕ → ℝ
  summable : BMSSummable alpha

/-- Semidirect `Lorentz ⋉ Supertranslation` composition on `BMSFrame` preserving `BMSSummable`. -/
def bmsCompose (F₁ F₂ : BMSFrame) : BMSFrame where
  eta := F₁.eta + F₂.eta
  alpha := fun k => F₁.alpha k + Real.exp (-F₁.eta) * F₂.alpha k
  summable := by
    have hExpPos : 0 < Real.exp (-F₁.eta) := Real.exp_pos (-F₁.eta)
    have hBound : Summable (fun k => |F₁.alpha k| + Real.exp (-F₁.eta) * |F₂.alpha k|) :=
      F₁.summable.add (F₂.summable.mul_left (Real.exp (-F₁.eta)))
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hBound
    calc |F₁.alpha k + Real.exp (-F₁.eta) * F₂.alpha k|
        ≤ |F₁.alpha k| + |Real.exp (-F₁.eta) * F₂.alpha k| := abs_add_le _ _
      _ = |F₁.alpha k| + Real.exp (-F₁.eta) * |F₂.alpha k| := by
        rw [abs_mul, abs_of_pos hExpPos]

/-- **Non-Abelian BMS Boost–Supertranslation Semidirect Holonomy (`bms_semidirect_nonabelian`):**
Constructs explicit `BMSFrame`s witnessing `[boost, supertranslation] ≠ 0` at mode `ℓ = 0`. -/
theorem bms_semidirect_nonabelian :
    ∃ F₁ F₂ : BMSFrame, (bmsCompose F₁ F₂).alpha 0 ≠ (bmsCompose F₂ F₁).alpha 0 := by
  let F₁ : BMSFrame := {
    eta := 1
    alpha := fun _ => 0
    summable := by
      unfold BMSSummable
      simpa only [abs_zero] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  }
  let F₂ : BMSFrame := {
    eta := 0
    alpha := fun k => if k = 0 then 1 else 0
    summable := by
      unfold BMSSummable
      have hEq : (fun k : ℕ => |if k = 0 then (1 : ℝ) else 0|) =
          fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
        funext k
        split_ifs <;> norm_num
      rw [hEq]
      exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  }
  refine ⟨F₁, F₂, ?_⟩
  dsimp [bmsCompose, F₁, F₂]
  norm_num

/-- Infinite-mode BMS supertranslation charge pairing `∑' k, q k * f k`. -/
def bmsChargePairing (q f : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, q k * f k

/-- **Summable Pairing & `ℓ¹` Bound (`bms_charge_pairing_summable_and_bound`):**
Every uniformly bounded angular detector profile `|q k| ≤ Qmax` pairs continuously with every
`BMSSummable` supertranslation field `f`, satisfying `|bmsChargePairing q f| ≤ Qmax * bmsL1Norm f`. -/
theorem bms_charge_pairing_summable_and_bound {q f : ℕ → ℝ} {Qmax : ℝ}
    (hq : ∀ k, |q k| ≤ Qmax) (hf : BMSSummable f) :
    Summable (fun k => q k * f k) ∧ |bmsChargePairing q f| ≤ Qmax * bmsL1Norm f := by
  have hAbsLe : ∀ k, |q k * f k| ≤ Qmax * |f k| := fun k => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hq k) (abs_nonneg (f k))
  have hAbsSum : Summable (fun k => |q k * f k|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hAbsLe (hf.mul_left Qmax)
  have hNormSum : Summable (fun k => ‖q k * f k‖) := by
    simpa only [Real.norm_eq_abs] using hAbsSum
  have hPairSum : Summable (fun k => q k * f k) := Summable.of_norm hNormSum
  have hNormLe : |bmsChargePairing q f| ≤ ∑' k : ℕ, |q k * f k| := by
    unfold bmsChargePairing
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hNormSum
  have hTsumLe : ∑' k : ℕ, |q k * f k| ≤ ∑' k : ℕ, Qmax * |f k| :=
    hAbsSum.tsum_le_tsum hAbsLe (hf.mul_left Qmax)
  have hMulTsum : ∑' k : ℕ, Qmax * |f k| = Qmax * bmsL1Norm f := by
    unfold bmsL1Norm
    exact tsum_mul_left
  exact ⟨hPairSum, hNormLe.trans (hTsumLe.trans_eq hMulTsum)⟩

/-- **Bondi News Memory Holonomy Shift (`bms_memory_holonomy_shift`):**
Under a gravitational-wave memory burst `Δα k = Real.exp η * Δσ k`, the asymptotic charge shift
equals `Real.exp η * bmsChargePairing q Δσ`, and is strictly nonzero for any supported soft
mode `ℓ₀` (`Δσ k = if k = ℓ₀ then c_mem else 0` with `c_mem ≠ 0`, `q ℓ₀ ≠ 0`). -/
theorem bms_memory_holonomy_shift (F : BMSFrame) (η : ℝ) (q : ℕ → ℝ) {Qmax : ℝ}
    (hq : ∀ k, |q k| ≤ Qmax) (Δσ : ℕ → ℝ) (hσ : BMSSummable Δσ) :
    (bmsChargePairing q (fun k => F.alpha k + Real.exp η * Δσ k) - bmsChargePairing q F.alpha =
      Real.exp η * bmsChargePairing q Δσ) ∧
    (∀ (ℓ₀ : ℕ) (c_mem : ℝ), (∀ k, Δσ k = if k = ℓ₀ then c_mem else 0) →
      c_mem ≠ 0 → q ℓ₀ ≠ 0 →
      bmsChargePairing q (fun k => F.alpha k + Real.exp η * Δσ k) ≠ bmsChargePairing q F.alpha) := by
  have hSumF := (bms_charge_pairing_summable_and_bound hq F.summable).1
  have hExpσ : BMSSummable (fun k => Real.exp η * Δσ k) := by
    unfold BMSSummable
    have hEq : (fun k => |Real.exp η * Δσ k|) = fun k => Real.exp η * |Δσ k| := by
      funext k
      rw [abs_mul, abs_of_pos (Real.exp_pos η)]
    rw [hEq]
    exact hσ.mul_left (Real.exp η)
  have hSumExpσ := (bms_charge_pairing_summable_and_bound hq hExpσ).1
  have hShift :
      bmsChargePairing q (fun k => F.alpha k + Real.exp η * Δσ k) - bmsChargePairing q F.alpha =
        Real.exp η * bmsChargePairing q Δσ := by
    unfold bmsChargePairing
    have hDist : (fun k => q k * (F.alpha k + Real.exp η * Δσ k)) =
        fun k => q k * F.alpha k + Real.exp η * (q k * Δσ k) := by
      funext k
      ring
    have hSumScaled : Summable (fun k => Real.exp η * (q k * Δσ k)) := by
      simpa only [mul_left_comm] using hSumExpσ
    rw [hDist, hSumF.tsum_add hSumScaled, tsum_mul_left]
    ring
  refine ⟨hShift, fun ℓ₀ c_mem hMode hc hq0 => ?_⟩
  have hEval : bmsChargePairing q Δσ = q ℓ₀ * c_mem := by
    unfold bmsChargePairing
    have hIte : (fun k => q k * Δσ k) = fun k => if k = ℓ₀ then q ℓ₀ * c_mem else 0 := by
      funext k
      rw [hMode k]
      split_ifs with hk
      · subst hk; rfl
      · simp
    rw [hIte, tsum_ite_eq]
  intro hEq
  rw [hEq, sub_self, hEval] at hShift
  have hProdNe : Real.exp η * (q ℓ₀ * c_mem) ≠ 0 :=
    mul_ne_zero (Real.exp_pos η).ne' (mul_ne_zero hq0 hc)
  exact hProdNe hShift.symm

/-- **Finite-`ℓ` Bondi News Truncation Bridge (`bms_truncation_matches_finite_bondi_news`):**
Connects every finite multipole truncation `Finset.range (L + 1)` of an infinite-mode Bondi
news sequence directly to `NonlinearStrongFieldAndNullCone.bondiMassLossRate`. -/
theorem bms_truncation_matches_finite_bondi_news (L : ℕ) (w news : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) :
    (∑ k ∈ Finset.range (L + 1), w k * (news k) ^ 2) =
      -(4 * Real.pi) * bondiMassLossRate (fun i : Fin (L + 1) => w i.1)
        (fun i : Fin (L + 1) => news i.1) ∧
    bondiMassLossRate (fun i : Fin (L + 1) => w i.1) (fun i : Fin (L + 1) => news i.1) ≤ 0 := by
  have hLoss := bondi_mass_loss_nonincreasing
    (fun i : Fin (L + 1) => w i.1) (fun i : Fin (L + 1) => news i.1) (fun i => hw i.1)
  refine ⟨?_, hLoss.1⟩
  unfold bondiMassLossRate
  rw [← Fin.sum_univ_eq_sum_range (fun k => w k * (news k) ^ 2) (L + 1)]
  have hPi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Finite-`ℓ` multipole cutoff truncating all BMS supertranslation modes above `L`. -/
def bmsTruncate (L : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if k ≤ L then f k else 0

/-- Property of carrying summable, non-vanishing asymptotic BMS soft memory. -/
def HasNonzeroSoftMemory (f : ℕ → ℝ) : Prop :=
  BMSSummable f ∧ bmsL1Norm f ≠ 0

/-- **Finite-`ℓ` Cutoff Blind Spot (`bms_finite_cutoff_fiber_split`):**
For every finite multipole cutoff `L`, zero memory `0` and the pure `ℓ = L + 1` soft mode
share identical `bmsTruncate L` while splitting `HasNonzeroSoftMemory`. -/
theorem bms_finite_cutoff_fiber_split (L : ℕ) :
    FiberSplit (bmsTruncate L) HasNonzeroSoftMemory := by
  let fZero : ℕ → ℝ := fun _ => 0
  let fSoft : ℕ → ℝ := fun k => if k = L + 1 then 1 else 0
  have hTrunc : bmsTruncate L fSoft = bmsTruncate L fZero := by
    funext k
    dsimp [bmsTruncate, fSoft, fZero]
    split_ifs with hle heq
    · subst heq; omega
    · rfl
    · rfl
  have hNoZero : ¬ HasNonzeroSoftMemory fZero := by
    intro ⟨_, hNe⟩
    have hZ : bmsL1Norm fZero = 0 := by
      unfold bmsL1Norm
      simp [fZero]
    exact hNe hZ
  have hSoftSum : BMSSummable fSoft := by
    unfold BMSSummable
    have hEq : (fun k : ℕ => |fSoft k|) = fun k : ℕ => if k = L + 1 then (1 : ℝ) else 0 := by
      funext k
      dsimp [fSoft]
      split_ifs <;> norm_num
    rw [hEq]
    exact (hasSum_ite_eq (L + 1) (1 : ℝ)).summable
  have hSoftNorm : bmsL1Norm fSoft = 1 := by
    unfold bmsL1Norm
    have hEq : (fun k : ℕ => |fSoft k|) = fun k : ℕ => if k = L + 1 then (1 : ℝ) else 0 := by
      funext k
      dsimp [fSoft]
      split_ifs <;> norm_num
    rw [hEq, tsum_ite_eq]
  have hYesSoft : HasNonzeroSoftMemory fSoft := ⟨hSoftSum, hSoftNorm ▸ one_ne_zero⟩
  exact ⟨fSoft, fZero, hTrunc, hYesSoft, hNoZero⟩

/-- **Boundary 1 (`验 ⊭`, `bms_finite_cutoff_cannot_certify`):**
No certificate closed under `bmsTruncate L` can be both sound and complete for
`HasNonzeroSoftMemory`, nor can any decoder read soft memory off truncated multipoles alone. -/
theorem bms_finite_cutoff_cannot_certify (L : ℕ)
    (cert : (ℕ → ℝ) → Prop)
    (hClosed : Closed (fun f g => bmsTruncate L f = bmsTruncate L g) cert) :
    ¬ ((∀ f, HasNonzeroSoftMemory f → cert f) ∧ (∀ f, cert f → HasNonzeroSoftMemory f)) ∧
    ¬ ∃ judge : (ℕ → ℝ) → Prop, ∀ f, HasNonzeroSoftMemory f ↔ judge (bmsTruncate L f) :=
  ⟨fiberSplit_refutes_closed_cert (bms_finite_cutoff_fiber_split L) cert hClosed,
   fiberSplit_refutes_reads_off (bms_finite_cutoff_fiber_split L)⟩

/-- **Boundary 2 (`独 ⊭`, `bms_bridge_not_entails_normative`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, pure Poisson sprinkling and BMS
supertranslation kinematics never entails `Becoming.Unrestricted` or any evaluative target. -/
theorem bms_bridge_not_entails_normative
    {Eval : Type*} (target : Eval → Prop) (v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (_ : BMSFrame) (_ : Eval) => True) ∧
    ¬ ∀ (_ : BMSFrame) (e : Eval), True → target e := by
  let law : BMSFrame → Eval → Prop := fun _ _ => True
  have hInd : ParamIndep law := fun _ _ _ h => h
  let F₀ : BMSFrame := {
    eta := 0
    alpha := fun _ => 0
    summable := by
      unfold BMSSummable
      simpa only [abs_zero] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  }
  exact ⟨hInd, hInd.cannot_entail (d := F₀) (v := v₀) (v₀ := v₀) trivial hFail⟩

end

end LorentzianSpacetimeGravity
