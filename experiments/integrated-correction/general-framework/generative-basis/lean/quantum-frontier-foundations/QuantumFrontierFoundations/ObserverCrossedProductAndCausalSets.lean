import Becoming.Kernel.Modal
import InevitableLaws.HorizonThermodynamicsAndGravity
import Mathlib.Tactic

/-!
# Observer Crossed-Product Generalized Entropy (`Type III → Type II`) & Discrete Causal Sets

Path 2C of `QuantumFrontierFoundations` (Row `CFP8`, 6 December 2026) under **Seeing the Way (`见道`)**.
Connects `InevitableLaws.HorizonThermodynamicsAndGravity`, `CausalFlowPhysics.InternalEntropyProduction`,
`UmegakiDPI`, and `Becoming.Kernel.Modal` across two complementary pillars:

1. **Part A — Observer Crossed-Product Regularization (`Type III → Type II`) & Generalized Entropy:**
   - **Unregularized Type III Trace Obstruction (`NoObserverScalingModel`, `NoObserverTraceDivergence`,
     `no_observer_trace_scaling_obstruction`, `unregularized_modular_integral_diverges`):**
     Without an internal observer clock, modular scaling `scale c` multiplies weights by `exp (-c)`,
     blocking any nontrivial scale-invariant finite trace (`τ (scale c a) = τ a` forces `τ = 0`)
     and causing unregularized modular-time integrals to diverge past every finite bound.
   - **CLPW Observer Crossed-Product Algebra (`modularDressingUnitary`, `ObserverClockAlgebra`,
     `renormalizedTrace`, `observer_crossed_product_admits_renormalized_trace`):**
     Dressing matter observables with modular unitary flow `e^{i p H_mod}` and adjoining an
     internal observer clock with bounded-below energy `H_obs ≥ qMin` restores a finite, positive,
     unitarily invariant renormalized trace `τ_ren` (`Real.exp c * (Tr(ρ A) * exp (-qMin))`),
     uniquely determined up to an explicit additive entropy shift constant `c : ℝ` while leaving
     entropy differences `ΔS_gen` strictly invariant.
   - **Generalized Second Law (`generalizedEntropy`, `gsl_monotone_under_horizon_dpi`):**
     Joins `InevitableLaws.horizon_crossing_positive_entropy_production` (and underlying
     `UmegakiDPI` / `CausalFlowPhysics` entropy production) to prove `S_gen(A, sOut) = A/(4G) + sOut`
     is monotone nondecreasing under horizon-crossing unitary interactions with Clausius area-heat
     balance.
   - **Clock-Shift / Renormalization-Constant Ambiguity Wall (`crossed_product_additive_constant_indep`):**
     Via `Becoming.Kernel.Modal.ParamIndep`, proves that crossed-product transition laws uniquely
     fix entropy differences `ΔS_gen` while leaving the additive zero-point constant `c : ℝ` free
     (never entailing a privileged zero-point normalization `c = c₀`).

2. **Part B — `0`-Axiom-Candidate Discrete Causal Sets (`FiniteCausalSet`):**
   - Pure `Init`-style computable `FiniteCausalSet (n : ℕ)` over `Fin n → Fin n → Bool` (irreflexive,
     transitive, proved asymmetric in `FiniteCausalSet.asymm`), with `isCausalLink`,
     `alexandrovIntervalSize`, `comparablePairCount` (Myrheim–Meyer relation count), and
     `causalLinkCount`.
   - General `0`-axiom bounds `two_mul_comparablePairCount_le` (`2 * C₂ ≤ n * (n - 1)`),
     `causalLinkCount_le_comparablePairCount`, and `isCausalLink_alexandrovIntervalSize_zero`.
   - Concrete `0`-axiom `[]` candidate evaluations on `n = 4` causal sets:
     `chain4_comparablePairs_eq_six` (`C₂ = 6`, ordering fraction `1`),
     `antichain4_comparablePairs_eq_zero` (`C₂ = 0`), and `diamond4_comparablePairs_eq_five`
     (`C₂ = 5 < 6`, separating the 2D branching causal diamond `{bottom, left, right, top}` from
     the 1D chain).
   - Boundary-link vs. bulk scaling bridge `causal_set_boundary_links_scale_below_bulk` joining
     `InevitableLaws.horizon_area_law_scales_below_volume`.

**Explicit Scope, Limitations & Non-Entailments (Rule 2):**
- Full non-perturbative curved-spacetime quantum gravity, dynamical Einstein metric backreaction
  beyond semiclassical / crossed-product models, and 4D interacting constructive Yang–Mills AQFT
  are **NOT proved** here.
- Model–World Boundary (`验`, `Finite ⊭ Eternal`): empirical applicability of GSL and Myrheim–Meyer
  dimension estimators depends on unverified physical premises (horizon Clausius balance, observer
  clock boundedness, continuum Poisson sprinkling), which finite observations cannot eternally certify.
- Is–Ought Boundary (`独`, `Dynamics ⊭ Orientation`): descriptive crossed-product and causal-set
  invariants leave evaluative zero-point conventions and normative orientations underdetermined
  (`crossed_product_additive_constant_indep`).
-/

namespace QuantumFrontierFoundations

open scoped Matrix Topology BigOperators
open Becoming.Kernel.Modal
open QuantumOperatorLayer
open QuantumMultiBody
open UmegakiDPI
open CausalFlowPhysics
open InevitableLaws

/-! ## Part A: Observer Crossed-Product Regularization (`Type III → Type II`) & GSL -/

section CrossedProductRegularization

noncomputable section

set_option genSizeOfSpec false in
/-- Unregularized modular scaling system without an internal observer clock: a scaling symmetry
`scale c` shifts modular weights exponentially by `exp (-c)` around a positive observable `a₀`. -/
structure NoObserverScalingModel where
  α : Type
  scale : ℝ → α → α
  weight : α → ℝ
  a₀ : α
  hw₀ : 0 < weight a₀
  hscale : ∀ c a, weight (scale c a) = Real.exp (-c) * weight a

/-- Summary predicate capturing both Type III unregularized obstructions on `M`:
(1) no nontrivial `scale`-covariant functional can be `scale`-invariant, and
(2) unregularized integration of the positive modular weight exceeds every finite bound. -/
def NoObserverTraceDivergence (M : NoObserverScalingModel) : Prop :=
  (∀ τ : M.α → ℝ, τ M.a₀ = M.weight M.a₀ →
    (∀ c a, τ (M.scale c a) = Real.exp (-c) * τ a) →
    ¬ (∀ c a, τ (M.scale c a) = τ a)) ∧
  (∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ B < R * M.weight M.a₀)

/-- Without an observer clock, any functional agreeing with `M.weight` on `M.a₀` and transforming
covariantly under modular scaling cannot be scale-invariant. -/
theorem no_observer_trace_scaling_obstruction (M : NoObserverScalingModel)
    (τ : M.α → ℝ) (hAgree : τ M.a₀ = M.weight M.a₀)
    (hCov : ∀ c a, τ (M.scale c a) = Real.exp (-c) * τ a) :
    ¬ (∀ c a, τ (M.scale c a) = τ a) := by
  intro hInv
  have h1 : Real.exp (-1 : ℝ) * τ M.a₀ = τ M.a₀ := by
    rw [← hCov 1 M.a₀, hInv 1 M.a₀]
  have hpos : 0 < τ M.a₀ := hAgree ▸ M.hw₀
  have hexp : Real.exp (-1 : ℝ) = 1 := by
    have hmul : Real.exp (-1 : ℝ) * τ M.a₀ = 1 * τ M.a₀ := by simpa [one_mul] using h1
    exact mul_right_cancel₀ hpos.ne' hmul
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Without a bounded-below observer clock cutoff, integrating a positive modular weight over
arbitrarily large modular-time intervals `R > 0` exceeds every finite bound `B : ℝ`. -/
theorem unregularized_modular_integral_diverges (M : NoObserverScalingModel) :
    ∀ B : ℝ, ∃ R : ℝ, 0 < R ∧ B < R * M.weight M.a₀ := by
  intro B
  refine ⟨max 1 ((B + 1) / M.weight M.a₀), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have hle : (B + 1) / M.weight M.a₀ ≤ max 1 ((B + 1) / M.weight M.a₀) := le_max_right _ _
  have hmul : B + 1 ≤ max 1 ((B + 1) / M.weight M.a₀) * M.weight M.a₀ := by
    calc
      B + 1 = ((B + 1) / M.weight M.a₀) * M.weight M.a₀ := by
        field_simp [M.hw₀.ne']
      _ ≤ max 1 ((B + 1) / M.weight M.a₀) * M.weight M.a₀ :=
        mul_le_mul_of_nonneg_right hle M.hw₀.le
  linarith

/-- Both unregularized Type III obstructions hold for every `NoObserverScalingModel`. -/
theorem no_observer_trace_divergence_holds (M : NoObserverScalingModel) :
    NoObserverTraceDivergence M :=
  ⟨fun τ hA hC => no_observer_trace_scaling_obstruction M τ hA hC,
   unregularized_modular_integral_diverges M⟩

/-- Modular time-shift / dressing unitary `U_mod(p) = exp(i p H_mod)` built from the spectral
diagonalization `w` of a Hermitian modular Hamiltonian `H_mod`. -/
def modularDressingUnitary {s : Type*} [Fintype s] [DecidableEq s]
    {H_mod : Matrix s s ℂ} (w : SpectralWitness H_mod) (p : ℝ) : Matrix s s ℂ :=
  w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p * w.eigs k : ℝ) : ℂ))) * w.Uᴴ

theorem modularDressingUnitary_isUnitary {s : Type*} [Fintype s] [DecidableEq s]
    {H_mod : Matrix s s ℂ} (w : SpectralWitness H_mod) (p : ℝ) :
    IsUnitary (modularDressingUnitary w p) := by
  let D : Matrix s s ℂ :=
    Matrix.diagonal fun k => Complex.exp (Complex.I * ((p * w.eigs k : ℝ) : ℂ))
  have hD_left : Dᴴ * D = 1 := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext k
    simp [← Complex.exp_conj, ← Complex.exp_add]
  have hD_right : D * Dᴴ = 1 := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext k
    simp [← Complex.exp_conj, ← Complex.exp_add]
  have hAdj : (w.U * D * w.Uᴴ)ᴴ = w.U * Dᴴ * w.Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  constructor
  · change (w.U * D * w.Uᴴ)ᴴ * (w.U * D * w.Uᴴ) = 1
    rw [hAdj]
    calc
      (w.U * Dᴴ * w.Uᴴ) * (w.U * D * w.Uᴴ)
          = w.U * (Dᴴ * (w.Uᴴ * w.U) * D) * w.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = w.U * (Dᴴ * D) * w.Uᴴ := by rw [w.unitary.1, Matrix.mul_one]
      _ = w.U * w.Uᴴ := by rw [hD_left, Matrix.mul_one]
      _ = 1 := w.unitary.2
  · change (w.U * D * w.Uᴴ) * (w.U * D * w.Uᴴ)ᴴ = 1
    rw [hAdj]
    calc
      (w.U * D * w.Uᴴ) * (w.U * Dᴴ * w.Uᴴ)
          = w.U * (D * (w.Uᴴ * w.U) * Dᴴ) * w.Uᴴ := by simp only [Matrix.mul_assoc]
      _ = w.U * (D * Dᴴ) * w.Uᴴ := by rw [w.unitary.1, Matrix.mul_one]
      _ = w.U * w.Uᴴ := by rw [hD_right, Matrix.mul_one]
      _ = 1 := w.unitary.2

theorem modularDressingUnitary_add {s : Type*} [Fintype s] [DecidableEq s]
    {H_mod : Matrix s s ℂ} (w : SpectralWitness H_mod) (p₁ p₂ : ℝ) :
    modularDressingUnitary w (p₁ + p₂) =
      modularDressingUnitary w p₁ * modularDressingUnitary w p₂ := by
  simp only [modularDressingUnitary]
  calc
    w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * (((p₁ + p₂) * w.eigs k : ℝ) : ℂ))) * w.Uᴴ
        = w.U * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p₁ * w.eigs k : ℝ) : ℂ))) *
            Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p₂ * w.eigs k : ℝ) : ℂ)))) * w.Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          apply congrArg Matrix.diagonal
          funext k
          simp [add_mul, mul_add, Complex.exp_add]
    _ = w.U * (Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p₁ * w.eigs k : ℝ) : ℂ))) *
          (w.Uᴴ * w.U) *
          Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p₂ * w.eigs k : ℝ) : ℂ)))) * w.Uᴴ := by
        rw [w.unitary.1, Matrix.mul_one]
    _ = (w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p₁ * w.eigs k : ℝ) : ℂ))) * w.Uᴴ) *
          (w.U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((p₂ * w.eigs k : ℝ) : ℂ))) * w.Uᴴ) := by
        simp only [Matrix.mul_assoc]

/-- Crossed-product modular dressing `e^{i p H_mod} A e^{-i p H_mod}` of a matter observable `A`. -/
def dressedObservable {s : Type*} [Fintype s] [DecidableEq s]
    {H_mod : Matrix s s ℂ} (w : SpectralWitness H_mod) (p : ℝ) (A : Matrix s s ℂ) : Matrix s s ℂ :=
  modularDressingUnitary w p * A * (modularDressingUnitary w p)ᴴ

set_option genSizeOfSpec false in
/-- Observer-coupled crossed-product algebra `A ⋊_σ ℝ` over a finite-dimensional matter slice `s`:
couples a matter density state `ρMat` and modular Hamiltonian `H_mod` with a bounded-below
observer clock `H_obs ≥ qMin`, finite clock wavepacket contribution `clockTerm`, and additive
renormalization zero-point constant `shiftConst : ℝ`. -/
structure ObserverClockAlgebra (s : Type*) [Fintype s] [DecidableEq s] where
  ρMat : DensityState s
  H_mod : Matrix s s ℂ
  hH_mod : IsHermitian H_mod
  qMin : ℝ
  clockTerm : ℝ
  shiftConst : ℝ

/-- Renormalized Type II trace `τ_ren(c; A, clockInt) = exp c * (Re Tr(ρ A) * clockInt)`.
For the identity observer clock projection onto `H_obs ≥ qMin`, `clockInt = exp (-qMin)`. -/
def renormalizedTrace {s : Type*} [Fintype s] [DecidableEq s]
    (c : ℝ) (ρ : DensityState s) (A : Matrix s s ℂ) (clockInt : ℝ) : ℝ :=
  Real.exp c * ((ρ.mat * A).trace.re * clockInt)

theorem renormalizedTrace_unit_pos {s : Type*} [Fintype s] [DecidableEq s]
    (alg : ObserverClockAlgebra s) :
    renormalizedTrace alg.shiftConst alg.ρMat 1 (Real.exp (-alg.qMin)) =
      Real.exp (alg.shiftConst - alg.qMin) ∧
    0 < renormalizedTrace alg.shiftConst alg.ρMat 1 (Real.exp (-alg.qMin)) := by
  have hEq : renormalizedTrace alg.shiftConst alg.ρMat 1 (Real.exp (-alg.qMin)) =
      Real.exp (alg.shiftConst - alg.qMin) := by
    unfold renormalizedTrace
    rw [Matrix.mul_one, alg.ρMat.trace_re, one_mul, ← Real.exp_add, sub_eq_add_neg]
  exact ⟨hEq, hEq ▸ Real.exp_pos _⟩

theorem renormalizedTrace_shift_compensates {s : Type*} [Fintype s] [DecidableEq s]
    (alg : ObserverClockAlgebra s) (δ : ℝ) :
    renormalizedTrace (alg.shiftConst + δ) alg.ρMat 1 (Real.exp (-(alg.qMin + δ))) =
      renormalizedTrace alg.shiftConst alg.ρMat 1 (Real.exp (-alg.qMin)) := by
  unfold renormalizedTrace
  rw [Matrix.mul_one, alg.ρMat.trace_re, one_mul, one_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem renormalizedTrace_unitary_invariant {s : Type*} [Fintype s] [DecidableEq s]
    (c : ℝ) (ρ : DensityState s) (U A : Matrix s s ℂ) (hU : IsUnitary U) (clockInt : ℝ) :
    renormalizedTrace c ((unitaryKrausChannel U hU.1).applyDensity ρ) (U * A * Uᴴ) clockInt =
      renormalizedTrace c ρ A clockInt := by
  unfold renormalizedTrace
  have hMat : ((unitaryKrausChannel U hU.1).applyDensity ρ).mat = U * ρ.mat * Uᴴ :=
    unitaryKrausChannel_apply_eq U hU.1 ρ.mat
  rw [hMat]
  have htr : ((U * ρ.mat * Uᴴ) * (U * A * Uᴴ)).trace = (ρ.mat * A).trace := by
    calc
      ((U * ρ.mat * Uᴴ) * (U * A * Uᴴ)).trace
          = (U * (ρ.mat * (Uᴴ * U) * A) * Uᴴ).trace := by
            congr 1
            simp only [Matrix.mul_assoc]
      _ = (U * (ρ.mat * A) * Uᴴ).trace := by
            rw [hU.1, Matrix.mul_one]
      _ = (Uᴴ * (U * (ρ.mat * A))).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (ρ.mat * A).trace := by
            rw [← Matrix.mul_assoc, hU.1, Matrix.one_mul]
  rw [htr]

/-- Type II renormalized entropy `S_τ(ρ, clockTerm, c) = S_vN(ρ) + clockTerm + c`. -/
def typeIIRenormalizedEntropy {s : Type*} [Fintype s] [DecidableEq s]
    (c : ℝ) (ρ : DensityState s) (clockTerm : ℝ) : ℝ :=
  vonNeumannEnt ρ + clockTerm + c

theorem typeIIRenormalizedEntropy_shift_add {s : Type*} [Fintype s] [DecidableEq s]
    (c δ : ℝ) (ρ : DensityState s) (clockTerm : ℝ) :
    typeIIRenormalizedEntropy (c + δ) ρ clockTerm =
      typeIIRenormalizedEntropy c ρ clockTerm + δ := by
  unfold typeIIRenormalizedEntropy
  ring

theorem typeIIRenormalizedEntropy_diff_invariant {s₁ s₂ : Type*}
    [Fintype s₁] [DecidableEq s₁] [Fintype s₂] [DecidableEq s₂]
    (c c' : ℝ) (ρ₁ : DensityState s₁) (ρ₂ : DensityState s₂) (clock₁ clock₂ : ℝ) :
    typeIIRenormalizedEntropy c ρ₂ clock₂ - typeIIRenormalizedEntropy c ρ₁ clock₁ =
      typeIIRenormalizedEntropy c' ρ₂ clock₂ - typeIIRenormalizedEntropy c' ρ₁ clock₁ := by
  unfold typeIIRenormalizedEntropy
  ring

/-- **CLPW Regularization Theorem (`observer_crossed_product_admits_renormalized_trace`):**
Adjoining an internal bounded-below observer clock `H_obs ≥ alg.qMin` to the modular-dressed
matter algebra yields:
1. a finite, positive, unitarily invariant renormalized trace `τ_ren` on dressed observables, and
2. a Type II renormalized entropy `typeIIRenormalizedEntropy` shifted by `c` whose differences are
   invariant across all `c' : ℝ`. -/
theorem observer_crossed_product_admits_renormalized_trace {s : Type*} [Fintype s] [DecidableEq s]
    (alg : ObserverClockAlgebra s) (p : ℝ) (A : Matrix s s ℂ) (c' : ℝ) :
    let w := SpectralWitness.ofHermitian alg.hH_mod
    let U := modularDressingUnitary w p
    let hU := modularDressingUnitary_isUnitary w p
    0 < renormalizedTrace alg.shiftConst alg.ρMat 1 (Real.exp (-alg.qMin)) ∧
    renormalizedTrace alg.shiftConst ((unitaryKrausChannel U hU.1).applyDensity alg.ρMat)
      (dressedObservable w p A) (Real.exp (-alg.qMin)) =
      renormalizedTrace alg.shiftConst alg.ρMat A (Real.exp (-alg.qMin)) ∧
    typeIIRenormalizedEntropy c' alg.ρMat alg.clockTerm -
      typeIIRenormalizedEntropy alg.shiftConst alg.ρMat alg.clockTerm =
      c' - alg.shiftConst := by
  dsimp only
  refine ⟨(renormalizedTrace_unit_pos alg).2, ?_, ?_⟩
  · exact renormalizedTrace_unitary_invariant alg.shiftConst alg.ρMat
      (modularDressingUnitary (SpectralWitness.ofHermitian alg.hH_mod) p) A
      (modularDressingUnitary_isUnitary (SpectralWitness.ofHermitian alg.hH_mod) p)
      (Real.exp (-alg.qMin))
  · unfold typeIIRenormalizedEntropy
    ring

/-- Semiclassical generalized entropy `S_gen = Area / (4 G) + S_out`. -/
def generalizedEntropy (area G sOut : ℝ) : ℝ :=
  area / (4 * G) + sOut

/-- **Generalized Second Law under Horizon DPI (`gsl_monotone_under_horizon_dpi`):**
Joining `InevitableLaws.horizon_crossing_positive_entropy_production`, whenever the outside
system `ρ` and initially uncorrelated interior bath `ω` evolve unitarily across the horizon
with `SupportLe bath ω` and the Clausius horizon-area growth covers the bath entropy flow
`bathEntropyFlow bath ω ≤ area' / (4 * G) - area / (4 * G)`, generalized entropy is
monotone nondecreasing: `S_gen(area, G, S(ρ)) ≤ S_gen(area', G, S(ρ'_out))`. -/
theorem gsl_monotone_under_horizon_dpi {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat)
    (area area' G : ℝ)
    (hClausius : bathEntropyFlow (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))) ω ≤
      area' / (4 * G) - area / (4 * G)) :
    let out := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let ρ'Out := partialTraceB_density out
    generalizedEntropy area G (vonNeumannEnt ρ) ≤
      generalizedEntropy area' G (vonNeumannEnt ρ'Out) := by
  dsimp only
  have hProd := (horizon_crossing_positive_entropy_production U hU ρ ω hE).2
  unfold localEntropyProduction at hProd
  unfold generalizedEntropy
  linarith

/-- Exact Clausius horizon balance yields `S_gen(area', G, S(ρ'_out)) - S_gen(area, G, S(ρ)) =
I(S':E') + D(ρ'_E ‖ ω) ≥ 0`. -/
theorem gsl_clausius_exact_production {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat)
    (area area' G : ℝ)
    (hClausius : area' / (4 * G) - area / (4 * G) =
      bathEntropyFlow (partialTraceA_density
        ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))) ω) :
    let out := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let ρ'Out := partialTraceB_density out
    let bath := partialTraceA_density out
    generalizedEntropy area' G (vonNeumannEnt ρ'Out) -
      generalizedEntropy area G (vonNeumannEnt ρ) =
      quantumMutualInfo out + umegakiRelEnt bath ω := by
  dsimp only
  have hEq := (horizon_crossing_positive_entropy_production U hU ρ ω hE).1
  unfold localEntropyProduction at hEq
  unfold generalizedEntropy
  linarith

set_option genSizeOfSpec false in
/-- Transition data for two crossed-product semiclassical horizon states with observed generalized
entropy jump `ΔS_gen_obs ≥ 0`. -/
structure CrossedProductStateData where
  area₁ : ℝ
  area₂ : ℝ
  G : ℝ
  hG : 0 < G
  s₁ : ℝ
  s₂ : ℝ
  clock₁ : ℝ
  clock₂ : ℝ
  ΔS_gen_obs : ℝ
  hBalance : generalizedEntropy area₂ G (s₂ + clock₂) -
    generalizedEntropy area₁ G (s₁ + clock₁) = ΔS_gen_obs
  hGsl : 0 ≤ ΔS_gen_obs

/-- Type II renormalized generalized entropy with additive renormalization constant `c : ℝ`. -/
def typeIIRenormGenEntropy (area G sOut clockTerm c : ℝ) : ℝ :=
  generalizedEntropy area G (sOut + clockTerm) + c

/-- Crossed-product transition law parameterized by dynamics `d` and additive trace-shift
renormalization constant `c : ℝ`. -/
def CrossedProductDynamicsLaw (d : CrossedProductStateData) (c : ℝ) : Prop :=
  0 < Real.exp c ∧
  typeIIRenormGenEntropy d.area₂ d.G d.s₂ d.clock₂ c -
    typeIIRenormGenEntropy d.area₁ d.G d.s₁ d.clock₁ c = d.ΔS_gen_obs ∧
  0 ≤ d.ΔS_gen_obs

theorem crossed_product_law_holds (d : CrossedProductStateData) (c : ℝ) :
    CrossedProductDynamicsLaw d c := by
  refine ⟨Real.exp_pos c, ?_, d.hGsl⟩
  unfold typeIIRenormGenEntropy
  have hc : (generalizedEntropy d.area₂ d.G (d.s₂ + d.clock₂) + c) -
      (generalizedEntropy d.area₁ d.G (d.s₁ + d.clock₁) + c) =
      generalizedEntropy d.area₂ d.G (d.s₂ + d.clock₂) -
      generalizedEntropy d.area₁ d.G (d.s₁ + d.clock₁) := by ring
  rw [hc, d.hBalance]

/-- The crossed-product dynamics law is invariant under changing the additive renormalization
constant `c : ℝ` (`Becoming.Kernel.Modal.ParamIndep`). -/
theorem crossed_product_law_paramIndep :
    ParamIndep CrossedProductDynamicsLaw := by
  intro d c c' h
  refine ⟨Real.exp_pos c', ?_, h.2.2⟩
  unfold typeIIRenormGenEntropy
  have hc : (generalizedEntropy d.area₂ d.G (d.s₂ + d.clock₂) + c') -
      (generalizedEntropy d.area₁ d.G (d.s₁ + d.clock₁) + c') =
      (generalizedEntropy d.area₂ d.G (d.s₂ + d.clock₂) + c) -
      (generalizedEntropy d.area₁ d.G (d.s₁ + d.clock₁) + c) := by ring
  rw [hc]
  exact h.2.1

def canonicalCrossedProductData : CrossedProductStateData where
  area₁ := 0
  area₂ := 4
  G := 1
  hG := one_pos
  s₁ := 0
  s₂ := 0
  clock₁ := 0
  clock₂ := 0
  ΔS_gen_obs := 1
  hBalance := by unfold generalizedEntropy; norm_num
  hGsl := by norm_num

/-- **Clock-Shift / Renormalization-Constant Ambiguity Wall (`crossed_product_additive_constant_indep`):**
1. For any admissible `d` and shifts `c, c'`, the entropy difference `ΔS_gen` is uniquely pinned to
   `d.ΔS_gen_obs`;
2. By `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `CrossedProductDynamicsLaw` NEVER entails
   any privileged additive zero-point constant `c = c₀` (nor any property falsified at a rival shift). -/
theorem crossed_product_additive_constant_indep (c₀ : ℝ) :
    (∀ d c c', CrossedProductDynamicsLaw d c →
      typeIIRenormGenEntropy d.area₂ d.G d.s₂ d.clock₂ c' -
        typeIIRenormGenEntropy d.area₁ d.G d.s₁ d.clock₁ c' = d.ΔS_gen_obs) ∧
    (¬ ∀ d c, CrossedProductDynamicsLaw d c → c = c₀) := by
  constructor
  · intro d _ c' _
    exact (crossed_product_law_holds d c').2.1
  · apply ParamIndep.cannot_entail
      (law := CrossedProductDynamicsLaw) (Target := fun c : ℝ => c = c₀)
      (d := canonicalCrossedProductData) (v := c₀) (v₀ := c₀ + 1)
    · exact crossed_product_law_paramIndep
    · exact crossed_product_law_holds canonicalCrossedProductData c₀
    · intro hEq
      linarith

end

end CrossedProductRegularization

/-! ## Part B: `0`-Axiom-Candidate Discrete Causal Sets (`FiniteCausalSet`) -/

section DiscreteCausalSets

/-- Convert a `Bool` predicate value to `0` or `1` without `Classical` or `propext`. -/
def boolToNat : Bool → ℕ
  | true => 1
  | false => 0

theorem boolToNat_le_one : ∀ b : Bool, boolToNat b ≤ 1
  | true => Nat.le_refl 1
  | false => Nat.zero_le 1

theorem boolToNat_mono : ∀ a b : Bool, (a = true → b = true) → boolToNat a ≤ boolToNat b
  | false, _, _ => Nat.zero_le _
  | true, true, _ => Nat.le_refl 1
  | true, false, h => Bool.noConfusion (h rfl)

/-- Bounded recursion counting elements `i < m` (`m ≤ n`) where `p i = true`. -/
def countFinAux {n : ℕ} : (m : ℕ) → m ≤ n → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | m + 1, hm, p =>
    countFinAux m (Nat.le_trans (Nat.le_succ m) hm) p + boolToNat (p ⟨m, hm⟩)

/-- Count of all indices `i : Fin n` satisfying `p i = true` (`0` axioms, `rfl`-computable). -/
def countFin {n : ℕ} (p : Fin n → Bool) : ℕ :=
  countFinAux n (Nat.le_refl n) p

theorem countFinAux_le {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (p : Fin n → Bool), countFinAux m hm p ≤ m
  | 0, _, _ => Nat.le_refl 0
  | m + 1, hm, p =>
    Nat.add_le_add (countFinAux_le m (Nat.le_trans (Nat.le_succ m) hm) p) (boolToNat_le_one _)

theorem countFinAux_mono {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (p q : Fin n → Bool),
      (∀ i : Fin n, p i = true → q i = true) →
      countFinAux m hm p ≤ countFinAux m hm q
  | 0, _, _, _, _ => Nat.le_refl 0
  | m + 1, hm, p, q, hImp =>
    Nat.add_le_add
      (countFinAux_mono m (Nat.le_trans (Nat.le_succ m) hm) p q hImp)
      (boolToNat_mono (p ⟨m, hm⟩) (q ⟨m, hm⟩) (hImp ⟨m, hm⟩))

/-- Bounded recursion checking whether any `i < m` (`m ≤ n`) satisfies `p i = true`. -/
def existsFinAux {n : ℕ} : (m : ℕ) → m ≤ n → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | m + 1, hm, p => existsFinAux m (Nat.le_trans (Nat.le_succ m) hm) p || p ⟨m, hm⟩

/-- Boolean existential over `Fin n` (`0` axioms, `rfl`-computable). -/
def existsFin {n : ℕ} (p : Fin n → Bool) : Bool :=
  existsFinAux n (Nat.le_refl n) p

theorem countFinAux_eq_zero_of_existsFinAux_false {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (p : Fin n → Bool),
      existsFinAux m hm p = false → countFinAux m hm p = 0
  | 0, _, _, _ => rfl
  | m + 1, hm, p, h =>
    match he : existsFinAux m (Nat.le_trans (Nat.le_succ m) hm) p, hp : p ⟨m, hm⟩ with
    | false, false => by
      change countFinAux m (Nat.le_trans (Nat.le_succ m) hm) p + boolToNat (p ⟨m, hm⟩) = 0
      rw [countFinAux_eq_zero_of_existsFinAux_false m _ p he, hp]
      rfl
    | true, _ => by
      change (existsFinAux m (Nat.le_trans (Nat.le_succ m) hm) p || p ⟨m, hm⟩) = false at h
      rw [he] at h
      exact Bool.noConfusion h
    | false, true => by
      change (existsFinAux m (Nat.le_trans (Nat.le_succ m) hm) p || p ⟨m, hm⟩) = false at h
      rw [he, hp] at h
      exact Bool.noConfusion h

set_option genSizeOfSpec false in
/-- A finite causal set on `n` elements: an irreflexive, transitive Boolean precedence relation
`rel i j` representing `i ≺ j` (`0`-axiom `Init`-compatible structure). -/
structure FiniteCausalSet (n : ℕ) where
  rel : Fin n → Fin n → Bool
  irrefl : ∀ i : Fin n, rel i i = false
  trans : ∀ i j k : Fin n, rel i j = true → rel j k = true → rel i k = true

/-- Irreflexivity + transitivity imply strict asymmetry (`0` axioms). -/
theorem FiniteCausalSet.asymm {n : ℕ} (C : FiniteCausalSet n) {i j : Fin n}
    (hij : C.rel i j = true) (hji : C.rel j i = true) : False :=
  Bool.noConfusion ((C.trans i j i hij hji).symm.trans (C.irrefl i))

/-- Nearest-neighbor causal link predicate: `i ≺ j` with no strictly intermediate event `k`. -/
def isCausalLink {n : ℕ} (C : FiniteCausalSet n) (i j : Fin n) : Bool :=
  C.rel i j && !(existsFin fun k => C.rel i k && C.rel k j)

/-- Cardinality of the open Alexandrov causal interval `I(x, y) = {z | x ≺ z ∧ z ≺ y}`. -/
def alexandrovIntervalSize {n : ℕ} (C : FiniteCausalSet n) (x y : Fin n) : ℕ :=
  countFin fun z => C.rel x z && C.rel z y

/-- Count of unordered pairs `{i, j}` with `i.val < j.val < m` satisfying `f i j || f j i = true`. -/
def upperPairSumAux {n : ℕ} (f : Fin n → Fin n → Bool) : (m : ℕ) → m ≤ n → ℕ
  | 0, _ => 0
  | m + 1, hm =>
    let j : Fin n := ⟨m, hm⟩
    upperPairSumAux f m (Nat.le_trans (Nat.le_succ m) hm) +
      countFinAux m (Nat.le_trans (Nat.le_succ m) hm) (fun i => f i j || f j i)

/-- Count of unordered pairs `{i, j}` (`i.val < j.val`) where `f i j || f j i = true`. -/
def upperPairCount {n : ℕ} (f : Fin n → Fin n → Bool) : ℕ :=
  upperPairSumAux f n (Nat.le_refl n)

/-- Discrete Myrheim–Meyer comparable pair count `C₂`: number of causally related unordered pairs. -/
def comparablePairCount {n : ℕ} (C : FiniteCausalSet n) : ℕ :=
  upperPairCount C.rel

/-- Number of nearest-neighbor Hasse causal links in `C`. -/
def causalLinkCount {n : ℕ} (C : FiniteCausalSet n) : ℕ :=
  upperPairCount (isCausalLink C)

theorem upperPairSumAux_mono {n : ℕ} (f g : Fin n → Fin n → Bool)
    (hImp : ∀ i j : Fin n, f i j = true → g i j = true) :
    ∀ (m : ℕ) (hm : m ≤ n), upperPairSumAux f m hm ≤ upperPairSumAux g m hm
  | 0, _ => Nat.le_refl 0
  | m + 1, hm =>
    let j : Fin n := ⟨m, hm⟩
    let hk : m ≤ n := Nat.le_trans (Nat.le_succ m) hm
    have hPair : ∀ i : Fin n, (f i j || f j i) = true → (g i j || g j i) = true := by
      intro i hij
      cases h1 : f i j
      · cases h2 : f j i
        · rw [h1, h2] at hij; exact Bool.noConfusion hij
        · rw [hImp j i h2]; cases g i j <;> rfl
      · rw [hImp i j h1]; rfl
    Nat.add_le_add
      (upperPairSumAux_mono f g hImp m hk)
      (countFinAux_mono m hk (fun i => f i j || f j i) (fun i => g i j || g j i) hPair)

/-- Every causal link is a comparable pair (`causalLinkCount C ≤ comparablePairCount C`, `0` axioms). -/
theorem causalLinkCount_le_comparablePairCount {n : ℕ} (C : FiniteCausalSet n) :
    causalLinkCount C ≤ comparablePairCount C := by
  refine upperPairSumAux_mono (isCausalLink C) C.rel (fun i j h => ?_) n (Nat.le_refl n)
  cases hr : C.rel i j
  · change (C.rel i j && !(existsFin fun k => C.rel i k && C.rel k j)) = true at h
    rw [hr] at h
    exact Bool.noConfusion h
  · rfl

theorem mul_pred_add_two_mul : ∀ k : ℕ, k * (k - 1) + 2 * k = (k + 1) * k
  | 0 => rfl
  | r + 1 => by
    change (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1)
    rw [Nat.mul_comm 2 (r + 1), ← Nat.mul_add (r + 1) r 2, Nat.mul_comm (r + 1) (r + 2)]

theorem two_mul_upperPairSumAux_le {n : ℕ} (f : Fin n → Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n), 2 * upperPairSumAux f m hm ≤ m * (m - 1)
  | 0, _ => Nat.le_refl 0
  | k + 1, hm =>
    let j : Fin n := ⟨k, hm⟩
    let hk : k ≤ n := Nat.le_trans (Nat.le_succ k) hm
    have ih := two_mul_upperPairSumAux_le f k hk
    have hcur : countFinAux k hk (fun i => f i j || f j i) ≤ k := countFinAux_le k hk _
    have hstep : 2 * (upperPairSumAux f k hk + countFinAux k hk (fun i => f i j || f j i)) ≤
        k * (k - 1) + 2 * k := by
      rw [Nat.mul_add]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left 2 hcur)
    Nat.le_trans hstep (Nat.le_of_eq (mul_pred_add_two_mul k))

/-- **Myrheim–Meyer Ordering Fraction Upper Bound (`two_mul_comparablePairCount_le`, `0` axioms):**
For every finite causal set on `n` elements, `2 * C₂ ≤ n * (n - 1)`, i.e. `C₂ / C(n, 2) ≤ 1`. -/
theorem two_mul_comparablePairCount_le {n : ℕ} (C : FiniteCausalSet n) :
    2 * comparablePairCount C ≤ n * (n - 1) :=
  two_mul_upperPairSumAux_le C.rel n (Nat.le_refl n)

/-- Nearest-neighbor link count also obeys `2 * causalLinkCount C ≤ n * (n - 1)` (`0` axioms). -/
theorem two_mul_causalLinkCount_le {n : ℕ} (C : FiniteCausalSet n) :
    2 * causalLinkCount C ≤ n * (n - 1) :=
  Nat.le_trans (Nat.mul_le_mul_left 2 (causalLinkCount_le_comparablePairCount C))
    (two_mul_comparablePairCount_le C)

/-- Every causal link `(i, j)` has empty open Alexandrov causal interval `I(i, j)` (`0` axioms). -/
theorem isCausalLink_alexandrovIntervalSize_zero {n : ℕ} (C : FiniteCausalSet n)
    {i j : Fin n} (hLink : isCausalLink C i j = true) :
    alexandrovIntervalSize C i j = 0 := by
  change (C.rel i j && !(existsFin fun k => C.rel i k && C.rel k j)) = true at hLink
  cases hr : C.rel i j
  · rw [hr] at hLink
    exact Bool.noConfusion hLink
  · cases hex : existsFin fun k => C.rel i k && C.rel k j
    · exact countFinAux_eq_zero_of_existsFinAux_false n (Nat.le_refl n)
        (fun k => C.rel i k && C.rel k j) hex
    · rw [hr, hex] at hLink
      exact Bool.noConfusion hLink

/-- Pure `Bool` strict-less-than relation on `ℕ` (`0` axioms). -/
def natLtBool : ℕ → ℕ → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtBool a b

theorem natLtBool_irrefl : ∀ a : ℕ, natLtBool a a = false
  | 0 => rfl
  | a + 1 => natLtBool_irrefl a

theorem natLtBool_trans :
    ∀ a b c : ℕ, natLtBool a b = true → natLtBool b c = true → natLtBool a c = true
  | 0, 0, _, hab, _ => Bool.noConfusion hab
  | _ + 1, 0, _, hab, _ => Bool.noConfusion hab
  | _, _ + 1, 0, _, hbc => Bool.noConfusion hbc
  | 0, _ + 1, _ + 1, _, _ => rfl
  | a + 1, b + 1, c + 1, hab, hbc => natLtBool_trans a b c hab hbc

/-- Canonical `n`-element `1D` total-order causal chain (`0` axioms). -/
def chainCausalSet (n : ℕ) : FiniteCausalSet n where
  rel i j := natLtBool i.val j.val
  irrefl i := natLtBool_irrefl i.val
  trans i j k hij hjk := natLtBool_trans i.val j.val k.val hij hjk

/-- Canonical `n`-element purely spatial antichain with zero causal relations (`0` axioms). -/
def antichainCausalSet (n : ℕ) : FiniteCausalSet n where
  rel _ _ := false
  irrefl _ := rfl
  trans _ _ _ h _ := Bool.noConfusion h

/-- Precedence table on `ℕ` for the 4-element `2D` causal diamond `{0=bottom, 1=left, 2=right, 3=top}`. -/
def diamond4RelNat : ℕ → ℕ → Bool
  | 0, 1 => true
  | 0, 2 => true
  | 0, 3 => true
  | 1, 3 => true
  | 2, 3 => true
  | _, _ => false

/-- Precedence relation on `Fin 4` for the `2D` causal diamond. -/
def diamond4Rel (i j : Fin 4) : Bool :=
  diamond4RelNat i.val j.val

theorem diamond4RelNat_irrefl : ∀ a : ℕ, diamond4RelNat a a = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem diamond4RelNat_cases {a b : ℕ} (h : diamond4RelNat a b = true) :
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ ((a = 1 ∨ a = 2) ∧ b = 3) := by
  match a with
  | 0 =>
    match b with
    | 1 => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | 2 => exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
    | 3 => exact Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩
    | 0 => exact Bool.noConfusion h
    | _ + 4 => exact Bool.noConfusion h
  | 1 =>
    match b with
    | 3 => exact Or.inr ⟨Or.inl rfl, rfl⟩
    | 0 => exact Bool.noConfusion h
    | 1 => exact Bool.noConfusion h
    | 2 => exact Bool.noConfusion h
    | _ + 4 => exact Bool.noConfusion h
  | 2 =>
    match b with
    | 3 => exact Or.inr ⟨Or.inr rfl, rfl⟩
    | 0 => exact Bool.noConfusion h
    | 1 => exact Bool.noConfusion h
    | 2 => exact Bool.noConfusion h
    | _ + 4 => exact Bool.noConfusion h
  | 3 => exact Bool.noConfusion h
  | _ + 4 => exact Bool.noConfusion h

theorem diamond4RelNat_trans {a b c : ℕ}
    (hab : diamond4RelNat a b = true) (hbc : diamond4RelNat b c = true) :
    diamond4RelNat a c = true := by
  match diamond4RelNat_cases hab, diamond4RelNat_cases hbc with
  | .inl ⟨ha, _⟩, .inr ⟨_, hc⟩ =>
    rw [ha, hc]
    rfl
  | .inl ⟨_, .inl hb⟩, .inl ⟨hb0, _⟩ =>
    exact Nat.noConfusion (hb.symm.trans hb0)
  | .inl ⟨_, .inr (.inl hb)⟩, .inl ⟨hb0, _⟩ =>
    exact Nat.noConfusion (hb.symm.trans hb0)
  | .inl ⟨_, .inr (.inr hb)⟩, .inl ⟨hb0, _⟩ =>
    exact Nat.noConfusion (hb.symm.trans hb0)
  | .inr ⟨_, hb⟩, .inl ⟨hb0, _⟩ =>
    exact Nat.noConfusion (hb.symm.trans hb0)
  | .inr ⟨_, hb⟩, .inr ⟨.inl hb1, _⟩ =>
    exact Nat.noConfusion (hb.symm.trans hb1) (fun h => Nat.noConfusion h)
  | .inr ⟨_, hb⟩, .inr ⟨.inr hb2, _⟩ =>
    exact Nat.noConfusion (hb.symm.trans hb2) (fun h1 => Nat.noConfusion h1 (fun h2 => Nat.noConfusion h2))

/-- Exact 4-element `2D` branching causal diamond `{0=bottom, 1=left, 2=right, 3=top}` (`0` axioms). -/
def diamond4 : FiniteCausalSet 4 where
  rel := diamond4Rel
  irrefl i := diamond4RelNat_irrefl i.val
  trans _ _ _ hij hjk := diamond4RelNat_trans hij hjk

/-- Concrete `0`-axiom evaluation (`[]` candidate): 4-element `1D` total-order chain has `C₂ = 6`
comparable pairs (`2 * C₂ = 12 = 4 * 3`, ordering fraction `1`). -/
theorem chain4_comparablePairs_eq_six :
    comparablePairCount (chainCausalSet 4) = 6 ∧
    2 * comparablePairCount (chainCausalSet 4) = 4 * (4 - 1) :=
  ⟨rfl, rfl⟩

/-- Concrete `0`-axiom evaluation (`[]` candidate): 4-element `1D` chain has `3` nearest-neighbor links. -/
theorem chain4_causalLinks_eq_three :
    causalLinkCount (chainCausalSet 4) = 3 :=
  rfl

/-- Concrete `0`-axiom evaluation (`[]` candidate): 4-element spatial antichain has `0` comparable
pairs and `0` causal links. -/
theorem antichain4_comparablePairs_eq_zero :
    comparablePairCount (antichainCausalSet 4) = 0 ∧
    causalLinkCount (antichainCausalSet 4) = 0 :=
  ⟨rfl, rfl⟩

/-- Concrete `0`-axiom evaluation (`[]` candidate): 4-element `2D` causal diamond has `C₂ = 5 < 6`
comparable pairs, separating the `2D` branching causal diamond from the `1D` chain. -/
theorem diamond4_comparablePairs_eq_five :
    comparablePairCount diamond4 = 5 ∧
    comparablePairCount diamond4 < comparablePairCount (chainCausalSet 4) :=
  ⟨rfl, Nat.lt_succ_self 5⟩

/-- Concrete `0`-axiom evaluation (`[]` candidate): `diamond4` has `4` Hasse links (since `0 ≺ 3` is
mediated by `1` and `2`). -/
theorem diamond4_causalLinks_eq_four :
    causalLinkCount diamond4 = 4 :=
  rfl

/-- Concrete `0`-axiom evaluation (`[]` candidate): open Alexandrov interval `I(bottom, top)` in
`diamond4` has cardinality `2` (`{left, right}`). -/
theorem diamond4_alexandrovInterval_eq_two :
    alexandrovIntervalSize diamond4 ⟨0, Nat.zero_lt_succ 3⟩ ⟨3, Nat.lt_succ_self 3⟩ = 2 :=
  rfl

/-- Boundary Bell-pair entanglement entropy across a discretized `L`-cube causal cut with
`cubeBoundaryArea L = 6 * L ^ 2` exposed boundary links. -/
noncomputable def causalSetBoundaryEntropy (L : ℕ) : ℝ :=
  boundaryBellEntropy (cubeBoundaryArea L)

/-- **Causal Boundary Links vs. Bulk Volume Scaling (`causal_set_boundary_links_scale_below_bulk`):**
Joins `InevitableLaws.horizon_area_law_scales_below_volume`: for `L ≥ 7`, the boundary-link count
`cubeBoundaryArea L` is strictly below bulk spacetime element count `cubeVolume L = L ^ 3`, and the
boundary entropy per bulk element `causalSetBoundaryEntropy L / (L^3 * log 2)` tends to `0`. -/
theorem causal_set_boundary_links_scale_below_bulk :
    (∀ L : ℕ, 7 ≤ L → cubeBoundaryArea L < cubeVolume L) ∧
    Filter.Tendsto (fun L : ℕ => causalSetBoundaryEntropy L /
      ((cubeVolume L : ℝ) * Real.log 2)) Filter.atTop (𝓝 0) := by
  simpa only [causalSetBoundaryEntropy] using horizon_area_law_scales_below_volume

end DiscreteCausalSets

end QuantumFrontierFoundations
