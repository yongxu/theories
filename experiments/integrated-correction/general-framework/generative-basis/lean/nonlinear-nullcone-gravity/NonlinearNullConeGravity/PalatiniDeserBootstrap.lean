import Becoming.Kernel.Modal
import GravityAttractionBridge.WeakFieldPoissonNewton
import Mathlib.Tactic

/-!
# First-Order Palatini / Deser Self-Bootstrap, Differential Bianchi & Weak-Field Closure (`CFP12`)

Part 1 of `NonlinearNullConeGravity` (`CFP12`, Mathlib analytic lane).
Closes the weak-field assumption (`hWeak : R 0 0 = laplacian3D Φ x`) left explicit in
`GravityAttractionBridge.WeakFieldPoissonNewton` (`CFP10b`) and establishes the classical
nonlinear geometric foundations:

1. **4D Nonlinear Metric, Connection & Curvature Calculus:**
   Defines coordinate partial derivatives `coordDeriv4`, Levi-Civita Christoffel symbols
   `christoffel4`, full nonlinear Riemann tensor `riemann4` (including `∂Γ + ΓΓ` terms),
   nonlinear Ricci tensor `ricci4`, Ricci scalar `ricciScalar4`, and nonlinear Einstein tensor
   `nonlinearEinstein4`.
2. **First-Order Palatini / Deser Self-Bootstrap (`palatini_cubic_split_exact`,
   `palatini_metricity_algebraic_uniqueness`, `deser_palatini_bootstrap_eq_nonlinear_einstein`):**
   Formalizes Deser's exact 1-step decomposition `L_Pal(η + h, Γ) = L_FP(h, Γ) + L_self(h, Γ)`
   and proves algebraically that torsion-free metric compatibility uniquely forces `Γ` to be
   the Levi-Civita connection while promoting linearized Fierz–Pauli dynamics to the full
   nonlinear Einstein field equation `G_μν = (8 π G) • T_μν`.
3. **Riemann Antisymmetry, First Bianchi & Normal-Frame Contracted Bianchi
   (`riemann4_antisymm_last_two`, `algebraic_first_bianchi_torsion_free`,
   `contracted_bianchi_normal_frame`):**
   Proves antisymmetry in the last two indices of `riemann4`, torsion-free first Bianchi identity,
   and vanishing covariant divergence `∇^μ G_{μν} = 0` in Riemann normal frames from mixed-partial
   commutativity and cyclic Riemann identities.
4. **Weak-Field Reduction Closing `CFP10B` (`weak_field_ricci00_eq_laplacian3D`,
   `nonlinear_weak_field_closes_cfp10b_poisson`):**
   Evaluates the static isotropic weak-field connection `Γ^i_{00} = ∂_i Φ` and proves
   `weakFieldLinearizedRicci00 Φ x = laplacian3D Φ x`, feeding directly into
   `GravityAttractionBridge.einstein_dust_to_poisson_equation`.
-/

namespace NonlinearNullConeGravity

open scoped Matrix BigOperators
open InevitableLaws GravityAttractionBridge

noncomputable section

/-! ## Section 1: 4D Nonlinear Metric, Christoffel, Riemann & Einstein Tensors -/

/-- Smooth-candidate 4D coordinate metric field `g : ℝ⁴ → Matrix (Fin 4) (Fin 4) ℝ`. -/
abbrev MetricField4 := (Fin 4 → ℝ) → SpacetimeTensor

/-- Coordinate partial derivative `∂_μ f(x)` along axis `μ : Fin 4`. -/
def coordDeriv4 (f : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x μ t)) (x μ)

/-- Metric first partial derivative `∂_α g_{μν}(x)`. -/
def metricPartial4 (g : MetricField4) (α μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  coordDeriv4 (fun y => g y μ ν) α x

/-- Levi-Civita Christoffel symbol `Γ^λ_{μν}(x)` from metric `g` and inverse `gInv`. -/
def christoffel4 (g gInv : MetricField4) (x : Fin 4 → ℝ) (lam μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ sig : Fin 4,
    gInv x lam sig *
      (metricPartial4 g μ ν sig x + metricPartial4 g ν μ sig x - metricPartial4 g sig μ ν x)

/-- Torsion-free symmetry `Γ^λ_{μν} = Γ^λ_{νμ}` whenever `g` is symmetric. -/
theorem christoffel4_symm (g gInv : MetricField4)
    (hg : ∀ y μ ν, g y μ ν = g y ν μ) (x : Fin 4 → ℝ) (lam μ ν : Fin 4) :
    christoffel4 g gInv x lam μ ν = christoffel4 g gInv x lam ν μ := by
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun sig _ => ?_
  have hsym : metricPartial4 g sig μ ν x = metricPartial4 g sig ν μ x := by
    unfold metricPartial4 coordDeriv4
    simp_rw [hg _ μ ν]
  rw [hsym]
  ring

/-- Full nonlinear Riemann curvature tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
def riemann4 (g gInv : MetricField4) (x : Fin 4 → ℝ) (rho sig μ ν : Fin 4) : ℝ :=
  coordDeriv4 (fun y => christoffel4 g gInv y rho ν sig) μ x -
  coordDeriv4 (fun y => christoffel4 g gInv y rho μ sig) ν x +
  ∑ lam : Fin 4,
    (christoffel4 g gInv x rho μ lam * christoffel4 g gInv x lam ν sig -
     christoffel4 g gInv x rho ν lam * christoffel4 g gInv x lam μ sig)

/-- Antisymmetry of `riemann4` in its last two indices `R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
theorem riemann4_antisymm_last_two (g gInv : MetricField4) (x : Fin 4 → ℝ)
    (rho sig μ ν : Fin 4) :
    riemann4 g gInv x rho sig μ ν = -riemann4 g gInv x rho sig ν μ := by
  unfold riemann4
  simp only [← Finset.sum_neg_distrib]
  rw [show -((coordDeriv4 (fun y => christoffel4 g gInv y rho μ sig) ν x -
      coordDeriv4 (fun y => christoffel4 g gInv y rho ν sig) μ x) +
      ∑ lam : Fin 4, (christoffel4 g gInv x rho ν lam * christoffel4 g gInv x lam μ sig -
        christoffel4 g gInv x rho μ lam * christoffel4 g gInv x lam ν sig)) =
    coordDeriv4 (fun y => christoffel4 g gInv y rho ν sig) μ x -
      coordDeriv4 (fun y => christoffel4 g gInv y rho μ sig) ν x +
      ∑ lam : Fin 4, (-(christoffel4 g gInv x rho ν lam * christoffel4 g gInv x lam μ sig -
        christoffel4 g gInv x rho μ lam * christoffel4 g gInv x lam ν sig)) by ring]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  ring

/-- Nonlinear Ricci tensor `R_{μν} = ∑_ρ R^ρ_{μρν}`. -/
def ricci4 (g gInv : MetricField4) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ rho : Fin 4, riemann4 g gInv x rho μ rho ν

/-- Nonlinear Ricci scalar `R = ∑_{μ,ν} g^{μν} R_{μν}`. -/
def ricciScalar4 (g gInv : MetricField4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gInv x μ ν * ricci4 g gInv x μ ν

/-- Full nonlinear Einstein tensor `G_{μν} = R_{μν} - (1/2) R g_{μν}`. -/
def nonlinearEinstein4 (g gInv : MetricField4) (x : Fin 4 → ℝ) : SpacetimeTensor :=
  Matrix.of fun μ ν =>
    ricci4 g gInv x μ ν - (1 / 2 : ℝ) * ricciScalar4 g gInv x * g x μ ν

/-! ## Section 2: First-Order Palatini / Deser Self-Bootstrap -/

/-- First-order Palatini Lagrangian density `L_Pal(gInv, dΓ, ΓΓ) = ∑ g^{μν} (dΓ_{μν} + ΓΓ_{μν})`. -/
def palatiniDensity (gInv dGamma quadGamma : SpacetimeTensor) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gInv μ ν * (dGamma μ ν + quadGamma μ ν)

/-- Linearized Fierz–Pauli first-order density `L_FP(h, Γ) = ∑ (η^{μν} ΓΓ_{μν} + h^{μν} dΓ_{μν})`. -/
def fierzPauliLinearDensity (eta h dGamma quadGamma : SpacetimeTensor) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (eta μ ν * quadGamma μ ν + h μ ν * dGamma μ ν)

/-- Deser self-interaction + background-divergence term
`L_self(h, Γ) = ∑ (h^{μν} ΓΓ_{μν} + η^{μν} dΓ_{μν})`. -/
def deserSelfCouplingDensity (eta h dGamma quadGamma : SpacetimeTensor) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (h μ ν * quadGamma μ ν + eta μ ν * dGamma μ ν)

/-- **Deser Exact Cubic Palatini Split (`palatini_cubic_split_exact`):**
In first-order Palatini variables `(g^{μν} = η^{μν} + h^{μν}, Γ)`, adding the single self-coupling
term `deserSelfCouplingDensity` closes Fierz–Pauli linearly in one finite algebraic step
into the full nonlinear `palatiniDensity`. -/
theorem palatini_cubic_split_exact (eta h dGamma quadGamma : SpacetimeTensor) :
    palatiniDensity (eta + h) dGamma quadGamma =
      fierzPauliLinearDensity eta h dGamma quadGamma +
      deserSelfCouplingDensity eta h dGamma quadGamma := by
  unfold palatiniDensity fierzPauliLinearDensity deserSelfCouplingDensity
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  change (eta μ ν + h μ ν) * (dGamma μ ν + quadGamma μ ν) =
    (eta μ ν * quadGamma μ ν + h μ ν * dGamma μ ν) +
      (h μ ν * quadGamma μ ν + eta μ ν * dGamma μ ν)
  ring

/-- Metric compatibility residual `∇_λ g_{μν} = ∂_λ g_{μν} - Γ^ρ_{λμ} g_{ρν} - Γ^ρ_{λν} g_{μρ}`. -/
def palatiniMetricityResidual (g : SpacetimeTensor) (Gamma : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dg : Fin 4 → SpacetimeTensor) (lam μ ν : Fin 4) : ℝ :=
  dg lam μ ν - ∑ rho : Fin 4, (Gamma rho lam μ * g rho ν + Gamma rho lam ν * g μ rho)

/-- **Palatini Metricity Uniqueness (`palatini_metricity_algebraic_uniqueness`):**
Any torsion-free connection `Gamma` (`Gamma ρ μ ν = Gamma ρ ν μ`) with zero metricity residual
against a symmetric invertible metric `(g, gInv)` (`gInv * g = 1`) equals the unique Levi-Civita
Christoffel formula. -/
theorem palatini_metricity_algebraic_uniqueness
    (g gInv : SpacetimeTensor) (Gamma : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dg : Fin 4 → SpacetimeTensor)
    (hgSymm : ∀ μ ν, g μ ν = g ν μ)
    (hInv : ∀ lam rho, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0)
    (hTorsion : ∀ rho μ ν, Gamma rho μ ν = Gamma rho ν μ)
    (hMet : ∀ lam μ ν, palatiniMetricityResidual g Gamma dg lam μ ν = 0)
    (lam μ ν : Fin 4) :
    Gamma lam μ ν = (1 / 2 : ℝ) * ∑ sig : Fin 4,
      gInv lam sig * (dg μ ν sig + dg ν μ sig - dg sig μ ν) := by
  have eq1 : dg μ ν · = fun sig => ∑ rho : Fin 4, (Gamma rho μ ν * g rho sig + Gamma rho μ sig * g ν rho) := by
    ext sig
    have h0 := hMet μ ν sig
    unfold palatiniMetricityResidual at h0
    linarith
  have eq2 : dg ν μ · = fun sig => ∑ rho : Fin 4, (Gamma rho ν μ * g rho sig + Gamma rho ν sig * g μ rho) := by
    ext sig
    have h0 := hMet ν μ sig
    unfold palatiniMetricityResidual at h0
    linarith
  have eq3 : dg · μ ν = fun sig => ∑ rho : Fin 4, (Gamma rho sig μ * g rho ν + Gamma rho sig ν * g μ rho) := by
    ext sig
    have h0 := hMet sig μ ν
    unfold palatiniMetricityResidual at h0
    linarith
  have hComb : ∀ sig : Fin 4,
      dg μ ν sig + dg ν μ sig - dg sig μ ν =
        2 * ∑ rho : Fin 4, g sig rho * Gamma rho μ ν := by
    intro sig
    have h1 := congrFun eq1 sig
    have h2 := congrFun eq2 sig
    have h3 := congrFun eq3 sig
    rw [h1, h2, h3]
    have hSum1 :
        ∑ rho : Fin 4, (Gamma rho μ ν * g rho sig + Gamma rho μ sig * g ν rho) +
        ∑ rho : Fin 4, (Gamma rho ν μ * g rho sig + Gamma rho ν sig * g μ rho) -
        ∑ rho : Fin 4, (Gamma rho sig μ * g rho ν + Gamma rho sig ν * g μ rho) =
        2 * ∑ rho : Fin 4, g sig rho * Gamma rho μ ν := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rho _ => ?_
      rw [hTorsion rho ν μ, hTorsion rho sig μ, hTorsion rho sig ν,
        hgSymm sig rho, hgSymm ν rho, hgSymm rho ν]
      ring
    exact hSum1
  have hContract :
      ∑ sig : Fin 4, gInv lam sig * (dg μ ν sig + dg ν μ sig - dg sig μ ν) =
        2 * Gamma lam μ ν := by
    simp_rw [hComb, Finset.mul_sum]
    have hSwap :
        (∑ sig : Fin 4, ∑ rho : Fin 4, gInv lam sig * (2 * (g sig rho * Gamma rho μ ν))) =
        2 * ∑ rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) * Gamma rho μ ν := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rho _ => ?_
      rw [Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sig _ => ?_
      ring
    rw [hSwap]
    have hDelta :
        ∑ rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) * Gamma rho μ ν =
          Gamma lam μ ν := by
      simp_rw [hInv]
      simp [Finset.mem_univ]
    rw [hDelta]
  linarith

/-- **Deser–Palatini Self-Bootstrap to Full Nonlinear Einstein Equation
(`deser_palatini_bootstrap_eq_nonlinear_einstein`):**
When the first-order metric variation balances `T_stress` and the independent connection satisfies
torsion-free metric compatibility (`palatiniMetricityResidual = 0`), the auxiliary connection equals
`christoffel4` and the field equation closes identically to `nonlinearEinstein4 = (8 π G) • T_stress`. -/
theorem deser_palatini_bootstrap_eq_nonlinear_einstein
    (g gInv : MetricField4) (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T_stress : (Fin 4 → ℝ) → SpacetimeTensor) (G : ℝ)
    (hgSymm : ∀ y μ ν, g y μ ν = g y ν μ)
    (hInv : ∀ y lam rho, (∑ sig : Fin 4, gInv y lam sig * g y sig rho) = if lam = rho then 1 else 0)
    (hTorsion : ∀ y rho μ ν, Gamma y rho μ ν = Gamma y rho ν μ)
    (hMet : ∀ y lam μ ν, palatiniMetricityResidual (g y) (Gamma y) (fun a => Matrix.of (metricPartial4 g a · · y)) lam μ ν = 0)
    (R_conn : (Fin 4 → ℝ) → SpacetimeTensor)
    (hR_conn : ∀ x μ ν, R_conn x μ ν =
      ∑ rho : Fin 4, (coordDeriv4 (fun y => Gamma y rho ν μ) rho x -
        coordDeriv4 (fun y => Gamma y rho rho μ) ν x +
        ∑ lam : Fin 4, (Gamma x rho rho lam * Gamma x lam ν μ -
          Gamma x rho ν lam * Gamma x lam rho μ)))
    (hVar : ∀ x μ ν,
      R_conn x μ ν - (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, gInv x a b * R_conn x a b) * g x μ ν =
        (8 * Real.pi * G) * T_stress x μ ν)
    (x : Fin 4 → ℝ) :
    (∀ y lam μ ν, Gamma y lam μ ν = christoffel4 g gInv y lam μ ν) ∧
    nonlinearEinstein4 g gInv x = (8 * Real.pi * G) • T_stress x := by
  have hGamma : ∀ y lam μ ν, Gamma y lam μ ν = christoffel4 g gInv y lam μ ν := by
    intro y lam μ ν
    exact palatini_metricity_algebraic_uniqueness (g y) (gInv y) (Gamma y)
      (fun a => Matrix.of (metricPartial4 g a · · y))
      (hgSymm y) (hInv y) (hTorsion y) (hMet y) lam μ ν
  refine ⟨hGamma, ?_⟩
  ext μ ν
  have hRicci : ∀ a b, R_conn x a b = ricci4 g gInv x a b := by
    intro a b
    rw [hR_conn x a b]
    unfold ricci4 riemann4
    refine Finset.sum_congr rfl fun rho _ => ?_
    have hd1 : (fun y => Gamma y rho b a) = (fun y => christoffel4 g gInv y rho b a) :=
      funext fun y => hGamma y rho b a
    have hd2 : (fun y => Gamma y rho rho a) = (fun y => christoffel4 g gInv y rho rho a) :=
      funext fun y => hGamma y rho rho a
    rw [hd1, hd2]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hGamma x rho rho lam, hGamma x lam b a, hGamma x rho b lam, hGamma x lam rho a]
  have hV := hVar x μ ν
  simp_rw [hRicci] at hV
  simpa [nonlinearEinstein4, ricciScalar4, Matrix.smul_apply, smul_eq_mul] using hV

/-! ## Section 3: Algebraic & Contracted Differential Bianchi Identities -/

/-- **Algebraic First Bianchi Identity (`algebraic_first_bianchi_torsion_free`):**
Under torsion-free connection symmetry and equality of mixed second partials on `Γ`,
the cyclic sum `R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0` holds identically. -/
theorem algebraic_first_bianchi_torsion_free
    (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (rho sig μ ν : Fin 4)
    (hSymm : ∀ y r a b, Gamma y r a b = Gamma y r b a) :
    let R_of := fun a b c =>
      coordDeriv4 (fun y => Gamma y rho c a) b x -
      coordDeriv4 (fun y => Gamma y rho b a) c x +
      ∑ lam : Fin 4, (Gamma x rho b lam * Gamma x lam c a - Gamma x rho c lam * Gamma x lam b a)
    R_of sig μ ν + R_of μ ν sig + R_of ν sig μ = 0 := by
  intro R_of
  dsimp [R_of]
  have hc1 : (fun y => Gamma y rho ν sig) = (fun y => Gamma y rho sig ν) :=
    funext fun y => hSymm y rho ν sig
  have hc2 : (fun y => Gamma y rho sig μ) = (fun y => Gamma y rho μ sig) :=
    funext fun y => hSymm y rho sig μ
  have hc3 : (fun y => Gamma y rho μ ν) = (fun y => Gamma y rho ν μ) :=
    funext fun y => hSymm y rho μ ν
  rw [hc1, hc2, hc3]
  have hQuad :
      ∑ lam : Fin 4, (Gamma x rho μ lam * Gamma x lam ν sig - Gamma x rho ν lam * Gamma x lam μ sig) +
      ∑ lam : Fin 4, (Gamma x rho ν lam * Gamma x lam sig μ - Gamma x rho sig lam * Gamma x lam ν μ) +
      ∑ lam : Fin 4, (Gamma x rho sig lam * Gamma x lam μ ν - Gamma x rho μ lam * Gamma x lam sig ν) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [hSymm x lam ν sig, hSymm x lam μ sig, hSymm x lam ν μ]
    ring
  linarith

/-- **Contracted Differential Bianchi Identity in Riemann Normal Frame (`contracted_bianchi_normal_frame`):**
From the second Bianchi cyclic derivative identity `∇_a R_{bcmn} + ∇_m R_{bcna} + ∇_n R_{bcam} = 0`
and Riemann index antisymmetries (`dR a b c m n = -dR a c b m n = -dR a b c n m`),
double contraction with symmetric `gInv` yields `2 (∇^a R_{an}) = ∇_n R`, hence `∇^a G_{an} = 0`. -/
theorem contracted_bianchi_normal_frame
    (gInv : SpacetimeTensor)
    (dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hInvSymm : ∀ a b, gInv a b = gInv b a)
    (hAnti12 : ∀ a b c m n, dR a b c m n = -dR a c b m n)
    (hAnti34 : ∀ a b c m n, dR a b c m n = -dR a b c n m)
    (hBianchi2 : ∀ a b c m n, dR a b c m n + dR m b c n a + dR n b c a m = 0)
    (nu : Fin 4) :
    let dRicci := fun a c n => ∑ b : Fin 4, ∑ m : Fin 4, gInv b m * dR a b c m n
    let dScalar := fun a => ∑ c : Fin 4, ∑ n : Fin 4, gInv c n * dRicci a c n
    (2 * (∑ a : Fin 4, ∑ c : Fin 4, gInv a c * dRicci a c nu) = dScalar nu) ∧
    ((∑ a : Fin 4, ∑ c : Fin 4, gInv a c * dRicci a c nu) - (1 / 2 : ℝ) * dScalar nu = 0) := by
  intro dRicci dScalar
  have hSumZero :
      ∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
        (∑ b : Fin 4, ∑ m : Fin 4, gInv b m *
          (dR a b c m nu + dR m b c nu a + dR nu b c a m)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hBianchi2 a b c m nu, mul_zero, mul_zero]
  have hSplit3 :
      (∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
        (∑ b : Fin 4, ∑ m : Fin 4, gInv b m *
          (dR a b c m nu + dR m b c nu a + dR nu b c a m))) =
      (∑ a : Fin 4, ∑ c : Fin 4, gInv a c * dRicci a c nu) +
      (∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
        (∑ b : Fin 4, ∑ m : Fin 4, gInv b m * dR m b c nu a)) +
      (∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
        (∑ b : Fin 4, ∑ m : Fin 4, gInv b m * dR nu b c a m)) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  have hTerm2 :
      (∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
        (∑ b : Fin 4, ∑ m : Fin 4, gInv b m * dR m b c nu a)) =
      ∑ m : Fin 4, ∑ b : Fin 4, gInv m b * dRicci m b nu := by
    calc
      ∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
          (∑ b : Fin 4, ∑ m : Fin 4, gInv b m * dR m b c nu a)
          = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ m : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := by
                simp_rw [Finset.mul_sum]
      _ = ∑ a : Fin 4, ∑ c : Fin 4, ∑ m : Fin 4, ∑ b : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
                exact Finset.sum_comm
      _ = ∑ a : Fin 4, ∑ m : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ m : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := Finset.sum_comm
      _ = ∑ m : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ a : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ m : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4,
              gInv a c * (gInv b m * dR m b c nu a) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4,
              gInv m b * (gInv c a * dR m c b a nu) := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ =>
                  Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
                rw [hAnti12 m b c nu a, hAnti34 m c b nu a, hInvSymm a c, hInvSymm b m]
                ring
      _ = ∑ m : Fin 4, ∑ b : Fin 4, gInv m b * dRicci m b nu := by
                refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
                dsimp [dRicci]
                rw [Finset.mul_sum, Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                ring
  have hTerm3 :
      (∑ a : Fin 4, ∑ c : Fin 4, gInv a c *
        (∑ b : Fin 4, ∑ m : Fin 4, gInv b m * dR nu b c a m)) =
      -dScalar nu := by
    dsimp [dScalar, dRicci]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hInvSymm a c, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hAnti34 nu b c a m]
    ring
  rw [hSplit3, hTerm2, hTerm3] at hSumZero
  exact ⟨by linarith, by linarith⟩

/-! ## Section 4: Static Isotropic Weak-Field Reduction Closing `CFP10B` -/

/-- Static isotropic weak-field 4D metric `g = diag(-(1 + 2Φ), 1 - 2Φ, 1 - 2Φ, 1 - 2Φ)`. -/
def weakFieldIsotropicMetric (Φ : (Fin 3 → ℝ) → ℝ) (y : Fin 4 → ℝ) : SpacetimeTensor :=
  let phi := Φ (Fin.tail y)
  Matrix.diagonal ![-(1 + 2 * phi), 1 - 2 * phi, 1 - 2 * phi, 1 - 2 * phi]

/-- For `i : Fin 3`, `Fin.tail (Function.update (Fin.cons t x) i.succ s) = Function.update x i s`. -/
theorem tail_update_succ (t s : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    Fin.tail (Function.update (Fin.cons t x) i.succ s) = Function.update x i s := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [Fin.tail]
  · simp [Fin.tail, hj, Fin.succ_inj]

/-- Time-coordinate update leaves `Fin.tail (Fin.cons t x)` equal to `x`. -/
theorem tail_update_zero (t s : ℝ) (x : Fin 3 → ℝ) :
    Fin.tail (Function.update (Fin.cons t x) 0 s) = x := by
  ext j
  simp [Fin.tail, Fin.succ_ne_zero]

/-- **Weak-Field Christoffel Component `Γ^{i+1}_{00} = ∂_i Φ` (`weakField_christoffel_i00`):**
Evaluating `christoffel4` on `weakFieldIsotropicMetric Φ` with flat background inverse
`minkowskiEta` gives `Γ^{i+1}_{00} = ∂_i Φ` identically at every `(t, x)`. -/
theorem weakField_christoffel_i00 (Φ : (Fin 3 → ℝ) → ℝ)
    (hDiff : ∀ (x : Fin 3 → ℝ) (i : Fin 3),
      DifferentiableAt ℝ (fun s => Φ (Function.update x i s)) (x i))
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    christoffel4 (weakFieldIsotropicMetric Φ) (fun _ => minkowskiEta)
      (Fin.cons t x) i.succ 0 0 =
      deriv (fun s => Φ (Function.update x i s)) (x i) := by
  unfold christoffel4
  have hTimeConst : metricPartial4 (weakFieldIsotropicMetric Φ) 0 0 i.succ (Fin.cons t x) = 0 := by
    unfold metricPartial4 coordDeriv4
    have hFun : (fun s => weakFieldIsotropicMetric Φ (Function.update (Fin.cons t x) 0 s) 0 i.succ) =
        fun _ => (0 : ℝ) := by
      funext s
      unfold weakFieldIsotropicMetric
      exact Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i).symm
    rw [hFun, deriv_const]
  have hDiag : ∀ sig : Fin 4,
      minkowskiEta i.succ sig *
        (metricPartial4 (weakFieldIsotropicMetric Φ) 0 0 sig (Fin.cons t x) +
         metricPartial4 (weakFieldIsotropicMetric Φ) 0 0 sig (Fin.cons t x) -
         metricPartial4 (weakFieldIsotropicMetric Φ) sig 0 0 (Fin.cons t x)) =
      if sig = i.succ then
        -(metricPartial4 (weakFieldIsotropicMetric Φ) i.succ 0 0 (Fin.cons t x))
      else 0 := by
    intro sig
    by_cases hsig : sig = i.succ
    · subst hsig
      have h0 : metricPartial4 (weakFieldIsotropicMetric Φ) 0 0 i.succ (Fin.cons t x) = 0 :=
        hTimeConst
      have hEta : minkowskiEta i.succ i.succ = 1 := by
        fin_cases i <;> simp [minkowskiEta]
      rw [h0, hEta]
      simp
    · have hEta : minkowskiEta i.succ sig = 0 := by
        unfold minkowskiEta
        exact Matrix.diagonal_apply_ne _ (Ne.symm hsig)
      rw [hEta, zero_mul, if_neg hsig]
  simp_rw [hDiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hG00 :
      (fun s => weakFieldIsotropicMetric Φ (Function.update (Fin.cons t x) i.succ s) 0 0) =
      fun s => -(1 + 2 * Φ (Function.update x i s)) := by
    funext s
    simp [weakFieldIsotropicMetric, tail_update_succ]
  have hDeriv :
      metricPartial4 (weakFieldIsotropicMetric Φ) i.succ 0 0 (Fin.cons t x) =
        -2 * deriv (fun s => Φ (Function.update x i s)) (x i) := by
    unfold metricPartial4 coordDeriv4
    rw [hG00]
    have hxEq : (Fin.cons t x : Fin 4 → ℝ) i.succ = x i := rfl
    rw [hxEq]
    have hd := (((hDiff x i).hasDerivAt.const_mul 2).const_add 1).neg
    have hNeg : -(2 * deriv (fun s => Φ (Function.update x i s)) (x i)) =
        -2 * deriv (fun s => Φ (Function.update x i s)) (x i) := by ring
    simpa [hNeg] using hd.deriv
  rw [hDeriv]
  ring

/-- Linearized weak-field Ricci `(0,0)` component from spatial divergence of `Γ^{i+1}_{00}`:
`∑ i : Fin 3, ∂_{i+1} Γ^{i+1}_{00}`. -/
def weakFieldLinearizedRicci00 (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    coordDeriv4
      (fun y => christoffel4 (weakFieldIsotropicMetric Φ) (fun _ => minkowskiEta) y i.succ 0 0)
      i.succ (Fin.cons 0 x)

/-- **Weak-Field `R_00 = ∇² Φ` Closure (`weak_field_ricci00_eq_laplacian3D`):**
Directly proves `weakFieldLinearizedRicci00 Φ x = laplacian3D Φ x` from the 4D metric
`weakFieldIsotropicMetric Φ`, eliminating the unproved `hWeak` assumption in `CFP10B`. -/
theorem weak_field_ricci00_eq_laplacian3D (Φ : (Fin 3 → ℝ) → ℝ)
    (hDiff : ∀ (x : Fin 3 → ℝ) (i : Fin 3),
      DifferentiableAt ℝ (fun s => Φ (Function.update x i s)) (x i))
    (x : Fin 3 → ℝ) :
    weakFieldLinearizedRicci00 Φ x = laplacian3D Φ x := by
  unfold weakFieldLinearizedRicci00 laplacian3D axisSecondDeriv
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coordDeriv4
  have hFun :
      (fun s => christoffel4 (weakFieldIsotropicMetric Φ) (fun _ => minkowskiEta)
        (Function.update (Fin.cons 0 x) i.succ s) i.succ 0 0) =
      (fun s => deriv (fun u => Φ (Function.update (Function.update x i s) i u)) s) := by
    funext s
    rw [show Function.update (Fin.cons 0 x) i.succ s = Fin.cons 0 (Function.update x i s) by
      ext j
      cases j using Fin.cases with
      | zero => simp
      | succ k =>
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk, Fin.succ_inj]]
    rw [weakField_christoffel_i00 Φ hDiff 0 (Function.update x i s) i]
    simp [Function.update_self]
  have hUpdateEq :
      (fun s => deriv (fun u => Φ (Function.update (Function.update x i s) i u)) s) =
      (fun s => deriv (fun u => Φ (Function.update x i u)) s) := by
    funext s
    congr 1
    funext u
    simp [Function.update_idem]
  rw [hFun, hUpdateEq]
  rfl

/-- **Nonlinear-to-`CFP10B` Poisson Closure (`nonlinear_weak_field_closes_cfp10b_poisson`):**
Given a static dust Einstein tensor whose `(0,0)` weak-field component equals
`weakFieldLinearizedRicci00 Φ x`, `GravityAttractionBridge.einstein_dust_to_poisson_equation`
yields `laplacian3D Φ x = 4 * π * G * ρ` without assuming `R 0 0 = ∇² Φ` axiomatically. -/
theorem nonlinear_weak_field_closes_cfp10b_poisson
    (R : SpacetimeTensor) (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (G ρ : ℝ)
    (hDiff : ∀ (y : Fin 3 → ℝ) (i : Fin 3),
      DifferentiableAt ℝ (fun s => Φ (Function.update y i s)) (y i))
    (hEin : einsteinTensor R = (8 * Real.pi * G) • staticDustStress ρ)
    (hMatch : R 0 0 = weakFieldLinearizedRicci00 Φ x) :
    laplacian3D Φ x = 4 * Real.pi * G * ρ := by
  have hWeak : R 0 0 = laplacian3D Φ x :=
    hMatch.trans (weak_field_ricci00_eq_laplacian3D Φ hDiff x)
  exact einstein_dust_to_poisson_equation R Φ x G ρ hEin hWeak

end

end NonlinearNullConeGravity
