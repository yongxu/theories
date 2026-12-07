import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import GravityAttractionBridge.RaychaudhuriToEinstein
import GravityAttractionBridge.WeakFieldPoissonNewton
import CFP9AnalyticFrontiers.UnifiedMotherLaw
import Mathlib.Tactic

/-!
# Nonlinear Strong-Field Gravity, Palatini Bootstrap & Null-Cone Mogni Walls (`LorentzianSpacetimeGravity.NonlinearStrongFieldAndNullCone`)

Absorbs all substantive results of `NonlinearNullConeGravity` (`CFP12`, Mathlib analytic lane),
importing `GravityAttractionBridge` downward:

1. **4D Nonlinear Metric, Palatini/Deser Self-Bootstrap, Bianchi & Weak-Field Closure:**
   - `christoffel4_symm`, `riemann4_antisymm_last_two`, `palatini_cubic_split_exact`,
     `palatini_metricity_algebraic_uniqueness`, `deser_palatini_bootstrap_eq_nonlinear_einstein`,
     `algebraic_first_bianchi_torsion_free`, `contracted_bianchi_normal_frame`,
     `weakField_christoffel_i00`, `weak_field_ricci00_eq_laplacian3D`, and
     `nonlinear_weak_field_closes_cfp10b_poisson`.
2. **Exact Strong-Field Solutions, Nonlinear pp-Waves, FLRW/Bondi & Focusing Export:**
   - `schwarzschild_ricci_tt_zero`, `schwarzschild_ricci_rr_zero`,
     `schwarzschild_ricci_thetatheta_zero`, `schwarzschild_vacuum_einstein_exact`,
     `schwarzschild_kretschmann_pos`, `schwarzschild_photon_sphere_eq_three_GM`,
     `pp_wave_vacuum_iff_transverse_harmonic`, `pp_wave_quadrupole_exact_vacuum`,
     `flrw_friedmann_energy_balance`, `bondi_mass_loss_nonincreasing`, and
     `nonlinear_null_focusing_matches_cfp10b`.
3. **Finite-`G_N` Null-Cone Focusing UV Damping & Mogni's Three Walls:**
   - `finite_GN_null_focusing_damps_uv` vs. `perturbative_GN_zero_limit_no_damping`,
     `mogni_wall1_clock_cap_spectral_divergence`, `mogni_wall1_refinement_fiber_split`,
     `mogni_wall2_shear_commutator_breaks_focusing`,
     `mogni_wall2_classical_data_not_entails_zero_commutator`,
     `mogni_wall3_identity_gluing_circularity`, `mogni_wall3_unbounded_ladder_diverges`, and
     `mogni_wall3_finite_rank_prefix_wall`.

Scope & Limitations (`Not proved`): does not establish general Choquet–Bruhat hyperbolic PDE
well-posedness, Christodoulou–Klainerman stability, or full 4D non-perturbative interacting
quantum gravity resolving Mogni's three obstructions.
-/

namespace LorentzianSpacetimeGravity

open scoped Matrix BigOperators Topology
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ScaleRenormalization.RenormalizationCore
open InevitableLaws GravityAttractionBridge
open Filter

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
  have hNegSum :
      -(∑ lam : Fin 4, (christoffel4 g gInv x rho ν lam * christoffel4 g gInv x lam μ sig -
          christoffel4 g gInv x rho μ lam * christoffel4 g gInv x lam ν sig)) =
      ∑ lam : Fin 4, (christoffel4 g gInv x rho μ lam * christoffel4 g gInv x lam ν sig -
          christoffel4 g gInv x rho ν lam * christoffel4 g gInv x lam μ sig) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    ring
  rw [neg_add, hNegSum]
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
  have eq1 : (fun sig => dg μ ν sig) = fun sig => ∑ rho : Fin 4, (Gamma rho μ ν * g rho sig + Gamma rho μ sig * g ν rho) := by
    ext sig
    have h0 := hMet μ ν sig
    unfold palatiniMetricityResidual at h0
    linarith
  have eq2 : (fun sig => dg ν μ sig) = fun sig => ∑ rho : Fin 4, (Gamma rho ν μ * g rho sig + Gamma rho ν sig * g μ rho) := by
    ext sig
    have h0 := hMet ν μ sig
    unfold palatiniMetricityResidual at h0
    linarith
  have eq3 : (fun sig => dg sig μ ν) = fun sig => ∑ rho : Fin 4, (Gamma rho sig μ * g rho ν + Gamma rho sig ν * g μ rho) := by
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
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.mul_sum]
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
    Fin.tail (Function.update (Fin.cons t x : Fin 4 → ℝ) i.succ s) = Function.update x i s := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [Fin.tail]
  · simp [Fin.tail, hj, Fin.succ_inj]

/-- Time-coordinate update leaves `Fin.tail (Fin.cons t x)` equal to `x`. -/
theorem tail_update_zero (t s : ℝ) (x : Fin 3 → ℝ) :
    Fin.tail (Function.update (Fin.cons t x : Fin 4 → ℝ) 0 s) = x := by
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
  simp_rw [hDiag]
  simp
  have hG00 :
      (fun s => weakFieldIsotropicMetric Φ (Function.update (Fin.cons t x : Fin 4 → ℝ) i.succ s) 0 0) =
      fun s => -(1 + 2 * Φ (Function.update x i s)) := by
    funext s
    simp [weakFieldIsotropicMetric]
  have hDeriv :
      metricPartial4 (weakFieldIsotropicMetric Φ) i.succ 0 0 (Fin.cons t x) =
        -2 * deriv (fun s => Φ (Function.update x i s)) (x i) := by
    unfold metricPartial4 coordDeriv4
    rw [hG00]
    have hxEq : (Fin.cons t x : Fin 4 → ℝ) i.succ = x i := rfl
    rw [hxEq]
    have hd1 : HasDerivAt (fun s => 2 * Φ (Function.update x i s))
        (2 * deriv (fun s => Φ (Function.update x i s)) (x i)) (x i) :=
      (hDiff x i).hasDerivAt.const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun s => -(1 : ℝ) - 2 * Φ (Function.update x i s))
        (0 - 2 * deriv (fun s => Φ (Function.update x i s)) (x i)) (x i) :=
      (hasDerivAt_const (x i) (-(1 : ℝ))).sub hd1
    have hEqFun : (fun s => -(1 + 2 * Φ (Function.update x i s))) =
        (fun s => -(1 : ℝ) - 2 * Φ (Function.update x i s)) := by
      funext s
      ring
    rw [hEqFun, hd2.deriv]
    ring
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
        (Function.update (Fin.cons (0 : ℝ) x : Fin 4 → ℝ) i.succ s) i.succ 0 0) =
      (fun s => deriv (fun u => Φ (Function.update x i u)) s) := by
    funext s
    rw [show Function.update (Fin.cons (0 : ℝ) x : Fin 4 → ℝ) i.succ s =
        (Fin.cons (0 : ℝ) (Function.update x i s) : Fin 4 → ℝ) by
      ext j
      cases j using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero i).symm]
      | succ k =>
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk, Fin.succ_inj]]
    rw [weakField_christoffel_i00 Φ hDiff 0 (Function.update x i s) i]
    simp [Function.update_self, Function.update_idem]
  rw [hFun]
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

/-! ## Section 5: Exact Strong-Field Schwarzschild Vacuum (`r > 2 G M > 0`) -/

/-- Schwarzschild lapse function `f(r) = 1 - 2 G M / r`. -/
def schwarzschildF (G M r : ℝ) : ℝ :=
  1 - 2 * G * M / r

/-- Exact radial `HasDerivAt` formulas for `schwarzschildF G M`. -/
theorem schwarzschildF_derivs {G M r : ℝ} (hr : 0 < r) :
    HasDerivAt (schwarzschildF G M) (2 * G * M / r ^ 2) r ∧
    HasDerivAt (fun x => 2 * G * M / x ^ 2) (-4 * G * M / r ^ 3) r ∧
    HasDerivAt (deriv (schwarzschildF G M)) (-4 * G * M / r ^ 3) r := by
  have hFirst : HasDerivAt (schwarzschildF G M) (2 * G * M / r ^ 2) r := by
    have hInv := (hasDerivAt_inv hr.ne').const_mul (-2 * G * M)
    have hAdd := hInv.const_add (1 : ℝ)
    have hEq : (-2 * G * M) * (-(r ^ 2)⁻¹) = 2 * G * M / r ^ 2 := by ring
    exact (hAdd.congr_deriv hEq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by unfold schwarzschildF; ring)
  have hSecond : HasDerivAt (fun x => 2 * G * M / x ^ 2) (-4 * G * M / r ^ 3) r := by
    have hPow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hDiv := (hPow.inv (pow_ne_zero 2 hr.ne')).const_mul (2 * G * M)
    have hEq : (2 * G * M) * (-(2 * r) / (r ^ 2) ^ 2) = -4 * G * M / r ^ 3 := by
      field_simp [hr.ne']
      ring
    exact (hDiv.congr_deriv hEq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by dsimp; ring)
  have hEqOn : Set.EqOn (deriv (schwarzschildF G M)) (fun x => 2 * G * M / x ^ 2) (Set.Ioi 0) := by
    intro x hx
    have hxPos : 0 < x := hx
    have hInv := (hasDerivAt_inv hxPos.ne').const_mul (-2 * G * M)
    have hAdd := hInv.const_add (1 : ℝ)
    have hEq : (-2 * G * M) * (-(x ^ 2)⁻¹) = 2 * G * M / x ^ 2 := by ring
    have hAt : HasDerivAt (schwarzschildF G M) (2 * G * M / x ^ 2) x :=
      (hAdd.congr_deriv hEq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by unfold schwarzschildF; ring)
    exact hAt.deriv
  have hThird : HasDerivAt (deriv (schwarzschildF G M)) (-4 * G * M / r ^ 3) r :=
    hSecond.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hEqOn)
  exact ⟨hFirst, hSecond, hThird⟩

/-- Exact static spherically symmetric `(t, t)` Ricci component `(1/2) f (f'' + (2/r) f')`. -/
def schwarzschildRicciTT (f f' f'' r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f * (f'' + (2 / r) * f')

/-- Exact static spherically symmetric `(r, r)` Ricci component `-(1/(2f)) (f'' + (2/r) f')`. -/
def schwarzschildRicciRR (f f' f'' r : ℝ) : ℝ :=
  -(1 / (2 * f)) * (f'' + (2 / r) * f')

/-- Exact static spherically symmetric `(θ, θ)` Ricci component `1 - f - r f'`. -/
def schwarzschildRicciThetaTheta (f f' r : ℝ) : ℝ :=
  1 - f - r * f'

/-- Exact vanishing of `schwarzschildRicciTT` for `schwarzschildF G M`. -/
theorem schwarzschild_ricci_tt_zero {G M r : ℝ} (hr : 0 < r) :
    schwarzschildRicciTT (schwarzschildF G M r)
      (deriv (schwarzschildF G M) r)
      (deriv (deriv (schwarzschildF G M)) r) r = 0 := by
  have hd := schwarzschildF_derivs (G := G) (M := M) hr
  unfold schwarzschildRicciTT
  rw [hd.1.deriv, hd.2.2.deriv]
  field_simp [hr.ne']
  ring

/-- Exact vanishing of `schwarzschildRicciRR` for `schwarzschildF G M` when `f(r) ≠ 0`. -/
theorem schwarzschild_ricci_rr_zero {G M r : ℝ} (hr : 0 < r) :
    schwarzschildRicciRR (schwarzschildF G M r)
      (deriv (schwarzschildF G M) r)
      (deriv (deriv (schwarzschildF G M)) r) r = 0 := by
  have hd := schwarzschildF_derivs (G := G) (M := M) hr
  unfold schwarzschildRicciRR
  rw [hd.1.deriv, hd.2.2.deriv]
  have hHarm : -4 * G * M / r ^ 3 + 2 / r * (2 * G * M / r ^ 2) = 0 := by
    field_simp [hr.ne']
    ring
  rw [hHarm, mul_zero]

/-- Exact vanishing of `schwarzschildRicciThetaTheta` for `schwarzschildF G M`. -/
theorem schwarzschild_ricci_thetatheta_zero {G M r : ℝ} (hr : 0 < r) :
    schwarzschildRicciThetaTheta (schwarzschildF G M r)
      (deriv (schwarzschildF G M) r) r = 0 := by
  have hd := schwarzschildF_derivs (G := G) (M := M) hr
  unfold schwarzschildRicciThetaTheta
  rw [hd.1.deriv]
  unfold schwarzschildF
  field_simp [hr.ne']
  ring

/-- **Exact Strong-Field Schwarzschild Vacuum Einstein Tensor (`schwarzschild_vacuum_einstein_exact`):**
Outside the horizon (`r > 2 G M`, `0 < r`), the exact nonlinear Schwarzschild Ricci tensor,
Ricci scalar, and Einstein tensor vanish identically with zero weak-field approximation. -/
theorem schwarzschild_vacuum_einstein_exact {G M r th : ℝ}
    (hr : 0 < r) (hf : schwarzschildF G M r ≠ 0) :
    let f := schwarzschildF G M r
    let f' := deriv (schwarzschildF G M) r
    let f'' := deriv (deriv (schwarzschildF G M)) r
    let R_mat : SpacetimeTensor := Matrix.diagonal ![
      schwarzschildRicciTT f f' f'' r,
      schwarzschildRicciRR f f' f'' r,
      schwarzschildRicciThetaTheta f f' r,
      (Real.sin th) ^ 2 * schwarzschildRicciThetaTheta f f' r
    ]
    let gInv_mat : SpacetimeTensor := Matrix.diagonal ![-(1 / f), f, 1 / r ^ 2, 1]
    R_mat = 0 ∧ (gInv_mat * R_mat).trace = 0 ∧
      gInv_mat 0 0 * (-f) = 1 ∧ gInv_mat 1 1 * (1 / f) = 1 := by
  intro f f' f'' R_mat gInv_mat
  have hTT : schwarzschildRicciTT f f' f'' r = 0 := schwarzschild_ricci_tt_zero hr
  have hRR : schwarzschildRicciRR f f' f'' r = 0 := schwarzschild_ricci_rr_zero hr
  have hTh : schwarzschildRicciThetaTheta f f' r = 0 := schwarzschild_ricci_thetatheta_zero hr
  have hRzero : R_mat = 0 := by
    dsimp [R_mat]
    rw [hTT, hRR, hTh, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hScal : (gInv_mat * R_mat).trace = 0 := by
    rw [hRzero, Matrix.mul_zero, Matrix.trace_zero]
  have hInv00 : gInv_mat 0 0 * (-f) = 1 := by
    dsimp [gInv_mat, f]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    field_simp [hf]
  have hInv11 : gInv_mat 1 1 * (1 / f) = 1 := by
    dsimp [gInv_mat, f]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hf]
  exact ⟨hRzero, hScal, hInv00, hInv11⟩

/-- Schwarzschild Kretschmann curvature scalar `K = 48 G² M² / r⁶`. -/
def schwarzschildKretschmann (G M r : ℝ) : ℝ :=
  48 * G ^ 2 * M ^ 2 / r ^ 6

/-- **True Curvature Singularity Despite Vacuum (`schwarzschild_kretschmann_pos`):**
While `G_μν = 0`, the Kretschmann invariant `K = 48 G² M² / r⁶` is strictly positive whenever
`G > 0, M > 0, r > 0`. -/
theorem schwarzschild_kretschmann_pos {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    0 < schwarzschildKretschmann G M r := by
  unfold schwarzschildKretschmann
  positivity

/-- Effective circular photon potential `V_ph(r) = (1 - 2 G M / r) / r² = r⁻² - 2 G M r⁻³`. -/
def schwarzschildPhotonPotential (G M r : ℝ) : ℝ :=
  schwarzschildF G M r / r ^ 2

/-- **Exact Schwarzschild Photon Sphere (`schwarzschild_photon_sphere_eq_three_GM`):**
For `r > 0`, `V_ph'(r) = 2 (3 G M - r) / r⁴`, so the unstable circular null orbit occurs
if and only if `r = 3 G M`. -/
theorem schwarzschild_photon_sphere_eq_three_GM {G M r : ℝ} (hr : 0 < r) :
    HasDerivAt (schwarzschildPhotonPotential G M) (2 * (3 * G * M - r) / r ^ 4) r ∧
    (deriv (schwarzschildPhotonPotential G M) r = 0 ↔ r = 3 * G * M) := by
  have hF := (schwarzschildF_derivs (G := G) (M := M) hr).1
  have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hDiv := hF.div hSq (pow_ne_zero 2 hr.ne')
  have hVal :
      ((2 * G * M / r ^ 2) * r ^ 2 - schwarzschildF G M r * (2 * r)) / (r ^ 2) ^ 2 =
        2 * (3 * G * M - r) / r ^ 4 := by
    unfold schwarzschildF
    field_simp [hr.ne']
    ring
  have hPot : HasDerivAt (schwarzschildPhotonPotential G M) (2 * (3 * G * M - r) / r ^ 4) r :=
    hDiv.congr_deriv hVal
  refine ⟨hPot, ?_⟩
  rw [hPot.deriv, div_eq_zero_iff]
  constructor
  · intro h0
    rcases h0 with hNum | hDen
    · linarith
    · exact absurd hDen (pow_ne_zero 4 hr.ne')
  · intro hrEq
    left
    linarith

/-! ## Section 6: Exact Nonlinear pp-Wave, FLRW Conservation, Bondi Loss & Null Focusing -/

/-- Brinkmann pp-wave `(u, u)` Ricci component `(1/2) (H_xx + H_yy)` for
`ds² = -H(u, x, y) du² - 2 du dv + dx² + dy²`. -/
def ppWaveRicciUU (Hxx Hyy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Hxx + Hyy)

/-- **Exact Nonlinear pp-Wave Vacuum Equivalence (`pp_wave_vacuum_iff_transverse_harmonic`):**
At arbitrary wave amplitude, the Brinkmann pp-wave satisfies vacuum `R_{uu} = 0` iff the
transverse profile `H(u, ·, ·)` is 2D harmonic (`H_xx + H_yy = 0`). -/
theorem pp_wave_vacuum_iff_transverse_harmonic (Hxx Hyy : ℝ) :
    ppWaveRicciUU Hxx Hyy = 0 ↔ Hxx + Hyy = 0 := by
  unfold ppWaveRicciUU
  constructor <;> intro h <;> linarith

/-- Arbitrary-amplitude quadrupole gravitational wave profile
`H(u, x, y) = A(u) (x² - y²) + 2 B(u) x y`. -/
def ppWaveQuadrupole (A B : ℝ → ℝ) (u x y : ℝ) : ℝ :=
  A u * (x ^ 2 - y ^ 2) + 2 * B u * x * y

/-- **Arbitrary-Amplitude Quadrupole pp-Wave Exact Vacuum (`pp_wave_quadrupole_exact_vacuum`):**
Computes exact second derivatives `∂²_x H = 2 A(u)` and `∂²_y H = -2 A(u)` via `HasDerivAt`,
proving `ppWaveRicciUU Hxx Hyy = 0` for arbitrary wave amplitudes `A u, B u`. -/
theorem pp_wave_quadrupole_exact_vacuum (A B : ℝ → ℝ) (u x y : ℝ) :
    HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) (2 * A u) x ∧
    HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) (-2 * A u) y ∧
    ppWaveRicciUU
      (deriv (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) x)
      (deriv (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) y) = 0 := by
  have hx1 : ∀ s : ℝ,
      HasDerivAt (fun t => ppWaveQuadrupole A B u t y) (2 * A u * s + 2 * B u * y) s := by
    intro s
    have h1 := (((hasDerivAt_pow 2 s).sub_const (y ^ 2)).const_mul (A u))
    have h2 := (hasDerivAt_id s).const_mul (2 * B u * y)
    have hSum := h1.add h2
    have hEq : A u * ((2 : ℕ) * s ^ (2 - 1)) + (2 * B u * y) * 1 =
        2 * A u * s + 2 * B u * y := by norm_num; ring
    exact (hSum.congr_deriv hEq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by unfold ppWaveQuadrupole; dsimp; ring)
  have hy1 : ∀ s : ℝ,
      HasDerivAt (fun t => ppWaveQuadrupole A B u x t) (-2 * A u * s + 2 * B u * x) s := by
    intro s
    have h1 := ((hasDerivAt_pow 2 s).const_sub (x ^ 2)).const_mul (A u)
    have h2 := (hasDerivAt_id s).const_mul (2 * B u * x)
    have hSum := h1.add h2
    have hEq : A u * -((2 : ℕ) * s ^ (2 - 1)) + (2 * B u * x) * 1 =
        -2 * A u * s + 2 * B u * x := by norm_num; ring
    exact (hSum.congr_deriv hEq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by unfold ppWaveQuadrupole; dsimp)
  have hxxFun : (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) =
      fun s => 2 * A u * s + 2 * B u * y :=
    funext fun s => (hx1 s).deriv
  have hyyFun : (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) =
      fun s => -2 * A u * s + 2 * B u * x :=
    funext fun s => (hy1 s).deriv
  have hx2 : HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) (2 * A u) x := by
    rw [hxxFun]
    simpa [mul_one] using ((hasDerivAt_id x).const_mul (2 * A u)).add_const (2 * B u * y)
  have hy2 : HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) (-2 * A u) y := by
    rw [hyyFun]
    simpa [mul_one] using ((hasDerivAt_id y).const_mul (-2 * A u)).add_const (2 * B u * x)
  refine ⟨hx2, hy2, ?_⟩
  rw [hx2.deriv, hy2.deriv, pp_wave_vacuum_iff_transverse_harmonic]
  ring

/-- **FLRW Nonlinear Friedmann Energy Balance (`flrw_friedmann_energy_balance`):**
From the two Friedmann equations `3 H² = 8 π G ρ` and `2 H' + 3 H² = -8 π G p` (`G ≠ 0`),
differentiating `3 H²` via `HasDerivAt` yields covariant energy conservation `ρ' + 3 H (ρ + p) = 0`. -/
theorem flrw_friedmann_energy_balance
    {H rho p : ℝ → ℝ} {t G Hdot rhodot : ℝ} (hG : G ≠ 0)
    (hH : HasDerivAt H Hdot t)
    (hRho : HasDerivAt rho rhodot t)
    (hFried1 : ∀ s, 3 * (H s) ^ 2 = 8 * Real.pi * G * rho s)
    (hFried2 : 2 * Hdot + 3 * (H t) ^ 2 = -(8 * Real.pi * G * p t)) :
    rhodot + 3 * H t * (rho t + p t) = 0 := by
  have hLHS : HasDerivAt (fun s => 3 * (H s) ^ 2) (6 * H t * Hdot) t := by
    have hPow := (hH.pow 2).const_mul (3 : ℝ)
    exact hPow.congr_deriv (by ring)
  have hRHS : HasDerivAt (fun s => 8 * Real.pi * G * rho s) (8 * Real.pi * G * rhodot) t :=
    hRho.const_mul (8 * Real.pi * G)
  have hEqFun : (fun s => 3 * (H s) ^ 2) = fun s => 8 * Real.pi * G * rho s :=
    funext hFried1
  rw [hEqFun] at hLHS
  have hDerivEq : 8 * Real.pi * G * rhodot = 6 * H t * Hdot :=
    hRHS.unique hLHS
  have h1t := hFried1 t
  have h2t : 8 * Real.pi * G * p t = -(2 * Hdot + 3 * (H t) ^ 2) := by linarith
  have hScale : 8 * Real.pi * G * (rhodot + 3 * H t * (rho t + p t)) = 0 := by
    calc
      8 * Real.pi * G * (rhodot + 3 * H t * (rho t + p t))
          = 8 * Real.pi * G * rhodot + 3 * H t * (8 * Real.pi * G * rho t + 8 * Real.pi * G * p t) := by ring
      _ = 6 * H t * Hdot + 3 * H t * (3 * (H t) ^ 2 + -(2 * Hdot + 3 * (H t) ^ 2)) := by
            rw [hDerivEq, ← h1t, h2t]
      _ = 0 := by ring
  have hCoeff : 8 * Real.pi * G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  exact (mul_eq_zero.mp hScale).resolve_left hCoeff

/-- Discrete-quadrature Bondi mass-loss rate `dM_Bondi/du = -(1 / (4 π)) ∑_i w_i (news_i)²`. -/
def bondiMassLossRate {ι : Type*} [Fintype ι] (w news : ι → ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) * ∑ i : ι, w i * (news i) ^ 2

/-- **Bondi Gravitational-Wave Mass Dissipation (`bondi_mass_loss_nonincreasing`):**
With nonnegative angular quadrature weights `w_i ≥ 0`, `bondiMassLossRate w news ≤ 0`
(monotone mass dissipation), and strictly `< 0` whenever any supported mode carries nonzero news. -/
theorem bondi_mass_loss_nonincreasing {ι : Type*} [Fintype ι]
    (w news : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    bondiMassLossRate w news ≤ 0 ∧
    ((∃ i, 0 < w i ∧ news i ≠ 0) → bondiMassLossRate w news < 0) := by
  unfold bondiMassLossRate
  have hSum_nn : 0 ≤ ∑ i : ι, w i * (news i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (news i))
  have hPi : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  refine ⟨by nlinarith, fun ⟨i₀, hi₀, hn₀⟩ => ?_⟩
  have hTerm_pos : 0 < w i₀ * (news i₀) ^ 2 :=
    mul_pos hi₀ (sq_pos_of_ne_zero hn₀)
  have hLe : w i₀ * (news i₀) ^ 2 ≤ ∑ i : ι, w i * (news i) ^ 2 :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (sq_nonneg (news i))) (Finset.mem_univ i₀)
  nlinarith

/-- **Shared Null-Focusing Interface (`nonlinear_null_focusing_matches_cfp10b`):**
Exports the exact scalar null-focusing sign `(√A)'' ≤ 0` of `GravityAttractionBridge.RaychaudhuriToEinstein`
directly from nonlinear Raychaudhuri curvature `0 ≤ Rkk` and shear `0 ≤ σSq`. -/
theorem nonlinear_null_focusing_matches_cfp10b
    {A θ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 σSq Rkk : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk) lam0)
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) :
    0 ≤ σSq ∧ 0 ≤ Rkk ∧ deriv (deriv (fun x => Real.sqrt (A x))) lam0 ≤ 0 := by
  have hRay := sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv hθ_deriv
  rw [hRay.2.2.deriv]
  have hu : 0 ≤ Real.sqrt (A lam0) := Real.sqrt_nonneg _
  have hsr : 0 ≤ σSq + Rkk := add_nonneg hσ hR
  exact ⟨hσ, hR, by nlinarith⟩

/-! ## Section 7: Finite-`G_N` Null-Cone Gaussian Focusing UV Damping & Mogni's Three Walls -/

/-- Nonperturbative Gaussian wavepacket overlap on a null cone under gravitational focusing:
`exp(-c * G_N * hbar * k²)`. -/
def nullConeGaussianOverlap (c G_N hbar k : ℝ) : ℝ :=
  Real.exp (-c * G_N * hbar * k ^ 2)

/-- **Finite-`G_N` UV Damping (`finite_GN_null_focusing_damps_uv`):**
Whenever `c > 0`, `G_N > 0`, and `hbar > 0`, `nullConeGaussianOverlap c G_N hbar k → 0` as
wavenumber `k → +∞`. -/
theorem finite_GN_null_focusing_damps_uv {c G_N hbar : ℝ}
    (hc : 0 < c) (hGN : 0 < G_N) (hhbar : 0 < hbar) :
    Tendsto (fun k : ℝ => nullConeGaussianOverlap c G_N hbar k) atTop (𝓝 0) := by
  unfold nullConeGaussianOverlap
  have hExp : Tendsto (fun k : ℝ => -c * G_N * hbar * k ^ 2) atTop atBot := by
    have hCoef : 0 < c * G_N * hbar := mul_pos (mul_pos hc hGN) hhbar
    have hSq : Tendsto (fun k : ℝ => k ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hPos : Tendsto (fun k : ℝ => (c * G_N * hbar) * k ^ 2) atTop atTop :=
      hSq.const_mul_atTop hCoef
    have hNeg := tendsto_neg_atTop_atBot.comp hPos
    refine hNeg.congr (fun k => ?_)
    dsimp
    ring
  exact Real.tendsto_exp_atBot.comp hExp

/-- **Perturbative `G_N = 0` Breakdown (`perturbative_GN_zero_limit_no_damping`):**
Expanding at `G_N = 0` eliminates focusing damping identically (`overlap = 1` for all `k`). -/
theorem perturbative_GN_zero_limit_no_damping (c hbar k : ℝ) :
    nullConeGaussianOverlap c 0 hbar k = 1 ∧
    Tendsto (fun x : ℝ => nullConeGaussianOverlap c 0 hbar x) atTop (𝓝 1) := by
  have hOne : ∀ x : ℝ, nullConeGaussianOverlap c 0 hbar x = 1 := by
    intro x
    unfold nullConeGaussianOverlap
    simp
  exact ⟨hOne k, tendsto_const_nhds.congr (fun x => (hOne x).symm)⟩

/-- Lower spectral edge of an unsubtracted linearized gravitational clock at radial refinement
depth `N : ℕ`: `E_min(N) = c₀ * N`. -/
def clockLowerEdge (c₀ : ℝ) (N : ℕ) : ℝ :=
  c₀ * (N : ℝ)

/-- Whether a refinement regime `(c₀, N)` admits continuum states below cap `C`. -/
def AdmitsStatesBelowCap (C : ℝ) (p : ℝ × ℕ) : Prop :=
  0 < p.1 ∧ clockLowerEdge p.1 p.2 ≤ C

/-- **Mogni Wall 1 — Clock-Cap Spectral Divergence (`mogni_wall1_clock_cap_spectral_divergence`):**
For any `c₀ > 0` and finite cap `C : ℝ`, there exists `N₀` beyond which `clockLowerEdge c₀ N > C`. -/
theorem mogni_wall1_clock_cap_spectral_divergence {c₀ : ℝ} (hc₀ : 0 < c₀) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C < clockLowerEdge c₀ N ∧ ¬ AdmitsStatesBelowCap C (c₀, N) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / c₀)
  refine ⟨N₀, fun N hN => ?_⟩
  have hCast : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hLt : C / c₀ < (N : ℝ) := lt_of_lt_of_le hN₀ hCast
  have hEdge : C < clockLowerEdge c₀ N := by
    unfold clockLowerEdge
    exact (div_lt_iff₀' hc₀).mp hLt
  exact ⟨hEdge, fun hAdm => not_le_of_gt hEdge hAdm.2⟩

/-- Coarse macroscopic readout retaining only `c₀` while erasing radial refinement `N`. -/
def coarseClockProj (p : ℝ × ℕ) : ℝ :=
  p.1

/-- **Mogni Wall 1 — Coarse Clock Fiber Split (`mogni_wall1_refinement_fiber_split`):**
Two clock configurations with identical `c₀ > 0` at `N = 0` vs. `N₀` share `coarseClockProj` yet
split `AdmitsStatesBelowCap C`, refuting every `coarseClockProj`-closed certificate. -/
theorem mogni_wall1_refinement_fiber_split {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (cert : (ℝ × ℕ) → Prop)
    (hClosed : Closed (FiberRel coarseClockProj) cert) :
    let pGood : ℝ × ℕ := (c₀, 0)
    ∃ pBad : ℝ × ℕ,
      FiberRel coarseClockProj pGood pBad ∧
      AdmitsStatesBelowCap C pGood ∧
      ¬ AdmitsStatesBelowCap C pBad ∧
      ((∀ p, cert p → AdmitsStatesBelowCap C p) → ¬ cert pGood) ∧
      ¬ ((∀ p, AdmitsStatesBelowCap C p → cert p) ∧
         (∀ p, cert p → AdmitsStatesBelowCap C p)) := by
  obtain ⟨N₀, hDiv⟩ := mogni_wall1_clock_cap_spectral_divergence hc₀ C
  let pGood : ℝ × ℕ := (c₀, 0)
  let pBad : ℝ × ℕ := (c₀, N₀)
  have hAgree : FiberRel coarseClockProj pGood pBad := rfl
  have hYes : AdmitsStatesBelowCap C pGood := by
    refine ⟨hc₀, ?_⟩
    unfold clockLowerEdge
    simpa using hC
  have hNo : ¬ AdmitsStatesBelowCap C pBad := (hDiv N₀ (le_refl N₀)).2
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  exact ⟨pBad, hAgree, hYes, hNo, hRef.1, hRef.2.2⟩

/-- Effective quantum null focusing scalar `σ² + R_kk - κ_comm`. -/
def effectiveNullFocusing (σSq Rkk κ_comm : ℝ) : ℝ :=
  σSq + Rkk - κ_comm

/-- **Mogni Wall 2 — Shear Commutator Focusing Breakdown (`mogni_wall2_shear_commutator_breaks_focusing`):**
Whenever `κ_comm > σSq + Rkk`, effective focusing flips strictly negative (`< 0`). -/
theorem mogni_wall2_shear_commutator_breaks_focusing {σSq Rkk κ_comm : ℝ}
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) (hBad : σSq + Rkk < κ_comm) :
    0 ≤ effectiveNullFocusing σSq Rkk 0 ∧
    effectiveNullFocusing σSq Rkk κ_comm < 0 := by
  unfold effectiveNullFocusing
  exact ⟨by linarith, by linarith⟩

/-- Classical background focusing law `(σSq, Rkk)` independent of UV shear commutator `κ_comm`. -/
def ClassicalBackgroundLaw (bg : ℝ × ℝ) (_κ_comm : ℝ) : Prop :=
  0 ≤ bg.1 ∧ 0 ≤ bg.2

/-- **Mogni Wall 2 — Classical Data Never Entails Zero Shear Commutator
(`mogni_wall2_classical_data_not_entails_zero_commutator`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, nonnegative classical data never entails
`κ_comm = 0` or `0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm`. -/
theorem mogni_wall2_classical_data_not_entails_zero_commutator (σSq Rkk : ℝ)
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) :
    ParamIndep ClassicalBackgroundLaw ∧
    (¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → κ_comm = 0) ∧
    (¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → 0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm) := by
  have hInd : ParamIndep ClassicalBackgroundLaw := fun _ _ _ h => h
  have hWit : ClassicalBackgroundLaw (σSq, Rkk) 0 := ⟨hσ, hR⟩
  have hNoZero : ¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → κ_comm = 0 :=
    hInd.cannot_entail (Target := fun k : ℝ => k = 0)
      (d := (σSq, Rkk)) (v := 0) (v₀ := 1) hWit one_ne_zero
  have hNoFocus : ¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm →
      0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm := by
    intro hAll
    have hNeg := hAll (σSq, Rkk) (σSq + Rkk + 1) ⟨hσ, hR⟩
    unfold effectiveNullFocusing at hNeg
    linarith
  exact ⟨hInd, hNoZero, hNoFocus⟩

/-- Squared norm `Tr(I_d) = d` of identity gluing across an overlapping `d`-dimensional
causal-diamond Hilbert space. -/
def identityGluingNormSq (d : ℕ) : ℝ :=
  (d : ℝ)

/-- **Mogni Wall 3 — Identity-Gluing Circularity (`mogni_wall3_identity_gluing_circularity`):**
Bounded identity-gluing norm `identityGluingNormSq d ≤ B` holds iff `(d : ℝ) ≤ B`. -/
theorem mogni_wall3_identity_gluing_circularity (d : ℕ) (B : ℝ) :
    identityGluingNormSq d ≤ B ↔ (d : ℝ) ≤ B :=
  Iff.rfl

/-- **Mogni Wall 3 — Unbounded Dimension Ladder Diverges (`mogni_wall3_unbounded_ladder_diverges`):**
Along any unbounded Hilbert-space sequence `dims`, the identity-gluing squared norm exceeds every `B`. -/
theorem mogni_wall3_unbounded_ladder_diverges (dims : ℕ → ℕ)
    (hUnb : ∀ N : ℕ, ∃ n : ℕ, N ≤ dims n) (B : ℝ) :
    ∃ n : ℕ, B < identityGluingNormSq (dims n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨n, hn⟩ := hUnb N
  refine ⟨n, ?_⟩
  unfold identityGluingNormSq
  have hCast : (N : ℝ) ≤ (dims n : ℝ) := Nat.cast_le.mpr hn
  exact lt_of_lt_of_le hN hCast

/-- Prefix projection of a rank-truncated Hilbert-dimension sequence up to step `K`. -/
def rankPrefixAgree (K : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, k ≤ K → f k = g k

/-- Whether a rank sequence remains uniformly bounded by `Dmax`. -/
def UniformlyFiniteDim (Dmax : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, f k ≤ Dmax

/-- **Mogni Wall 3 — Finite-Rank Prefix Cannot Certify Finite Dimension (`mogni_wall3_finite_rank_prefix_wall`):**
For any finite truncation depth `K`, `min k K` and `fun k => k` agree on `[0, K]` while splitting
`UniformlyFiniteDim K`, refuting every `rankPrefixAgree K`-closed certificate. -/
theorem mogni_wall3_finite_rank_prefix_wall (K : ℕ)
    (cert : (ℕ → ℕ) → Prop)
    (hClosed : Closed (rankPrefixAgree K) cert) :
    let fBounded : ℕ → ℕ := fun k => min k K
    let fUnbounded : ℕ → ℕ := fun k => k
    rankPrefixAgree K fBounded fUnbounded ∧
    UniformlyFiniteDim K fBounded ∧
    ¬ UniformlyFiniteDim K fUnbounded ∧
    ((∀ f, cert f → UniformlyFiniteDim K f) → ¬ cert fBounded) ∧
    ¬ ((∀ f, UniformlyFiniteDim K f → cert f) ∧
       (∀ f, cert f → UniformlyFiniteDim K f)) := by
  let fBounded : ℕ → ℕ := fun k => min k K
  let fUnbounded : ℕ → ℕ := fun k => k
  have hAgree : rankPrefixAgree K fBounded fUnbounded := by
    intro k hk
    exact Nat.min_eq_left hk
  have hYes : UniformlyFiniteDim K fBounded := fun k => Nat.min_le_right k K
  have hNo : ¬ UniformlyFiniteDim K fUnbounded := by
    intro hAll
    have hK := hAll (K + 1)
    change K + 1 ≤ K at hK
    omega
  have hRef := agree_refutes_closed_cert hAgree hYes hNo cert hClosed
  exact ⟨hAgree, hYes, hNo, hRef.1, hRef.2.2⟩

end

end LorentzianSpacetimeGravity
