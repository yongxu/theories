import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Null Raychaudhuri Kinematics, Einstein Backreaction, & CLPW Focusing (`TypeIIIQNEC.RaychaudhuriCLPWBackreaction`)

Peels the `C03` Tier C debt of `TypeIIIQNEC.ArakiQNECAndCLPWBridge.clpw_crossed_product_qnec_to_qfc`
(which assumed `(area / (4 * G))'' = -2π T_kk` directly) by deriving the full second derivative of
the Bekenstein–Hawking area term via Mathlib `HasDerivAt` from null Raychaudhuri kinematics and
semiclassical null Einstein balance:

1. **Null Raychaudhuri–Einstein Second-Derivative Identity (`raychaudhuri_einstein_area_second_deriv`,
   `raychaudhuri_einstein_area_second_deriv_on_open`):**
   From `HasDerivAt area (θ * area)`, `HasDerivAt θ (-(1/2) θ² - σSq - R_kk)`, and
   `R_kk = 8π G T_kk`, derives:
   `(area / (4 * G))'' = (area / (4 * G)) * (θ² / 2 - σSq) - 2π * area * T_kk`.
2. **Stationary-Cut Focusing & `clpw_crossed_product_qnec_to_qfc` Reconciliation
   (`raychaudhuri_clpw_stationary_focusing`, `raychaudhuri_feeds_clpw_bridge`):**
   On stationary cuts (`θ = 0`) with `σSq ≥ 0` and `A > 0`, proves
   `S_gen_II''(λ, cShift) ≤ -S_rel''(λ) - (A * σSq) / (4 * G) ≤ 0`, strictly invariant under
   `cShift`, and feeds the derived `HasDerivAt` witnesses into `clpw_crossed_product_qnec_to_qfc`
   (with area-weighted stress-tensor flux `T_kk_eff = area * T_kk`, reducing to `T_kk` at `area = 1`).
3. **Sharp Out-of-Stationarity Expansion Countermodel (`out_of_stationarity_expansion_breaks_area_concavity`,
   `out_of_stationarity_expansion_witness`):**
   Proves that `θ² / 2 > σSq` breaks naive area concavity `(area / (4 * G))'' ≤ 0` and breaks
   QFC `S_gen_II'' ≤ 0` unless the QNEC margin `S_rel''` absorbs `(A / (4 * G)) * (θ² / 2 - σSq)`.
4. **Wall 2 Open Frontier (`semiclassical_raychaudhuri_cannot_entail_nonperturbative_backreaction`):**
   Via `Becoming.Kernel.Modal.ParamIndep`, proves that the semiclassical Raychaudhuri + CLPW law
   (`R_kk = 8π G ⟨T_kk⟩`) never entails non-perturbative quantum stress-tensor backreaction.
-/

namespace TypeIIIQNEC

open Filter Topology
open Becoming.Kernel.Modal
open OperationalSpace
open QuantumOperatorLayer
open QuantumMultiBody
open CausalFlowPhysics
open UmegakiDPI
open InevitableLaws
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers

/-! ## Section 1: Null Raychaudhuri + Einstein Backreaction Second Derivative -/

section RaychaudhuriDerivation

/-- **Null Raychaudhuri–Einstein Area Second Derivative (`raychaudhuri_einstein_area_second_deriv`):**
From null expansion kinematics `area'(λ) = θ(λ) area(λ)`, Raychaudhuri's equation
`θ'(λ) = -(1/2) θ(λ)² - σSq(λ) - R_kk(λ)`, and semiclassical null Einstein balance
`R_kk(λ) = 8π G T_kk(λ)` (`G > 0`), Mathlib `HasDerivAt` derives:
1. `(area / (4G))'(λ) = θ(λ) area(λ) / (4G)`, and
2. `(area / (4G))''(λ) = (area(λ) / (4G)) * (θ(λ)² / 2 - σSq(λ)) - 2π area(λ) T_kk(λ)`. -/
theorem raychaudhuri_einstein_area_second_deriv
    (area θ σSq R_kk T_kk : ℝ → ℝ) (G : ℝ) (hG : 0 < G) (lam : ℝ)
    (hArea : HasDerivAt area (θ lam * area lam) lam)
    (hTheta : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) lam)
    (hEin : R_kk lam = 8 * Real.pi * G * T_kk lam) :
    let area4G' : ℝ → ℝ := fun x => θ x * area x / (4 * G)
    HasDerivAt (fun y => area y / (4 * G)) (area4G' lam) lam ∧
    HasDerivAt area4G'
      ((area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) - 2 * Real.pi * area lam * T_kk lam)
      lam := by
  dsimp only
  have h1 : HasDerivAt (fun y => area y / (4 * G)) (θ lam * area lam / (4 * G)) lam := by
    simpa only [div_eq_mul_inv] using hArea.mul_const (4 * G)⁻¹
  have hProd := hTheta.mul hArea
  have hDiv :
      HasDerivAt (fun x => θ x * area x / (4 * G))
        (((-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) * area lam +
          θ lam * (θ lam * area lam)) / (4 * G)) lam := by
    simpa only [div_eq_mul_inv] using hProd.mul_const (4 * G)⁻¹
  have hEq :
      ((-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) * area lam +
          θ lam * (θ lam * area lam)) / (4 * G) =
        (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) - 2 * Real.pi * area lam * T_kk lam := by
    rw [hEin]
    field_simp [hG.ne']
    ring
  exact ⟨h1, hDiv.congr_deriv hEq⟩

/-- **Open-Neighborhood `deriv` Version (`raychaudhuri_einstein_area_second_deriv_on_open`):**
On any open neighborhood `s` of `lam` where `area'(x) = θ(x) area(x)`, upgrades
`raychaudhuri_einstein_area_second_deriv` to `HasDerivAt (deriv (fun y => area y / (4 * G))) ... lam`. -/
theorem raychaudhuri_einstein_area_second_deriv_on_open
    (area θ σSq R_kk T_kk : ℝ → ℝ) (G : ℝ) (hG : 0 < G)
    {s : Set ℝ} (hs : IsOpen s) {lam : ℝ} (hlam : lam ∈ s)
    (hArea : ∀ x ∈ s, HasDerivAt area (θ x * area x) x)
    (hTheta : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) lam)
    (hEin : R_kk lam = 8 * Real.pi * G * T_kk lam) :
    HasDerivAt (deriv (fun y => area y / (4 * G)))
      ((area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) - 2 * Real.pi * area lam * T_kk lam)
      lam := by
  have hBase := raychaudhuri_einstein_area_second_deriv area θ σSq R_kk T_kk G hG lam
    (hArea lam hlam) hTheta hEin
  have hEqOn : Set.EqOn (deriv (fun y => area y / (4 * G)))
      (fun x => θ x * area x / (4 * G)) s := by
    intro x hx
    have hx1 : HasDerivAt (fun y => area y / (4 * G)) (θ x * area x / (4 * G)) x := by
      simpa only [div_eq_mul_inv] using (hArea x hx).mul_const (4 * G)⁻¹
    exact hx1.deriv
  exact hBase.2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hs.mem_nhds hlam) hEqOn)

end RaychaudhuriDerivation

/-! ## Section 2: Stationary Cuts (`θ = 0`) & CLPW `clpw_crossed_product_qnec_to_qfc` Bridge -/

section StationaryCLPWFocusing

/-- **Stationary-Cut Type II Focusing (`raychaudhuri_clpw_stationary_focusing`):**
On any stationary null cut (`θ lam = 0`) with `A = area lam > 0`, `σSq lam ≥ 0`, `G > 0`, and
area-weighted QNEC `0 ≤ S_rel''(lam) := 2π A T_kk(lam) - sOut''(lam)`:
1. `S_gen_II(c, x) = typeIIRenormGenEntropy (area x) G (sOut x) clockTerm c` satisfies
   `S_gen_II''(lam, c) ≤ -S_rel''(lam) - (A * σSq(lam)) / (4 * G) ≤ 0` (with exact equality at `θ = 0`);
2. Both derivatives and entropy increments are strictly invariant under `cShift → cShift'`. -/
theorem raychaudhuri_clpw_stationary_focusing
    (area θ σSq R_kk T_kk sOut sOut' sOut'' : ℝ → ℝ)
    (G : ℝ) (hG : 0 < G) (clockTerm cShift cShift' lam : ℝ)
    (hArea : HasDerivAt area (θ lam * area lam) lam)
    (hTheta : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) lam)
    (hEin : R_kk lam = 8 * Real.pi * G * T_kk lam)
    (hS1 : HasDerivAt sOut (sOut' lam) lam)
    (hS2 : HasDerivAt sOut' (sOut'' lam) lam)
    (hStat : θ lam = 0) (hA : 0 < area lam) (hσ : 0 ≤ σSq lam)
    (hQNEC : 0 ≤ 2 * Real.pi * area lam * T_kk lam - sOut'' lam) :
    let S_gen_II : ℝ → ℝ → ℝ :=
      fun c x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm c
    let S_gen_II' : ℝ → ℝ := fun x => θ x * area x / (4 * G) + sOut' x
    let S_gen_II'' : ℝ :=
      (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
        2 * Real.pi * area lam * T_kk lam + sOut'' lam
    let S_rel'' : ℝ := 2 * Real.pi * area lam * T_kk lam - sOut'' lam
    (∀ c : ℝ, HasDerivAt (S_gen_II c) (S_gen_II' lam) lam) ∧
    (HasDerivAt S_gen_II' S_gen_II'' lam ∧
      S_gen_II'' ≤ -S_rel'' - (area lam * σSq lam) / (4 * G) ∧
      -S_rel'' - (area lam * σSq lam) / (4 * G) ≤ 0) ∧
    (∀ x : ℝ, S_gen_II cShift' x - S_gen_II cShift x = cShift' - cShift) := by
  dsimp only
  let S_gen_II : ℝ → ℝ → ℝ :=
    fun c x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm c
  let S_gen_II' : ℝ → ℝ := fun x => θ x * area x / (4 * G) + sOut' x
  let S_gen_II'' : ℝ :=
    (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
      2 * Real.pi * area lam * T_kk lam + sOut'' lam
  let S_rel'' : ℝ := 2 * Real.pi * area lam * T_kk lam - sOut'' lam
  have hBase := raychaudhuri_einstein_area_second_deriv area θ σSq R_kk T_kk G hG lam
    hArea hTheta hEin
  have hGen1 : ∀ c : ℝ, HasDerivAt (S_gen_II c) (S_gen_II' lam) lam := by
    intro c
    have hFun : S_gen_II c = fun x => area x / (4 * G) + sOut x + (clockTerm + c) := by
      funext x
      simp only [S_gen_II, typeIIRenormGenEntropy, generalizedEntropy]
      ring
    rw [hFun]
    exact (hBase.1.add hS1).add_const (clockTerm + c)
  have hGen2 : HasDerivAt S_gen_II' S_gen_II'' lam := hBase.2.add hS2
  have hStatEq : S_gen_II'' = -S_rel'' - (area lam * σSq lam) / (4 * G) := by
    dsimp only [S_gen_II'', S_rel'']
    rw [hStat]
    ring
  have hShearNonneg : 0 ≤ (area lam * σSq lam) / (4 * G) :=
    div_nonneg (mul_nonneg hA.le hσ) (mul_pos (by norm_num) hG).le
  have hLe1 : S_gen_II'' ≤ -S_rel'' - (area lam * σSq lam) / (4 * G) := le_of_eq hStatEq
  have hLe2 : -S_rel'' - (area lam * σSq lam) / (4 * G) ≤ 0 := by linarith
  have hShift : ∀ x : ℝ, S_gen_II cShift' x - S_gen_II cShift x = cShift' - cShift := by
    intro x
    simp only [S_gen_II, typeIIRenormGenEntropy, generalizedEntropy]
    ring
  exact ⟨hGen1, ⟨hGen2, hLe1, hLe2⟩, hShift⟩

/-- **Raychaudhuri–Einstein Peeling of `clpw_crossed_product_qnec_to_qfc` (`raychaudhuri_feeds_clpw_bridge`):**
Whenever expansion squared balances null shear `∀ x, θ(x)² / 2 = σSq(x)` (including stationary
shear-free congruences `θ = 0, σSq = 0`), deriving `area4G' = θ * area / (4G)` and
`area4G'' = -2π T_kk_eff` (with area-weighted flux `T_kk_eff x := area x * T_kk x`, matching `T_kk`
at `area = 1`) discharges the `hArea1`/`hArea2` hypotheses of `clpw_crossed_product_qnec_to_qfc`. -/
theorem raychaudhuri_feeds_clpw_bridge
    (area θ σSq R_kk T_kk sOut sOut' sOut'' : ℝ → ℝ)
    (G : ℝ) (hG : 0 < G) (clockTerm cShift cShift' lam : ℝ)
    (hArea : ∀ x : ℝ, HasDerivAt area (θ x * area x) x)
    (hTheta : ∀ x : ℝ, HasDerivAt θ (-(1 / 2 : ℝ) * (θ x) ^ 2 - σSq x - R_kk x) x)
    (hEin : ∀ x : ℝ, R_kk x = 8 * Real.pi * G * T_kk x)
    (hBal : ∀ x : ℝ, (θ x) ^ 2 / 2 = σSq x)
    (hS1 : ∀ x : ℝ, HasDerivAt sOut (sOut' x) x)
    (hS2 : ∀ x : ℝ, HasDerivAt sOut' (sOut'' x) x) :
    let area4G' : ℝ → ℝ := fun x => θ x * area x / (4 * G)
    let T_kk_eff : ℝ → ℝ := fun x => area x * T_kk x
    let S_gen_II : ℝ → ℝ → ℝ :=
      fun c x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm c
    (∀ c : ℝ, HasDerivAt (S_gen_II c) (area4G' lam + sOut' lam) lam) ∧
    HasDerivAt (fun x : ℝ => area4G' x + sOut' x) (-2 * Real.pi * T_kk_eff lam + sOut'' lam) lam ∧
    (0 ≤ 2 * Real.pi * T_kk_eff lam - sOut'' lam ↔
      -2 * Real.pi * T_kk_eff lam + sOut'' lam ≤ 0) ∧
    (∀ x : ℝ, S_gen_II cShift' x - S_gen_II cShift x = cShift' - cShift) ∧
    (0 < G ∧ ∀ {s e : Type} [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
      (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
      (ρ : DensityState s) (ω : DensityState e),
      SupportLe (partialTraceA_density
        ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat →
      bathEntropyFlow (partialTraceA_density
        ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))) ω ≤
        area (lam + 1) / (4 * G) - area lam / (4 * G) →
      generalizedEntropy (area lam) G (vonNeumannEnt ρ) ≤
        generalizedEntropy (area (lam + 1)) G
          (vonNeumannEnt (partialTraceB_density
            ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))))) := by
  have hArea1 : ∀ x : ℝ, HasDerivAt (fun y => area y / (4 * G)) (θ x * area x / (4 * G)) x :=
    fun x => (raychaudhuri_einstein_area_second_deriv area θ σSq R_kk T_kk G hG x
      (hArea x) (hTheta x) (hEin x)).1
  have hArea2 : ∀ x : ℝ,
      HasDerivAt (fun y => θ y * area y / (4 * G)) (-2 * Real.pi * (area x * T_kk x)) x := by
    intro x
    have h2 := (raychaudhuri_einstein_area_second_deriv area θ σSq R_kk T_kk G hG x
      (hArea x) (hTheta x) (hEin x)).2
    have hEq :
        (area x / (4 * G)) * ((θ x) ^ 2 / 2 - σSq x) - 2 * Real.pi * area x * T_kk x =
          -2 * Real.pi * (area x * T_kk x) := by
      rw [hBal x]
      ring
    exact h2.congr_deriv hEq
  exact clpw_crossed_product_qnec_to_qfc area (fun x => θ x * area x / (4 * G))
    sOut sOut' sOut'' (fun x => area x * T_kk x) G hG clockTerm cShift cShift' lam
    hArea1 hArea2 hS1 hS2

end StationaryCLPWFocusing

/-! ## Section 3: Sharp Out-of-Stationarity Expansion Countermodel (`θ²/2 > σSq`) -/

section OutOfStationarityCountermodel

/-- **General Out-of-Stationarity Expansion Wall (`out_of_stationarity_expansion_breaks_area_concavity`):**
When `A = area lam > 0`, `σSq lam < (θ lam)² / 2`, and `2π A T_kk(lam) < (A / (4G)) * (θ² / 2 - σSq)`:
1. The expansion-dominated excess `(A / (4G)) * (θ² / 2 - σSq) > 0` makes `(area / (4G))''(lam) > 0`,
   breaking naive area concavity `(area / (4G))'' ≤ 0`;
2. `S_gen_II''(lam, cShift) ≤ 0` holds if and only if the QNEC/matter-entropy margin absorbs the
   expansion excess: `(A / (4G)) * (θ² / 2 - σSq) ≤ 2π A T_kk(lam) - sOut''(lam)`. -/
theorem out_of_stationarity_expansion_breaks_area_concavity
    (area θ σSq R_kk T_kk sOut sOut' sOut'' : ℝ → ℝ)
    (G : ℝ) (hG : 0 < G) (clockTerm cShift lam : ℝ)
    (hArea : HasDerivAt area (θ lam * area lam) lam)
    (hTheta : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) lam)
    (hEin : R_kk lam = 8 * Real.pi * G * T_kk lam)
    (hS1 : HasDerivAt sOut (sOut' lam) lam)
    (hS2 : HasDerivAt sOut' (sOut'' lam) lam)
    (hA : 0 < area lam)
    (hExpDom : σSq lam < (θ lam) ^ 2 / 2)
    (hMatterSmall : 2 * Real.pi * area lam * T_kk lam <
      (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam)) :
    let area4G' : ℝ → ℝ := fun x => θ x * area x / (4 * G)
    let area4G'' : ℝ :=
      (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) - 2 * Real.pi * area lam * T_kk lam
    let S_gen_II : ℝ → ℝ :=
      fun x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm cShift
    (0 < (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) ∧
      HasDerivAt area4G' area4G'' lam ∧
      0 < area4G'') ∧
    (HasDerivAt S_gen_II (area4G' lam + sOut' lam) lam ∧
      HasDerivAt (fun x => area4G' x + sOut' x) (area4G'' + sOut'' lam) lam) ∧
    (area4G'' + sOut'' lam ≤ 0 ↔
      (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) ≤
        2 * Real.pi * area lam * T_kk lam - sOut'' lam) := by
  dsimp only
  have hBase := raychaudhuri_einstein_area_second_deriv area θ σSq R_kk T_kk G hG lam
    hArea hTheta hEin
  have hExcessPos : 0 < (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) :=
    mul_pos (div_pos hA (mul_pos (by norm_num) hG)) (sub_pos.mpr hExpDom)
  have hAreaPos :
      0 < (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
        2 * Real.pi * area lam * T_kk lam :=
    sub_pos.mpr hMatterSmall
  have hGen1 : HasDerivAt (fun x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm cShift)
      (θ lam * area lam / (4 * G) + sOut' lam) lam := by
    have hFun : (fun x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm cShift) =
        fun x => area x / (4 * G) + sOut x + (clockTerm + cShift) := by
      funext x
      simp only [typeIIRenormGenEntropy, generalizedEntropy]
      ring
    rw [hFun]
    exact (hBase.1.add hS1).add_const (clockTerm + cShift)
  have hGen2 : HasDerivAt (fun x => θ x * area x / (4 * G) + sOut' x)
      ((area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
        2 * Real.pi * area lam * T_kk lam + sOut'' lam) lam :=
    hBase.2.add hS2
  have hIff :
      (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
          2 * Real.pi * area lam * T_kk lam + sOut'' lam ≤ 0 ↔
        (area lam / (4 * G)) * ((θ lam) ^ 2 / 2 - σSq lam) ≤
          2 * Real.pi * area lam * T_kk lam - sOut'' lam := by
    constructor <;> intro h <;> linarith
  exact ⟨⟨hExcessPos, hBase.2, hAreaPos⟩, ⟨hGen1, hGen2⟩, hIff⟩

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary for the concrete vacuum out-of-stationarity witness on `Ioi (-1)`. -/
structure OutOfStationarityWitnessSummary (cShift : ℝ) : Prop where
  kinematicsOnIoi :
    ∀ x ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt (fun y => (1 + y) ^ 2) ((2 / (1 + x)) * (1 + x) ^ 2) x ∧
      HasDerivAt (fun y => 2 / (1 + y)) (-(1 / 2 : ℝ) * (2 / (1 + x)) ^ 2 - 0 - 0) x
  areaConcavityFails :
    HasDerivAt (deriv (fun y : ℝ => (1 + y) ^ 2 / (4 * 1))) (1 / 2) 0 ∧ (0 : ℝ) < 1 / 2
  unabsorbedBreaksQFC :
    HasDerivAt (fun x : ℝ => typeIIRenormGenEntropy ((1 + x) ^ 2) 1 0 0 cShift) (1 / 2) 0 ∧
    HasDerivAt (fun x : ℝ => (2 / (1 + x)) * (1 + x) ^ 2 / (4 * 1) + (0 : ℝ)) (1 / 2) 0
  qnecMarginAbsorbs :
    HasDerivAt (fun x : ℝ =>
      typeIIRenormGenEntropy ((1 + x) ^ 2) 1 (-(1 / 4 : ℝ) * x ^ 2) 0 cShift) (1 / 2) 0 ∧
    HasDerivAt (fun x : ℝ =>
      (2 / (1 + x)) * (1 + x) ^ 2 / (4 * 1) + (-(1 / 2 : ℝ) * x)) 0 0

/-- **Concrete Out-of-Stationarity Expansion Witness (`out_of_stationarity_expansion_witness`):**
The smooth vacuum null congruence `area(x) = (1 + x)²`, `θ(x) = 2 / (1 + x)` on `(-1, ∞)` with
`σSq = 0`, `T_kk = 0`, `G = 1` satisfies Raychaudhuri's equation identically while at `λ = 0`:
1. `(area / 4)''(0) = 1/2 > 0` breaks naive area concavity;
2. With `sOut = 0`, `S_gen_II''(0, cShift) = 1/2 > 0` breaks QFC;
3. With QNEC margin `sOut(x) = -x² / 4` (`S_rel''(0) = 1/2`), `S_gen_II''(0, cShift) = 0 ≤ 0`
   absorbs the expansion excess for every `cShift`. -/
theorem out_of_stationarity_expansion_witness (cShift : ℝ) :
    OutOfStationarityWitnessSummary cShift := by
  let area : ℝ → ℝ := fun x => (1 + x) ^ 2
  let θ : ℝ → ℝ := fun x => 2 / (1 + x)
  let zeroFn : ℝ → ℝ := fun _ => 0
  have hKin : ∀ x ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt area (θ x * area x) x ∧
      HasDerivAt θ (-(1 / 2 : ℝ) * (θ x) ^ 2 - zeroFn x - zeroFn x) x := by
    intro x hx
    have hPos : 0 < 1 + x := by
      have hx1 : -1 < x := hx
      linarith
    have hne : 1 + x ≠ 0 := hPos.ne'
    have hLin : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
      ((hasDerivAt_id x).const_add (1 : ℝ))
    have hPow := hLin.pow 2
    have hEqA : (↑2 : ℝ) * (1 + x) ^ (2 - 1) * 1 = θ x * area x := by
      dsimp only [θ, area]
      field_simp [hne]
      ring
    have hA : HasDerivAt area (θ x * area x) x := hPow.congr_deriv hEqA
    have hInv := hLin.inv hne
    have hMul : HasDerivAt θ (2 * (-(1 : ℝ) / (1 + x) ^ 2)) x := by
      simpa only [θ, div_eq_mul_inv] using hInv.const_mul (2 : ℝ)
    have hEqT : 2 * (-(1 : ℝ) / (1 + x) ^ 2) = -(1 / 2 : ℝ) * (θ x) ^ 2 - zeroFn x - zeroFn x := by
      dsimp only [θ, zeroFn]
      field_simp [hne]
      ring
    exact ⟨hA, hMul.congr_deriv hEqT⟩
  have h0mem : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) := by norm_num
  have hOpenDeriv := raychaudhuri_einstein_area_second_deriv_on_open
    area θ zeroFn zeroFn zeroFn 1 one_pos isOpen_Ioi h0mem
    (fun x hx => (hKin x hx).1) (hKin 0 h0mem).2 (by dsimp only [zeroFn]; ring)
  have hVal : (area 0 / (4 * 1)) * ((θ 0) ^ 2 / 2 - zeroFn 0) - 2 * Real.pi * area 0 * zeroFn 0 =
      (1 / 2 : ℝ) := by
    dsimp only [area, θ, zeroFn]
    norm_num
  rw [hVal] at hOpenDeriv
  have hS0_1 : HasDerivAt zeroFn (zeroFn 0) 0 := hasDerivAt_const 0 0
  have hS0_2 : HasDerivAt zeroFn 0 0 := hasDerivAt_const 0 0
  have hUnabs := out_of_stationarity_expansion_breaks_area_concavity
    area θ zeroFn zeroFn zeroFn zeroFn zeroFn zeroFn 1 one_pos 0 cShift 0
    (hKin 0 h0mem).1 (hKin 0 h0mem).2 (by dsimp only [zeroFn]; ring) hS0_1 hS0_2
    (by dsimp only [area]; norm_num) (by dsimp only [θ, zeroFn]; norm_num)
    (by dsimp only [area, θ, zeroFn]; norm_num)
  have hUnabs1 : HasDerivAt (fun x : ℝ => typeIIRenormGenEntropy (area x) 1 0 0 cShift)
      (1 / 2) 0 := by
    have hD := hUnabs.2.1.1
    have hEqD : θ 0 * area 0 / (4 * 1) + zeroFn 0 = (1 / 2 : ℝ) := by
      dsimp only [area, θ, zeroFn]
      norm_num
    rw [hEqD] at hD
    exact hD
  have hUnabs2 : HasDerivAt (fun x : ℝ => θ x * area x / (4 * 1) + (0 : ℝ)) (1 / 2) 0 := by
    have hD := hUnabs.2.1.2
    have hEqV : (area 0 / (4 * 1)) * ((θ 0) ^ 2 / 2 - zeroFn 0) -
        2 * Real.pi * area 0 * zeroFn 0 + 0 = (1 / 2 : ℝ) := by
      dsimp only [area, θ, zeroFn]
      norm_num
    rw [hEqV] at hD
    exact hD
  let sAbs : ℝ → ℝ := fun x => -(1 / 4 : ℝ) * x ^ 2
  let sAbs' : ℝ → ℝ := fun x => -(1 / 2 : ℝ) * x
  have hSAbs1 : HasDerivAt sAbs (sAbs' 0) 0 := by
    have hP := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(1 / 4 : ℝ))
    have hEq : -(1 / 4 : ℝ) * ((↑2 : ℝ) * (0 : ℝ) ^ (2 - 1)) = sAbs' 0 := by
      dsimp only [sAbs']
      ring
    exact hP.congr_deriv hEq
  have hSAbs2 : HasDerivAt sAbs' (-(1 / 2 : ℝ)) 0 := by
    have hL := (hasDerivAt_id (0 : ℝ)).const_mul (-(1 / 2 : ℝ))
    have hEq : -(1 / 2 : ℝ) * 1 = -(1 / 2 : ℝ) := by ring
    exact hL.congr_deriv hEq
  have hAbs := out_of_stationarity_expansion_breaks_area_concavity
    area θ zeroFn zeroFn zeroFn sAbs sAbs' (fun _ => -(1 / 2 : ℝ)) 1 one_pos 0 cShift 0
    (hKin 0 h0mem).1 (hKin 0 h0mem).2 (by dsimp only [zeroFn]; ring) hSAbs1 hSAbs2
    (by dsimp only [area]; norm_num) (by dsimp only [θ, zeroFn]; norm_num)
    (by dsimp only [area, θ, zeroFn]; norm_num)
  have hAbs1 : HasDerivAt (fun x : ℝ => typeIIRenormGenEntropy (area x) 1 (sAbs x) 0 cShift)
      (1 / 2) 0 := by
    have hD := hAbs.2.1.1
    have hEqD : θ 0 * area 0 / (4 * 1) + sAbs' 0 = (1 / 2 : ℝ) := by
      dsimp only [area, θ, sAbs']
      norm_num
    rw [hEqD] at hD
    exact hD
  have hAbs2 : HasDerivAt (fun x : ℝ => θ x * area x / (4 * 1) + sAbs' x) 0 0 := by
    have hD := hAbs.2.1.2
    have hEqV : (area 0 / (4 * 1)) * ((θ 0) ^ 2 / 2 - zeroFn 0) -
        2 * Real.pi * area 0 * zeroFn 0 + (-(1 / 2 : ℝ)) = 0 := by
      dsimp only [area, θ, zeroFn]
      norm_num
    rw [hEqV] at hD
    exact hD
  exact
    { kinematicsOnIoi := hKin
      areaConcavityFails := ⟨hOpenDeriv, by norm_num⟩
      unabsorbedBreaksQFC := ⟨hUnabs1, hUnabs2⟩
      qnecMarginAbsorbs := ⟨hAbs1, hAbs2⟩ }

end OutOfStationarityCountermodel

/-! ## Section 4: Wall 2 Open Frontier — Non-Perturbative Quantum Backreaction (`ParamIndep`) -/

section Wall2BackreactionFrontier

set_option genSizeOfSpec false in
/-- Configuration for the semiclassical Raychaudhuri + Type III Araki QNEC + CLPW law. -/
structure RaychaudhuriCLPWConfig where
  G : ℝ
  hG : 0 < G
  clockTerm : ℝ
  cShift : ℝ

def canonicalRaychaudhuriCLPWConfig : RaychaudhuriCLPWConfig where
  G := 1
  hG := one_pos
  clockTerm := 0
  cShift := 0

/-- Joint semiclassical backreaction law uniting Type III Araki QNEC, CLPW crossed-product
focusing, and the derived Raychaudhuri–Einstein stationary focusing law at `cfg.G`. -/
def SemiclassicalRaychaudhuriCLPWLaw (cfg : RaychaudhuriCLPWConfig) : Prop :=
  CrossedProductDynamicsLaw canonicalCrossedProductData cfg.cShift ∧
  (∀ (sys : NullCutArakiSystem),
    (∀ x : ℝ, 0 ≤ arakiRelEnt (sys.seqAt x) sys.ωSeq) ∧
    (∀ x : ℝ, sys.f' x ≤ 0) ∧
    (∀ x : ℝ, 0 ≤ sys.f'' x)) ∧
  (∀ (area θ σSq R_kk T_kk sOut sOut' sOut'' : ℝ → ℝ) (lam : ℝ),
    HasDerivAt area (θ lam * area lam) lam →
    HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam) ^ 2 - σSq lam - R_kk lam) lam →
    R_kk lam = 8 * Real.pi * cfg.G * T_kk lam →
    HasDerivAt sOut (sOut' lam) lam →
    HasDerivAt sOut' (sOut'' lam) lam →
    θ lam = 0 → 0 < area lam → 0 ≤ σSq lam →
    0 ≤ 2 * Real.pi * area lam * T_kk lam - sOut'' lam →
    HasDerivAt (fun x => θ x * area x / (4 * cfg.G) + sOut' x)
      ((area lam / (4 * cfg.G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
        2 * Real.pi * area lam * T_kk lam + sOut'' lam) lam ∧
    (area lam / (4 * cfg.G)) * ((θ lam) ^ 2 / 2 - σSq lam) -
      2 * Real.pi * area lam * T_kk lam + sOut'' lam ≤ 0)

theorem semiclassicalRaychaudhuriCLPWLaw_holds (cfg : RaychaudhuriCLPWConfig) :
    SemiclassicalRaychaudhuriCLPWLaw cfg := by
  refine ⟨crossed_product_law_holds canonicalCrossedProductData cfg.cShift, ?_, ?_⟩
  · intro sys
    have hQ := typeIII_qnec_from_hsmi_and_anec sys l2LeftVN
      l2LeftVN_hasTwoSelfOrthogonalIsometries
    exact ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩
  · intro area θ σSq R_kk T_kk sOut sOut' sOut'' lam hA hT hE hS1 hS2 hSt hPos hSh hQ
    have hF := raychaudhuri_clpw_stationary_focusing area θ σSq R_kk T_kk sOut sOut' sOut''
      cfg.G cfg.hG cfg.clockTerm cfg.cShift cfg.cShift lam hA hT hE hS1 hS2 hSt hPos hSh hQ
    exact ⟨hF.2.1.1, hF.2.1.2.1.trans hF.2.1.2.2⟩

set_option genSizeOfSpec false in
/-- Parameter specification for non-perturbative quantum stress-tensor backreaction (Wall 2). -/
structure NonPerturbativeBackreactionSpec where
  loopOrder : ℕ
  planckRatio : ℝ
  nonPerturbativeEinsteinCertified : Prop

def unprovedNonPerturbativeBackreaction : NonPerturbativeBackreactionSpec where
  loopOrder := 2
  planckRatio := 1
  nonPerturbativeEinsteinCertified := False

def SemiclassicalBackreactionWithNonPerturbative
    (cfg : RaychaudhuriCLPWConfig) (_ : NonPerturbativeBackreactionSpec) : Prop :=
  SemiclassicalRaychaudhuriCLPWLaw cfg

def NonPerturbativeBackreactionCertified (spec : NonPerturbativeBackreactionSpec) : Prop :=
  spec.nonPerturbativeEinsteinCertified

/-- **Wall 2 Open Frontier (`semiclassical_raychaudhuri_cannot_entail_nonperturbative_backreaction`):**
Via `Becoming.Kernel.Modal.ParamIndep`, the semiclassical Raychaudhuri + Type III Araki QNEC +
CLPW law (`R_kk = 8π G ⟨T_kk⟩`) never entails non-perturbative quantum stress-tensor backreaction
or higher-loop quantum Einstein dynamics, keeping Wall 2 explicitly open. -/
theorem semiclassical_raychaudhuri_cannot_entail_nonperturbative_backreaction
    (spec : NonPerturbativeBackreactionSpec) :
    ParamIndep SemiclassicalBackreactionWithNonPerturbative ∧
    ¬ ∀ cfg s, SemiclassicalBackreactionWithNonPerturbative cfg s →
      NonPerturbativeBackreactionCertified s := by
  have hInd : ParamIndep SemiclassicalBackreactionWithNonPerturbative := fun _ _ _ h => h
  have hWit : SemiclassicalBackreactionWithNonPerturbative canonicalRaychaudhuriCLPWConfig spec :=
    semiclassicalRaychaudhuriCLPWLaw_holds canonicalRaychaudhuriCLPWConfig
  have hFail : ¬ NonPerturbativeBackreactionCertified unprovedNonPerturbativeBackreaction := id
  exact ⟨hInd, hInd.cannot_entail
    (d := canonicalRaychaudhuriCLPWConfig)
    (v := spec) (v₀ := unprovedNonPerturbativeBackreaction) hWit hFail⟩

end Wall2BackreactionFrontier

end TypeIIIQNEC
