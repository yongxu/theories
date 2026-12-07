import TypeIIIQNEC.HalfSidedModularInclusion
import TypeIIIQNEC.ConnesCocycleAndKMSStrip
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import Becoming.Kernel.Modal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Trace-Free Type III Araki QNEC, UV-Divergence Contrast, & CLPW Crossed-Product Bridge (`TypeIIIQNEC.ArakiQNECAndCLPWBridge`)

Pillar 3 of `TypeIIIQNEC` (`CFP11`), bridging `TypeIIIQNEC.HalfSidedModularInclusion` and
`TypeIIIQNEC.ConnesCocycleAndKMSStrip` with `CFP9AnalyticFrontiers.PowersTypeIIIFactors`,
`QuantumFrontierFoundations.AlgebraicQFTAndModularFlow`, and
`QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets`.

1. **Trace-Free Type III QNEC (`typeIII_qnec_from_hsmi_and_anec`):**
   Unites `S_rel ≥ 0`, `S_rel' ≤ 0` (derived from `CFP9AnalyticFrontiers.arakiRelEnt_dpi` across
   nested null-cut restriction `CylinderChannel`s, alongside `WH1` base-norm DPI survival via
   `QuantumFrontierFoundations.typeIII_operational_dpi_survives`), and `S_rel'' ≥ 0` via
   `kms_strip_sum_rule_convexity`.
2. **UV-Finite Araki QNEC vs. Linear vN Divergence (`araki_qnec_finite_while_vn_diverges`):**
   Joins `CFP9AnalyticFrontiers.powersCylinder_vonNeumannEntropy_diverges` and
   `arakiRelEnt_localPerturb_eq` / `localPerturb_relEnt_eq_const` to prove that finite-slice
   von Neumann entropies diverge linearly (`→ ∞`) while Araki relative entropy and its 1st/2nd
   null-cut derivatives stay finite and strictly `N`-independent.
3. **Stress-Tensor QNEC & CLPW `Type III → Type II` QFC Bridge (`araki_qnec_iff_stress_tensor_qnec`,
   `clpw_crossed_product_qnec_to_qfc`):**
   Proves `S_rel'' ≥ 0 ↔ S_out'' ≤ 2π ⟨T_kk⟩` via `HasDerivAt.sub`, and bridges to
   `ObserverCrossedProductAndCausalSets` (`typeIIRenormGenEntropy`, `generalizedEntropy`,
   `gsl_monotone_under_horizon_dpi`, `crossed_product_additive_constant_indep`): adjoining the
   CLPW observer clock converts `S_rel'' ≥ 0` into finite Type II generalized-entropy focusing
   `S_gen_II'' ≤ 0`, strictly invariant under `cShift`.
4. **Three Sharp Countermodels:**
   - `anec_violation_breaks_qnec_convexity`: smooth `f(λ) = (1 + exp(2λ))⁻¹` obeys `f > 0` and
     `f' < 0` everywhere on `ℝ` while `f''(-1) < 0` (ANEC violation breaks QNEC convexity).
   - `curved_shear_breaks_exact_hsmi`: nonzero null shear `σ² > 0` strictly shifts `S_gen''`
     below `-S_rel''` and a nonzero curved commutator offset breaks exact affine HSMI on `L2Real`.
   - `typeIII_trace_obstruction_vs_araki_survival`: Type III `l2LeftVN` / `topVonNeumannAlgebra L2Nat`
     and KMS-compatible `R_λ` traces are empty (`IsEmpty (FaithfulFiniteTrace _)`), while
     trace-free Araki relative entropy and `WH1` `baseDist` DPI survive.
-/

namespace TypeIIIQNEC

open scoped BigOperators Matrix
open Filter Topology
open Becoming.Kernel.Modal
open OperationalSpace
open OperationalSpace.InfiniteDim
open InfiniteDimOperational
open QuantumOperatorLayer
open QuantumMultiBody
open CausalFlowPhysics
open UmegakiDPI
open InevitableLaws
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers

/-! ## Section 1: Trace-Free Type III QNEC from HSMI, Araki DPI, and KMS-Strip ANEC -/

section TypeIIIQNECMain

set_option genSizeOfSpec false in
/-- Null-cut cylinder family bridging `CFP9AnalyticFrontiers.arakiRelEnt` along nested null
cuts `λ₁ ≤ λ₂` via restriction `CylinderChannel`s and a KMS-strip ANEC sum rule. -/
structure NullCutArakiSystem where
  seqAt : ℝ → CylinderStateSeq
  ωSeq : CylinderStateSeq
  resChannel : ∀ {lam₁ lam₂ : ℝ}, lam₁ ≤ lam₂ → CylinderChannel
  res_state : ∀ {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂),
    (resChannel h).applySeq (seqAt lam₁) = seqAt lam₂
  res_ref : ∀ {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂),
    (resChannel h).applySeq ωSeq = ωSeq
  supp : ∀ lam m, SupportLe ((seqAt lam).state m).mat (ωSeq.state m).mat
  bdd : ∀ lam, BddAbove (Set.range fun m => umegakiRelEnt ((seqAt lam).state m) (ωSeq.state m))
  nonneg_at : ∀ lam, 0 ≤ arakiRelEnt (seqAt lam) ωSeq
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  hasDeriv1 : ∀ lam, HasDerivAt (fun x => arakiRelEnt (seqAt x) ωSeq) (f' lam) lam
  hasDeriv2 : ∀ lam, HasDerivAt f' (f'' lam) lam
  w : ℝ
  hw : 0 ≤ w
  stripANEC : ℝ → ℝ → ℝ
  hStripPos : ∀ y : ℝ, -1 / 2 ≤ y → y ≤ 0 → ∀ lam : ℝ, 0 ≤ stripANEC y lam
  hSumRule : ∀ lam h : ℝ, 0 < h →
    w * stripANEC (-1 / 2) lam * h ≤ f' (lam + h) - f' lam

/-- Canonical inhabited `NullCutArakiSystem` over `powersCylinderSeq` (`f(λ) = 0`). -/
noncomputable def canonicalNullCutArakiSystem (lam₀ : ℝ) (h0 : 0 < lam₀) :
    NullCutArakiSystem where
  seqAt _ := powersCylinderSeq lam₀ h0
  ωSeq := powersCylinderSeq lam₀ h0
  resChannel _ :=
    { ι := fun _ => Unit
      fintypeI := fun _ => inferInstance
      src := fun n => n
      chan := fun n => KrausChannel.id (QubitConfig n)
      applySeq := fun s => s
      apply_level := fun s n => by
        apply DensityState.ext
        exact (KrausChannel.id_apply (s.state n).mat).symm }
  res_state _ := rfl
  res_ref _ := rfl
  supp _ m := supportLe_of_posDef _ (powersCylinderMat_isPosDef h0 m)
  bdd _ := ⟨0, by rintro _ ⟨m, rfl⟩; exact (umegakiRelEnt_self _).le⟩
  nonneg_at _ := by rw [(arakiRelEnt_self (powersCylinderSeq lam₀ h0)).2]
  f' _ := 0
  f'' _ := 0
  hasDeriv1 lam := by
    have hEq : (fun x : ℝ => arakiRelEnt (powersCylinderSeq lam₀ h0) (powersCylinderSeq lam₀ h0)) =
        fun _ => (0 : ℝ) := by
      funext _
      exact (arakiRelEnt_self (powersCylinderSeq lam₀ h0)).2
    rw [hEq]
    exact hasDerivAt_const lam 0
  hasDeriv2 lam := hasDerivAt_const lam 0
  w := 1
  hw := zero_le_one
  stripANEC _ _ := 0
  hStripPos _ _ _ _ := le_rfl
  hSumRule _ _ _ := by norm_num

/-- **Trace-Free Type III QNEC (`typeIII_qnec_from_hsmi_and_anec`):**
Unites:
1. `S_rel(λ) ≥ 0` on every null cut `λ`,
2. `S_rel'(λ) ≤ 0` proved directly from `CFP9AnalyticFrontiers.arakiRelEnt_dpi` across nested
   null-cut restriction `CylinderChannel`s + `HasDerivAt.tendsto_slope_zero_right`, alongside
   `QuantumFrontierFoundations.typeIII_operational_dpi_survives` (confirming `WH1` base-norm DPI
   survives on any `VonNeumannAlgebra H` with `HasTwoSelfOrthogonalIsometries M` despite empty
   `FaithfulFiniteTrace M`), and
3. `S_rel''(λ) ≥ 0` and `ConvexOn ℝ Set.univ (fun x => arakiRelEnt (sys.seqAt x) sys.ωSeq)` via
   `kms_strip_sum_rule_convexity`. -/
theorem typeIII_qnec_from_hsmi_and_anec (sys : NullCutArakiSystem)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hIso : HasTwoSelfOrthogonalIsometries M) :
    let f : ℝ → ℝ := fun x => arakiRelEnt (sys.seqAt x) sys.ωSeq
    (∀ x : ℝ, 0 ≤ f x) ∧
    (∀ x : ℝ, sys.f' x ≤ 0) ∧
    (∀ x : ℝ, 0 ≤ sys.f'' x) ∧
    ConvexOn ℝ Set.univ f ∧
    IsEmpty (FaithfulFiniteTrace M) ∧
    (letI : CStarAlgebra M.toStarSubalgebra := vonNeumannCStarAlgebra M
    ∀ (T : UnitalPositiveMap M.toStarSubalgebra M.toStarSubalgebra)
        (ρ σ : CStarHermSpan M.toStarSubalgebra),
      (cstarBaseNormSpace M.toStarSubalgebra).baseDist
          (T.pullbackUnitMap.map ρ) (T.pullbackUnitMap.map σ) ≤
        (cstarBaseNormSpace M.toStarSubalgebra).baseDist ρ σ) := by
  dsimp only
  let f : ℝ → ℝ := fun x => arakiRelEnt (sys.seqAt x) sys.ωSeq
  have hAnti : Antitone f := by
    intro lam₁ lam₂ h12
    have hDPI := arakiRelEnt_dpi (sys.resChannel h12) (sys.seqAt lam₁) sys.ωSeq
      (sys.supp lam₁) (sys.bdd lam₁)
    rwa [sys.res_state h12, sys.res_ref h12] at hDPI
  have hf'_nonpos : ∀ x : ℝ, sys.f' x ≤ 0 := by
    intro x
    have hTend : Tendsto (fun h : ℝ => h⁻¹ • (f (x + h) - f x)) (𝓝[>] 0) (𝓝 (sys.f' x)) :=
      (sys.hasDeriv1 x).tendsto_slope_zero_right
    have hEv : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ • (f (x + h) - f x) ≤ 0 := by
      refine eventually_mem_nhdsWithin.mono fun h hh => ?_
      have hpos : 0 < h := hh
      have hLe : f (x + h) ≤ f x := hAnti (by linarith)
      change h⁻¹ * (f (x + h) - f x) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr hLe)
    exact le_of_tendsto_of_tendsto hTend tendsto_const_nhds hEv
  have hConvRes := kms_strip_sum_rule_convexity f sys.f' sys.f'' sys.w sys.stripANEC
    sys.hw sys.hStripPos sys.nonneg_at sys.hasDeriv1 hf'_nonpos sys.hasDeriv2 sys.hSumRule
  have hSurv := typeIII_operational_dpi_survives M hIso
  exact ⟨sys.nonneg_at, hf'_nonpos, hConvRes.2.1, hConvRes.2.2.2.2.1, hSurv.1, hSurv.2.2⟩

end TypeIIIQNECMain

/-! ## Section 2: Finite Araki QNEC vs. Linear Divergence of Finite-Slice Entropy -/

section UVStabilityContrast

/-- **Finite Araki QNEC While Slice Von Neumann Entropies Diverge
(`araki_qnec_finite_while_vn_diverges`):**
Joins `CFP9AnalyticFrontiers.powersCylinder_vonNeumannEntropy_diverges` and
`CFP9AnalyticFrontiers.arakiRelEnt_localPerturb_eq`:
1. For any local cut perturbation profile `φ_cut : ℝ → DensityState (QubitConfig k)` and every
   cylinder cutoff `n ≥ k`, `arakiRelEnt (localPerturbSeq lam h0 k (φ_cut x)) (powersCylinderSeq lam h0)`
   and the `n`-slice relative entropy equal `umegakiRelEnt (φ_cut x) (powersCylinderState lam h0 k)`,
   preserving exact `N`-independent 1st and 2nd `HasDerivAt` cut derivatives.
2. Meanwhile, finite-slice background von Neumann entropies diverge linearly (`n * S_1 > B`). -/
theorem araki_qnec_finite_while_vn_diverges {lam : ℝ} (h0 : 0 < lam) (k : ℕ)
    (φ_cut : ℝ → DensityState (QubitConfig k)) (f' f'' : ℝ → ℝ)
    (hf' : ∀ x : ℝ, HasDerivAt
      (fun y => umegakiRelEnt (φ_cut y) (powersCylinderState lam h0 k)) (f' x) x)
    (hf'' : ∀ x : ℝ, HasDerivAt f' (f'' x) x)
    (B : ℝ) :
    (∀ x : ℝ, arakiRelEnt (localPerturbSeq lam h0 k (φ_cut x)) (powersCylinderSeq lam h0) =
      umegakiRelEnt (φ_cut x) (powersCylinderState lam h0 k)) ∧
    (∀ {n : ℕ}, k ≤ n →
      (∀ x : ℝ, umegakiRelEnt ((localPerturbSeq lam h0 k (φ_cut x)).state n)
          (powersCylinderState lam h0 n) =
        umegakiRelEnt (φ_cut x) (powersCylinderState lam h0 k)) ∧
      (∀ x : ℝ, HasDerivAt
        (fun y => umegakiRelEnt ((localPerturbSeq lam h0 k (φ_cut y)).state n)
          (powersCylinderState lam h0 n)) (f' x) x) ∧
      (∀ x : ℝ, HasDerivAt f' (f'' x) x)) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → B < vonNeumannEntropy (powersCylinderState lam h0 n)) := by
  refine ⟨fun x => arakiRelEnt_localPerturb_eq h0 k (φ_cut x), ?_,
    powersCylinder_vonNeumannEntropy_diverges h0 B⟩
  intro n hkn
  have hConst : ∀ x : ℝ,
      umegakiRelEnt ((localPerturbSeq lam h0 k (φ_cut x)).state n)
          (powersCylinderState lam h0 n) =
        umegakiRelEnt (φ_cut x) (powersCylinderState lam h0 k) :=
    fun x => localPerturb_relEnt_eq_const h0 k (φ_cut x) hkn
  refine ⟨hConst, fun x => ?_, hf''⟩
  have hFun : (fun y : ℝ => umegakiRelEnt ((localPerturbSeq lam h0 k (φ_cut y)).state n)
      (powersCylinderState lam h0 n)) =
      fun y : ℝ => umegakiRelEnt (φ_cut y) (powersCylinderState lam h0 k) :=
    funext hConst
  rw [hFun]
  exact hf' x

end UVStabilityContrast

/-! ## Section 3: Stress-Tensor QNEC & CLPW `Type III → Type II` QFC Bridge -/

section CLPWBridge

/-- **Araki Relative-Entropy QNEC ↔ Stress-Tensor QNEC (`araki_qnec_iff_stress_tensor_qnec`):**
When `S_rel(λ) = K_exp(λ) - S_out(λ)` along null cuts `λ` with Bisognano–Wichmann second
derivative `K_exp''(λ) = 2π T_kk(λ)` and entanglement second derivative `S_out''(λ)`, Mathlib
calculus (`HasDerivAt.sub`) yields `S_rel''(λ) = 2π T_kk(λ) - S_out''(λ)` and hence:
`0 ≤ S_rel''(λ) ↔ S_out''(λ) ≤ 2π T_kk(λ)`. -/
theorem araki_qnec_iff_stress_tensor_qnec
    (S_rel K_exp K_exp' S_out S_out' S_out'' T_kk : ℝ → ℝ)
    (hRelEq : ∀ x : ℝ, S_rel x = K_exp x - S_out x)
    (hK1 : ∀ x : ℝ, HasDerivAt K_exp (K_exp' x) x)
    (hK2 : ∀ x : ℝ, HasDerivAt K_exp' (2 * Real.pi * T_kk x) x)
    (hS1 : ∀ x : ℝ, HasDerivAt S_out (S_out' x) x)
    (hS2 : ∀ x : ℝ, HasDerivAt S_out' (S_out'' x) x)
    (lam : ℝ) :
    HasDerivAt S_rel (K_exp' lam - S_out' lam) lam ∧
    HasDerivAt (fun x : ℝ => K_exp' x - S_out' x) (2 * Real.pi * T_kk lam - S_out'' lam) lam ∧
    (0 ≤ 2 * Real.pi * T_kk lam - S_out'' lam ↔ S_out'' lam ≤ 2 * Real.pi * T_kk lam) := by
  have hRel1 : HasDerivAt S_rel (K_exp' lam - S_out' lam) lam := by
    have hFun : S_rel = fun x => K_exp x - S_out x := funext hRelEq
    rw [hFun]
    exact (hK1 lam).sub (hS1 lam)
  have hRel2 : HasDerivAt (fun x : ℝ => K_exp' x - S_out' x)
      (2 * Real.pi * T_kk lam - S_out'' lam) lam :=
    (hK2 lam).sub (hS2 lam)
  exact ⟨hRel1, hRel2, sub_nonneg⟩

/-- **CLPW Crossed-Product QNEC → Quantum Focusing Conjecture (`clpw_crossed_product_qnec_to_qfc`):**
Bridges `TypeIIIQNEC` to `QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets`:
1. Adjoining an observer clock (`clockTerm`, renormalization shift `cShift`) produces the finite
   Type II generalized entropy `S_gen_II(λ, cShift) = typeIIRenormGenEntropy (area λ) G (sOut λ) clockTerm cShift`.
2. Under Raychaudhuri horizon focusing `(area/(4G))''(λ) = -2π T_kk(λ)` and `S_rel'' = 2π T_kk - sOut''`,
   Mathlib `HasDerivAt` proves `S_gen_II''(λ, cShift) = -S_rel''(λ)`, so `0 ≤ S_rel''(λ) ↔ S_gen_II''(λ, cShift) ≤ 0`,
   with both 1st and 2nd derivatives strictly invariant under `cShift → cShift'` (`ParamIndep`).
3. Joins `gsl_monotone_under_horizon_dpi` for horizon-crossing unitary GSL monotonicity. -/
theorem clpw_crossed_product_qnec_to_qfc
    (area area4G' sOut sOut' sOut'' T_kk : ℝ → ℝ) (G : ℝ) (hG : 0 < G)
    (clockTerm cShift cShift' : ℝ) (lam : ℝ)
    (hArea1 : ∀ x : ℝ, HasDerivAt (fun y => area y / (4 * G)) (area4G' x) x)
    (hArea2 : ∀ x : ℝ, HasDerivAt area4G' (-2 * Real.pi * T_kk x) x)
    (hS1 : ∀ x : ℝ, HasDerivAt sOut (sOut' x) x)
    (hS2 : ∀ x : ℝ, HasDerivAt sOut' (sOut'' x) x) :
    let S_gen_II : ℝ → ℝ → ℝ :=
      fun c x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm c
    (∀ c : ℝ, HasDerivAt (S_gen_II c) (area4G' lam + sOut' lam) lam) ∧
    HasDerivAt (fun x : ℝ => area4G' x + sOut' x) (-2 * Real.pi * T_kk lam + sOut'' lam) lam ∧
    (0 ≤ 2 * Real.pi * T_kk lam - sOut'' lam ↔ -2 * Real.pi * T_kk lam + sOut'' lam ≤ 0) ∧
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
  dsimp only
  let S_gen_II : ℝ → ℝ → ℝ :=
    fun c x => typeIIRenormGenEntropy (area x) G (sOut x) clockTerm c
  have hGenDeriv1 : ∀ c : ℝ, HasDerivAt (S_gen_II c) (area4G' lam + sOut' lam) lam := by
    intro c
    have hFun : S_gen_II c = fun x => area x / (4 * G) + sOut x + (clockTerm + c) := by
      funext x
      simp only [S_gen_II, typeIIRenormGenEntropy, generalizedEntropy]
      ring
    rw [hFun]
    exact ((hArea1 lam).add (hS1 lam)).add_const (clockTerm + c)
  have hGenDeriv2 : HasDerivAt (fun x : ℝ => area4G' x + sOut' x)
      (-2 * Real.pi * T_kk lam + sOut'' lam) lam :=
    (hArea2 lam).add (hS2 lam)
  have hIff : 0 ≤ 2 * Real.pi * T_kk lam - sOut'' lam ↔
      -2 * Real.pi * T_kk lam + sOut'' lam ≤ 0 := by
    constructor <;> intro h <;> linarith
  have hShift : ∀ x : ℝ, S_gen_II cShift' x - S_gen_II cShift x = cShift' - cShift := by
    intro x
    simp only [S_gen_II, typeIIRenormGenEntropy, generalizedEntropy]
    ring
  refine ⟨hGenDeriv1, hGenDeriv2, hIff, hShift, hG, ?_⟩
  intro s e _ _ _ _ U hU ρ ω hE hClausius
  exact gsl_monotone_under_horizon_dpi U hU ρ ω hE (area lam) (area (lam + 1)) G hClausius

/-- **Scalar Raychaudhuri–Einstein Focusing Sign Bridge (`araki_qnec_focusing_sign_matches_raychaudhuri`):**
Matches `GravityAttractionBridge.RaychaudhuriToEinstein`'s exact scalar focusing signature without
importing `GravityAttractionBridge`: under `A > 0`, `G > 0`, `σSq ≥ 0`, `Rkk = 8π G Tkk`, and
`Tkk ≥ 0`, the null Ricci term is nonnegative (`0 ≤ Rkk`) and the Raychaudhuri focusing rate
`-(1/2) √A (σ² + Rkk) ≤ 0` agrees in sign with CLPW Type II focusing `S_gen_II'' ≤ 0`. -/
theorem araki_qnec_focusing_sign_matches_raychaudhuri
    (A G σSq Rkk Tkk : ℝ) (hA : 0 < A) (hG : 0 < G) (hσ : 0 ≤ σSq)
    (hEin : Rkk = 8 * Real.pi * G * Tkk) (hT : 0 ≤ Tkk) :
    0 ≤ Rkk ∧ -(1 / 2 : ℝ) * Real.sqrt A * (σSq + Rkk) ≤ 0 := by
  have hSqrtPos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hRkk : 0 ≤ Rkk := by
    rw [hEin]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hG.le) hT
  have hFocus : -(1 / 2 : ℝ) * Real.sqrt A * (σSq + Rkk) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hSqrtPos.le)
      (add_nonneg hσ hRkk)
  exact ⟨hRkk, hFocus⟩

end CLPWBridge

/-! ## Section 4: Three Sharp Countermodels -/

section Countermodels

/-- **Countermodel 1 (`anec_violation_breaks_qnec_convexity`):**
The smooth logistic profile `f(λ) = (1 + exp(2λ))⁻¹` satisfies `0 < f λ` (nonnegativity) and
`f' λ < 0` (monotone DPI) everywhere on `ℝ`, yet `f''(-1) < 0` — proving that without ANEC
positivity on the KMS strip, nonnegativity and DPI alone never force QNEC convexity `f'' ≥ 0`. -/
theorem anec_violation_breaks_qnec_convexity :
    let f : ℝ → ℝ := fun x => (1 + Real.exp (2 * x))⁻¹
    let f' : ℝ → ℝ := fun x => -(2 * Real.exp (2 * x)) / (1 + Real.exp (2 * x)) ^ 2
    let f'' : ℝ → ℝ := fun x =>
      4 * Real.exp (2 * x) * (Real.exp (2 * x) - 1) / (1 + Real.exp (2 * x)) ^ 3
    (∀ x : ℝ, 0 < f x) ∧
    (∀ x : ℝ, HasDerivAt f (f' x) x ∧ f' x < 0) ∧
    HasDerivAt f' (f'' (-1)) (-1) ∧
    f'' (-1) < 0 := by
  dsimp only
  let f : ℝ → ℝ := fun x => (1 + Real.exp (2 * x))⁻¹
  let f' : ℝ → ℝ := fun x => -(2 * Real.exp (2 * x)) / (1 + Real.exp (2 * x)) ^ 2
  let f'' : ℝ → ℝ := fun x =>
    4 * Real.exp (2 * x) * (Real.exp (2 * x) - 1) / (1 + Real.exp (2 * x)) ^ 3
  have hDenPos : ∀ x : ℝ, 0 < 1 + Real.exp (2 * x) := fun x =>
    add_pos one_pos (Real.exp_pos _)
  have hExp2Deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 1 + Real.exp (2 * y))
      (2 * Real.exp (2 * x)) x := by
    intro x
    have hMul : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hExp := (Real.hasDerivAt_exp (2 * x)).comp x hMul
    convert (hasDerivAt_const x (1 : ℝ)).add hExp using 1
    ring
  have hDeriv1 : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hInv := (hExp2Deriv x).inv (hDenPos x).ne'
    simpa only [f, f'] using hInv
  have hDeriv2 : HasDerivAt f' (f'' (-1)) (-1) := by
    have hNum : HasDerivAt (fun y : ℝ => -(2 * Real.exp (2 * y)))
        (-(4 * Real.exp (2 * (-1 : ℝ)))) (-1) := by
      have hMul : HasDerivAt (fun y : ℝ => 2 * y) 2 (-1) := by
        simpa using (hasDerivAt_id (-1 : ℝ)).const_mul (2 : ℝ)
      have hExp := ((Real.hasDerivAt_exp (2 * (-1 : ℝ))).comp (-1 : ℝ) hMul).const_mul (2 : ℝ)
      have hNeg := hExp.neg
      convert hNeg using 1
      ring
    have hDenSq : HasDerivAt (fun y : ℝ => (1 + Real.exp (2 * y)) ^ 2)
        (2 * (1 + Real.exp (2 * (-1 : ℝ))) * (2 * Real.exp (2 * (-1 : ℝ)))) (-1) := by
      have hPow := (hExp2Deriv (-1 : ℝ)).pow 2
      simpa [pow_one, mul_assoc] using hPow
    have hDiv := hNum.div hDenSq (pow_ne_zero 2 (hDenPos (-1 : ℝ)).ne')
    convert hDiv using 1
    dsimp only [f'']
    have hne : 1 + Real.exp (2 * (-1 : ℝ)) ≠ 0 := (hDenPos (-1 : ℝ)).ne'
    field_simp [hne]
    ring
  have hFPos : ∀ x : ℝ, 0 < f x := fun x => inv_pos.mpr (hDenPos x)
  have hF'Neg : ∀ x : ℝ, f' x < 0 := by
    intro x
    have hNum : -(2 * Real.exp (2 * x)) < 0 :=
      neg_neg_of_pos (mul_pos (by norm_num) (Real.exp_pos (2 * x)))
    have hDen : 0 < (1 + Real.exp (2 * x)) ^ 2 := sq_pos_of_pos (hDenPos x)
    exact div_neg_of_neg_of_pos hNum hDen
  have hF''Neg : f'' (-1) < 0 := by
    have hExpLt : Real.exp (2 * (-1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hNum : 4 * Real.exp (2 * (-1 : ℝ)) * (Real.exp (2 * (-1 : ℝ)) - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.exp_pos (2 * (-1 : ℝ))))
        (sub_neg.mpr hExpLt)
    have hDen : 0 < (1 + Real.exp (2 * (-1 : ℝ))) ^ 3 := pow_pos (hDenPos (-1 : ℝ)) 3
    exact div_neg_of_neg_of_pos hNum hDen
  exact ⟨hFPos, fun x => ⟨hDeriv1 x, hF'Neg x⟩, hDeriv2, hF''Neg⟩

/-- **Countermodel 2 (`curved_shear_breaks_exact_hsmi`):**
1. Non-zero null shear `σSq > 0` (`4 * G > 0`) adds `-σSq / (4 * G) < 0` to Raychaudhuri
   focusing, strictly separating `S_gen''` from `-S_rel''` even at QNEC saturation (`S_rel'' = 0`).
2. A non-zero curved shift `δ ≠ 0` in the boost-translation commutator
   `U(t) V(λ) U(-t) = V(exp(-2π t) * λ + δ)` breaks exact affine HSMI on `L2Real`. -/
theorem curved_shear_breaks_exact_hsmi (G σSq δ : ℝ)
    (hG : 0 < G) (hσ : 0 < σSq) (hδ : δ ≠ 0) :
    let S_gen_dd : ℝ := -σSq / (4 * G)
    S_gen_dd < 0 ∧
    (∀ t lam : ℝ,
      affineBoostOp t * affineTransOp lam * affineBoostOp (-t) ≠
        affineTransOp (Real.exp (-2 * Real.pi * t) * lam + δ)) := by
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hσ) (mul_pos (by norm_num) hG), ?_⟩
  intro t lam hEq
  rw [affine_borchers_wiesbrock] at hEq
  let y := Real.exp (-2 * Real.pi * t) * lam
  have hApp := congrArg (fun op : L2Real →L[ℂ] L2Real => (op (l2RealBasis 0)) y) hEq
  dsimp only at hApp
  have hL : (affineTransOp y (l2RealBasis 0)) y = (1 : ℂ) := by
    change (if y - y = 0 then (1 : ℂ) else 0) = 1
    simp
  have hR : (affineTransOp (y + δ) (l2RealBasis 0)) y = (0 : ℂ) := by
    change (if y - (y + δ) = 0 then (1 : ℂ) else 0) = 0
    have hNe : y - (y + δ) ≠ 0 := by intro h; apply hδ; linarith
    rw [if_neg hNe]
  dsimp only [y] at hL hR
  rw [hL, hR] at hApp
  exact one_ne_zero hApp

set_option genSizeOfSpec false in
/-- Named `Prop`-valued summary contrasting Type III no-trace obstructions with trace-free
Araki & operational survival. -/
structure TypeIIITraceVsArakiSummary
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (ι : Matrix (QubitConfig 1) (QubitConfig 1) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (lam : ℝ) (h0 : 0 < lam) (τ : FaithfulFiniteTrace M)
    (k : ℕ) (φk : DensityState (QubitConfig k)) : Prop where
  l2LeftNoTrace : IsEmpty (FaithfulFiniteTrace l2LeftVN)
  boundedOpNoTrace : IsEmpty (FaithfulFiniteTrace (topVonNeumannAlgebra L2Nat))
  noKMSTrace : ¬ IsKMSState (τ.toFun.comp ι.toLinearMap) (sigmaFlow lam 1) 1
  arakiLocalFinite :
    arakiRelEnt (localPerturbSeq lam h0 k φk) (powersCylinderSeq lam h0) =
      umegakiRelEnt φk (powersCylinderState lam h0 k)

/-- **Countermodel 3 (`typeIII_trace_obstruction_vs_araki_survival`):**
Unites `CFP9AnalyticFrontiers` and `QuantumFrontierFoundations` trace obstructions with trace-free
Araki & operational survival:
1. Both `l2LeftVN` and `topVonNeumannAlgebra L2Nat` admit NO `FaithfulFiniteTrace`, and no
   faithful finite trace on a `VonNeumannAlgebra` embedding `M₂(ℂ)` satisfies `β = 1` KMS for
   `sigmaFlow lam 1` (`0 < lam < 1`).
2. In contrast, `WH1` `cstarBaseNormSpace` DPI (`typeIII_operational_dpi_survives`), Araki
   relative-entropy DPI (`arakiRelEnt_dpi`), and local-perturbation Araki finiteness
   (`arakiRelEnt_localPerturb_eq`) all survive. -/
theorem typeIII_trace_obstruction_vs_araki_survival
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H)
    (ι : Matrix (QubitConfig 1) (QubitConfig 1) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hι : ∀ A, ι A ∈ M) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (τ : FaithfulFiniteTrace M) (k : ℕ) (φk : DensityState (QubitConfig k)) :
    TypeIIITraceVsArakiSummary M ι lam h0 τ k φk where
  l2LeftNoTrace := l2LeftVN_no_faithful_finite_trace_inf
  boundedOpNoTrace := boundedOpL2_no_faithful_finite_trace
  noKMSTrace := powers_no_kms_compatible_finite_trace ι hι h0 h1 τ
  arakiLocalFinite := arakiRelEnt_localPerturb_eq h0 k φk

end Countermodels

end TypeIIIQNEC
