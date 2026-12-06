import QuantumDeepFoundations
import CrossScaleUnification
import Becoming.Kernel.Modal

/-!
# Tier-1 Quantum Foundations ↔ Three-Mother-Pillar Bridge (`Tier1UnifiedSpine.QuantumFoundationsBridge`)

Row `UNIFY1` (order: `215`, Phase 1 `EXACT_LEAN=0` uncompiled text queued for Solo `-j 1` Slot 8).
Formally connects Pillar 4 (`QuantumDeepFoundations`, Row `CFP7`) to Pillar 2
(`CrossScaleUnification` + `CS3` `MeasureLedger` / `WindowOrder` / `GeometricCapacity` / `ExteriorCAR`)
with zero `UniversalKernel` imports, zero retired compatibility shells, zero `sorry`, and Lean 4's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

1. **Continuous PBR Mutual Singularity → Two-Sided Infinite `MeasureLedger` KL Divergence vs.
   Coarse Markov-Kernel DPI Blindness (`mutuallySingular_prob_implies_klDiv_top_both`,
   `pbr_measure_kl_top_vs_markovKernel_blindness`,
   `pbr_continuous_vs_single_copy_epistemic_wall`):**
   - Proves that any pair of mutually singular probability measures `μ₀ ⟂ₘ μ₁` on an arbitrary
     `[MeasurableSpace Λ]` forces BOTH `InformationTheory.klDiv μ₀ μ₁ = ⊤` and
     `InformationTheory.klDiv μ₁ μ₀ = ⊤` (using both `[IsProbabilityMeasure]` instances explicitly).
   - Connects `pbr_general_angle_measure_mutuallySingular` (`t ∈ (0, 1]`) directly to
     `CrossScaleUnification.measure_markovKernel_dpi_blindness`: while `n`-copy Born reproduction
     forces `klDiv M.μ₀ M.μ₁ = ⊤` and `klDiv M.μ₁ M.μ₀ = ⊤`, any coarse Markov kernel `κ`
     collapsing `klDiv (κ ∘ₘ M.μ₀) (κ ∘ₘ M.μ₁) = 0` permanently blinds every downstream kernel `τ`.
   - Contrasts this with the explicit atomless Lebesgue `[0, 1]` single-copy boundary wall
     (`single_copy_continuous_epistemic_overlap_possible`, continuous overlap `1 / 2`).
2. **Real `Y ⊗ Y` Local-Tomography Blindness as a `WindowOrder` `FiberSplit` vs. `d ≥ 3` Complex
   Reconstruction (`realLocalTomoWindow`, `real_local_tomography_window_fiberSplit`,
   `real_local_tomography_coarsen_and_complex_selection`):**
   - Seats `real_two_qubit_y_tensor_y_blind_witness` directly inside `CrossScaleUnification`'s
     0D `WindowOrder` (`FiberSplit realLocalTomoWindow realHiddenCorrelationTarget`), proving via
     `fiberSplit_coarsen` and `agree_refutes_closed_cert` that every coarser local window inherits
     blindness to `realSigmaYTensorSigmaY`, whereas `local_tomography_selects_complex` (`r = 2`)
     and `dim_two_nonborn_wall_vs_busch_highdim` (`d ≥ 3`) close local tomography uniquely in ℂ.
3. **Relativistic `MicrocausalityNet` Spacelike No-Signaling as a `WindowOrder` Invariant
   (`regionExpWindow`, `microcausality_spacelike_window_agree`,
   `microcausality_spacelike_coarsen_blind`):**
   - Proves that any local CPTP Kraus channel `Φ` in region `R₁` leaves the spacelike observable
     window `regionExpWindow net R₂` identically unchanged, so any global property `P` splitting
     `ρ` from `Φ.applyDensity ρ` induces a `FiberSplit` persisting along every coarser window `q₂`
     and refuting every `regionExpWindow net R₂`-closed classifier.
4. **Spatial CSL `ℓ²(ℕ, ℂ)` Base-Norm DPI Contrasted with `W₁`/KL Window Separation & Curvature
   (`csl_baseDist_dpi_vs_w1_kl_coupling`, `QuantumFoundationsBridgeWitness`,
   `quantum_foundations_bridge_synthesis`):**
   - Couples `QuantumDeepFoundations`'s infinite-dimensional `ℓ²(ℕ, ℂ)` CSL base-norm contraction
     (`spatialDephase_contracts_l2Nat_baseDist`) directly beside `CS3`'s cross-pillar `W₁`-vs-TV
     KL witness (`w1_tv_window_split_coarsens_to_kl_witness`), `MeanWidthCapacity` intersecting-hull
     submodularity (+ disjoint break), `CAT(0)` CN identity vs `S²` curvature break, and 0-axiom
     `ℤ` `ExteriorCAR`.

**Explicit Scope & Non-Entailments (`AGENTS.md` Rule 2):**
- Phase 1 text is uncompiled (`EXACT_LEAN=0`) awaiting Solo `-j 1` Slot 8 compilation after
  `CFP7` (Slot 2) and `CS3` (Slot 3) land.
- Not proved here: interacting Haag–Kastler / Type III QFT nets, curved-spacetime quantum gravity,
  empirical calibration of `(lam, rC, dx)` or preparation independence on physical labs, or any
  normative commitment (`向〔生〕`).
-/

namespace Tier1UnifiedSpine

open scoped Matrix Kronecker BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory
open Becoming.Kernel.Modal
open ScaleRenormalization.RenormalizationCore
open QuantumOperatorLayer
open QuantumOnticFoundations
open CausalSpaceProjection
open InfiniteDimOperational
open QuantumDeepFoundations
open CrossScaleUnification

/-! ## Section 1: Continuous PBR Mutual Singularity ↔ `MeasureLedger` KL & Markov-Kernel Blindness -/

/-- **Two-Sided Mutual Singularity Forces Infinite KL Divergence
(`mutuallySingular_prob_implies_klDiv_top_both`):**
On any measurable space `[MeasurableSpace Λ]` (zero `StandardBorelSpace`), two mutually singular
probability measures `μ₀ ⟂ₘ μ₁` fail both `μ₀ ≪ μ₁` and `μ₁ ≪ μ₀`, forcing
`klDiv μ₀ μ₁ = ⊤ ∧ klDiv μ₁ μ₀ = ⊤`. -/
theorem mutuallySingular_prob_implies_klDiv_top_both {Λ : Type*} [MeasurableSpace Λ]
    (μ₀ μ₁ : Measure Λ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hSing : μ₀ ⟂ₘ μ₁) :
    InformationTheory.klDiv μ₀ μ₁ = ⊤ ∧ InformationTheory.klDiv μ₁ μ₀ = ⊤ := by
  obtain ⟨T, hT_meas, hμ₀T, hμ₁Tc⟩ := hSing
  constructor
  · by_contra hNeTop
    have hAC : μ₀ ≪ μ₁ := (InformationTheory.klDiv_ne_top_iff.mp hNeTop).1
    have hμ₀Tc : μ₀ Tᶜ = 0 := hAC hμ₁Tc
    have hUniv : μ₀ Set.univ = 0 := by
      rw [← Set.union_compl_self T, measure_union disjoint_compl_right hT_meas.compl,
        hμ₀T, hμ₀Tc, add_zero]
    have hOne : μ₀ Set.univ = 1 := measure_univ
    rw [hOne] at hUniv
    exact one_ne_zero hUniv
  · by_contra hNeTop
    have hAC : μ₁ ≪ μ₀ := (InformationTheory.klDiv_ne_top_iff.mp hNeTop).1
    have hμ₁T : μ₁ T = 0 := hAC hμ₀T
    have hUniv : μ₁ Set.univ = 0 := by
      rw [← Set.union_compl_self T, measure_union disjoint_compl_right hT_meas.compl,
        hμ₁T, hμ₁Tc, add_zero]
    have hOne : μ₁ Set.univ = 1 := measure_univ
    rw [hOne] at hUniv
    exact one_ne_zero hUniv

/-- **PBR Ontic Singularity (`klDiv = ⊤`) vs. Coarse Markov-Kernel DPI Blindness
(`pbr_measure_kl_top_vs_markovKernel_blindness`):**
For every PBR amplitude ratio `t ∈ (0, 1]`, there exist `n > 0` and an orthogonal projector family
`P` such that any `[MeasurableSpace Λ]` `MeasureOnticModel` reproducing the `n`-copy Born table
has both `klDiv M.μ₀ M.μ₁ = ⊤ ∧ klDiv M.μ₁ M.μ₀ = ⊤` (with zero Radon–Nikodym overlap wrt
`M.μ₀ + M.μ₁`), yet any coarse Markov kernel `κ` collapsing `klDiv (κ ∘ₘ M.μ₀) (κ ∘ₘ M.μ₁) = 0`
permanently blinds every downstream Markov kernel `τ` via `measure_markovKernel_dpi_blindness`. -/
theorem pbr_measure_kl_top_vs_markovKernel_blindness (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type) [MeasurableSpace Λ] (M : MeasureOnticModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet t (fun i => decide (x i = 1)))
            (pbrProdKet_norm t _)).mat).trace.re) →
        ((InformationTheory.klDiv M.μ₀ M.μ₁ = ⊤ ∧ InformationTheory.klDiv M.μ₁ M.μ₀ = ⊤) ∧
          ∫⁻ l, min (M.μ₀.rnDeriv (M.μ₀ + M.μ₁) l) (M.μ₁.rnDeriv (M.μ₀ + M.μ₁) l)
            ∂(M.μ₀ + M.μ₁) = 0) ∧
        (∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
          (κ : Kernel Λ β) [IsMarkovKernel κ]
          (τ : Kernel β γ) [IsMarkovKernel τ],
          InformationTheory.klDiv (κ ∘ₘ M.μ₀) (κ ∘ₘ M.μ₁) = 0 →
          InformationTheory.klDiv (τ ∘ₘ (κ ∘ₘ M.μ₀)) (τ ∘ₘ (κ ∘ₘ M.μ₁)) = 0) := by
  obtain ⟨n, P, hn, hP, hSingAll⟩ := pbr_general_angle_measure_mutuallySingular t ht0 ht1
  refine ⟨n, P, hn, hP, fun Λ _ M hRep => ?_⟩
  have hSing : M.μ₀ ⟂ₘ M.μ₁ := hSingAll Λ M hRep
  haveI : IsProbabilityMeasure M.μ₀ := M.μ₀_prob
  haveI : IsProbabilityMeasure M.μ₁ := M.μ₁_prob
  refine ⟨⟨mutuallySingular_prob_implies_klDiv_top_both M.μ₀ M.μ₁ hSing,
      measure_rnDeriv_sum_overlap_zero_of_mutuallySingular M.μ₀ M.μ₁ hSing⟩, ?_⟩
  intro β γ _ _ κ _ τ _ hZero
  exact measure_markovKernel_dpi_blindness κ τ M.μ₀ M.μ₁ hZero

/-- **Continuous PBR Exclusion Contrasted with Single-Copy Atomless Epistemic Overlap
(`pbr_continuous_vs_single_copy_epistemic_wall`):**
Pairs `n`-copy `klDiv = ⊤` PBR exclusion at `t = 1` directly against the `n = 1` continuous
atomless Lebesgue countermodel (`epistemicMu0`, `epistemicMu1`) having overlap `1 / 2 > 0`
and reproducing single-copy Pauli-`Z` and Pauli-`X` Born statistics. -/
theorem pbr_continuous_vs_single_copy_epistemic_wall :
    (¬ (epistemicMu0 ⟂ₘ epistemicMu1) ∧
      ∫⁻ x, min (epistemicMu0.rnDeriv unitIntervalMeasure x)
        (epistemicMu1.rnDeriv unitIntervalMeasure x) ∂unitIntervalMeasure = ENNReal.ofReal (1 / 2)) ∧
    (∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type) [MeasurableSpace Λ] (M : MeasureOnticModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet 1 (fun i => decide (x i = 1)))
            (pbrProdKet_norm 1 _)).mat).trace.re) →
        InformationTheory.klDiv M.μ₀ M.μ₁ = ⊤ ∧ InformationTheory.klDiv M.μ₁ M.μ₀ = ⊤) := by
  obtain ⟨n, P, hn, hP, hAll⟩ := pbr_measure_kl_top_vs_markovKernel_blindness 1 one_pos (le_refl 1)
  exact ⟨single_copy_continuous_epistemic_overlap_possible.1,
    ⟨n, P, hn, hP, fun Λ _ M hRep => (hAll Λ M hRep).1.1⟩⟩

/-! ## Section 2: Real Local-Tomography Blindness as `WindowOrder` `FiberSplit` vs. `d ≥ 3` Complex Selection -/

/-- Observation window mapping a two-qubit real state to all real symmetric local product
expectation values `Tr((A ⊗ B) ρ)`. -/
def realLocalTomoWindow (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    RealSymMat (Fin 2) × RealSymMat (Fin 2) → ℝ :=
  fun AB => ((AB.1.val ⊗ₖ AB.2.val) * ρ).trace

/-- Global anti-symmetric correlation predicate matching `realBlindStatePlus` on `Y ⊗ Y`. -/
def realHiddenCorrelationTarget (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Prop :=
  (realSigmaYTensorSigmaY * ρ).trace = (realSigmaYTensorSigmaY * realBlindStatePlus).trace

/-- **Real Local Tomography Splits the `Y ⊗ Y` Fiber (`real_local_tomography_window_fiberSplit`):**
`realBlindStatePlus` and `realBlindStateMinus` agree on every real symmetric product observable
(`realLocalTomoWindow`) while splitting `realHiddenCorrelationTarget`, so no `realLocalTomoWindow`-
closed classifier can decide `realHiddenCorrelationTarget`. -/
theorem real_local_tomography_window_fiberSplit :
    FiberSplit realLocalTomoWindow realHiddenCorrelationTarget ∧
    ∀ cert : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → Prop,
      Closed (fun ρ₁ ρ₂ => realLocalTomoWindow ρ₁ = realLocalTomoWindow ρ₂) cert →
      ¬ ((∀ ρ, realHiddenCorrelationTarget ρ → cert ρ) ∧
          (∀ ρ, cert ρ → realHiddenCorrelationTarget ρ)) := by
  have hWinEq : realLocalTomoWindow realBlindStatePlus = realLocalTomoWindow realBlindStateMinus := by
    funext AB
    exact real_two_qubit_y_tensor_y_blind_witness.2.1 AB.1 AB.2
  have hYes : realHiddenCorrelationTarget realBlindStatePlus := rfl
  have hNo : ¬ realHiddenCorrelationTarget realBlindStateMinus :=
    fun h => real_two_qubit_y_tensor_y_blind_witness.2.2 h.symm
  refine ⟨⟨realBlindStatePlus, realBlindStateMinus, hWinEq, hYes, hNo⟩, fun cert hCl => ?_⟩
  exact (agree_refutes_closed_cert
    (Agree := fun ρ₁ ρ₂ => realLocalTomoWindow ρ₁ = realLocalTomoWindow ρ₂)
    (PropU := realHiddenCorrelationTarget)
    hWinEq hYes hNo cert hCl).2.2

/-- **Coarsening Persistence & `d ≥ 3` Complex Selection
(`real_local_tomography_coarsen_and_complex_selection`):**
Any coarser observation window `q₂` factoring through `realLocalTomoWindow` inherits the exact
`FiberSplit` via `CrossScaleUnification.fiberSplit_coarsen`, whereas arbitrary-dimension local
tomography (`d₁, d₂ ≥ 2`) uniquely selects complex rank `r = 2` and `d ≥ 3` Busch POVM additivity
yields a unique Born `DensityState (Fin d)` (contrasted with the `d = 2` non-Born projector wall). -/
theorem real_local_tomography_coarsen_and_complex_selection
    {Q₂ : Type} (q₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ → Q₂)
    (hFactor : ∀ ρ₁ ρ₂, realLocalTomoWindow ρ₁ = realLocalTomoWindow ρ₂ → q₂ ρ₁ = q₂ ρ₂)
    (r d₁ d₂ d : ℕ) (hr : 1 ≤ r) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (hd : 3 ≤ d)
    (m : EffectProbabilityMeasure (Fin d)) :
    FiberSplit q₂ realHiddenCorrelationTarget ∧
    (tomoDim r (d₁ * d₂) = tomoDim r d₁ * tomoDim r d₂ ↔ r = 2) ∧
    (∃! ρ : DensityState (Fin d),
      ∀ E : Matrix (Fin d) (Fin d) ℂ, IsEffectMatrix E → m.eval E = (ρ.mat * E).trace.re) :=
  ⟨fiberSplit_coarsen hFactor real_local_tomography_window_fiberSplit.1,
   local_tomography_selects_complex r d₁ d₂ hr hd₁ hd₂,
   (dim_two_nonborn_wall_vs_busch_highdim hd m).2⟩

/-! ## Section 3: Relativistic `MicrocausalityNet` Spacelike No-Signaling as a `WindowOrder` Invariant -/

/-- Local expectation-value observation window attached to causal region `R` of `MicrocausalityNet`. -/
noncomputable def regionExpWindow {Reg n : Type} [Fintype n] [DecidableEq n]
    (net : MicrocausalityNet Reg n) (R : Reg) (σ : DensityState n) :
    { B : Matrix n n ℂ // B ∈ net.alg R } → ℂ :=
  fun B => (σ.mat * B.val).trace

/-- **Spacelike Window Agreement (`microcausality_spacelike_window_agree`):**
Any local CPTP Kraus channel `Φ` localized in `R₁` produces the exact same `regionExpWindow net R₂`
reading as the untouched state `ρ` whenever `net.Spacelike R₁ R₂`. -/
theorem microcausality_spacelike_window_agree {Reg n ι : Type}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (net : MicrocausalityNet Reg n) {R₁ R₂ : Reg} (hSpace : net.Spacelike R₁ R₂)
    (Φ : KrausChannel ι n n) (hLoc : IsLocalKrausChannel net R₁ Φ)
    (ρ : DensityState n) :
    regionExpWindow net R₂ (Φ.applyDensity ρ) = regionExpWindow net R₂ ρ := by
  funext B
  exact microcausality_expectation_no_signaling net hSpace Φ hLoc ρ B.property

/-- **Spacelike No-Signaling Coarsening Blindness (`microcausality_spacelike_coarsen_blind`):**
If a global property `P` separates `ρ` from a spacelike local Kraus update `Φ.applyDensity ρ`,
then `P` splits the fibre of `regionExpWindow net R₂` AND every coarser window `q₂` factoring
through `regionExpWindow net R₂`, refuting every `regionExpWindow net R₂`-closed classifier. -/
theorem microcausality_spacelike_coarsen_blind {Reg n ι Q₂ : Type}
    [Fintype n] [DecidableEq n] [Fintype ι]
    (net : MicrocausalityNet Reg n) {R₁ R₂ : Reg} (hSpace : net.Spacelike R₁ R₂)
    (Φ : KrausChannel ι n n) (hLoc : IsLocalKrausChannel net R₁ Φ)
    (ρ : DensityState n) {P : DensityState n → Prop}
    (hYes : P ρ) (hNo : ¬ P (Φ.applyDensity ρ))
    (q₂ : DensityState n → Q₂)
    (hFactor : ∀ σ₁ σ₂, regionExpWindow net R₂ σ₁ = regionExpWindow net R₂ σ₂ → q₂ σ₁ = q₂ σ₂) :
    FiberSplit (regionExpWindow net R₂) P ∧
    FiberSplit q₂ P ∧
    ∀ cert : DensityState n → Prop,
      Closed (fun σ₁ σ₂ => regionExpWindow net R₂ σ₁ = regionExpWindow net R₂ σ₂) cert →
      ¬ ((∀ σ, P σ → cert σ) ∧ (∀ σ, cert σ → P σ)) := by
  have hAgree : regionExpWindow net R₂ ρ = regionExpWindow net R₂ (Φ.applyDensity ρ) :=
    (microcausality_spacelike_window_agree net hSpace Φ hLoc ρ).symm
  have hSplit : FiberSplit (regionExpWindow net R₂) P := ⟨ρ, Φ.applyDensity ρ, hAgree, hYes, hNo⟩
  refine ⟨hSplit, fiberSplit_coarsen hFactor hSplit, fun cert hCl => ?_⟩
  exact (agree_refutes_closed_cert
    (Agree := fun σ₁ σ₂ => regionExpWindow net R₂ σ₁ = regionExpWindow net R₂ σ₂)
    (PropU := P) hAgree hYes hNo cert hCl).2.2

/-! ## Section 4: Spatial CSL `ℓ²(ℕ, ℂ)` DPI Contrasted with `CS3` `W₁`/KL Coupling & Geometric Capacity -/

/-- Named coupling structure pairing `CFP7` infinite-dimensional spatial CSL base-norm DPI with
`CS3`'s cross-pillar `W₁`→`WindowOrder`→`KL` separation and `S²` curvature break. -/
structure CslVsW1Coupling (cfg : QuantumDeepConfig)
    {Q : Type} [DecidableEq Q] (q : FiniteProb.FinDist (Fin 6) → Q) (ν : Bool → ℝ) : Prop where
  cslBaseDistContract :
    ∀ σ τ : CStarHermSpan BoundedOpL2,
      (cstarBaseNormSpace BoundedOpL2).baseDist
        ((spatialDephaseMap cfg.csl cfg.tObs cfg.htObs.le).map σ)
        ((spatialDephaseMap cfg.csl cfg.tObs cfg.htObs.le).map τ) ≤
      (cstarBaseNormSpace BoundedOpL2).baseDist σ τ
  w1WindowFiberSplit : FiberSplit q (fun μ => w1PathDist pathP0 μ ≤ 1)
  w1KlZeroCoarsePosTarget :
    ∃ μ : Bool → ℝ, ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ μ ∧
      ProbabilityCore.klDiv (Finset.univ.image (fun b => q (w1Pair b)))
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun b => q (w1Pair b)) μ)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun b => q (w1Pair b)) ν) = 0 ∧
      0 < ProbabilityCore.klDiv (Finset.univ.image w1NearBool)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ w1NearBool μ)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ w1NearBool ν)
  sphereS2BreaksCat0 :
    (1 / 2 : ℝ) * (sphereDist spherePtZ spherePtX) ^ 2 +
      (1 / 2 : ℝ) * (sphereDist spherePtZ spherePtY) ^ 2 -
      (1 / 4 : ℝ) * (sphereDist spherePtX spherePtY) ^ 2 <
    (sphereDist spherePtZ spherePtM) ^ 2

/-- **Spatial CSL Base-Norm DPI Coupled to `CS3` `W₁`→`WindowOrder`→`KL` Separation
(`csl_baseDist_dpi_vs_w1_kl_coupling`):**
Joins `CFP7`'s coupled spatial CSL base-norm contraction on `B(ℓ²(ℕ, ℂ))` directly beside `CS3`'s
cross-pillar `w1_tv_window_split_coarsens_to_kl_witness` and `S²` curvature counter-witness. -/
theorem csl_baseDist_dpi_vs_w1_kl_coupling (cfg : QuantumDeepConfig)
    {Q : Type} [DecidableEq Q] (q : FiniteProb.FinDist (Fin 6) → Q)
    (hFactor : ∀ μ ν, FiniteProb.tvDist pathP0 μ = FiniteProb.tvDist pathP0 ν → q μ = q ν)
    (ν : Bool → ℝ) (hν : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ ν) :
    CslVsW1Coupling cfg q ν where
  cslBaseDistContract := spatialDephase_contracts_l2Nat_baseDist cfg.csl cfg.tObs cfg.htObs.le
  w1WindowFiberSplit := (w1_tv_window_split_coarsens_to_kl_witness q hFactor ν hν).1
  w1KlZeroCoarsePosTarget := (w1_tv_window_split_coarsens_to_kl_witness q hFactor ν hν).2
  sphereS2BreaksCat0 := sphere_s2_breaks_cat0_cn_inequality.2.2

/-- Compact cross-pillar witness holding the four proved Pillar 4 ↔ Pillar 2 bridge deductions
(continuous PBR `klDiv = ⊤` vs. Markov-kernel DPI, real `Y ⊗ Y` `WindowOrder` `FiberSplit`,
relativistic `bipartiteDiamondNet` spacelike window invariance + Bell CHSH `> 2`, and `CS3`
`MeanWidthCapacity` + `W₁` + `CAT(0)` + 0-axiom `ℤ` `ExteriorCAR`). -/
structure QuantumFoundationsBridgeWitness (cfg : QuantumDeepConfig) : Prop where
  pbrKlTopVsKernelBlind :
    ∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type) [MeasurableSpace Λ] (M : MeasureOnticModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet cfg.t (fun i => decide (x i = 1)))
            (pbrProdKet_norm cfg.t _)).mat).trace.re) →
        (InformationTheory.klDiv M.μ₀ M.μ₁ = ⊤ ∧ InformationTheory.klDiv M.μ₁ M.μ₀ = ⊤) ∧
        (∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
          (κ : Kernel Λ β) [IsMarkovKernel κ]
          (τ : Kernel β γ) [IsMarkovKernel τ],
          InformationTheory.klDiv (κ ∘ₘ M.μ₀) (κ ∘ₘ M.μ₁) = 0 →
          InformationTheory.klDiv (τ ∘ₘ (κ ∘ₘ M.μ₀)) (τ ∘ₘ (κ ∘ₘ M.μ₁)) = 0)
  realLocalTomoFiberSplit : FiberSplit realLocalTomoWindow realHiddenCorrelationTarget
  complexSelection :
    ∀ r : ℕ, 1 ≤ r →
      (tomoDim r (cfg.d₁ * cfg.d₂) = tomoDim r cfg.d₁ * tomoDim r cfg.d₂ ↔ r = 2)
  bipartiteSpacelikeWindowAgree :
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ∀ ρ : DensityState (Fin 2 × Fin 2),
      regionExpWindow bipartiteDiamondNet .right (leftBitFlipChannel.applyDensity ρ) =
        regionExpWindow bipartiteDiamondNet .right ρ
  cslAndGeometricCapacity :
    (∀ σ τ : CStarHermSpan BoundedOpL2,
      (cstarBaseNormSpace BoundedOpL2).baseDist
        ((spatialDephaseMap cfg.csl cfg.tObs cfg.htObs.le).map σ)
        ((spatialDephaseMap cfg.csl cfg.tObs cfg.htObs.le).map τ) ≤
      (cstarBaseNormSpace BoundedOpL2).baseDist σ τ) ∧
    (∀ {d : Nat} (dirs : Finset (Fin d → ℝ)) (A B : Finset (Fin d → ℝ)),
      (∃ p, InConvexHull A p ∧ InConvexHull B p) →
      meanWidth dirs (A ∪ B) + meanWidth dirs (A ∩ B) ≤ meanWidth dirs A + meanWidth dirs B) ∧
    (∀ m : Nat, ExteriorCARLaw m)

/-- **Quantum Foundations ↔ Geometric Capacity Bridge Synthesis
(`quantum_foundations_bridge_synthesis`):**
Constructs `QuantumFoundationsBridgeWitness cfg` for every admissible `cfg : QuantumDeepConfig`,
including the direct `bipartiteDiamondNet` spacelike `regionExpWindow` invariance proof. -/
theorem quantum_foundations_bridge_synthesis (cfg : QuantumDeepConfig) :
    QuantumFoundationsBridgeWitness cfg where
  pbrKlTopVsKernelBlind := by
    obtain ⟨n, P, hn, hP, hAll⟩ :=
      pbr_measure_kl_top_vs_markovKernel_blindness cfg.t cfg.ht0 cfg.ht1
    exact ⟨n, P, hn, hP, fun Λ _ M hRep => ⟨(hAll Λ M hRep).1.1, (hAll Λ M hRep).2⟩⟩
  realLocalTomoFiberSplit := real_local_tomography_window_fiberSplit.1
  complexSelection := fun r hr =>
    local_tomography_selects_complex r cfg.d₁ cfg.d₂ hr cfg.hd₁ cfg.hd₂
  bipartiteSpacelikeWindowAgree := by
    refine ⟨microcausality_entangled_bell_no_signaling_wall.2.1, fun ρ => ?_⟩
    funext B
    rcases B with ⟨matB, B₀, rfl⟩
    exact microcausality_entangled_bell_no_signaling_wall.2.2 ρ B₀
  cslAndGeometricCapacity :=
    ⟨spatialDephase_contracts_l2Nat_baseDist cfg.csl cfg.tObs cfg.htObs.le,
     @meanWidth_intersecting_hull_submodular,
     exterior_car_holds⟩

end Tier1UnifiedSpine
