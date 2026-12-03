import InevitableLaws

/-! Standalone CFP3 statement contracts. These types are inputs to verification,
not outputs of the build. Keep changes to them subject to separate review. -/

open InevitableLaws QuantumOperatorLayer QuantumMultiBody OperationalSpace
open OperationalSpace.Models.QuantumL3 OperationalSpace.DonskerVaradhan
open CausalFlowPhysics UmegakiDPI LayerJoins Filter Set MeasureTheory
open scoped Matrix Kronecker BigOperators Topology

/-! ## Module 1: WaveParticleComplementarity -/

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e),
    2 * ‖((stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity
        CausalFlowPhysics.ketPlusState).mat 0 1‖ =
      fringeVisibility V ω :=
  @InevitableLaws.fringeVisibility_eq_twice_offdiag

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (E_det : Effect (quantumBaseNormSpace e)),
    (E_det.eval (densityToState (detectorState V hV ω 0)) +
      E_det.complement.eval (densityToState (detectorState V hV ω 1))) / 2 ≤
      (1 + pathDistinguishability V hV ω) / 2 :=
  @InevitableLaws.detector_guessing_probability_le

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (χ₀ χ₁ : e → ℂ) (h₀ : star χ₀ ⬝ᵥ χ₀ = 1) (h₁ : star χ₁ ⬝ᵥ χ₁ = 1),
    traceDist (pureKetDensity χ₀ h₀) (pureKetDensity χ₁ h₁) =
      Real.sqrt (1 - ‖star χ₁ ⬝ᵥ χ₀‖ ^ 2) :=
  @InevitableLaws.pure_ket_traceDist_eq_sqrt

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i))
    (χ : e → ℂ) (hχ : star χ ⬝ᵥ χ = 1),
    fringeVisibility V (pureKetDensity χ hχ) ^ 2 +
      pathDistinguishability V hV (pureKetDensity χ hχ) ^ 2 = 1 :=
  @InevitableLaws.pure_detector_wave_particle_equality

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e),
    pathDistinguishability V hV ω ≤ Real.sqrt (1 - fringeVisibility V ω ^ 2) ∧
      fringeVisibility V ω ^ 2 ≤ 1 :=
  @InevitableLaws.pathDistinguishability_le_sqrt

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e),
    fringeVisibility V ω ^ 2 + pathDistinguishability V hV ω ^ 2 ≤ 1 :=
  @InevitableLaws.englert_wave_particle_inequality

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (_ : pathDistinguishability V hV ω = 1),
    fringeVisibility V ω = 0 :=
  @InevitableLaws.full_which_way_kills_interference

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (_ : fringeVisibility V ω = 1),
    pathDistinguishability V hV ω = 0 ∧ detectorState V hV ω 0 = detectorState V hV ω 1 :=
  @InevitableLaws.full_interference_forbids_which_way

example :
    let ω := DensityState.maxMixed (Fin 2)
    fringeVisibility czFamily ω = 0 ∧
      pathDistinguishability czFamily czFamily_isUnitary ω = 0 ∧
      fringeVisibility czFamily ω ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 < 1 :=
  @InevitableLaws.strict_mixed_bath_duality_witness

example :
    quantumMutualInfo ((unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ketPlusState (DensityState.maxMixed (Fin 2)))) =
      Real.log 2 :=
  @InevitableLaws.mixed_bath_joint_information

example :
    let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
    fringeVisibility czFamily ω = 1 / 2 ∧
      pathDistinguishability czFamily czFamily_isUnitary ω = 0 ∧
      fringeVisibility czFamily ω ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 = 1 / 4 ∧
      fringeVisibility czFamily ω ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 < 1 :=
  @InevitableLaws.biased_bath_duality_witness

example :
    detectorState czFamily czFamily_isUnitary CausalFlowPhysics.ketPlusState 0 =
        CausalFlowPhysics.ketPlusState ∧
      detectorState czFamily czFamily_isUnitary CausalFlowPhysics.ketPlusState 1 = ketMinusState ∧
      pathDistinguishability czFamily czFamily_isUnitary CausalFlowPhysics.ketPlusState = 1 ∧
      fringeVisibility czFamily CausalFlowPhysics.ketPlusState = 0 ∧
      fringeVisibility czFamily CausalFlowPhysics.ketPlusState ^ 2 +
        pathDistinguishability czFamily czFamily_isUnitary CausalFlowPhysics.ketPlusState ^ 2 = 1 :=
  @InevitableLaws.pure_bath_saturation_witness

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e)
    (_ : pathDistinguishability V hV ω = 1) (ρ : DensityState (Fin 2)),
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ =
      LayerJoins.pinch.applyDensity ρ :=
  @InevitableLaws.full_which_way_eq_pinch

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e) (φ : ℝ),
    |2 * screenProb V hV ω φ - 1| ≤ fringeVisibility V ω :=
  @InevitableLaws.screen_fringe_bound

example : ∀ {e : Type*} [Fintype e] [DecidableEq e]
    (V : Fin 2 → Matrix e e ℂ) (hV : ∀ i, IsUnitary (V i)) (ω : DensityState e),
    ∃ φ : ℝ, 2 * screenProb V hV ω φ - 1 = fringeVisibility V ω :=
  @InevitableLaws.screen_fringe_attained

/-! ## Module 2: UncertaintyAndFourier -/

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A B : Matrix n n ℂ},
    IsHermitian A → IsHermitian B →
    InevitableLaws.obsCov ρ A B ^ 2 + (1 / 4 : ℝ) * InevitableLaws.obsCommExp ρ A B ^ 2 ≤
      InevitableLaws.obsVar ρ A * InevitableLaws.obsVar ρ B :=
  @InevitableLaws.schrodinger_robertson_uncertainty

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A B : Matrix n n ℂ},
    IsHermitian A → IsHermitian B →
    InevitableLaws.obsCov ρ A B ^ 2 + (1 / 4 : ℝ) * ‖(ρ.mat * (A * B - B * A)).trace‖ ^ 2 ≤
      InevitableLaws.obsVar ρ A * InevitableLaws.obsVar ρ B :=
  @InevitableLaws.schrodinger_robertson_uncertainty_norm

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A B : Matrix n n ℂ},
    IsHermitian A → IsHermitian B →
    (1 / 2 : ℝ) * ‖(ρ.mat * (A * B - B * A)).trace‖ ≤
      Real.sqrt (InevitableLaws.obsVar ρ A) * Real.sqrt (InevitableLaws.obsVar ρ B) :=
  @InevitableLaws.heisenberg_robertson_uncertainty

example :
    InevitableLaws.obsVar QuantumOperatorLayer.ket0State pauliX = 1 ∧
      InevitableLaws.obsVar QuantumOperatorLayer.ket0State pauliY = 1 ∧
      ‖(QuantumOperatorLayer.ket0State.mat * (pauliX * pauliY - pauliY * pauliX)).trace‖ = 2 :=
  @InevitableLaws.pauli_xy_uncertainty_saturated

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (A B : Matrix n n ℂ),
    A * B = B * A → InevitableLaws.obsCommExp ρ A B = 0 :=
  @InevitableLaws.commuting_observables_zero_bound

example : ∀ (N : ℕ), 0 < N → ∀ (f : Fin N → ℂ),
    ∑ k : Fin N, ‖dft N f k‖ ^ 2 = ∑ x : Fin N, ‖f x‖ ^ 2 :=
  @InevitableLaws.dft_parseval

example : ∀ (N : ℕ), 0 < N → ∀ (f : Fin N → ℂ), (∃ x, f x ≠ 0) →
    (N : ℝ) ≤ (finSupport f).card * (finSupport (dft N f)).card :=
  @InevitableLaws.donoho_stark_fourier_uncertainty

example : ∀ (N : ℕ), 0 < N → ∀ (f : Fin N → ℂ), (∃ x, f x ≠ 0) →
    N ≤ (finSupport f).card * (finSupport (dft N f)).card :=
  @InevitableLaws.donoho_stark_fourier_uncertainty_nat

example : ∀ (N : ℕ), 0 < N →
    (finSupport (deltaZero N)).card = 1 ∧
      (finSupport (dft N (deltaZero N))).card = N :=
  @InevitableLaws.dft_delta_saturates

example : ∀ (u : ℝ), |u| ≤ 1 →
    (1 - u ^ 2) * Real.log 2 ≤ InevitableLaws.binEnt ((1 + u) / 2) :=
  @InevitableLaws.binEnt_ge_quad_log2

example : ∀ (ρ : DensityState (Fin 2)),
    (2 * (projZ0 * ρ.mat).trace.re - 1) ^ 2 +
      (2 * (projXPlus * ρ.mat).trace.re - 1) ^ 2 ≤ 1 :=
  @InevitableLaws.qubit_bloch_ball

example : ∀ (ρ : DensityState (Fin 2)),
    Real.log 2 ≤ InevitableLaws.binEnt (projZ0 * ρ.mat).trace.re +
      InevitableLaws.binEnt (projXPlus * ρ.mat).trace.re :=
  @InevitableLaws.maassen_uffink_qubit_entropic_uncertainty

example :
    InevitableLaws.binEnt (projZ0 * QuantumOperatorLayer.ket0State.mat).trace.re +
      InevitableLaws.binEnt (projXPlus * QuantumOperatorLayer.ket0State.mat).trace.re = Real.log 2 :=
  @InevitableLaws.maassen_uffink_ket0_saturated

example : ∀ (ρ : DensityState (Fin 2)),
    Real.log 2 ≤
      InevitableLaws.binEnt (projZ0Effect.eval (densityToState ρ)) +
      InevitableLaws.binEnt (projXPlusEffect.eval (densityToState ρ)) :=
  @InevitableLaws.maassen_uffink_operational

example : ∀ (target : ℝ),
    ¬ ∀ ρ hbar, DimensionlessUncertaintyLaw ρ hbar → hbar = target :=
  @InevitableLaws.hbar_scale_firewall

/-! ## Module 3: PlanckQuantizationAndRadiation -/

example : ∀ {n : Type*} [Fintype n] [DecidableEq n] (ω : n → ℝ) (t : ℝ),
    IsUnitary (phaseFlow ω t) :=
  @InevitableLaws.phaseFlow_isUnitary

example : ∀ {n : Type*} [Fintype n] [DecidableEq n] (ω : n → ℝ) (s t : ℝ),
    phaseFlow ω (s + t) = phaseFlow ω s * phaseFlow ω t :=
  @InevitableLaws.phaseFlow_add

example : ∀ {n : Type*} [DecidableEq n] (ω : n → ℝ) (k : n),
    HasDerivAt (fun t => phaseFlow ω t k k) (-Complex.I * (ω k : ℂ)) (0 : ℝ) :=
  @InevitableLaws.phaseFlow_hasDerivAt_zero

example : ∀ {n : Type*} [DecidableEq n] (ω : n → ℝ) {hbar : ℝ}, 0 < hbar →
    ∀ (j k : n) (t : ℝ),
    let E := fun i => hbar * ω i
    E k = hbar * ω k ∧ phaseFlow (fun i => E i / hbar) t = phaseFlow ω t ∧
      E j / E k = ω j / ω k :=
  @InevitableLaws.energy_proportional_to_frequency

example : ∀ {β hbar ω : ℝ}, 0 < β → 0 < hbar → 0 < ω →
    planckPartition β hbar ω = 1 / (1 - Real.exp (-(β * hbar * ω))) :=
  @InevitableLaws.planckPartition_eq

example : ∀ {β hbar ω : ℝ}, 0 < β → 0 < hbar → 0 < ω →
    boseEinsteinOcc β hbar ω = 1 / (Real.exp (β * hbar * ω) - 1) :=
  @InevitableLaws.boseEinsteinOcc_eq

example : ∀ {β hbar ω : ℝ}, 0 < β → 0 < hbar → 0 < ω →
    planckMeanEnergy β hbar ω = hbar * ω / (Real.exp (β * hbar * ω) - 1) :=
  @InevitableLaws.planckMeanEnergy_eq

example : ∀ (N : ℕ) {β : ℝ}, 0 < β → ∀ (hbar ω : ℝ),
    let g := truncatedGibbs N (β * hbar * ω)
    IsSimplexDist Finset.univ g ∧ ∀ p, IsSimplexDist Finset.univ p →
      oscillatorObjective β hbar ω g - oscillatorObjective β hbar ω p =
        (1 / β) * Becoming.FreeEnergy.divergence Finset.univ p g ∧
      oscillatorObjective β hbar ω p ≤ oscillatorObjective β hbar ω g ∧
      (oscillatorObjective β hbar ω p = oscillatorObjective β hbar ω g ↔ p = g) :=
  @InevitableLaws.truncated_oscillator_gibbs_unique_optimum

example : ∀ {β hbar ω : ℝ}, 0 < β → 0 < hbar → 0 < ω →
    Tendsto (fun N : ℕ => ∑ i : Fin (N + 1),
      hbar * ω * i.val * truncatedGibbs N (β * hbar * ω) i)
      atTop (𝓝 (planckMeanEnergy β hbar ω)) :=
  @InevitableLaws.truncated_planck_tendsto_exact

example : ∀ {β ω : ℝ}, 0 < β → 0 < ω →
    Tendsto (fun hbar => planckMeanEnergy β hbar ω) (𝓝[>] 0) (𝓝 (1 / β)) :=
  @InevitableLaws.planck_classical_equipartition_limit

example : ∀ {β hbar ω : ℝ}, 0 < β → 0 < hbar → 0 < ω →
    0 < planckMeanEnergy β hbar ω ∧ planckMeanEnergy β hbar ω < 1 / β :=
  @InevitableLaws.planck_strictly_below_equipartition

example : ∀ {β hbar ω : ℝ}, 0 < β → 0 < hbar → 0 < ω →
    planckMeanEnergy β hbar ω ≤ (2 / β) * Real.exp (-(β * hbar * ω) / 2) :=
  @InevitableLaws.planck_high_freq_exponential_suppression

example : ∀ {β : ℝ}, 0 < β →
    (∀ Λ : ℝ, 0 ≤ Λ → (∫ ω in Ioc 0 Λ, rayleighJeansDensity β ω) = Λ ^ 3 / (3 * β)) ∧
    Tendsto (fun Λ => ∫ ω in Ioc 0 Λ, rayleighJeansDensity β ω) atTop atTop :=
  @InevitableLaws.rayleighJeans_uv_catastrophe

example :
    IntegrableOn (fun u : ℝ => u ^ 3 / (Real.exp u - 1)) (Ioi 0) ∧
    0 < stefanBoltzmannConst ∧ ∀ {β hbar : ℝ}, 0 < β → 0 < hbar →
      IntegrableOn (planckSpectralDensity β hbar) (Ioi 0) ∧
      (∫ ω in Ioi (0 : ℝ), planckSpectralDensity β hbar ω) =
        stefanBoltzmannConst / (hbar ^ 3 * β ^ 4) :=
  @InevitableLaws.planck_uv_finite_and_stefan_boltzmann_scaling

example : ∀ (target : {h : ℝ // 0 < h}),
    let law := fun (x : {u : ℝ // 0 < u}) (_ : {h : ℝ // 0 < h}) =>
      dimensionlessPlanckLaws x.val
    Becoming.Kernel.Modal.ParamIndep law ∧
      ¬ (∀ x h, law x h → h = target) :=
  @InevitableLaws.planck_hbar_firewall

/-! ## Module 4: HorizonThermodynamicsAndGravity -/

example :
    vonNeumannEnt (partialTraceB_density bellPhiPlus) = Real.log 2 :=
  @InevitableLaws.boundary_bell_pair_entropy

example : ∀ (k : ℕ),
    @vonNeumannEnt _ (boundaryBellRegister k).finiteBasis (boundaryBellRegister k).decidableBasis
      (boundaryBellRegister k).state = boundaryBellEntropy k :=
  @InevitableLaws.boundary_bell_register_entropy

example :
    (∀ L : ℕ, 7 ≤ L → cubeBoundaryArea L < cubeVolume L) ∧
    Filter.Tendsto (fun L : ℕ => boundaryBellEntropy (cubeBoundaryArea L) /
      ((cubeVolume L : ℝ) * Real.log 2)) Filter.atTop (𝓝 0) :=
  @InevitableLaws.horizon_area_law_scales_below_volume

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ : DensityState s) (ω : DensityState e)
    (_ : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat),
    let out := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let bath := partialTraceA_density out
    let production := localEntropyProduction ρ (partialTraceB_density out) bath ω
    production = quantumMutualInfo out + umegakiRelEnt bath ω ∧ 0 ≤ production :=
  @InevitableLaws.horizon_crossing_positive_entropy_production

example : ∀ (M : SpacetimeTensor), Mᵀ = M →
    ((∀ k : Fin 4 → ℝ, IsNullVector k → k ⬝ᵥ (M *ᵥ k) = 0) ↔
      ∃ f : ℝ, M = f • minkowskiEta) :=
  @InevitableLaws.null_cone_vanishing_iff_proportional_eta

example : ∀ (R_ric T_stress : SpacetimeTensor),
    R_ricᵀ = R_ric → T_stressᵀ = T_stress →
    ∀ {hbar κ η_S : ℝ}, 0 < hbar → 0 < κ → 0 < η_S →
    ((∀ k, IsNullVector k → deltaQ T_stress k = T_unruh hbar κ * deltaS η_S κ R_ric k) ↔
      ∃ f : ℝ, R_ric + f • minkowskiEta = ((2 * Real.pi) / (hbar * η_S)) • T_stress) :=
  @InevitableLaws.jacobson_clausius_iff_einstein_form

example : ∀ (R_ric T_stress : SpacetimeTensor) (hbar η_S f Λ : ℝ),
    R_ric + f • minkowskiEta = ((2 * Real.pi) / (hbar * η_S)) • T_stress →
    f = -(1 / 2) * minkowskiTrace R_ric + Λ →
    einsteinTensor R_ric + Λ • minkowskiEta =
      (8 * Real.pi * horizonNewtonConstant hbar η_S) • T_stress :=
  @InevitableLaws.jacobson_bianchi_fixes_newton_constant

example : ∀ {hbar G c Δx E : ℝ},
    0 < hbar → 0 < G → 0 < c → 0 < Δx → locEnergyMin hbar c Δx ≤ E →
    (schwarzschildRadius G c E ≤ Δx → planckLength hbar G c ≤ Δx) ∧
    (Δx < planckLength hbar G c → Δx < schwarzschildRadius G c E) :=
  @InevitableLaws.planck_length_localization_wall

example : ∀ (proposed : HorizonParameters),
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.micro = proposed.micro) ∧
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.G = proposed.G) ∧
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.c = proposed.c) ∧
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.Λ = proposed.Λ) :=
  @InevitableLaws.quantum_gravity_open_boundary_firewall

/-! ## Module 5: PrimesAndArithmeticIncompatibility -/

example : ∀ (n : ℕ), 2 ≤ n →
    ∃ L : List ℕ, (∀ p ∈ L, Nat.Prime p) ∧ L.prod = n ∧ L.SortedLE ∧
      ∀ T : List ℕ, (∀ p ∈ T, Nat.Prime p) → T.prod = n →
        T.Perm L ∧ (T.SortedLE → T = L) :=
  @InevitableLaws.primes_inevitable_fundamental_theorem

example : ∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p) →
    2 ≤ euclidShift L ∧ ¬ CoveredByPrimes L (euclidShift L) ∧
      ∃ q : ℕ, Nat.Prime q ∧ q ∣ euclidShift L ∧ q ∉ L :=
  @InevitableLaws.euclid_diagonal_escapes_finite_catalog

example : ∀ (L : List ℕ), (∀ p ∈ L, Nat.Prime p) → ∀ (ψ : ℕ → ℕ → Prop),
    (¬ ∀ n, 2 ≤ n → CoveredByPrimes L n) ∧
      ¬ ∀ g : ℕ → Prop, Becoming.Kernel.Diagonal.Says Iff ψ g :=
  @InevitableLaws.prime_catalog_lawvere_incomplete

example : ∀ (f : ℕ → ℕ),
    (∀ a b, f (a + b) = f a + f b) → (∀ a b, f (a * b) = f a * f b) →
    (∀ n, f n = 0) ∨ (∀ n, f n = n) :=
  @InevitableLaws.nat_add_mul_hom_rigid

example : ∀ {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
    Function.Surjective (primeResidues hp hq) ∧
    Function.Bijective (fun n : Fin (p * q) => primeResidues hp hq n) ∧
    ProjectionAudit.Situational (fun n : ℕ => n % p) (fun n => q ∣ n) :=
  @InevitableLaws.distinct_primes_crt_fiber_independence

example : ∀ (M : ℕ), 1 ≤ M →
    (∃ p : ℕ, M < p ∧ Nat.Prime p ∧ p % M = (p * (M + 1)) % M ∧ ¬ Nat.Prime (p * (M + 1))) ∧
    ProjectionAudit.Situational (fun n : ℕ => n % M) Nat.Prime ∧
    ¬ ProjectionAudit.VerbalInvariant (fun n : ℕ => n % M) Nat.Prime ∧
    ∀ cert : ℕ → Prop,
      ¬ ((∀ n, Nat.Prime n → cert (n % M)) ∧ (∀ n, cert (n % M) → Nat.Prime n)) :=
  @InevitableLaws.periodic_additive_projection_blind_to_primality

example : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ (K : ℕ),
    Function.Injective (smoothVal S K) :=
  @InevitableLaws.smoothVal_injective

example : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ (K : ℕ) (s : ℝ),
    truncEulerProd S K s = truncSmoothDirichlet S K s :=
  @InevitableLaws.finite_euler_product_exact

example : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ (s : ℝ), 0 < s →
    Filter.Tendsto (fun K => truncEulerProd S K s) Filter.atTop
      (𝓝 (∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹)) :=
  @InevitableLaws.euler_product_infinite_limit

example : ∀ (facts : Prop), facts → ∀ (verdict : Bool),
    ¬ ∀ rh : Bool, (facts ∧
      (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ K s,
        truncEulerProd S K s = truncSmoothDirichlet S K s) ∧
      (∀ M : ℕ, 1 ≤ M → ¬ ProjectionAudit.VerbalInvariant (fun n : ℕ => n % M) Nat.Prime)) →
      rh = verdict :=
  @InevitableLaws.riemann_fluctuation_open_firewall

/-! ## Root Module: InevitableLaws -/

example : ∀ {X Y : Type*} (π : X → Y) (P : X → Prop),
    ProjectionAudit.VerbalInvariant π P ↔ ¬ ProjectionAudit.Situational π P :=
  @InevitableLaws.observation_exact_classifier_iff_not_situational

example :
    (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellPhiPlus.mat *
      (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = bellPhiMinus.mat :=
  @InevitableLaws.cz_purified_bell_action

example :
    partialTraceB_density bellPhiPlus = DensityState.maxMixed (Fin 2) ∧
    partialTraceB_density bellPhiMinus = DensityState.maxMixed (Fin 2) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    ProjectionAudit.Situational (partialTraceB_density (m := Fin 2) (n := Fin 2))
      (fun ρ => ρ = bellPhiPlus) :=
  @InevitableLaws.cz_purified_records_situational_split

example :
    (projZ0 * CausalFlowPhysics.ketPlusState.mat).trace.re =
      (projZ0 * ketMinusState.mat).trace.re ∧
    (projXPlus * CausalFlowPhysics.ketPlusState.mat).trace.re = 1 ∧
    (projXPlus * ketMinusState.mat).trace.re = 0 ∧
    ProjectionAudit.Situational
      (fun ρ : DensityState (Fin 2) => (projZ0 * ρ.mat).trace.re)
      (fun ρ => (projXPlus * ρ.mat).trace.re = 1) :=
  @InevitableLaws.z_readout_situational_for_x_outcome

example :
    let pDet : Fin 3 → ℝ := ![0, 1, 0]
    let pMix : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    IsSimplexDist Finset.univ pDet ∧
    IsSimplexDist Finset.univ pMix ∧
    simplexMeanEnergy3 pDet = 1 ∧
    simplexMeanEnergy3 pMix = 1 ∧
    simplexShannonEnt3 pDet = 0 ∧
    simplexShannonEnt3 pMix = Real.log 2 ∧
    ProjectionAudit.Situational
      (fun p : {q : Fin 3 → ℝ // IsSimplexDist Finset.univ q} => simplexMeanEnergy3 p.val)
      (fun p => simplexShannonEnt3 p.val = 0) :=
  @InevitableLaws.mean_energy_readout_situational_for_entropy

example :
    ProjectionAudit.Situational
      (fun M : SpacetimeTensor => fun k : {v : Fin 4 → ℝ // IsNullVector v} => k.val ⬝ᵥ (M *ᵥ k.val))
      (fun M => M = 0) :=
  @InevitableLaws.null_readout_situational_for_metric_shift

example : ∀ (target : EmpiricalScaleAssignment),
    Becoming.Kernel.Modal.ParamIndep
      (fun (d : PositiveHorizonScale × DensityState (Fin 2)) (s : EmpiricalScaleAssignment) =>
        DimensionlessCoreLaws d.1 d.2 s) ∧
    ¬ ∀ (x : PositiveHorizonScale) (ρ : DensityState (Fin 2)) (s : EmpiricalScaleAssignment),
        DimensionlessCoreLaws x ρ s → s = target :=
  @InevitableLaws.empirical_scales_firewall

example :
    (¬ ∀ (_ : Unit) (dim : ℕ),
      (∀ (X Y : Type) (π : X → Y) (P : X → Prop),
        ProjectionAudit.VerbalInvariant π P ↔ ¬ ProjectionAudit.Situational π P) →
      dim = 3) ∧
    (¬ ∀ (d : Unit) (ρ : DensityState (Fin 2 × Fin 2)),
      ValidReducedStateLaw d ρ → vonNeumannEnt ρ = 0) :=
  @InevitableLaws.empirical_dimension_and_preparation_firewall

example : ∀ {Pos F : Type} (p : Pos) (f : F),
    let w := inevitableLawsWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  @InevitableLaws.inevitable_laws_firewall_not_entails

example : ∀ {V : Type*} (target : V → Prop) (v₀ : V), ¬ target v₀ →
    ¬ (∀ d v, InevitableLawsDomainLaws d → target v) :=
  @InevitableLaws.inevitable_laws_cannot_entail_evaluative_target

/-! ## Bundle Field-Projection Contracts (Guard Against Silent Bundle Weakening) -/

example : ∀ (ρ : DensityState (Fin 2)) (hbar : ℝ),
    DimensionlessUncertaintyLaw ρ hbar →
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ, IsHermitian A → IsHermitian B →
      InevitableLaws.obsCov ρ A B ^ 2 + (1 / 4 : ℝ) * InevitableLaws.obsCommExp ρ A B ^ 2 ≤
        InevitableLaws.obsVar ρ A * InevitableLaws.obsVar ρ B) ∧
    (∀ (N : ℕ), 0 < N → ∀ f : Fin N → ℂ, (∃ x, f x ≠ 0) →
      N ≤ (finSupport f).card * (finSupport (dft N f)).card) ∧
    Real.log 2 ≤ InevitableLaws.binEnt (projZ0 * ρ.mat).trace.re +
      InevitableLaws.binEnt (projXPlus * ρ.mat).trace.re :=
  fun _ _ h => ⟨h.1, h.2.1, h.2.2⟩

example : ∀ (hbar : PositiveHorizonScale) (p : HorizonParameters),
    SemiclassicalHorizonLaws hbar p →
    (∀ (R T : SpacetimeTensor), Rᵀ = R → Tᵀ = T → ∀ (κ : PositiveHorizonScale),
      let η := 1 / (4 * hbar.val * p.G.val)
      (∀ k, IsNullVector k → deltaQ T k = T_unruh hbar κ * deltaS η κ R k) ↔
        ∃ f : ℝ, R + f • minkowskiEta = (8 * Real.pi * p.G.val) • T) ∧
    (∀ (x E : ℝ), 0 < x → locEnergyMin hbar p.c x ≤ E →
      (schwarzschildRadius p.G p.c E ≤ x → planckLength hbar p.G p.c ≤ x) ∧
      (x < planckLength hbar p.G p.c → x < schwarzschildRadius p.G p.c E)) :=
  fun _ _ h => ⟨h.balance, h.localization⟩

example : ∀ (x : PositiveHorizonScale) (ρ : DensityState (Fin 2)) (s : EmpiricalScaleAssignment),
    DimensionlessCoreLaws x ρ s →
    DimensionlessUncertaintyLaw ρ s.hbar.val ∧
    dimensionlessPlanckLaws x.val ∧
    SemiclassicalHorizonLaws s.hbar ⟨0, s.G, s.c, s.Λ⟩ :=
  fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩

example : ∀ (d : InevitableLawsSystem),
    InevitableLawsDomainLaws d →
    (fringeVisibility czFamily d.bath ^ 2 +
      pathDistinguishability czFamily czFamily_isUnitary d.bath ^ 2 ≤ 1) ∧
    DimensionlessUncertaintyLaw d.qubit d.hbar.val ∧
    (IntegrableOn (planckSpectralDensity d.β.val d.hbar.val) (Ioi 0) ∧
      (∫ ω in Ioi (0 : ℝ), planckSpectralDensity d.β.val d.hbar.val ω) =
        stefanBoltzmannConst / (d.hbar.val ^ 3 * d.β.val ^ 4)) ∧
    SemiclassicalHorizonLaws d.hbar d.horizon ∧
    (ProjectionAudit.Situational (fun n : ℕ => n % d.modulus) Nat.Prime ∧
      ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ K s,
        truncEulerProd S K s = truncSmoothDirichlet S K s) :=
  fun _ h => ⟨h.complementarity, h.uncertainty, h.planckRadiation, h.horizons, h.arithmetic⟩
