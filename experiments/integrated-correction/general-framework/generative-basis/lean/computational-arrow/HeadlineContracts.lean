import ComputationalArrow

/-! Standalone CB2 statement contracts. These types are inputs to verification,
not outputs of the build. Keep changes to them subject to separate review. -/

open ComputationalArrow
open ComputationalArrow.CausalAsymmetry
open ComputationalArrow.CompositionalScaffolding
open CausalFlowPhysics QuantumOperatorLayer QuantumMultiBody OperationalSpace
open Becoming.FinitePrefixFirewall
open scoped Matrix Kronecker BigOperators

example : ¬ PolyBound (fun n => 2 ^ n) :=
  @ComputationalArrow.CausalAsymmetry.exp_not_polyBound

example : ∀ {R : List Bool → List Bool → Bool} {wlen : Nat → Nat} {x : List Bool}
    {oracle : List Bool → Bool}
    (_ : DecidesPrefixSat R wlen x oracle)
    (_ : ∃ w, w.length = wlen x.length ∧ R x w = true),
    let w := findWitness oracle (wlen x.length) []
    w.length = wlen x.length ∧ R x w = true :=
  @ComputationalArrow.CausalAsymmetry.search_from_decision_prefix

example : ∀ (PF : PolyFamily) (_ : DecisionCollapse PF), SearchCollapse PF :=
  @ComputationalArrow.CausalAsymmetry.decisionCollapse_implies_searchCollapse

example : ∀ (PF : PolyFamily) (_ : DecisionCollapse PF) (M : CausalForwardMap PF),
    ¬ WorstCaseOneWay PF M :=
  @ComputationalArrow.CausalAsymmetry.collapse_kills_worst_case_owf

example : ∀ (PF : PolyFamily) (_ : DecisionCollapse PF) (M : CausalForwardMap PF),
    ∀ num denom, ¬ AverageCaseOneWay PF M num denom :=
  @ComputationalArrow.CausalAsymmetry.collapse_kills_average_case_owf

example : ([true] : List Bool) ≠ [false] ∧
    dropHead [true] = dropHead [false] ∧
    ¬ ∃ inv : List Bool → List Bool, ∀ x, inv (dropHead x) = x :=
  @ComputationalArrow.CausalAsymmetry.erasure_not_uniquely_recoverable

example : ∀ {run : Becoming.DescriptionComplexity.Family}
    (_ : Becoming.DescriptionComplexity.FuelMonotone run) (e t k : Nat),
    ∃ y, y ≤ 2 ^ k ∧ ¬ KtBounded run e t k y :=
  @ComputationalArrow.CausalAsymmetry.kt_counting_incompressible

example : ∀ (PF : PolyFamily) (_ : DecisionCollapse PF)
    (gen : List Bool → Nat → List Bool) (t k : Nat)
    (_ : PF.InPoly (fun seed => gen seed t)),
    ∃ recover : List Bool → List Bool,
      PF.InPoly recover ∧
      ∀ y, KtBitBounded gen t k y →
        (recover y).length = k ∧ gen (recover y) t = y :=
  @ComputationalArrow.CausalAsymmetry.collapse_inverts_kt_seed

example : ∀ (PF : PolyFamily) (_ : StaticCollapse PF),
    SearchCollapse PF ∧
    (∀ M : CausalForwardMap PF, ¬ WorstCaseOneWay PF M ∧ ∀ num denom, ¬ AverageCaseOneWay PF M num denom) ∧
    Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding ∧
    (∀ n, ¬ Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n)
              (Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n))) ∧
    (∀ n k, ¬ ∀ g, Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (n + 1 + k)) g →
                   Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n) g) ∧
    (∀ (L : Nat) (r : Nat → Nat → Bool),
      ¬ ∀ n, ∃ i, i < L ∧
          ∀ x, r i x = Becoming.Kernel.Diagonal.gap Bool.not (Becoming.Kernel.Diagonal.unfolding n) x) :=
  @ComputationalArrow.CausalAsymmetry.open_unfolding_survives_static_collapse

example : ∀ {S : Type*} (L : FunnelLandscape S) (s₀ : S),
    ∃ k, k ≤ L.rank s₀ ∧ L.rank (CompositionalScaffolding.orbit L.step k s₀) = 0 :=
  @ComputationalArrow.CompositionalScaffolding.funnel_reaches_ground_within_rank

example : ∀ (ws : List Nat), 2 ≤ ws.length → (∀ w, w ∈ ws → 3 ≤ w) →
    listSum ws < listProd ws :=
  @ComputationalArrow.CompositionalScaffolding.modular_scaffold_lt_flat_search

example : ∀ {b : Nat} (_ : 2 ≤ b) {k : Nat}, 3 ≤ k → k * b < b ^ k :=
  @ComputationalArrow.CompositionalScaffolding.uniform_scaffold_exponential_gap

example : ∀ {N : Nat} (t : QueryTree N) (_ : t.depth + 1 < N),
    ∃ target : Fin N, t.run (needleOracle target) ≠ target :=
  @ComputationalArrow.CompositionalScaffolding.needle_query_lower_bound

example :
    (¬ ∃ L : FunnelLandscape (List Bool),
        L.rank = augmentedEnergy trapSystem3.rhs ∧
        (∀ s, L.rank s ≠ 0 → ∃ i : Fin 3, L.step s = flipBit i.val s)) ∧
    (∀ (n : Nat) (sys : TriangularSystem n),
        sys.solve.length = n ∧
        augmentedEnergy sys.rhs sys.solve = 0 ∧
        (∀ x : List Bool, x.length = n → augmentedEnergy sys.rhs x = 0 → x = sys.solve)) :=
  @ComputationalArrow.CompositionalScaffolding.local_trap_does_not_imply_global_hardness

example : ∀ {Full : Type*} (P : LayeredPipeline Full),
    ∀ x, P.inputSpec x → P.outputSpec x :=
  @ComputationalArrow.CompositionalScaffolding.passthrough_modular_verification_sound

example : ∀ {N : Nat} (t : QueryTree N) (_ : t.depth + 2 < N),
    ∃ a b : Fin N,
      a ≠ b ∧
      trojanCircuit a b ≠ cleanCircuit N ∧
      ¬ IsCleanCircuit N (trojanCircuit a b) ∧
      ((∀ x y, trojanCircuit a b x = trojanCircuit a b y → x = y) ∧
       (∀ y, ∃ x, trojanCircuit a b x = y)) ∧
      t.transcript (trojanOracle a b) = t.transcript (deviationOracle (cleanCircuit N)) ∧
      t.run (trojanOracle a b) = t.run (deviationOracle (cleanCircuit N)) ∧
      t.run (trojanOracle a b) ≠ a ∧
      t.run (trojanOracle a b) ≠ b :=
  @ComputationalArrow.CompositionalScaffolding.lossless_opaque_trojan_query_wall

example : ∀ {N : Nat} (t : OutputQueryTree N Bool) (_ : t.cleanQueries.length + 2 ≤ N),
    ¬ (∀ f : Fin N → Fin N, t.eval f = true ↔ IsCleanCircuit N f) :=
  @ComputationalArrow.CompositionalScaffolding.no_sublinear_sound_complete_blackbox_trojan_detector

example : ∀ {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Φ : KrausChannel ι (Fin 2) m) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1),
    traceDist (Φ.applyDensity (flagState 0 le_rfl zero_le_one))
      (Φ.applyDensity (flagState p h0 h1)) ≤ p :=
  @ComputationalArrow.linear_cptp_cannot_amplify_sat_signal

example : ∀ {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m] {n : Nat}
    (V : Fin (2 ^ n) → Bool) (_ : satCount V = 1) (Φ : KrausChannel ι (Fin 2) m),
    satProb V = 1 / (2 : ℝ) ^ n ∧
    traceDist (Φ.applyDensity (flagState 0 le_rfl zero_le_one))
      (Φ.applyDensity (satFlagState V)) ≤ 1 / (2 : ℝ) ^ n :=
  @ComputationalArrow.linear_cptp_sat_single_witness_exponential_wall

example : ∀ {N : Nat} [NeZero N] (V : Fin N → Bool) {ρ : DensityState (Fin N)}
    (_ : IsDeutschFixedPoint V (NeZero.pos N) ρ),
    ((∃ x : Fin N, V x = true) → witnessMeasureProb V ρ = 1) ∧
    ((∀ x : Fin N, V x = false) →
      ρ = DensityState.maxMixed (Fin N) ∧ witnessMeasureProb V ρ = 0) :=
  @ComputationalArrow.deutsch_ctc_decides_sat_exactly

example : ∀ {ι : Type*} [Fintype ι] {n : Nat} (_ : 2 ≤ n) (V : Fin (2 ^ n) → Bool)
    {x : Fin (2 ^ n)} (_ : V x = true) (_ : satCount V = 1)
    (Φ : KrausChannel ι (Fin 2) (Fin (2 ^ n))),
    (∀ ρ : DensityState (Fin (2 ^ n)),
      IsDeutschFixedPoint V (NeZero.pos (2 ^ n)) ρ → ρ = basisPureState x) ∧
    ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = DensityState.maxMixed (Fin (2 ^ n)) ∧
       Φ.applyDensity (satFlagState V) = basisPureState x) :=
  @ComputationalArrow.deutsch_ctc_unique_witness_violates_cptp_wall

example : ∀ (n : Nat) {p : ℝ} (_ : 1 / (2 : ℝ) ^ n ≤ p) (_ : p ≤ 1),
    (3 / 5 : ℝ) ≤ postSelectProb p (1 / (4 * (2 : ℝ) ^ n)) ∧
    postSelectProb p (1 / (4 * (2 : ℝ) ^ n)) ≤ 1 :=
  @ComputationalArrow.postSelect_sat_constant_gap

example : ∀ {ι : Type*} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2)) (n : Nat) (_ : 1 ≤ n),
    ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = flagState 0 le_rfl zero_le_one ∧
       Φ.applyDensity (flagState (1 / (2 : ℝ) ^ n) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)) =
         flagState (postSelectProb (1 / (2 : ℝ) ^ n) (1 / (4 * (2 : ℝ) ^ n)))
           (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 5)
             (postSelect_sat_constant_gap n le_rfl (inv_two_pow_le_one n)).1)
           (postSelect_sat_constant_gap n le_rfl (inv_two_pow_le_one n)).2) :=
  @ComputationalArrow.postSelect_violates_cptp_dpi

example : ∀ (n : Nat) {p : ℝ} (_ : 1 / (2 : ℝ) ^ n ≤ p) (_ : p ≤ 1),
    Nat.iterate nonlinearAmp (n + 1) 0 = 0 ∧
    (2 / 3 : ℝ) ≤ Nat.iterate nonlinearAmp (n + 1) p ∧
    Nat.iterate nonlinearAmp (n + 1) p ≤ 1 :=
  @ComputationalArrow.nonlinearAmp_amplifies_sat_in_linear_steps

example : ∀ {ι : Type*} [Fintype ι] (Φ : KrausChannel ι (Fin 2) (Fin 2)) (n : Nat) (_ : 1 ≤ n),
    ¬ (Φ.applyDensity (flagState 0 le_rfl zero_le_one) = flagState 0 le_rfl zero_le_one ∧
       Φ.applyDensity (flagState (1 / (2 : ℝ) ^ n) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)) =
         flagState (Nat.iterate nonlinearAmp (n + 1) (1 / (2 : ℝ) ^ n))
           (nonlinearAmp_iterate_mem_unit (n + 1) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)).1
           (nonlinearAmp_iterate_mem_unit (n + 1) (inv_two_pow_nonneg n) (inv_two_pow_le_one n)).2) :=
  @ComputationalArrow.nonlinearAmp_violates_cptp_dpi

example : ∀ {n e : Type*} [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (σ : Equiv.Perm n) (ρ : DensityState n) (ω : DensityState e),
    let U := permMat σ ⊗ₖ (1 : Matrix e e ℂ)
    let hU := permMat_kronecker_one_isUnitary (e := e) σ
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    ρ'S = (unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ ∧
    ρ'E = ω ∧
    quantumMutualInfo ρ' = 0 ∧
    localEntropyProduction ρ ρ'S ρ'E ω = 0 :=
  @ComputationalArrow.closed_permUnitary_zero_localEntropyProduction

example : ∀ {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T : Nat)
    (_ : (Fintype.card ι + 1) ^ T < (Fintype.card n).factorial),
    ∃ σ : Equiv.Perm n,
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ :=
  @ComputationalArrow.zero_entropy_unitary_exceeds_circuit_bound

example : ∀ {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (gate : ι → Equiv.Perm n) (T M : Nat)
    (_ : M * (Fintype.card ι + 1) ^ T ≤ (Fintype.card n).factorial),
    (reachablePerms gate T).card * M ≤ (Fintype.card n).factorial ∧
    (M - 1) * (Fintype.card n).factorial ≤
      (Finset.univ \ reachablePerms gate T).card * M ∧
    ∀ σ ∈ Finset.univ \ reachablePerms gate T,
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹ :=
  @ComputationalArrow.most_zero_entropy_permutations_high_complexity

example : ∀ (c₁ d₁ c₂ d₂ : Nat),
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ (gate : Fin (c₁ * k ^ d₁ + c₁) → Equiv.Perm (Fin (2 ^ k))),
        ∃ σ : Equiv.Perm (Fin (2 ^ k)),
          IsUnitary (permMat σ) ∧
          (∀ ρ : DensityState (Fin (2 ^ k)),
            vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
              vonNeumannEnt ρ) ∧
          (∀ (ρ : DensityState (Fin (2 ^ k))) (ω : DensityState (Fin 2)),
            let U := permMat σ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
            let hU := permMat_kronecker_one_isUnitary (e := Fin 2) σ
            let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
            localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
          ¬ HasCircuitComplexityLe gate (c₂ * k ^ d₂ + c₂) σ ∧
          ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) (c₂ * k ^ d₂ + c₂) σ⁻¹ :=
  @ComputationalArrow.qubits_poly_circuit_beaten_by_zero_entropy_unitaries

example : ∀ {ι n e : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype e] [DecidableEq e]
    (gate : ι → Equiv.Perm n) (T : Nat)
    (_ : (Fintype.card ι + 1) ^ T < (Fintype.card n).factorial),
    (let ω := DensityState.maxMixed (Fin 2)
     let ρCZ := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
       (DensityState.kronecker ketPlusState ω)
     let ρSwap := (unitaryKrausChannel (permMat swapPerm) (permMat_isUnitary swapPerm).1).applyDensity
       (DensityState.kronecker CausalFlowPhysics.ket0State ω)
     localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω =
       Real.log 2 ∧
     0 < localEntropyProduction ketPlusState (partialTraceB_density ρCZ) (partialTraceA_density ρCZ) ω ∧
     HasCircuitComplexityLe (fun _ : Fin 1 => swapPerm) 1 swapPerm ∧
     localEntropyProduction CausalFlowPhysics.ket0State
       (partialTraceB_density ρSwap) (partialTraceA_density ρSwap) ω = Real.log 2) ∧
    (∃ σ : Equiv.Perm n,
      IsUnitary (permMat σ) ∧
      (∀ ρ : DensityState n,
        vonNeumannEnt ((unitaryKrausChannel (permMat σ) (permMat_isUnitary σ).1).applyDensity ρ) =
          vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState n) (ω : DensityState e),
        let U := permMat σ ⊗ₖ (1 : Matrix e e ℂ)
        let hU := permMat_kronecker_one_isUnitary (e := e) σ
        let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density ρ') (partialTraceA_density ρ') ω = 0) ∧
      ¬ HasCircuitComplexityLe gate T σ ∧
      ¬ HasCircuitComplexityLe (fun g => (gate g)⁻¹) T σ⁻¹) :=
  @ComputationalArrow.two_arrows_independent

example :
    (∀ k : Fin 4,
      vonNeumannEnt ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity
        CausalFlowPhysics.ket0State) = 0 ∧
      (unitaryKrausChannel (pauliOTP k)ᴴ (pauliOTP_isUnitary k).conjTranspose.1).applyDensity
        ((unitaryKrausChannel (pauliOTP k) (pauliOTP_isUnitary k).1).applyDensity
          CausalFlowPhysics.ket0State) = CausalFlowPhysics.ket0State) ∧
    keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State =
      DensityState.maxMixed (Fin 2) ∧
    vonNeumannEnt (keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State) =
      Real.log 2 ∧
    0 < vonNeumannEnt (keyBlindOutput pauliOTP pauliOTP_isUnitary CausalFlowPhysics.ket0State) :=
  @ComputationalArrow.pauli_otp_globally_pure_locally_maxMixed

example :
    let ω := DensityState.maxMixed (Fin 4)
    let Uctrl := keyControlledUnitary pauliOTP
    let hUctrl := keyControlledUnitary_isUnitary pauliOTP pauliOTP_isUnitary
    let ρ' := (unitaryKrausChannel Uctrl hUctrl.1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ket0State ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'K := partialTraceA_density ρ'
    ρ'S = DensityState.maxMixed (Fin 2) ∧
    ρ'K = ω ∧
    quantumMutualInfo ρ' = Real.log 2 ∧
    localEntropyProduction CausalFlowPhysics.ket0State ρ'S ρ'K ω = Real.log 2 ∧
    0 < localEntropyProduction CausalFlowPhysics.ket0State ρ'S ρ'K ω :=
  @ComputationalArrow.pauli_otp_stinespring_entropy_production

example : ∀ (R : List Bool → List Bool → Bool) (wlen : Nat → Nat)
    (x pref : List Bool) (_ : pref.length ≤ wlen x.length),
    PrefixSat R wlen x pref ↔
      ∃ idx : Fin (2 ^ (wlen x.length - pref.length)), prefixVerifier R wlen x pref idx = true :=
  @ComputationalArrow.prefixSat_iff_verifier_sat

example : ∀ (PF : PolyFamily) (_ : NPHardnessPostulate PF),
    ¬ PolyDeutschCTCRealizable PF :=
  @ComputationalArrow.np_hardness_refutes_poly_deutsch_ctc

example : ∀ (PF : PolyFamily) (_ : NPHardnessPostulate PF),
    ¬ PolyPostSelectionRealizable PF :=
  @ComputationalArrow.np_hardness_refutes_poly_postselection

example : ∀ (PF : PolyFamily) (_ : NPHardnessPostulate PF),
    ¬ PolyNonlinearAmpRealizable PF :=
  @ComputationalArrow.np_hardness_refutes_poly_nonlinear_amp

example : ∀ (PF : PolyFamily),
    (NPHardnessPostulate PF ∨ DecisionCollapse PF) ∧
    (Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding ∧
      (∀ n k, ¬ ∀ g, Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding (n + 1 + k)) g →
        Becoming.Kernel.Diagonal.Says Eq (Becoming.Kernel.Diagonal.unfolding n) g)) ∧
    (DecisionCollapse PolyLenFamily ∧
      Becoming.Kernel.Diagonal.Unfolds Eq Bool.not Becoming.Kernel.Diagonal.unfolding) :=
  @ComputationalArrow.open_unfolding_independent_of_np_hardness

example : ∀ (T : Nat) (cert : BenchmarkTrace → Prop)
    (_ : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ tr, SuperPolyTrace tr → cert tr) ∧ (∀ tr, cert tr → SuperPolyTrace tr)) :=
  @ComputationalArrow.finite_benchmark_prefix_cannot_certify_superpoly_hardness

example : ∀ (T : Nat) (refutes : List Nat → Bool)
    (_ : ∀ tr, SuperPolyTrace tr → refutes (prefixOf T tr) = false),
    refutes (prefixOf T (switchToPoly T)) = false :=
  @ComputationalArrow.sound_hardness_monitor_passes_hidden_poly_shortcut

example : ∀ (T : Nat) (cert : JointTwoArrowTrace → Prop)
    (_ : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ tr, JointTwoArrowPremise tr → cert tr) ∧ (∀ tr, cert tr → JointTwoArrowPremise tr)) :=
  @ComputationalArrow.joint_two_arrows_empirical_prefix_firewall

example : ∀ {Pos F : Type} (p : Pos) (f : F),
    let w := computationalArrowWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  @ComputationalArrow.computational_arrow_firewall_not_entails

example : ∀ {V : Type*} (target : V → Prop)
    (v₀ : V) (_ : ¬ target v₀),
    ¬ (∀ d v, TwoArrowLaw d → target v) :=
  @ComputationalArrow.computational_arrow_cannot_entail_target

example : ∀ ck : PolyClock, PolyBound ck.eval :=
  @ComputationalArrow.CausalAsymmetry.PolyClock.eval_polyBound

example : ∀ σ : Equiv.Perm (Fin 8), ∃ length, HasCircuitComplexityLe sym2Gen length σ :=
  @ComputationalArrow.sym2Gen_generates_all

example :
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ ρ, vonNeumannEnt ((permUnitaryChannel σ).applyDensity ρ) = vonNeumannEnt ρ) ∧
      (∀ (ρ : DensityState (Fin 8)) (ω : DensityState (Fin 2)),
        let U := permMat σ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
        let output := (unitaryKrausChannel U (permMat_kronecker_one_isUnitary σ).1).applyDensity
          (DensityState.kronecker ρ ω)
        localEntropyProduction ρ (partialTraceB_density output) (partialTraceA_density output) ω = 0) ∧
      (∃ length, HasCircuitComplexityLe sym2Gen length σ) ∧ ¬ HasCircuitComplexityLe sym2Gen 9 σ :=
  @ComputationalArrow.generating_basis_zero_entropy_finite_but_high_complexity

example : ∀ (PF : PolyFamily) (M : CausalForwardMap PF) (num denom : Nat),
    AverageCaseOneWay PF M num denom ↔ num < denom ∧ ∀ inv, PF.InPoly inv → ∃ start : Nat,
      ∀ n, start ≤ n → hitsCount M.fn inv n * denom ≤ (allBits n).length * num :=
  @ComputationalArrow.CausalAsymmetry.averageCaseOneWay_iff
