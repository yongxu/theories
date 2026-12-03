import CausalFlowPhysics

/-! Standalone CFP1 statement contracts. These types are inputs to verification,
not outputs of the build. Keep changes to them subject to separate review. -/

open CausalFlowPhysics QuantumOperatorLayer QuantumMultiBody OperationalSpace
open OperationalSpace.Models.QuantumL3 OperationalSpace.DPIAsDissipation
open OperationalSpace.Quantum UmegakiDPI LayerJoins Becoming.FinitePrefixFirewall
open Finset hiding Ioc Ioo Icc Iic
open Filter Set
open scoped Matrix Kronecker BigOperators Topology

example : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : IsUnitary U) (ρ : DensityState n),
    vonNeumannEnt ((unitaryKrausChannel U hU.1).applyDensity ρ) = vonNeumannEnt ρ :=
  @CausalFlowPhysics.vonNeumannEnt_unitary_invariant

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState s) (ω : DensityState e),
    vonNeumannEnt (DensityState.kronecker ρ ω) = vonNeumannEnt ρ + vonNeumannEnt ω :=
  @CausalFlowPhysics.vonNeumannEnt_kronecker

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)),
    SupportLe ρ.mat
      (DensityState.kronecker (partialTraceB_density ρ) (partialTraceA_density ρ)).mat :=
  @CausalFlowPhysics.bipartite_supportLe_marginals

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)),
    0 ≤ quantumMutualInfo ρ :=
  @CausalFlowPhysics.quantumMutualInfo_nonneg

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (ρ : DensityState (s × e)),
    vonNeumannEnt ρ ≤
      vonNeumannEnt (partialTraceB_density ρ) + vonNeumannEnt (partialTraceA_density ρ) :=
  @CausalFlowPhysics.vonNeumannEnt_subadditive

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ σ : DensityState s) (ω : DensityState e) (_ : SupportLe ρ.mat σ.mat),
    let ρGlobal := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let σGlobal := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker σ ω)
    let Φ := stinespringLocalChannel U hU.1 ω
    umegakiRelEnt ρGlobal σGlobal = umegakiRelEnt ρ σ ∧
    traceDist ρGlobal σGlobal = traceDist (DensityState.kronecker ρ ω) (DensityState.kronecker σ ω) ∧
    umegakiRelEnt (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ umegakiRelEnt ρ σ ∧
    traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDist ρ σ :=
  @CausalFlowPhysics.global_reversible_vs_local_arrow

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (ω : DensityState e)
    (_ : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω))).mat ω.mat),
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    localEntropyProduction ρS ρ'S ρ'E ω = umegakiRelEnt ρ' (DensityState.kronecker ρ'S ω) ∧
    localEntropyProduction ρS ρ'S ρ'E ω = quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω ∧
    0 ≤ localEntropyProduction ρS ρ'S ρ'E ω :=
  @CausalFlowPhysics.exact_quantum_entropy_production

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (ω : DensityState e)
    (_ : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω))).mat ω.mat),
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    localEntropyProduction ρS ρ'S ρ'E ω = 0 ↔ ρ' = DensityState.kronecker ρ'S ω :=
  @CausalFlowPhysics.exact_quantum_entropy_production_eq_zero_iff

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e] [Nonempty e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (H : Matrix e e ℂ) (hH : IsHermitian H) (β : ℝ),
    let ω := gibbsState H hH β
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    let deltaQ := (ρ'E.mat * H).trace.re - (ω.mat * H).trace.re
    β * deltaQ =
      (vonNeumannEnt ρS - vonNeumannEnt ρ'S) + quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω ∧
    vonNeumannEnt ρS - vonNeumannEnt ρ'S ≤ β * deltaQ :=
  @CausalFlowPhysics.quantum_landauer_thermal_bound

example : ∀ {s e κ : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : κ → Matrix (s × e) (s × e) ℂ) (hU : ∀ k, (U k)ᴴ * (U k) = 1)
    (ω : κ → DensityState e) (ε : ℝ) (ρ σ : DensityState s)
    (_ : traceDist ρ σ ≤ ε),
    let Φ : κ → OperationalChannel (quantumBaseNormSpace s) (quantumBaseNormSpace s) :=
      fun k => krausOperationalChannel (stinespringLocalChannel (U k) (hU k) (ω k))
    Becoming.Viability.Kernel ((statePairSystem Φ).toProcess allInputs)
      (fun q => (quantumBaseNormSpace s).baseDist q.1.val q.2.val ≤ ε)
      (densityToState ρ, densityToState σ) :=
  @CausalFlowPhysics.stinespring_induces_willems_viability

example :
    let ρInit := bellPhiPlus
    let ρS := partialTraceB_density ρInit
    let ω := DensityState.maxMixed (Fin 2)
    let ρFinal := (unitaryKrausChannel bellDisentangleU bellDisentangleU_isUnitary.1).applyDensity ρInit
    let ρ'S := partialTraceB_density ρFinal
    let ρ'E := partialTraceA_density ρFinal
    localEntropyProduction ρS ρ'S ρ'E ω = -Real.log 2 ∧
    localEntropyProduction ρS ρ'S ρ'E ω < 0 :=
  @CausalFlowPhysics.past_hypothesis_necessary_bell_countermodel

example :
    let mixed := DensityState.maxMixed (Fin 2)
    let out := (unitaryKrausChannel swapU swapU_isUnitary.1).applyDensity
      (DensityState.kronecker mixed CausalFlowPhysics.ket0State)
    let sys := partialTraceB_density out
    let bath := partialTraceA_density out
    IsUnitary swapU ∧ sys = CausalFlowPhysics.ket0State ∧ bath = mixed ∧ ¬ SupportLe bath.mat CausalFlowPhysics.ket0State.mat ∧
      localEntropyProduction mixed sys bath CausalFlowPhysics.ket0State = -Real.log 2 ∧
      localEntropyProduction mixed sys bath CausalFlowPhysics.ket0State < 0 :=
  @CausalFlowPhysics.singular_bath_support_necessary_swap_countermodel

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (X : Matrix s s ℂ) (i j : s),
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).apply X i j =
      decoherenceFactor V ω i j * X i j :=
  @CausalFlowPhysics.pointer_decoherence_entry_law

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (X : Matrix s s ℂ) (i : s),
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).apply X i i = X i i :=
  @CausalFlowPhysics.pointer_decoherence_diag_preserved

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (_ : OrthogonalEnvRecords V ω) (ρ : DensityState s),
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ =
      pinch.applyDensity ρ ∧
    (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ =
      diagState (diagDist ρ) :=
  @CausalFlowPhysics.orthogonal_records_eq_pinch

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (_ : OrthogonalEnvRecords V ω) (ρ σ : DensityState s),
    traceDist
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ)
      ((stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity σ) =
      ObservationalFidelity.tvDist (diagDist ρ) (diagDist σ) :=
  @CausalFlowPhysics.orthogonal_records_traceDist_eq_tvDist

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (_ : OrthogonalEnvRecords V ω)
    (e₁ e₂ : Effect (quantumBaseNormSpace s)),
    let Φ := krausOperationalChannel
      (stinespringLocalChannel (pointerControlledUnitary V)
        (pointerControlledUnitary_isUnitary V hV).1 ω)
    JointEffectCompatible (quantumBaseNormSpace s) (e₁.pullback Φ) (e₂.pullback Φ) :=
  @CausalFlowPhysics.orthogonal_records_effects_joint_compatible

example : ∀ {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (V : s → Matrix e e ℂ) (hV : ∀ i : s, IsUnitary (V i))
    (ω : DensityState e) (_ : OrthogonalEnvRecords V ω) (ρ σ : DensityState s),
    let ρ' := (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity ρ
    let σ' := (stinespringLocalChannel (pointerControlledUnitary V)
      (pointerControlledUnitary_isUnitary V hV).1 ω).applyDensity σ
    ρ'.mat * σ'.mat = σ'.mat * ρ'.mat ∧
    ∃ Φ : KrausChannel (Fin (Fintype.card s)) s (s × s),
      partialTraceB_density (Φ.applyDensity ρ') = ρ' ∧
      partialTraceA_density (Φ.applyDensity ρ') = ρ' ∧
      partialTraceB_density (Φ.applyDensity σ') = σ' ∧
      partialTraceA_density (Φ.applyDensity σ') = σ' :=
  @CausalFlowPhysics.orthogonal_records_states_broadcastable

example :
    let ω := DensityState.maxMixed (Fin 2)
    let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker ketPlusState ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    vonNeumannEnt ρ' = Real.log 2 ∧
    ρ'S = ω ∧
    ρ'S = pinch.applyDensity ketPlusState ∧
    ρ'E = ω ∧
    quantumMutualInfo ρ' = Real.log 2 ∧
    localEntropyProduction ketPlusState ρ'S ρ'E ω = Real.log 2 ∧
    0 < localEntropyProduction ketPlusState ρ'S ρ'E ω :=
  @CausalFlowPhysics.cz_einselection_entropy_and_classicality

example :
    let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
    let out := (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity ketPlusState
    decoherenceFactor czFamily ω 0 1 = (1 / 2 : ℂ) ∧
    out.mat 0 1 = (1 / 4 : ℂ) ∧
    out ≠ pinch.applyDensity ketPlusState :=
  @CausalFlowPhysics.cz_partial_decoherence_wall

example : ∀ {S P E : Type} {next : S → S} (_ : Becoming.Law.Lossless next)
    {part : S → P} {rest : S → E}
    (_ : ∀ x y : S, part x = part y → rest x = rest y → x = y)
    {xs : List S} (_ : Becoming.Distinct xs)
    (n : Nat) {ps : List P} {es : List E}
    (_ : ∀ x, x ∈ xs → part (Becoming.Law.orbit next x n) ∈ ps)
    (_ : ∀ x, x ∈ xs → rest (Becoming.Law.orbit next x n) ∈ es),
    xs.length ≤ ps.length * es.length :=
  @CausalFlowPhysics.lossless_global_compression_expands_environment

example : ∀ {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {I J : Λ → Type*} [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)]
    [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)]
    (α₀ : Λ) (_ : I α₀) (j₀ j₁ : J α₀) (_ : j₀ ≠ j₁),
    ∃ (ρ σ : DensityState (SectorIdx I J)),
      (∀ O ∈ localSubalgebra I J, (O * ρ.mat).trace = (O * σ.mat).trace) ∧
      ∃ (C : Matrix (SectorIdx I J) (SectorIdx I J) ℂ),
        C ∈ commutantSubalgebra I J ∧
        (C * ρ.mat).trace ≠ (C * σ.mat).trace :=
  @CausalFlowPhysics.subalgebra_commutant_blindness_and_healing

example : ∀ (N : ℕ) (β J : ℝ),
    cwExpectedMag N β J 0 = 0 :=
  @CausalFlowPhysics.cwExpectedMag_zero_field_eq_zero

example : ∀ (N : ℕ) (β J : ℝ),
    Tendsto (cwExpectedMag N β J) (𝓝 0) (𝓝 0) :=
  @CausalFlowPhysics.cwExpectedMag_tendsto_zero_field

example : ∀ (β J : ℝ),
    Becoming.Law.Commutes (cwMeanFieldStep β J) (fun m => -m) :=
  @CausalFlowPhysics.cwMeanFieldStep_commutes_neg

example : ∀ {β J r m : ℝ} (_ : 0 ≤ β * J) (_ : β * J < 1)
    (_ : |m| ≤ r),
    Becoming.Viability.Kernel (Becoming.detProcess (cwMeanFieldStep β J))
      (fun x => |x| ≤ r) m :=
  @CausalFlowPhysics.cwParamagnetic_certifies_kernel

example : ∀ {β J : ℝ} (_ : 0 ≤ β * J) (_ : β * J < 1) (m : ℝ),
    Tendsto (fun n => (Becoming.Law.run (cwMeanFieldStep β J) m).state n) atTop (𝓝 0) :=
  @CausalFlowPhysics.cwParamagnetic_tendsto_zero

example : ∀ {β J : ℝ} (_ : 1 < β * J),
    ∃ mStar : ℝ, 0 < mStar ∧ mStar < 1 ∧ cwMeanFieldStep β J mStar = mStar ∧
      cwMeanFieldStep β J (-mStar) = -mStar :=
  @CausalFlowPhysics.cwFerromagnetic_broken_fixed_points

example : ∀ {N k : ℕ} (_ : 1 ≤ N) (_ : k ≤ N),
    let E := Real.exp ((N : ℝ) * binEnt (k / (N : ℝ)))
    E / (N+1) ≤ (N.choose k : ℝ) ∧ (N.choose k : ℝ) ≤ E :=
  @CausalFlowPhysics.cwChoose_sandwich

example : ∀ {β J : ℝ} (_ : 1 < β*J),
    ∃ δ > 0, ∃ c > 0,
      (∀ᶠ N : ℕ in atTop, cwMass N β J 0 (fun y => |y| ≤ δ) ≤ ((N : ℝ)+1)^2 * Real.exp (-(N : ℝ)*c)) ∧
      Tendsto (fun N => cwMass N β J 0 (fun y => |y| ≤ δ)) atTop (𝓝 0) :=
  @CausalFlowPhysics.cw_equator_exponential_suppression

example : ∀ {β J : ℝ} (_ : 0 < β) (_ : 1 < β*J),
    ∃ mFloor > 0,
      (∀ N ≥ 1, Tendsto (cwExpectedMag N β J) (𝓝 0) (𝓝 0) ∧ cwExpectedMag N β J 0 = 0) ∧
      ∀ h > 0, ∀ᶠ N : ℕ in atTop, mFloor ≤ cwExpectedMag N β J h :=
  @CausalFlowPhysics.cw_noncommuting_thermodynamic_limits

example : ∀ (T : Nat) (cert : ObsTrace → Prop)
    (_ : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ tr, AlwaysProductIsolated tr → cert tr) ∧ (∀ tr, cert tr → AlwaysProductIsolated tr)) :=
  @CausalFlowPhysics.local_observation_prefix_cannot_certify_global_isolation

example : ∀ (T : Nat) (refutes : List (DensityState (Fin 2)) → Bool)
    (_ : ∀ tr, AlwaysProductIsolated tr → refutes (prefixOf T tr) = false),
    refutes (prefixOf T (bellReleaseTrace T)) = false :=
  @CausalFlowPhysics.local_sound_monitor_passes_bell_release

example : ∀ (T : Nat)
    (cert : (Nat → ℝ) → Prop)
    (_ : Becoming.Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ tr, (∀ t, 0 < tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, 0 < tr t)) :=
  @CausalFlowPhysics.finite_magnetization_prefix_cannot_certify_permanent_lock

example : ∀ {Pos F : Type} (p : Pos) (f : F),
    let w := causalFlowPhysicsWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  @CausalFlowPhysics.causal_flow_physics_firewall_not_entails

example : ∀ {V : Type*} (target : V → Prop)
    (v₀ : V) (_ : ¬ target v₀),
    ¬ (∀ d v, PhysicsLaw d → target v) :=
  @CausalFlowPhysics.causal_flow_physics_cannot_entail_target
