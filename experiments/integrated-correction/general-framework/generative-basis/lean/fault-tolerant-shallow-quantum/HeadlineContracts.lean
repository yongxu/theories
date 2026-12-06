import FaultTolerantShallowQuantum

/-! Standalone statement contracts pinning all flagship theorems of `FaultTolerantShallowQuantum` (`BGK3`). -/

open FaultTolerantShallowQuantum Becoming OperationalSpace
open scoped BigOperators

/-! ## Module 1: RHGLatticeL1 (Pure `Init`, 0 axioms) -/

example : ∀ (c : Color4) (e f : RHGCoord) (_ : IsRHGCZGate c e f),
    l1Dist e f = 1 ∧ rhgRole e = .primalEdge ∧ rhgRole f = .primalFace :=
  @FaultTolerantShallowQuantum.rhgCZGate_bipartite_and_local

example : ∀ (c : Color4),
    (∀ e f₁ f₂, IsRHGCZGate c e f₁ → IsRHGCZGate c e f₂ → f₁ = f₂) ∧
    (∀ e₁ e₂ f, IsRHGCZGate c e₁ f → IsRHGCZGate c e₂ f → e₁ = e₂) ∧
    (∀ e₁ f₁ e₂ f₂, IsRHGCZGate c e₁ f₁ → IsRHGCZGate c e₂ f₂ → e₁ ≠ f₂) :=
  @FaultTolerantShallowQuantum.rhg_cz_layer_pairwise_disjoint

example : ∀ (cx cy cz : Nat) (e : RHGCoord) (_ : e ∈ primalCellEdges cx cy cz),
    countL1Neighbors e (primalCellFaces cx cy cz) = 2 :=
  @FaultTolerantShallowQuantum.rhg_primal_cell_edge_incidence_two

example : ∀ (vx vy vz : Nat) (f : RHGCoord) (_ : f ∈ dualCellFaces vx vy vz),
    countL1Neighbors f (dualCellEdges vx vy vz) = 2 :=
  @FaultTolerantShallowQuantum.rhg_dual_cell_face_incidence_two

example : rhgFoliationSchedule.length = 6 ∧ rhgFoliationSchedule.length ≤ 6 :=
  @FaultTolerantShallowQuantum.rhg_prep_depth_eq_six

example : ∀ (p q : RHGCoord) (_ : CausalReach rhgFoliationSchedule p q),
    l1Dist p q ≤ 4 ∧ l1Dist p q ≤ 6 :=
  @FaultTolerantShallowQuantum.rhg_causal_lightcone_radius_le_six

example : ∀ (s : DetMP3Strategy), mp3DetWinCount s ≤ 8 :=
  @FaultTolerantShallowQuantum.rhg_mp_det_win_count_le_eight

example : mp3DetWinCount mp3EightWinStrategy = 8 :=
  @FaultTolerantShallowQuantum.rhg_mp_det_tight_eight

example : ∀ (fA : MPIdx3 → Bool × Bool × Bool) (fB : MPIdx3 → Bool × Bool × Bool)
    (fx0 fz0 fx1 fz1 : Bool),
    mp3CountTrue (allMP3Queries.map (fun qc =>
      let a := fA qc.1
      let b := fB qc.2
      pauliFramedMP3Wins qc.1 qc.2 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 fx0 fz0 fx1 fz1)) ≤ 8 :=
  @FaultTolerantShallowQuantum.rhg_mp_pauli_framed_local_bound

/-! ## Module 2: SpacetimeSyndromeDistance -/

example : ∀ (k : Color4) (pEdge pFace : Pauli1),
    PlaqStabEquiv (rawCZPrimalMask k pEdge pFace)
      (reducedPlaqMask (reduceCZPrimalFault k pEdge pFace)) :=
  @FaultTolerantShallowQuantum.rhg_cyclic_cz_all_paulis_single_gcirc_edge

example : ∀ (m : Nat) (x₀ : Fin m) (E : List (GCircEdge m)),
    wallSum m x₀ (syndromeCount E) % 2 =
      (cutCount E (finCastSucc x₀) + cutCount E (finSucc x₀)) % 2 :=
  @FaultTolerantShallowQuantum.wallSum_syndromeCount_mod_two

example : ∀ (m : Nat) (E : List (GCircEdge m))
    (_ : ∀ v : CheckNode m, syndromeBit E v = false)
    (_ : primalLogicalFlip E = true),
    m + 1 ≤ E.length :=
  @FaultTolerantShallowQuantum.gcirc_homological_distance_ge_d

example : ∀ (m : Nat),
    (straightLogicalChain m).length = m + 1 ∧
    (∀ v : CheckNode m, syndromeBit (straightLogicalChain m) v = false) ∧
    primalLogicalFlip (straightLogicalChain m) = true :=
  @FaultTolerantShallowQuantum.gcirc_homological_distance_tight

example : ∀ {m : Nat} (plaq : RHGPlaquette m),
    let pair := [plaq.edge2, plaq.edge3].filterMap id
    let diag := [plaq.diag23].filterMap id
    (∀ v : CheckNode m, syndromeBit pair v = syndromeBit diag v) ∧
    (∀ k : Fin (m + 1), cutCount pair k % 2 = cutCount diag k % 2) :=
  @FaultTolerantShallowQuantum.plaq_hook_syndrome_and_cut_equiv

example : ∀ (m : Nat) (F : List (CircuitFault m))
    (_ : ∀ v : CheckNode m, syndromeBit (propagateCircuitPattern F) v = false)
    (_ : primalLogicalFlip (propagateCircuitPattern F) = true),
    m + 1 ≤ F.length :=
  @FaultTolerantShallowQuantum.rhg_circuit_level_distance_ge_d

example : ∀ (m t : Nat) (_ : 2 * t + 1 ≤ m + 1)
    (F : List (CircuitFault m)) (_ : F.length ≤ t),
    let F_dec := minWeightCircuitDecoder F
    F_dec.length ≤ F.length ∧
    (∀ v : CheckNode m,
      syndromeBit (propagateCircuitPattern F_dec) v = syndromeBit (propagateCircuitPattern F) v) ∧
    primalLogicalFlip (propagateCircuitPattern F_dec) =
      primalLogicalFlip (propagateCircuitPattern F) ∧
    primalLogicalFlip (propagateCircuitPattern F ++ propagateCircuitPattern F_dec) = false ∧
    (∀ F' : List (CircuitFault m), F'.length ≤ t →
      (∀ v : CheckNode m,
        syndromeBit (propagateCircuitPattern F') v = syndromeBit (propagateCircuitPattern F) v) →
      primalLogicalFlip (propagateCircuitPattern F') =
        primalLogicalFlip (propagateCircuitPattern F_dec)) :=
  @FaultTolerantShallowQuantum.rhg_unique_decoding_zero_logical_flip_le_t

example : ∀ (m : Nat) (F : List (DualCircuitFault m))
    (_ : ∀ v : DualCheckNode m, dualSyndromeBit F v = false)
    (_ : dualLogicalFlip F = true),
    m + 1 ≤ F.length :=
  @FaultTolerantShallowQuantum.rhg_dual_circuit_level_distance_ge_d

example : ∀ (m t : Nat) (_ : 2 * t + 1 ≤ m + 1)
    (F : List (DualCircuitFault m)) (_ : F.length ≤ t),
    let F_dec := minWeightDualCircuitDecoder F
    F_dec.length ≤ F.length ∧
    (∀ v : DualCheckNode m, dualSyndromeBit F_dec v = dualSyndromeBit F v) ∧
    dualLogicalFlip F_dec = dualLogicalFlip F :=
  @FaultTolerantShallowQuantum.rhg_dual_unique_decoding_zero_logical_flip_le_t

/-! ## Module 3: CircuitLevelThresholdSeparation -/

example : ∀ (p : ℝ) {n : Nat} (mask : CircuitBits n),
    sumCircuitBits (fun e : CircuitBits n =>
      if coversMask mask e = true then circuitBernWeight p e else 0) =
    p ^ (circuitBitWeight mask) :=
  @FaultTolerantShallowQuantum.sumCircuitBits_coversMask

example : ∀ (d k : Nat),
    5 * d ^ 2 *
      (18 ^ (2 * k - 1) * Nat.choose (2 * k - 1) k * 10 ^ k +
       18 ^ (2 * k) * Nat.choose (2 * k) k * 10 ^ k) ≤
    10 * d ^ 2 * 12960 ^ k :=
  @FaultTolerantShallowQuantum.rhg_3d_walk_witness_count_le

example : ∀ (N d t : Nat) (p_circ : ℝ)
    (_ : 0 ≤ p_circ) (_ : 12960 * p_circ ≤ (1 : ℝ) / 2)
    (witnesses : List (CircuitBits N))
    (_ : ∀ m ∈ witnesses, t + 1 ≤ circuitBitWeight m)
    (_ : ∀ k : Nat, t + 1 ≤ k →
      witnesses.countP (fun m => decide (circuitBitWeight m = k)) ≤ 10 * d ^ 2 * 12960 ^ k),
    percolationFailProb witnesses p_circ ≤ rhgBlockFailBound d t p_circ :=
  @FaultTolerantShallowQuantum.rhg_percolation_tail_bound

example : ∀ (N d t : Nat) (p_circ : ℝ)
    (_ : 0 ≤ p_circ) (_ : 12960 * p_circ ≤ (1 : ℝ) / 2)
    (decodeFails : CircuitBits N → Bool)
    (witnesses : List (CircuitBits N))
    (_ : ∀ e : CircuitBits N, decodeFails e = true → anyMaskCovered witnesses e = true)
    (_ : ∀ m ∈ witnesses, t + 1 ≤ circuitBitWeight m)
    (_ : ∀ k : Nat, t + 1 ≤ k →
      witnesses.countP (fun m => decide (circuitBitWeight m = k)) ≤ 10 * d ^ 2 * 12960 ^ k),
    sumCircuitBits (fun e : CircuitBits N =>
      if decodeFails e = true then circuitBernWeight p_circ e else 0) ≤
    rhgBlockFailBound d t p_circ :=
  @FaultTolerantShallowQuantum.decodeFails_prob_le_rhgBlockFailBound

example : ∀ (r c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool),
    mp3FramedBornWinProb r c fx0 fz0 fx1 fz1 = 1 :=
  @FaultTolerantShallowQuantum.pauliFramed_mp3_born_win_prob_one

example : ∀ (N d t : Nat) (p_circ : ℝ)
    (_ : 0 ≤ p_circ) (_ : 12960 * p_circ ≤ (1 : ℝ) / 2)
    (sectorFails : Fin 8 → CircuitBits N → Bool)
    (witnesses : Fin 8 → List (CircuitBits N))
    (_ : ∀ s : Fin 8, ∀ e : CircuitBits N,
      sectorFails s e = true → anyMaskCovered (witnesses s) e = true)
    (_ : ∀ s : Fin 8, ∀ m ∈ witnesses s, t + 1 ≤ circuitBitWeight m)
    (_ : ∀ s : Fin 8, ∀ k : Nat, t + 1 ≤ k →
      (witnesses s).countP (fun m => decide (circuitBitWeight m = k)) ≤ 10 * d ^ 2 * 12960 ^ k)
    (r c : MPIdx3) (fx0 fz0 fx1 fz1 : Bool),
    rhgMerminPeresWinLowerBound d t p_circ ≤
      noisyRHGMPWinProb sectorFails p_circ r c fx0 fz0 fx1 fz1 :=
  @FaultTolerantShallowQuantum.noisyRHGMPWinProb_ge

example : ∀ (rng : RandomizedMP3Strategy),
    mp3RandomizedAvgWinProb rng ≤ (8 : ℝ) / 9 :=
  @FaultTolerantShallowQuantum.mp3_randomized_lhv_le_eight_ninths

example :
    0 < rhgExplicitPCirc ∧
    12960 * rhgExplicitPCirc ≤ (1 : ℝ) / 2 ∧
    rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 ∧
    (8 : ℝ) / 9 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
    (17 : ℝ) / 18 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
    (7 : ℝ) / 8 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
    rhgBlockFailBound 9 4 rhgExplicitPCirc < rhgBlockFailBound 7 3 rhgExplicitPCirc ∧
    (∀ rng : RandomizedMP3Strategy,
      mp3RandomizedAvgWinProb rng < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) :=
  @FaultTolerantShallowQuantum.rhg_explicit_threshold_beats_eight_ninths

example : ∀ (p_circ : ℝ) (_ : 0 ≤ p_circ) (_ : 12960 * p_circ ≤ (1 : ℝ) / 2)
    {ε : ℝ} (_ : 0 < ε),
    ∃ t₀ : Nat, ∀ t : Nat, t₀ ≤ t → 8 * rhgBlockFailBound (2 * t + 1) t p_circ < ε :=
  @FaultTolerantShallowQuantum.rhg_asymptotic_threshold_suppression

example : ∀ {L K dc : Nat} (C : MPPauliGridCircuit L K dc)
    (a b h : Fin L) (_ : MPPauliIsolated C a b h),
    mpPauliTripleWinCount C a b h ≤ 8 :=
  @FaultTolerantShallowQuantum.mpPauli_isolated_triple_wins_at_most_eight

example : ∀ {L K dc : Nat} (C : MPPauliGridCircuit L K dc),
    mpPauliTotalWinCount C ≤ 8 * (L * (L - 1) * (L - 2)) + 14 * K ^ dc * L ^ 2 :=
  @FaultTolerantShallowQuantum.mpPauli_classical_nc0_win_count_le

example : ∀ {L K dc m : Nat} (_ : 4 ≤ L)
    (R : RandomizedMPPauliGridCircuit L K dc m),
    mpPauliAvgClassicalWinProb R ≤ (8 : ℝ) / 9 + (56 * (K : ℝ) ^ dc) / (9 * (L : ℝ)) :=
  @FaultTolerantShallowQuantum.mpPauli_randomized_nc0_upper_bound

example :
    (∀ (L K dc m : Nat), 112 * K ^ dc + 4 ≤ L →
      ∀ (R : RandomizedMPPauliGridCircuit L K dc m),
        mpPauliAvgClassicalWinProb R < (17 : ℝ) / 18 ∧
        mpPauliAvgClassicalWinProb R < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) ∧
    (∀ (L K dc m : Nat), 4 ≤ L → 2 ≤ K →
      ∀ (R : RandomizedMPPauliGridCircuit L K dc m),
        (17 : ℝ) / 18 ≤ mpPauliAvgClassicalWinProb R →
        Real.log ((L : ℝ) / 112) / Real.log (K : ℝ) ≤ (dc : ℝ)) :=
  @FaultTolerantShallowQuantum.rhg_beats_randomized_nc0_and_forces_log_depth

example : ∀ {L K dc m : Nat} (_ : 6 ≤ L) (_ : 2 ≤ K)
    (R' : QuantumShallowAdvantage.RandomizedGridCircuit L K dc m)
    (_ : rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ≤
      QuantumShallowAdvantage.avgClassicalWinProb R'),
    Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ (dc : ℝ) :=
  @FaultTolerantShallowQuantum.rhg_clears_bgk1_randomized_nc0_threshold

/-! ## Module 4: Root FaultTolerantShallowQuantum (Headline + Firewalls) -/

example :
    (rhgFoliationSchedule.length = 6 ∧
     (∀ p q, CausalReach rhgFoliationSchedule p q → l1Dist p q ≤ 6)) ∧
    ((∀ m t, 2 * t + 1 ≤ m + 1 → ∀ F : List (CircuitFault m), F.length ≤ t →
       primalLogicalFlip (propagateCircuitPattern (minWeightCircuitDecoder F)) =
         primalLogicalFlip (propagateCircuitPattern F)) ∧
     (∀ m t, 2 * t + 1 ≤ m + 1 → ∀ F : List (DualCircuitFault m), F.length ≤ t →
       dualLogicalFlip (minWeightDualCircuitDecoder F) = dualLogicalFlip F)) ∧
    ((∀ r c fx0 fz0 fx1 fz1, mp3FramedBornWinProb r c fx0 fz0 fx1 fz1 = 1) ∧
     0 < rhgExplicitPCirc ∧
     rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 ∧
     (8 : ℝ) / 9 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
     (∀ rng : RandomizedMP3Strategy,
       mp3RandomizedAvgWinProb rng < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc)) ∧
    ((∀ L K dc m, 112 * K ^ dc + 4 ≤ L → ∀ R : RandomizedMPPauliGridCircuit L K dc m,
       mpPauliAvgClassicalWinProb R < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) ∧
     (∀ L K dc m, 4 ≤ L → 2 ≤ K → ∀ R : RandomizedMPPauliGridCircuit L K dc m,
       (17 : ℝ) / 18 ≤ mpPauliAvgClassicalWinProb R →
       Real.log ((L : ℝ) / 112) / Real.log (K : ℝ) ≤ (dc : ℝ))) ∧
    (∀ p_circ : ℝ, 0 ≤ p_circ → 12960 * p_circ ≤ (1 : ℝ) / 2 →
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : Nat, ∀ t, t₀ ≤ t →
        8 * rhgBlockFailBound (2 * t + 1) t p_circ < ε) :=
  @FaultTolerantShallowQuantum.bgk3_headline_fault_tolerant_separation

example : ∀ (T : Nat) (cert : (Nat → Bool) → Prop)
    (_ : Becoming.Kernel.Modal.Closed
      (fun a b => rhgPrefixTrace T a = rhgPrefixTrace T b) cert),
    ((∀ tr, cert tr → AlwaysSubThreshold tr) → ¬ cert idealRHGHardware) ∧
    ((∀ tr, AlwaysSubThreshold tr → cert tr) → cert (collapseAfterRHGHardware T)) ∧
    ¬ ((∀ tr, AlwaysSubThreshold tr → cert tr) ∧ (∀ tr, cert tr → AlwaysSubThreshold tr)) :=
  @FaultTolerantShallowQuantum.bgk3_finite_noise_prefix_wall

example : ∀ (T : Nat) (refutes : (Nat → Bool) → Bool)
    (_ : ∀ tr, AlwaysSubThreshold tr → refutes (rhgPrefixTrace T tr) = false),
    refutes (rhgPrefixTrace T (collapseAfterRHGHardware T)) = false :=
  @FaultTolerantShallowQuantum.bgk3_sound_monitor_passes_threshold_collapse

example :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), BGK3Law s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted bgk3EvaluativeWitness.adverseEval :=
  @FaultTolerantShallowQuantum.bgk3_evaluative_non_entails

example : ∀ {V : Type} (Target : BGK3System → V → Prop) (v₀ : V)
    (_ : ¬ Target bgk3WitnessSystem v₀),
    ¬ (∀ s v, BGK3Law s → Target s v) :=
  @FaultTolerantShallowQuantum.bgk3_cannot_entail_target

example :
    ¬ (∀ s (pNeBQP : Bool), BGK3Law s → pNeBQP = true) :=
  @FaultTolerantShallowQuantum.bgk3_fault_tolerant_separation_not_entails_p_ne_bqp

example :
    ¬ (∀ s (nonMarkovianSafe : Bool), BGK3Law s → nonMarkovianSafe = true) :=
  @FaultTolerantShallowQuantum.bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk
