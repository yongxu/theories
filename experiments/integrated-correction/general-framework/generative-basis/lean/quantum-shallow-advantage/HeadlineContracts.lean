import QuantumShallowAdvantage

/-! Standalone statement contracts pinning all flagship theorems of `QuantumShallowAdvantage` (`BGK1`). -/

open QuantumShallowAdvantage Becoming Becoming.Kernel.FiniteCounting OperationalSpace
open scoped Matrix BigOperators

/-! ## Module 1: ClassicalLightCone (0 axioms, Init-only) -/

example : ∀ (L : Nat),
    (allValidSpecs L).length =
      L * L * (L - 1) * (L - 1) * (L - 2) * (L - 2) * (L - 3) :=
  @QuantumShallowAdvantage.allValidSpecs_length

example : ∀ {L : Nat} (spec : ValidGridSpec L),
    let rg := routeGridSpec spec
    (∀ v ∈ rg.leg1, (v.2 = spec.p₁.2 ∨ v.1 = spec.hubRow) ∧
      v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃) ∧
    (∀ v ∈ rg.leg2, (v.2 = spec.p₂.2 ∨ v.1 = spec.hubRow) ∧
      v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃) ∧
    (∀ v ∈ rg.leg3, (v.2 = spec.p₃.2 ∨ v.1 = spec.hubRow) ∧
      v ≠ rg.hub ∧ v ≠ spec.p₁ ∧ v ≠ spec.p₂ ∧ v ≠ spec.p₃) :=
  @QuantumShallowAdvantage.routeGridSpec_leg_geom

example : ∀ {L : Nat} (spec : ValidGridSpec L),
    let rg := routeGridSpec spec
    (∀ v, v ∈ rg.leg1 → v ∉ rg.leg2) ∧
    (∀ v, v ∈ rg.leg1 → v ∉ rg.leg3) ∧
    (∀ v, v ∈ rg.leg2 → v ∉ rg.leg3) :=
  @QuantumShallowAdvantage.routeGridSpec_paths_disjoint

example : ∀ {L K d : Nat} (C : GridCircuit L K d) (spec : ValidGridSpec L)
    (_ : IsIsolated C spec),
    (listFilter (fun t =>
      BGKRelation spec t.1 t.2.1 t.2.2
        (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2))) ghzPromiseTriples).length ≤ 3 :=
  @QuantumShallowAdvantage.isolated_spec_wins_at_most_three

example : ∀ {L K d : Nat} (C : GridCircuit L K d),
    totalWinCount C ≤ 3 * (allValidSpecs L).length + 27 * K ^ d * L ^ 6 :=
  @QuantumShallowAdvantage.bgk_classical_win_count_le

example : ∀ {L K d : Nat} (C : GridCircuit L K d)
    (_ : 27 * K ^ d * L ^ 6 < L * L * (L - 1) * (L - 1) * (L - 2) * (L - 2) * (L - 3)),
    ∃ spec : ValidGridSpec L, ∃ t ∈ ghzPromiseTriples,
      BGKRelation spec t.1 t.2.1 t.2.2 (evalGrid C (encodeGridInput spec t.1 t.2.1 t.2.2)) = false :=
  @QuantumShallowAdvantage.bgk_deterministic_nc0_impossibility

/-! ## Module 2: GHZQuantumPrimitives -/

example :
    Matrix.of (fun a b => bellPhiPlusVec a * star (bellPhiPlusVec b)) =
    QuantumOperatorLayer.bellPhiPlusMat :=
  @QuantumShallowAdvantage.bellPhiPlusVec_outer_eq_bellPhiPlusMat

example :
    QuantumOperatorLayer.partialTraceB ghzDensity.mat =
    ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  @QuantumShallowAdvantage.ghzDensity_single_marginal_maximally_mixed

example :
    ∀ a b c : Fin 2,
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ i3 : Fin 2,
        cnotMat (a, c) (a, i3) * cnotMat (a, b) (a, i2) * hadamardMat a i1 *
          (if i1 = 0 ∧ i2 = 0 ∧ i3 = 0 then (1 : ℂ) else 0)) = ghzVec (a, (b, c)) :=
  @QuantumShallowAdvantage.ghz_prepared_in_depth_three

example :
    ∀ (s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ : Bool) (_ : GHZPromise x₁ x₂ x₃),
    (∑ y1 : Bool, ∑ y2 : Bool, ∑ y3 : Bool,
      if pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ then
        Complex.normSq (ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3)
      else 0) = 1 ∧
    (∀ y1 y2 y3 : Bool,
      pauliGHZWin x₁ x₂ x₃ y1 y2 y3 s₁ s₂ s₃ t₁ t₂ t₃ m₀ m₂ m₃ = false →
      ghzOutcomeAmp s₁ t₁ s₂ t₂ s₃ t₃ m₀ m₂ m₃ x₁ x₂ x₃ y1 y2 y3 = 0) :=
  @QuantumShallowAdvantage.pauliFramed_ghz_born_prob_win_one

example :
    ∀ (s₁ t₁ s₂ t₂ s t : Bool),
    ∃ φ : ℂ, Complex.normSq φ = 1 ∧
      (∀ q1 q4 : Fin 2,
        bellSwapPostVec s₁ t₁ s₂ t₂ s t (q1, q4) =
          (1 / 2 : ℂ) * φ * framedBellRightVec (Bool.xor s₁ (Bool.xor s₂ s))
            (Bool.xor t₁ (Bool.xor t₂ t)) (q1, q4)) ∧
      (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (bellSwapPostVec s₁ t₁ s₂ t₂ s t (q1, q4))) =
        (1 / 4 : ℝ) :=
  @QuantumShallowAdvantage.bell_swap_four_qubit_exact

example :
    ∀ (S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ : Bool),
    ∃ φ : ℂ, Complex.normSq φ = 1 ∧
      (∀ p1 p2 p3 : Fin 2,
        hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)) =
          ((1 / 2 : ℂ) * invSqrt2) * φ *
            pauliFramedGHZVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3))) ∧
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, ∑ p3 : Fin 2,
        Complex.normSq (hubGHZFusionPostVec S₁ T₁ S₂ T₂ S₃ T₃ m₀ m₂ m₃ (p1, (p2, p3)))) =
        (1 / 8 : ℝ) :=
  @QuantumShallowAdvantage.hub_ghz_fusion_six_qubit_exact

example :
    ∀ (k : Nat) (ss ts : Fin k → Bool),
      (∃ φ : ℂ, Complex.normSq φ = 1 ∧
        ∀ q1 q4 : Fin 2,
          pathSwapState k ss ts (q1, q4) =
            ((1 / 2 : ℂ) ^ k) * φ *
              framedBellRightVec (xorList (List.ofFn ss)) (xorList (List.ofFn ts)) (q1, q4)) ∧
      (∑ q1 : Fin 2, ∑ q4 : Fin 2, Complex.normSq (pathSwapState k ss ts (q1, q4))) =
        pathSwapProb k ∧
      (∑ _ : Fin k → Bool, ∑ _ : Fin k → Bool, pathSwapProb k) = 1 :=
  @QuantumShallowAdvantage.path_swapping_exact_frame

/-! ## Module 3: QNC0GridProtocol -/

example : ∀ (L : Nat), Distinct (horizEdges L) :=
  @QuantumShallowAdvantage.distinct_horizEdges

example : ∀ (L : Nat), Distinct (vertEdges L) :=
  @QuantumShallowAdvantage.distinct_vertEdges

example : ∀ (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
    (bgkGridCircuit L spec x₁ x₂ x₃).depth = 5 :=
  @QuantumShallowAdvantage.bgkGridCircuit_depth_eq_five

example : ∀ (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
    ∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, PairwiseDisjoint lay.gates :=
  @QuantumShallowAdvantage.bgkGridCircuit_all_layers_disjoint

example : ∀ (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
    ∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, ∀ g ∈ lay.gates, GateIsGridLocal g :=
  @QuantumShallowAdvantage.bgkGridCircuit_grid_local

example : ∀ (L : Nat) (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool) (_ : GHZPromise x₁ x₂ x₃),
    bgkGridWinProb L spec x₁ x₂ x₃ = 1 :=
  @QuantumShallowAdvantage.bgkGridCircuit_win_prob_one

/-! ## Module 4: RandomizedSeparation -/

example : ∀ {L K d : Nat} (_ : 4 ≤ L) (C : GridCircuit L K d),
    detAvgWinProb C ≤
      (3 / 4 : ℝ) +
        (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
          (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) :=
  @QuantumShallowAdvantage.bgk_deterministic_avg_win_le

example : ∀ {L K d m : Nat} (_ : 4 ≤ L) (R : RandomizedGridCircuit L K d m),
    avgClassicalWinProb R ≤
      (3 / 4 : ℝ) +
        (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
          (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) :=
  @QuantumShallowAdvantage.bgk_randomized_nc0_upper_bound

example : ∀ (K d : Nat) {ε : ℝ} (_ : 0 < ε),
    ∃ L₀ : Nat, ∀ L, L₀ ≤ L → ∀ m (R : RandomizedGridCircuit L K d m),
      avgClassicalWinProb R < (3 / 4 : ℝ) + ε :=
  @QuantumShallowAdvantage.bgk_asymptotic_three_quarters_limit

example : ∀ (K d : Nat),
    ∀ L, 1728 * K ^ d + 6 ≤ L →
      (∀ m (R : RandomizedGridCircuit L K d m), avgClassicalWinProb R < (7 / 8 : ℝ)) ∧
      (∀ (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
        GHZPromise x₁ x₂ x₃ →
        (bgkGridCircuit L spec x₁ x₂ x₃).depth = 5 ∧
        (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, PairwiseDisjoint lay.gates) ∧
        (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, ∀ g ∈ lay.gates, GateIsGridLocal g) ∧
        bgkGridWinProb L spec x₁ x₂ x₃ = 1) :=
  @QuantumShallowAdvantage.bgk_unconditional_qnc0_vs_nc0_separation

example : ∀ {L K d m : Nat} (_ : 6 ≤ L)
    (R : RandomizedGridCircuit L K d m) (_ : (7 / 8 : ℝ) ≤ avgClassicalWinProb R),
    L ≤ 1728 * K ^ d :=
  @QuantumShallowAdvantage.bgk_classical_fanin_exponential_bound

example : ∀ {L K d m : Nat} (_ : 6 ≤ L) (_ : 2 ≤ K)
    (R : RandomizedGridCircuit L K d m) (_ : (7 / 8 : ℝ) ≤ avgClassicalWinProb R),
    Real.log ((L : ℝ) / 1728) / Real.log (K : ℝ) ≤ (d : ℝ) :=
  @QuantumShallowAdvantage.bgk_classical_depth_log_lower_bound

/-! ## Module 5: Root QuantumShallowAdvantage (Headline + Firewalls) -/

example : ∀ (K d : Nat) (L : Nat) (_ : 1728 * K ^ d + 6 ≤ L),
    (∀ m (R : RandomizedGridCircuit L K d m),
      avgClassicalWinProb R ≤
        (3 / 4 : ℝ) +
          (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
            (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) ∧
      avgClassicalWinProb R < (7 / 8 : ℝ)) ∧
    (∀ K' d' m', 2 ≤ K' → ∀ (R' : RandomizedGridCircuit L K' d' m'),
      (7 / 8 : ℝ) ≤ avgClassicalWinProb R' →
      Real.log ((L : ℝ) / 1728) / Real.log (K' : ℝ) ≤ (d' : ℝ)) ∧
    (∀ (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
      GHZPromise x₁ x₂ x₃ →
      (bgkGridCircuit L spec x₁ x₂ x₃).depth = 5 ∧
      (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, PairwiseDisjoint lay.gates) ∧
      (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, ∀ g ∈ lay.gates, GateIsGridLocal g) ∧
      bgkGridWinProb L spec x₁ x₂ x₃ = 1) :=
  @QuantumShallowAdvantage.bgk_headline_separation

example :
    QuantumOperatorLayer.partialTraceB ghzDensity.mat =
    (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  @QuantumShallowAdvantage.bgk_ghz_marginal_blindness

example : ∀ (T : Nat) (cert : (Nat → Bool) → Prop)
    (_ : Becoming.Kernel.Modal.Closed
      (fun a b => prefixTrace T a = prefixTrace T b) cert),
    ((∀ tr, cert tr → AlwaysFidelitous tr) → ¬ cert idealHardware) ∧
    ((∀ tr, AlwaysFidelitous tr → cert tr) → cert (collapseAfterHardware T)) ∧
    ¬ ((∀ tr, AlwaysFidelitous tr → cert tr) ∧ (∀ tr, cert tr → AlwaysFidelitous tr)) :=
  @QuantumShallowAdvantage.bgk_finite_grid_prefix_wall

example : ∀ (T : Nat) (refutes : (Nat → Bool) → Bool)
    (_ : ∀ tr, AlwaysFidelitous tr → refutes (prefixTrace T tr) = false),
    refutes (prefixTrace T (collapseAfterHardware T)) = false :=
  @QuantumShallowAdvantage.bgk_sound_monitor_passes_hardware_collapse

example :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), BGKLaw s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted bgkEvaluativeWitness.adverseEval :=
  @QuantumShallowAdvantage.bgk_evaluative_non_entails

example : ∀ {V : Type} (Target : BGKSystem → V → Prop) (v₀ : V)
    (_ : ¬ Target bgkWitnessSystem v₀),
    ¬ (∀ s v, BGKLaw s → Target s v) :=
  @QuantumShallowAdvantage.bgk_cannot_entail_target

example :
    ¬ (∀ s (pNeBQP : Bool), BGKLaw s → pNeBQP = true) :=
  @QuantumShallowAdvantage.bgk_separation_cannot_entail_p_ne_bqp

example :
    ∀ s : QuantumShallowAdvantage.DetMPStrategy,
      (∀ r c, QuantumShallowAdvantage.mpDetWins s r c = true) → False :=
  @QuantumShallowAdvantage.mp_det_no_all_nine

example :
    ∀ s : QuantumShallowAdvantage.DetMPStrategy,
      QuantumShallowAdvantage.mpDetWinCount s ≤ 8 :=
  @QuantumShallowAdvantage.mp_det_win_count_le_eight

example :
    QuantumShallowAdvantage.mpDetWinCount QuantumShallowAdvantage.mpEightWinStrategy = 8 :=
  @QuantumShallowAdvantage.mp_det_tight_eight

example :
    ∀ rng : QuantumShallowAdvantage.RandomizedMPStrategy,
      QuantumShallowAdvantage.mpRandomizedAvgWinProb rng ≤ (8 : ℝ) / 9 :=
  @QuantumShallowAdvantage.mp_randomized_lhv_le_eight_ninths

example :
    ∀ r c : QuantumShallowAdvantage.MPIdx,
      QuantumShallowAdvantage.mpQuantumQueryWinProb r c = 1 :=
  @QuantumShallowAdvantage.mp_quantum_win_prob_one

example :
    ((1 : ℝ) / 9) * QuantumShallowAdvantage.mpSumNine QuantumShallowAdvantage.mpQuantumQueryWinProb = 1 :=
  @QuantumShallowAdvantage.mp_quantum_avg_win_prob_one

example :
    ∀ d i j k l : Nat,
      QuantumShallowAdvantage.isZCheck d i j = true →
      QuantumShallowAdvantage.isXCheck d k l = true →
      (Finset.univ.filter fun q : Fin d × Fin d =>
        QuantumShallowAdvantage.inPlaqB i j q && QuantumShallowAdvantage.inPlaqB k l q).card % 2 = 0 :=
  @QuantumShallowAdvantage.rotatedSurface_css_commute

example :
    ∀ d i j : Nat,
      d % 2 = 1 → i ≤ d →
      QuantumShallowAdvantage.isZCheck d i j = QuantumShallowAdvantage.isXCheck d j (d - i) :=
  @QuantumShallowAdvantage.rotatedSurface_rot90_checks_iff

example :
    ∀ (d : Nat) (_ : 2 ≤ d) (q : Fin d × Fin d),
      QuantumShallowAdvantage.listXor ((List.range (d + 1)).map fun i =>
        QuantumShallowAdvantage.listXor ((List.range (d + 1)).map fun j =>
          QuantumShallowAdvantage.isZCheck d i j && QuantumShallowAdvantage.inPlaqB i j q)) =
      xor (QuantumShallowAdvantage.zLogicalMask q) (QuantumShallowAdvantage.rightColMask d q) :=
  @QuantumShallowAdvantage.rotatedSurface_rot90_xLogical_equiv_zLogical

example :
    ∀ (d : Nat) (hd : 0 < d) (e : Fin d × Fin d → Bool),
      (∀ i j, QuantumShallowAdvantage.isXCheck d i j = true →
        QuantumShallowAdvantage.plaqParity d e i j = false) →
      QuantumShallowAdvantage.zLogicalFlip d hd e = true →
      d ≤ QuantumShallowAdvantage.hammingWeight d e :=
  @QuantumShallowAdvantage.rotatedSurface_zDistance_ge_d

example :
    ∀ (d : Nat) (hd : 0 < d) (e : Fin d × Fin d → Bool),
      (∀ i j, QuantumShallowAdvantage.isZCheck d i j = true →
        QuantumShallowAdvantage.plaqParity d e i j = false) →
      QuantumShallowAdvantage.xLogicalFlip d hd e = true →
      d ≤ QuantumShallowAdvantage.hammingWeight d e :=
  @QuantumShallowAdvantage.rotatedSurface_xDistance_ge_d

example :
    ∀ (t : Nat) (e : Fin (2 * t + 1) × Fin (2 * t + 1) → Bool),
      QuantumShallowAdvantage.hammingWeight (2 * t + 1) e ≤ t →
      QuantumShallowAdvantage.zLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
        (QuantumShallowAdvantage.xorErr e (QuantumShallowAdvantage.minWeightZDecode (2 * t + 1) e)) = false :=
  @QuantumShallowAdvantage.rotatedSurface_decoder_recovers_below_half_distance

example :
    ∀ (t : Nat) (e : Fin (2 * t + 1) × Fin (2 * t + 1) → Bool),
      QuantumShallowAdvantage.hammingWeight (2 * t + 1) e ≤ t →
      QuantumShallowAdvantage.xLogicalFlip (2 * t + 1) (Nat.succ_pos (2 * t))
        (QuantumShallowAdvantage.xorErr e (QuantumShallowAdvantage.minWeightXDecode (2 * t + 1) e)) = false :=
  @QuantumShallowAdvantage.rotatedSurface_x_decoder_recovers_below_half_distance

example :
    ∀ (q : ℝ), 0 ≤ q → q ≤ 1 →
      ∀ (n k : Nat),
        QuantumShallowAdvantage.sumBitVec (fun e : QuantumShallowAdvantage.BitVecB n =>
          if k ≤ QuantumShallowAdvantage.bitWeight e then QuantumShallowAdvantage.bernWeight q e else 0) ≤
          (Nat.choose n k : ℝ) * q ^ k :=
  @QuantumShallowAdvantage.bernoulli_tail_le_choose_pow

example :
    ∀ (t : Nat) (q : ℝ),
      0 ≤ q → q ≤ 1 →
      QuantumShallowAdvantage.singlePatchFailProb (2 * t + 1) t q ≤
        (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1) :=
  @QuantumShallowAdvantage.singlePatchFailProb_le_choose_pow

example :
    ∀ (t : Nat) (q : ℝ),
      0 ≤ q → q ≤ 1 →
      QuantumShallowAdvantage.fourPatchLowWeightProb (2 * t + 1) t q ≥
        1 - 4 * (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1) :=
  @QuantumShallowAdvantage.noisy_css_low_weight_prob_ge

example :
    ∀ (r c : QuantumShallowAdvantage.MPIdx) (t : Nat) (q : ℝ),
      0 ≤ q → q ≤ 1 →
      QuantumShallowAdvantage.fourPatchLowWeightProb (2 * t + 1) t q ≤
        QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c t q :=
  @QuantumShallowAdvantage.fourPatchLowWeightProb_le_decodedGameWinProb

example :
    ∀ (r c : QuantumShallowAdvantage.MPIdx) (t : Nat) (q : ℝ),
      0 ≤ q → q ≤ 1 →
      QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c t q ≥
        1 - 4 * (Nat.choose ((2 * t + 1) * (2 * t + 1)) (t + 1) : ℝ) * q ^ (t + 1) :=
  @QuantumShallowAdvantage.noisy_css_decoded_game_win_prob_ge

example :
    QuantumShallowAdvantage.fourPatchLowWeightProb 3 1 ((1 : ℝ) / 40) ≥ (91 : ℝ) / 100 ∧
    (∀ r c : QuantumShallowAdvantage.MPIdx,
      (8 : ℝ) / 9 < QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40)) ∧
    ∀ (r c : QuantumShallowAdvantage.MPIdx) (rng : QuantumShallowAdvantage.RandomizedMPStrategy),
      QuantumShallowAdvantage.mpRandomizedAvgWinProb rng <
        QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40) :=
  @QuantumShallowAdvantage.noisy_css_d3_beats_eight_ninths_at_q0

example :
    QuantumShallowAdvantage.noisyCSSMPUnionFailBound 3 ((1 : ℝ) / 100) <
      QuantumShallowAdvantage.noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 100) ∧
    QuantumShallowAdvantage.noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 100) <
      QuantumShallowAdvantage.noisyCSSMPUnionFailBound 1 ((1 : ℝ) / 100) ∧
    (∀ r c : QuantumShallowAdvantage.MPIdx,
      (8 : ℝ) / 9 < QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 100)) ∧
    (∀ r c : QuantumShallowAdvantage.MPIdx,
      (8 : ℝ) / 9 < QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c 2 ((1 : ℝ) / 100)) ∧
    (∀ r c : QuantumShallowAdvantage.MPIdx,
      (8 : ℝ) / 9 < QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c 3 ((1 : ℝ) / 100)) :=
  @QuantumShallowAdvantage.noisy_css_d3_d5_d7_monotone_at_q1

example :
    QuantumShallowAdvantage.noisyCSSMPUnionFailBound 1 ((1 : ℝ) / 40) <
      QuantumShallowAdvantage.noisyCSSMPUnionFailBound 2 ((1 : ℝ) / 40) :=
  @QuantumShallowAdvantage.noisyCSSMPUnionFailBound_diverges_q0

example :
    QuantumShallowAdvantage.noisyCSSMPUnionFailBound 3 ((1 : ℝ) / 100) <
      QuantumShallowAdvantage.noisyCSSMPUnionFailBound 4 ((1 : ℝ) / 100) :=
  @QuantumShallowAdvantage.noisyCSSMPUnionFailBound_diverges_q1

example :
    ¬ (∀ w : QuantumShallowAdvantage.BGK2Witness,
      QuantumShallowAdvantage.BGK2NoisyLaw w → w.provesFull3DRHGFaultTolerance = true) :=
  @QuantumShallowAdvantage.bgk2_code_capacity_prep_not_entails_full_rhg

example :
    ¬ (∀ w : QuantumShallowAdvantage.BGK2Witness,
      QuantumShallowAdvantage.BGK2NoisyLaw w → w.establishesPNeBQP = true) :=
  @QuantumShallowAdvantage.bgk2_noisy_separation_not_entails_p_ne_bqp

example :
    ¬ (∀ w : QuantumShallowAdvantage.BGK2Witness,
      QuantumShallowAdvantage.BGK2NoisyLaw w → w.evaluativeAlignmentTarget = true) :=
  @QuantumShallowAdvantage.bgk2_evaluative_non_entails

example :
    ∀ T : Nat, ∃ trace : Nat → ℝ,
      (∀ k, k ≤ T → (8 : ℝ) / 9 < trace k) ∧ trace (T + 1) ≤ (8 : ℝ) / 9 :=
  @QuantumShallowAdvantage.bgk2_finite_noise_benchmark_prefix_wall

example :
    (∀ rng : QuantumShallowAdvantage.RandomizedMPStrategy,
      QuantumShallowAdvantage.mpRandomizedAvgWinProb rng ≤ (8 : ℝ) / 9) ∧
    (∀ r c : QuantumShallowAdvantage.MPIdx,
      QuantumShallowAdvantage.mpQuantumQueryWinProb r c = 1) ∧
    QuantumShallowAdvantage.fourPatchLowWeightProb 3 1 ((1 : ℝ) / 40) ≥ (91 : ℝ) / 100 ∧
    (∀ r c : QuantumShallowAdvantage.MPIdx,
      (8 : ℝ) / 9 < QuantumShallowAdvantage.fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40)) ∧
    ¬ (∀ w : QuantumShallowAdvantage.BGK2Witness,
      QuantumShallowAdvantage.BGK2NoisyLaw w → w.provesFull3DRHGFaultTolerance = true) ∧
    ¬ (∀ w : QuantumShallowAdvantage.BGK2Witness,
      QuantumShallowAdvantage.BGK2NoisyLaw w → w.establishesPNeBQP = true) :=
  @QuantumShallowAdvantage.bgk2_headline_noisy_css_separation
