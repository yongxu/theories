import PnPFrontierBridge

/-!
# Headline Signature Contracts for `PnPFrontierBridge`

Pins the exact type signatures of key public theorems across all eight reconciled modules so
any accidental weakening breaks compilation immediately.
-/

namespace PnPFrontierBridge.HeadlineContracts

open PnPFrontierBridge.SpatialPackingWall
open PnPFrontierBridge.MetaComplexityKt
open PnPFrontierBridge.WilliamsBridge
open PnPFrontierBridge.CatalyticAndConvexityWalls
open PnPFrontierBridge.WhiteBoxTC0FastCAPP
open PnPFrontierBridge.SuperlinearWireTC0FastCAPP
open PnPFrontierBridge.WhiteBoxSeamAndDepth3TC0

def contract_exponential_hardware_forces_radius_wall :
    ∀ {n numGates R : Nat},
      2 ^ n ≤ numGates → numGates ≤ cubicPackingBound R → 2 ^ n ≤ (2 * R + 1) ^ 3 :=
  @exponential_hardware_forces_radius_wall

def contract_polytime_1d_tm_obeys_packing_bound :
    ∀ n : Nat, linearTapeSites (n ^ 2) ≤ cubicPackingBound (n ^ 2) :=
  @polytime_1d_tm_obeys_packing_bound

def contract_williams_algo_to_lb_contradiction :
    ∀ {sys : ClockedNondetSystem} {C : CircuitClass} {T_sim T_exp T_fast : Nat → Nat},
      NTimeHierarchyHyp sys T_sim T_exp →
      HasFastCAPP C T_fast →
      HasEasyWitness sys C T_exp T_exp →
      HasSuccinctCookLevin sys C T_exp T_fast T_sim →
      ¬ NEXPSubset sys C T_exp :=
  @williams_algo_to_lb_contradiction

def contract_affine_parity_capp_count :
    ∀ (mask : List Bool) (bias : Bool),
      1 ≤ mask.length → countAccept mask.length (evalAffine mask bias) = fastAffineCount mask bias :=
  @affine_parity_capp_count

def contract_nexp_lower_bound_never_entails_np_lower_bound :
    ∀ (w : WilliamsWorld),
      (∀ d v, holdsNexpLowerBound d v → npLowerBoundTarget v) →
      ∀ v : Bool, ¬ holdsNexpLowerBound w v :=
  @nexp_lower_bound_never_entails_np_lower_bound

def contract_no_fast_inverter_forces_positive_soi_defect :
    ∀ (tr : SoITriple) {n d c_f s gap : Nat},
      n ≤ tr.k_y + d →
      tr.k_xy ≤ n + c_f →
      s + 1 ≤ tr.k_x_given_y →
      d + c_f + gap ≤ s + 1 →
      tr.k_xy + gap ≤ tr.k_y + tr.k_x_given_y :=
  @no_fast_inverter_forces_positive_soi_defect

def contract_exact_mktp_oracle_breaks_forward_injection :
    ∀ (oracle : Nat → List Bool → Bool) (pref : Nat → List Bool),
      pref 0 = [] →
      (∀ i : Nat, ∃ b : Bool, pref (i + 1) = b :: pref i) →
      (∀ i : Nat, oracle (i + 1) (true :: pref i) = boolListEq (pref (i + 1)) (true :: pref i)) →
      ∀ n : Nat, recoverPrefixBits oracle n = pref n ∧ recoverQueryCount n = n :=
  @exact_mktp_oracle_breaks_forward_injection

def contract_hjkp_quadratic_proxy_ceiling :
    ∀ (cov : ConvexSubadditiveCover), cov.halfA * cov.halfB ≤ (cov.N : ℝ) ^ 2 :=
  @hjkp_quadratic_proxy_ceiling

def contract_catalytic_three_register_exact_restoration :
    ∀ {m : Nat} (x y a b r : ZMod m),
      catalyticMulStep x y (a, b, r) = (a, b, r + x * y) :=
  @catalytic_three_register_exact_restoration

def contract_randomized_bgk_collision_strict_gap :
    ∀ {pWin collisionArea totalArea : ℝ},
      0 < totalArea → collisionArea < totalArea →
      pWin ≤ (1 - collisionArea / totalArea) * (3 / 4 : ℝ) + (collisionArea / totalArea) * 1 →
      pWin < 1 :=
  @randomized_bgk_collision_strict_gap

def contract_noisy_majority3_amplification :
    ∀ {p : ℝ}, (1 / 2 : ℝ) < p → p < 1 → p < maj3 p ∧ maj3 p < 1 :=
  @noisy_majority3_amplification

def contract_spatial_packing_never_entails_p_ne_np :
    ∀ (w : PhysicalPackingWorld),
      (∀ d v, obeysSpatialPacking d v → asymptoticPNeNPTarget v) →
      ∀ v : Bool, ¬ obeysSpatialPacking w v :=
  @spatial_packing_never_entails_p_ne_np

def contract_upper_threshold_kleene_sound :
    ∀ {m : Nat} (U : UpperThresholdCircuit m) (k : Fin m → Kleene3) (x : Fin m → Bool),
      (∀ j : Fin m, (k j).refines (x j)) →
      (evalUpperKleene U k).refines (evalUpperBool U x) :=
  @upper_threshold_kleene_sound

def contract_greedy_quantile_bin_count_le_two_B :
    ∀ (N B h H G nLight qPairs : Nat),
      1 ≤ B → H ≤ N → G ≤ h + 1 →
      h * (N + 1) ≤ B * H →
      qPairs * (N + 1) ≤ B * (N - H) →
      nLight ≤ 2 * qPairs + G →
      h + nLight + 1 ≤ 2 * B :=
  @greedy_quantile_bin_count_le_two_B

def contract_exact_boundary_refinement_soundness :
    ∀ {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
      (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)),
      exactSatCount C = sureOneCount C parts + refinedBoundarySatCount C parts :=
  @exact_boundary_refinement_soundness

def contract_quantile_mitm_ambig_count_union_bound :
    ∀ {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
      (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)),
      B * ambigCount C parts ≤ s1 * 2 ^ (nL + nR) :=
  @quantile_mitm_ambig_count_union_bound

def contract_quantile_mitm_certified_additive_error :
    ∀ {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
      (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j))
      (eps : ℝ), 1 ≤ B → (s1 : ℝ) / (2 * (B : ℝ)) ≤ eps →
      quantileProbLo C parts ≤ exactAcceptProb C ∧
      exactAcceptProb C ≤ quantileProbHi C parts ∧
      |quantileProbMid C parts - exactAcceptProb C| ≤ (s1 : ℝ) / (2 * (B : ℝ)) ∧
      |quantileProbMid C parts - exactAcceptProb C| ≤ eps :=
  @quantile_mitm_certified_additive_error

def contract_quantile_mitm_capp_decides_two_thirds_one_third :
    ∀ {nL nR s1 B : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
      (parts : ∀ j : Fin s1, GateQuantilePartition nL B (C.layer1 j)),
      3 * s1 + 1 ≤ B →
      ((2 / 3 : ℝ) ≤ exactAcceptProb C ∨ exactAcceptProb C ≤ (1 / 3 : ℝ)) →
      (((1 / 2 : ℝ) ≤ quantileProbMid C parts) ↔ ((2 / 3 : ℝ) ≤ exactAcceptProb C)) :=
  @quantile_mitm_capp_decides_two_thirds_one_third

def contract_quantile_mitm_linear_saving :
    ∀ (n s1 B L : Nat),
      16 ≤ n → 2 ≤ L → L ≤ n / 8 →
      2 * B ≤ 2 ^ L → s1 ≤ 2 ^ L → L * s1 ≤ n / 4 →
      qmitmOps n s1 B ≤ 2 ^ (n - n / 16) ∧ qmitmOps n s1 B < 2 ^ n ∧ qmitmSpace n s1 B < 2 ^ n :=
  @quantile_mitm_linear_saving

def contract_quantile_mitm_cube_root_saving :
    ∀ (n s1 B L k : Nat),
      4 ≤ k → k ^ 3 ≤ n → 2 ≤ L → L ≤ n / 8 →
      2 * B ≤ 2 ^ L → s1 ≤ 2 ^ L → L * s1 ≤ n / 4 →
      qmitmOps n s1 B ≤ 2 ^ (n - k) ∧ qmitmOps n s1 B < 2 ^ n ∧ qmitmSpace n s1 B < 2 ^ n :=
  @quantile_mitm_cube_root_saving

def contract_tc0_sparse_bottom_williams_separation :
    ∀ {sys : ClockedNondetSystem} (spec : TC0SparseBottomSpec)
      {T_sim T_exp : Nat → Nat},
      NTimeHierarchyHyp sys T_sim T_exp →
      HasEasyWitness sys spec.C T_exp T_exp →
      HasSuccinctCookLevin sys spec.C T_exp (tc0SparseBottomOps spec) T_sim →
      ¬ NEXPSubset sys spec.C T_exp :=
  @tc0_sparse_bottom_williams_separation

def contract_wall_1b_sharp_phase_dichotomy :
    ∀ (n s1Sparse s1General B L k : Nat),
      4 ≤ k → k ^ 3 ≤ n → 1 ≤ B → 2 ≤ L → L ≤ n / 8 →
      2 * B ≤ 2 ^ L → s1Sparse ≤ 2 ^ L → L * s1Sparse ≤ n / 4 → n + 1 ≤ s1General →
      qmitmOps n s1Sparse B ≤ 2 ^ (n - k) ∧
      qmitmOps n s1Sparse B < 2 ^ n ∧
      2 ^ n < qmitmOps n s1General B :=
  @wall_1b_sharp_phase_dichotomy

def contract_theorem_a4a_linf_approx_lower_bound :
    ∀ {N t : Nat} (P1 P0 : DistOnBits N)
      (D : List Bool → ℝ) (Q : WalshPoly) (γ err : ℝ),
      ExactTWiseIndist t P1 P0 → Q.degLe t →
      γ ≤ |expectDist P1 D - expectDist P0 D| →
      (∀ y : List Bool, y ∈ allBitStrings N → |D y - WalshPoly.eval Q y| ≤ err) →
      γ / 2 ≤ err :=
  @theorem_a4a_linf_approx_lower_bound

def contract_theorem_a4a_sandwiching_gap_lower_bound :
    ∀ {N t : Nat} (P1 P0 : DistOnBits N)
      (D : List Bool → ℝ) (P_lo P_hi : WalshPoly) (γ : ℝ),
      ExactTWiseIndist t P1 P0 → P_hi.degLe t →
      (∀ y : List Bool, y ∈ allBitStrings N →
        WalshPoly.eval P_lo y ≤ D y ∧ D y ≤ WalshPoly.eval P_hi y) →
      γ ≤ expectDist P1 D - expectDist P0 D →
      γ ≤ expectDist P0 (fun y => WalshPoly.eval P_hi y - WalshPoly.eval P_lo y) :=
  @theorem_a4a_sandwiching_gap_lower_bound

def contract_theorem_a4b_planted_tribe_coupling_tv_bound :
    ∀ {k : Nat} (m t : Nat) (δ : ℝ) (alloc : Fin k → Nat),
      1 ≤ m → sumFinNat alloc ≤ t → (t : ℝ) / (m : ℝ) ≤ δ →
      sumFinReal (fun i => (alloc i : ℝ) / (m : ℝ)) ≤ (t : ℝ) / (m : ℝ) ∧
      sumFinReal (fun i => (alloc i : ℝ) / (m : ℝ)) ≤ δ :=
  @theorem_a4b_planted_tribe_coupling_tv_bound

def contract_theorem_a4b_noisy_repetition_hellinger_tv_bound :
    ∀ (t : Nat) (η δ : ℝ),
      4 * η ^ 2 ≤ 1 → 4 * (t : ℝ) * η ^ 2 ≤ δ ^ 2 →
      1 - (1 - 4 * η ^ 2) ^ t ≤ 4 * (t : ℝ) * η ^ 2 ∧
      1 - (1 - 4 * η ^ 2) ^ t ≤ δ ^ 2 :=
  @theorem_a4b_noisy_repetition_hellinger_tv_bound

def contract_theorem_a4c_dnf_grouping_lower_bound :
    ∀ {L : Nat}, 1 ≤ L → ∀ (pD μU δ γ : ℝ) (p1 pU : Fin L → ℝ),
      pD ≤ sumFinReal p1 →
      (∀ j : Fin L, p1 j ≤ pU j + δ) →
      sumFinReal pU ≤ μU →
      γ ≤ pD - μU →
      γ ≤ (L : ℝ) * δ ∧ γ / (L : ℝ) ≤ δ :=
  @theorem_a4c_dnf_grouping_lower_bound

def contract_theorem_a4c_magnification_padding_collapse :
    ∀ (epsMag α β : ℝ), 0 ≤ α → 0 ≤ β → epsMag < α + β →
      (1 + epsMag) / (1 + α + β) < 1 :=
  @theorem_a4c_magnification_padding_collapse

def contract_sparse_tc0_not_entails_general_tc0 :
    ¬ (∀ d v, holdsSparseTC0Separation d v → generalTC0SeparationTarget v) :=
  sparse_tc0_not_entails_general_tc0

def contract_whitebox_finite_benchmarks_never_entail_asymptotic_separation :
    ∀ (T : Nat) (cert : WhiteBoxBenchmarkRun → Prop),
      Becoming.Kernel.Modal.Closed
        (fun a b => whiteBoxBenchmarkPrefix T a = whiteBoxBenchmarkPrefix T b) cert →
      ¬ ((∀ r, r.asymptoticSeparated = true → cert r) ∧
         (∀ r, cert r → r.asymptoticSeparated = true)) :=
  @whitebox_finite_benchmarks_never_entail_asymptotic_separation

def contract_whitebox_tc0_not_entails_orientation :
    ¬ (∀ d v, whiteBoxMechanisticLaw d v → whiteBoxOrientationTarget v) :=
  whitebox_tc0_not_entails_orientation

def contract_cooccurrence_degree_sum_le_pair_sum :
    ∀ {n s1 : Nat} (C : Depth2THRCircuit n s1) (deg : Fin n → Nat),
      (∀ i : Fin n, deg i ≤ cooccurrenceDegBound C i) →
      sumFinNat deg ≤ cooccurrencePairSum C :=
  @cooccurrence_degree_sum_le_pair_sum

def contract_cooccurrence_is_turan_lower_bound :
    ∀ {n : Nat} (deg : Fin n → Nat) (kSize : Nat) (D2 : ℝ),
      0 ≤ D2 →
      (sumFinNat deg : ℝ) ≤ (n : ℝ) * D2 →
      sumFinReal (fun i : Fin n => 1 / (1 + (deg i : ℝ))) ≤ (kSize : ℝ) →
      (n : ℝ) / (1 + D2) ≤ (kSize : ℝ) :=
  @cooccurrence_is_turan_lower_bound

def contract_is_collapse_exact_ltf_equiv :
    ∀ {n s1 : Nat} (C : Depth2THRCircuit n s1) (part : CooccurrenceISPartition C)
      (xE xK : Fin n → Bool),
      evalDepth2 C (mergeAssign part.inK xE xK) = evalCollapsedLeafLTF C part xE xK :=
  @is_collapse_exact_ltf_equiv

def contract_is_collapse_exact_sat_soundness :
    ∀ {n s1 : Nat} (C : Depth2THRCircuit n s1) (part : CooccurrenceISPartition C)
      (eList kList : List (Fin n → Bool)),
      sumListNat (fun xE => sumListNat (fun xK =>
        cond (evalDepth2 C (mergeAssign part.inK xE xK)) 1 0) kList) eList =
      sumListNat (fun xE => sumListNat (fun xK =>
        cond (evalCollapsedLeafLTF C part xE xK) 1 0) kList) eList :=
  @is_collapse_exact_sat_soundness

def contract_is_collapse_breaks_wall_1b_superlinear_width :
    ∀ (n s1 k w B L s : Nat),
      1 ≤ B → n + 1 ≤ s1 → k ≤ n → 1 ≤ s →
      w + 1 ≤ 2 ^ L → k + 1 ≤ 2 ^ L → L + s + 1 ≤ k / 2 →
      isCollapseOps n k w ≤ 2 ^ (n - s) ∧ isCollapseOps n k w < 2 ^ n ∧ 2 ^ n < qmitmOps n s1 B :=
  @is_collapse_breaks_wall_1b_superlinear_width

def contract_is_collapse_superlinear_balanced_wires :
    ∀ (n d k L s : Nat),
      1 ≤ n → 2 ≤ d → k ≤ n → 1 ≤ s →
      n / (1 + d * (d - 1)) ≤ k →
      n * d + 1 ≤ 2 ^ L → k + 1 ≤ 2 ^ L → L + s + 1 ≤ k / 2 →
      n < n * d ∧ n / (1 + d * (d - 1)) ≤ k ∧ isCollapseOps n k (n * d) ≤ 2 ^ (n - s) :=
  @is_collapse_superlinear_balanced_wires

def contract_tc0_superlinear_wire_williams_separation :
    ∀ {sys : ClockedNondetSystem} (spec : TC0SuperlinearWireSpec)
      {T_sim T_exp : Nat → Nat},
      NTimeHierarchyHyp sys T_sim T_exp →
      HasEasyWitness sys spec.C T_exp T_exp →
      HasSuccinctCookLevin sys spec.C T_exp (tc0SuperlinearOps spec) T_sim →
      ¬ NEXPSubset sys spec.C T_exp :=
  @tc0_superlinear_wire_williams_separation

def contract_hoeffding_disagreement_implies_deviation_ge_margin2 :
    ∀ (curSum remSum theta S : Int),
      decide (theta ≤ S) ≠ hoeffdingMajBit curSum remSum theta →
      hoeffdingMargin2 curSum remSum theta ≤ 2 * S - (2 * curSum + remSum) ∨
      hoeffdingMargin2 curSum remSum theta ≤ (2 * curSum + remSum) - 2 * S :=
  @hoeffding_disagreement_implies_deviation_ge_margin2

def contract_hoeffding_freezing_union_bound_soundness :
    ∀ {s1 : Nat} (U : UpperThresholdCircuit s1) (xs : List (List Bool))
      (gEval : Fin s1 → List Bool → Bool) (kFrozen : Fin s1 → Kleene3)
      (deltaGate : Fin s1 → ℝ),
      (∀ j : Fin s1,
        (sumListNat (fun x => cond (!kleeneRefinesBool (kFrozen j) (gEval j x)) 1 0) xs : ℝ) ≤
          (xs.length : ℝ) * deltaGate j) →
      (sumListNat (fun x =>
        cond (!kleeneRefinesBool (evalUpperKleene U kFrozen)
          (evalUpperBool U (fun j => gEval j x))) 1 0) xs : ℝ) ≤
      (xs.length : ℝ) * sumFinReal deltaGate :=
  @hoeffding_freezing_union_bound_soundness

def contract_ci_branch_prune_certified_error :
    ∀ {M : Nat} (n : Nat) (leaves : Fin M → CIBranchLeaf) (eps : ℝ),
      sumFinNat (fun l => (leaves l).leafSize) = 2 ^ n →
      ((sumFinNat (fun l => (leaves l).ambig) +
        2 * sumFinNat (fun l => (leaves l).freezeBad) : Nat) : ℝ) /
        (2 * ((2 ^ n : Nat) : ℝ)) ≤ eps →
      let totalSat : ℝ := (sumFinNat (fun l => (leaves l).exactSat) : ℝ)
      let totalSure : ℝ := (sumFinNat (fun l => (leaves l).sureOne) : ℝ)
      let totalAmbig : ℝ := (sumFinNat (fun l => (leaves l).ambig) : ℝ)
      let totalBad : ℝ := (sumFinNat (fun l => (leaves l).freezeBad) : ℝ)
      let denom : ℝ := ((2 ^ n : Nat) : ℝ)
      let pLo : ℝ := (totalSure - totalBad) / denom
      let pHi : ℝ := (totalSure + totalAmbig + totalBad) / denom
      let pMid : ℝ := (pLo + pHi) / 2
      let pExact : ℝ := totalSat / denom
      pLo ≤ pExact ∧ pExact ≤ pHi ∧ pExact ≤ 1 ∧ |pMid - pExact| ≤ eps :=
  @ci_branch_prune_certified_error

def contract_route1b_unbalanced_wire_saving_positive :
    ∀ (δ α c_be ρ : ℝ),
      0 ≤ c_be → 0 < α → α < 1 →
      δ < ((c_be + ρ) / (2 + c_be)) * α →
      let β : ℝ := ((2 - ρ) / (2 + c_be)) * α
      β + (1 + δ) - 2 * α = (1 + δ) - (1 + c_be) * β - ρ * α ∧
      β + (1 + δ) - 2 * α < 1 - α ∧
      0 < 1 - α ∧
      1 - α < 1 :=
  @route1b_unbalanced_wire_saving_positive

def contract_route1b_arbitrary_weights_nine_eighths :
    ∀ (hServ : ServedioRegularityPremise) (γ : ℝ),
      0 < γ → γ < 1 / 8 →
      let δ : ℝ := 1 / 8 - γ
      let α : ℝ := 1 - 4 * γ
      let β : ℝ := (7 / 8 : ℝ) * α
      (1 < 1 + δ ∧ 1 + δ = 9 / 8 - γ) ∧
      β + (1 + δ) - 2 * α = (1 + δ) - β - hServ.survExp * α ∧
      β + (1 + δ) - 2 * α < 1 - α ∧
      0 < 1 - α :=
  @route1b_arbitrary_weights_nine_eighths

def contract_route1b_general_regular_six_fifths :
    ∀ (γ : ℝ),
      0 < γ → γ < 1 / 5 →
      let δ : ℝ := 1 / 5 - γ
      let α : ℝ := 1 - (5 / 2 : ℝ) * γ
      let β : ℝ := (4 / 5 : ℝ) * α
      (1 < 1 + δ ∧ 1 + δ = 6 / 5 - γ) ∧
      β + (1 + δ) - 2 * α = (1 + δ) - (3 / 2 : ℝ) * β ∧
      β + (1 + δ) - 2 * α < 1 - α ∧
      0 < 1 - α :=
  @route1b_general_regular_six_fifths

def contract_route1b_regular_gap_five_fourths :
    ∀ (hGap : RegularFanInGapPremise) (γ : ℝ),
      0 < γ → γ < 1 / 4 →
      let δ : ℝ := 1 / 4 - γ
      let α : ℝ := 1 - 2 * γ
      let β : ℝ := (3 / 4 : ℝ) * α
      (1 < 1 + δ ∧ 1 + δ = 5 / 4 - γ) ∧
      β + (1 + δ) - 2 * α = (1 + δ) - β - hGap.survExp * α ∧
      β + (1 + δ) - 2 * α < 1 - α ∧
      0 < 1 - α :=
  @route1b_regular_gap_five_fourths

def contract_route1b_derandomized_leaf_budget_subexp :
    ∀ (n k sMax B L s : Nat),
      k ≤ n → 1 ≤ s → 2 ≤ L →
      2 * B ≤ 2 ^ L → sMax ≤ 2 ^ L →
      L * sMax ≤ k / 4 → L + s + 1 ≤ k / 4 →
      derandomizedRRCIOps n k sMax B ≤ 2 ^ (n - s) ∧ derandomizedRRCIOps n k sMax B < 2 ^ n :=
  @route1b_derandomized_leaf_budget_subexp

def contract_low_rank_circuit_factors_through_latent :
    ∀ {n s1 r : Nat} {C : Depth2THRCircuit n s1}
      (fac : LowRankFactorization n s1 r C) (U : UpperThresholdCircuit s1)
      (x y : Fin n → Bool),
      (∀ t : Fin r, latentCoord fac x t = latentCoord fac y t) →
      evalUpperBool U (fun j => evalBottomGate C j x) =
      evalUpperBool U (fun j => evalBottomGate C j y) :=
  @low_rank_circuit_factors_through_latent

def contract_rank1_exact_latent_collapse :
    ∀ {n s1 : Nat} {C : Depth2THRCircuit n s1}
      (fac : LowRankFactorization n s1 1 C) (j : Fin s1) (x : Fin n → Bool),
      evalBottomGate C j x =
      decide (fac.denom j * C.layer1Theta j ≤
        fac.coeff j ⟨0, Nat.succ_pos 0⟩ * latentCoord fac x ⟨0, Nat.succ_pos 0⟩) :=
  @rank1_exact_latent_collapse

def contract_rank1_ops_breaks_wall_1b :
    ∀ (n s1 sUp B L k : Nat),
      1 ≤ B → n + 1 ≤ s1 → 1 ≤ k →
      s1 * (n + sUp + 1) ≤ 2 ^ L → L + k ≤ n / 2 →
      rank1Ops n s1 sUp ≤ 2 ^ (n - k) ∧ rank1Ops n s1 sUp < 2 ^ n ∧ 2 ^ n < qmitmOps n s1 B :=
  @rank1_ops_breaks_wall_1b

def contract_one_sided_tight_partition_soundness :
    ∀ {nL nR s1 : Nat} (C : WhiteBoxTC0Circuit nL nR s1)
      (tp : OneSidedTightPartition nL s1 C.layer1),
      sumListNat (fun v => sumListNat (fun u =>
        cond (decide (evalTightPartitionKleene C tp u v = .kTrue)) 1 0)
        (allBitStrings nL)) (allBitStrings nR) ≤ exactSatCount C ∧
      exactSatCount C ≤
      sumListNat (fun v => sumListNat (fun u =>
        cond (decide (evalTightPartitionKleene C tp u v = .kTrue)) 1 0)
        (allBitStrings nL)) (allBitStrings nR) +
      sumListNat (fun v => sumListNat (fun u =>
        cond (decide (evalTightPartitionKleene C tp u v = .kBot)) 1 0)
        (allBitStrings nL)) (allBitStrings nR) :=
  @one_sided_tight_partition_soundness

def contract_const_rank_matousek_breaks_dense_tensor :
    ∀ (n s1 r M B L k : Nat),
      1 ≤ B → n + 1 ≤ s1 → 1 ≤ r → 1 ≤ k →
      s1 ≤ 2 ^ L → M ≤ 2 ^ L → L * r + k + 1 ≤ n / 2 →
      constRankMatousekOps n s1 r M ≤ 2 ^ (n - k) ∧
      constRankMatousekOps n s1 r M < 2 ^ n ∧
      2 ^ n < (2 * B) ^ s1 :=
  @const_rank_matousek_breaks_dense_tensor

def contract_gaussian_moment_sketch_counterexample :
    ∀ (tailW : List Int) (pSketch : ℝ),
      absSumInt tailW < 100 → (5 / 6 : ℝ) ≤ pSketch →
      (∀ (b0 : Bool) (rest : List Bool),
        decide ((100 : Int) ≤ dotInt (10000 :: tailW) (b0 :: rest)) = b0) ∧
      (1 / 3 : ℝ) ≤ |pSketch - (1 / 2 : ℝ)| :=
  @gaussian_moment_sketch_counterexample

def contract_int_vectors_dependent_of_lt :
    ∀ {m r : Nat} (A : Fin m → Fin r → Int),
      r < m →
      ∃ c : Fin m → Int, (∃ j : Fin m, c j ≠ 0) ∧
        ∀ t : Fin r, sumFinInt (fun j => c j * A j t) = 0 :=
  @int_vectors_dependent_of_lt

def contract_wall_1b2_is_collapse_forced_singleton :
    ∀ {n s1 : Nat} {C : Depth2THRCircuit n s1},
      DenseFullRankExpander n s1 C →
      1 ≤ s1 →
      ∀ (part : CooccurrenceISPartition C),
      2 ≤ n →
      let kSize := sumFinNat (fun i : Fin n => cond (part.inK i) 1 0)
      kSize ≤ 1 ∧ 2 ^ n ≤ isCollapseOps n kSize (bottomWireCount C) :=
  @wall_1b2_is_collapse_forced_singleton

def contract_wall_1b2_low_rank_forced_full_rank :
    ∀ {n s1 r : Nat} {C : Depth2THRCircuit n s1},
      DenseFullRankExpander n s1 C →
      LowRankFactorization n s1 r C →
      s1 ≤ r :=
  @wall_1b2_low_rank_forced_full_rank

def contract_wall_1b2_route1b_single_round_obstruction :
    ∀ (n m s1 L c0 : Nat),
      m ≤ n → c0 * n ^ 2 < s1 ^ 2 * L ^ 3 →
      ¬ (s1 ^ 2 * L ^ 3 ≤ c0 * m * n) :=
  @wall_1b2_route1b_single_round_obstruction

def contract_superlinear_tc0_nexp_never_entails_np :
    ∀ {sys : ClockedNondetSystem} (spec : TC0SuperlinearWireSpec)
      {T_sim T_exp : Nat → Nat}
      (hHier : NTimeHierarchyHyp sys T_sim T_exp)
      (hEW : HasEasyWitness sys spec.C T_exp T_exp)
      (hCL : HasSuccinctCookLevin sys spec.C T_exp (tc0SuperlinearOps spec) T_sim),
      (∀ d v, holdsNexpLowerBound d v → npLowerBoundTarget v) →
      ∀ v : Bool, ¬ holdsNexpLowerBound
        { sys := sys, C := spec.C, T_exp := T_exp,
          nexpSeparated := tc0_superlinear_wire_williams_separation spec hHier hEW hCL } v :=
  @superlinear_tc0_nexp_never_entails_np

def contract_depth2_superlinear_not_entails_general_tc0 :
    ¬ (∀ d v, holdsDepth2SuperlinearSeparation d v → generalDepthIndepTC0Target v) :=
  depth2_superlinear_not_entails_general_tc0

def contract_superlinear_tc0_not_entails_orientation :
    ¬ (∀ d v, superlinearMechanisticLaw d v → superlinearOrientationTarget v) :=
  superlinear_tc0_not_entails_orientation

def contract_wall_1c_low_pkt_is_deobfuscation_exact_eval :
    ∀ {n s1 : Nat} (seam : DeobfuscationISSeam n s1) (xE xK : Fin n → Bool),
      seam.obfEval (mergeAssign seam.part.inK xE xK) =
      evalCollapsedLeafLTF seam.decoded seam.part xE xK :=
  @wall_1c_low_pkt_is_deobfuscation_exact_eval

def contract_wall_1c_low_pkt_rank_deobfuscation_exact_eval :
    ∀ {n s1 r : Nat} (seam : DeobfuscationRankSeam n s1 r) (x y : Fin n → Bool),
      (∀ t : Fin r, latentCoord seam.fac x t = latentCoord seam.fac y t) →
      seam.obfEval x = seam.obfEval y :=
  @wall_1c_low_pkt_rank_deobfuscation_exact_eval

def contract_wall_1c_deobfuscation_subexp_ops_bound :
    ∀ (n k leafOps leafLog s : Nat),
      1 ≤ s → leafOps + 1 ≤ 2 ^ leafLog → k + leafLog + s ≤ n →
      deobfSeamOps k leafOps ≤ 2 ^ (n - s) ∧ deobfSeamOps k leafOps < 2 ^ n :=
  @wall_1c_deobfuscation_subexp_ops_bound

def contract_wall_1c_incompressible_spn_resists_low_pkt :
    ∀ {run : FuelFamily}, FuelMonotone run → ∀ (e k t : Nat) (tr : SoITriple)
      {n d c_f s gap : Nat},
      n ≤ tr.k_y + d → tr.k_xy ≤ n + c_f →
      s + 1 ≤ tr.k_x_given_y → d + c_f + gap ≤ s + 1 →
      (¬ ∀ x, x < 2 ^ k + 1 → BoundedDescribed run e k t x) ∧
      (tr.k_xy + gap ≤ tr.k_y + tr.k_x_given_y) :=
  @wall_1c_incompressible_spn_resists_low_pkt

def contract_wall_1c_deobfuscation_williams_separation :
    ∀ {sys : ClockedNondetSystem} (spec : DeobfSeamWilliamsSpec)
      {T_sim T_exp : Nat → Nat},
      NTimeHierarchyHyp sys T_sim T_exp →
      HasEasyWitness sys spec.C T_exp T_exp →
      HasSuccinctCookLevin sys spec.C T_exp (deobfSeamOpsOf spec) T_sim →
      ¬ NEXPSubset sys spec.C T_exp :=
  @wall_1c_deobfuscation_williams_separation

def contract_murray_williams_nqp_pushdown_crossover :
    ∀ (spec : MurrayWilliamsNQPSpec) (n : Nat),
      spec.n0 ≤ n →
      nqpFastCappBudget spec n ≤ nqpSimBudget spec n ∧
      nqpSimBudget spec n < nqpHierBudget spec n :=
  @murray_williams_nqp_pushdown_crossover

def contract_murray_williams_nqp_williams_separation :
    ∀ {sys : ClockedNondetSystem} (spec : MurrayWilliamsNQPSpec),
      (∀ n : Nat, spec.n0 ≤ n → (spec.logN n) ^ spec.cHier ≤ n) →
      NTimeHierarchyHyp sys (nqpSimBudget spec) (nqpHierBudget spec) →
      HasEasyWitness sys spec.C (nqpHierBudget spec) (nqpHierBudget spec) →
      HasSuccinctCookLevin sys spec.C (nqpHierBudget spec) (nqpFastCappBudget spec)
        (nqpSimBudget spec) →
      ¬ NEXPSubset sys spec.C (nqpHierBudget spec) :=
  @murray_williams_nqp_williams_separation

def contract_fixed_poly_vs_padded_pnp_noncontradiction :
    ∀ (n k cSat kPrime c0 d0 : Nat),
      2 ≤ n → 1 ≤ cSat →
      n ^ kPrime ≤ n ^ (cSat * kPrime) ∧
      (c0 * k + d0 < kPrime → n ^ (c0 * k + d0) < n ^ kPrime) :=
  @fixed_poly_vs_padded_pnp_noncontradiction

def contract_rademacher_cosh_mgf_le :
    ∀ (t : ℝ), (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) :=
  @rademacher_cosh_mgf_le

def contract_hoeffding_upper_tail_bitcube :
    ∀ (ws : List Int) (margin : ℝ),
      0 ≤ margin → 0 < sumSqListInt ws →
      (sumListNat (fun x =>
        if margin ≤ (dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2 then 1 else 0)
        (allBitStrings ws.length) : ℝ) / ((2 ^ ws.length : Nat) : ℝ) ≤
      Real.exp (-2 * margin ^ 2 / (sumSqListInt ws : ℝ)) :=
  @hoeffding_upper_tail_bitcube

def contract_hoeffding_freezing_disagreement_exp_bound :
    ∀ (curSum : Int) (remW : List Int) (theta : Int),
      0 < sumSqListInt remW →
      (sumListNat (fun x =>
        cond (decide (decide (theta ≤ curSum + dotInt remW x) ≠
          hoeffdingMajBit curSum (sumListInt remW) theta)) 1 0)
        (allBitStrings remW.length) : ℝ) ≤
      ((2 ^ remW.length : Nat) : ℝ) *
        Real.exp (-((hoeffdingMargin2 curSum (sumListInt remW) theta : ℝ) ^ 2) /
          (2 * (sumSqListInt remW : ℝ))) :=
  @hoeffding_freezing_disagreement_exp_bound

def contract_hoeffding_freezing_internalized_union_bound :
    ∀ {s1 m : Nat} (U : UpperThresholdCircuit s1)
      (curSum : Fin s1 → Int) (remW : Fin s1 → List Int) (theta : Fin s1 → Int),
      (∀ j : Fin s1, (remW j).length = m) →
      (∀ j : Fin s1, 0 < sumSqListInt (remW j)) →
      let kFrozen : Fin s1 → Kleene3 := fun j =>
        if hoeffdingMajBit (curSum j) (sumListInt (remW j)) (theta j) then .kTrue else .kFalse
      let deltaGate : Fin s1 → ℝ := fun j =>
        Real.exp (-((hoeffdingMargin2 (curSum j) (sumListInt (remW j)) (theta j) : ℝ) ^ 2) /
          (2 * (sumSqListInt (remW j) : ℝ)))
      (sumListNat (fun x =>
        cond (!kleeneRefinesBool (evalUpperKleene U kFrozen)
          (evalUpperBool U (fun j => decide (theta j ≤ curSum j + dotInt (remW j) x)))) 1 0)
        (allBitStrings m) : ℝ) ≤
      ((allBitStrings m).length : ℝ) * sumFinReal deltaGate :=
  @hoeffding_freezing_internalized_union_bound

def contract_sumListReal_sq_dotInt_centered_eq :
    ∀ ws : List Int,
      sumListReal (fun x => ((dotInt ws x : ℝ) - (sumListInt ws : ℝ) / 2) ^ 2)
        (allBitStrings ws.length) =
      ((2 ^ ws.length : Nat) : ℝ) * ((sumSqListInt ws : ℝ) / 4) :=
  @sumListReal_sq_dotInt_centered_eq

def contract_berry_esseen_smoothing_interval_bound :
    ∀ (F Φ : ℝ → ℝ) (C_BE η σ a b : ℝ),
      0 < σ → a ≤ b →
      |F a - Φ (a / σ)| ≤ C_BE * η →
      |F b - Φ (b / σ)| ≤ C_BE * η →
      Φ (b / σ) - Φ (a / σ) ≤ ((b - a) / σ) * (1 / Real.sqrt (2 * Real.pi)) →
      F b - F a ≤ 2 * C_BE * η + (b - a) / (2 * σ) :=
  @berry_esseen_smoothing_interval_bound

def contract_depth3_is_collapse_exact_depth2_equiv :
    ∀ {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2)
      (part1 : CooccurrenceISPartition (depth3BottomProjection C)) (xE1 xK1 : Fin n → Bool),
      evalDepth3 C (mergeAssign part1.inK xE1 xK1) =
      evalDepth2 (collapsedDepth2OfDepth3 C part1 xE1) xK1 :=
  @depth3_is_collapse_exact_depth2_equiv

def contract_depth3_recursive_is_collapse_exact_ltf_equiv :
    ∀ {n s1 s2 : Nat} (C : Depth3THRCircuit n s1 s2)
      (part1 : CooccurrenceISPartition (depth3BottomProjection C)) (xE1 : Fin n → Bool)
      (part2 : CooccurrenceISPartition (collapsedDepth2OfDepth3 C part1 xE1))
      (xE2 xK2 : Fin n → Bool),
      evalDepth3 C (mergeAssign part1.inK xE1 (mergeAssign part2.inK xE2 xK2)) =
      evalCollapsedLeafLTF (collapsedDepth2OfDepth3 C part1 xE1) part2 xE2 xK2 :=
  @depth3_recursive_is_collapse_exact_ltf_equiv

def contract_depth3_recursive_is_collapse_subexp_ops :
    ∀ (n k1 k2 w1 w2 L s : Nat),
      k1 ≤ n → k2 ≤ k1 → 1 ≤ s →
      w1 + 1 ≤ 2 ^ L → w2 + 1 ≤ 2 ^ L → k2 + 1 ≤ 2 ^ L →
      L + (s + 1) + 1 ≤ k2 / 2 →
      depth3ISCollapseOps n k1 k2 w1 w2 ≤ 2 ^ (n - s) ∧
      depth3ISCollapseOps n k1 k2 w1 w2 < 2 ^ n :=
  @depth3_recursive_is_collapse_subexp_ops

def contract_depth3_is_collapse_williams_separation :
    ∀ {sys : ClockedNondetSystem} (spec : Depth3ISCollapseSpec)
      {T_sim T_exp : Nat → Nat},
      NTimeHierarchyHyp sys T_sim T_exp →
      HasEasyWitness sys spec.C T_exp T_exp →
      HasSuccinctCookLevin sys spec.C T_exp (depth3ISCollapseOpsOf spec) T_sim →
      ¬ NEXPSubset sys spec.C T_exp :=
  @depth3_is_collapse_williams_separation

def contract_depth3_ci_branch_prune_certified_error :
    ∀ {M : Nat} (n : Nat) (leaves : Fin M → Depth3CIBranchLeaf) (eps : ℝ),
      sumFinNat (fun l => (leaves l).leafSize) = 2 ^ n →
      ((sumFinNat (fun l => (leaves l).ambig) +
        2 * sumFinNat (fun l => (leaves l).freezeBad1 + (leaves l).freezeBad2) : Nat) : ℝ) /
        (2 * ((2 ^ n : Nat) : ℝ)) ≤ eps →
      let totalSat : ℝ := (sumFinNat (fun l => (leaves l).exactSat) : ℝ)
      let totalSure : ℝ := (sumFinNat (fun l => (leaves l).sureOne) : ℝ)
      let totalAmbig : ℝ := (sumFinNat (fun l => (leaves l).ambig) : ℝ)
      let totalBad : ℝ :=
        (sumFinNat (fun l => (leaves l).freezeBad1 + (leaves l).freezeBad2) : ℝ)
      let denom : ℝ := ((2 ^ n : Nat) : ℝ)
      let pLo : ℝ := (totalSure - totalBad) / denom
      let pHi : ℝ := (totalSure + totalAmbig + totalBad) / denom
      let pMid : ℝ := (pLo + pHi) / 2
      let pExact : ℝ := totalSat / denom
      pLo ≤ pExact ∧ pExact ≤ pHi ∧ |pMid - pExact| ≤ eps :=
  @depth3_ci_branch_prune_certified_error

def contract_depth3_two_stage_freezing_union_bound :
    ∀ {s1 s2 : Nat} (layer2 : Fin s2 → LayerGate s1) (topGate : LayerGate s2)
      (xs : List (List Bool)) (g1Eval : Fin s1 → List Bool → Bool)
      (k1Frozen : Fin s1 → Kleene3) (k2Frozen : Fin s2 → Kleene3)
      (delta1 : Fin s1 → ℝ) (delta2 : Fin s2 → ℝ),
      (∀ j : Fin s1,
        (sumListNat (fun x => cond (!kleeneRefinesBool (k1Frozen j) (g1Eval j x)) 1 0) xs : ℝ) ≤
          (xs.length : ℝ) * delta1 j) →
      (∀ m : Fin s2,
        (sumListNat (fun x =>
          cond (!kleeneRefinesBool (k2Frozen m)
            (evalLayerGateBool (layer2 m) (fun j => g1Eval j x))) 1 0) xs : ℝ) ≤
          (xs.length : ℝ) * delta2 m) →
      (sumListNat (fun x =>
        cond (!kleeneRefinesBool (evalLayerGateKleene topGate k2Frozen)
          (evalLayerGateBool topGate (fun m =>
            evalLayerGateBool (layer2 m) (fun j => g1Eval j x)))) 1 0) xs : ℝ) ≤
      (xs.length : ℝ) * sumFinReal delta2 ∧
      (sumListNat (fun x =>
        cond (!kleeneRefinesBool (evalUpperKleene
          (.composeLayer layer2 (.topGate topGate)) k1Frozen)
          (evalLayerGateBool topGate (fun m =>
            evalLayerGateBool (layer2 m) (fun j => g1Eval j x)))) 1 0) xs : ℝ) ≤
      (xs.length : ℝ) * sumFinReal delta1 :=
  @depth3_two_stage_freezing_union_bound

def contract_depth3_route1b_two_stage_saving_positive :
    ∀ (δ₁ α₁ c_be1 ρ₁ δ₂ α₂ c_be2 ρ₂ : ℝ),
      0 ≤ c_be1 → 0 < α₁ → α₁ < 1 →
      δ₁ < ((c_be1 + ρ₁) / (2 + c_be1)) * α₁ →
      0 ≤ c_be2 → 0 < α₂ → α₂ < 1 →
      δ₂ < ((c_be2 + ρ₂) / (2 + c_be2)) * α₂ →
      ((2 - ρ₁) / (2 + c_be1)) * α₁ + (1 + δ₁) - 2 * α₁ < 1 - α₁ ∧
      ((2 - ρ₂) / (2 + c_be2)) * α₂ + (1 + δ₂) - 2 * α₂ < 1 - α₂ ∧
      0 < (1 - α₁) * (1 - α₂) :=
  @depth3_route1b_two_stage_saving_positive

def contract_depth3_derandomized_leaf_budget_subexp :
    ∀ (n k1 k2 s2Max B L s : Nat),
      k1 ≤ n → k2 ≤ k1 → 1 ≤ s → 2 ≤ L →
      2 * B ≤ 2 ^ L → s2Max ≤ 2 ^ L →
      L * s2Max ≤ k2 / 4 → L + s + 1 ≤ k2 / 4 →
      depth3DerandomizedRRCIOps n k1 k2 s2Max B ≤ 2 ^ (n - s) ∧
      depth3DerandomizedRRCIOps n k1 k2 s2Max B < 2 ^ n :=
  @depth3_derandomized_leaf_budget_subexp

def contract_charFunCos_eq_prod_cos :
    ∀ a : List ℝ, charFunCos a = prodListReal Real.cos a :=
  @charFunCos_eq_prod_cos

def contract_gram_orthogonal_decouples_quad_form :
    ∀ {n s1 : Nat} {C : Depth2THRCircuit n s1},
      OrthogonalRegularTHR2 n s1 C → ∀ t : Fin s1 → ℝ,
      sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) =
      sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) :=
  @gram_orthogonal_decouples_quad_form

def contract_gram_spectral_gap_sandwiches_quad_form :
    ∀ {n s1 : Nat} {C : Depth2THRCircuit n s1}
      (hSpec : SpectralGapRegularTHR2 n s1 C) (t : Fin s1 → ℝ),
      (1 - hSpec.gammaSpec) *
        sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) ≤
      sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) ∧
      sumFinReal (fun i => (sumFinReal (fun j => t j * (C.layer1W j i : ℝ))) ^ 2) ≤
      (1 + hSpec.gammaSpec) *
        sumFinReal (fun j => t j ^ 2 * l2SqFinReal (fun i => (C.layer1W j i : ℝ))) :=
  @gram_spectral_gap_sandwiches_quad_form

def contract_orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal :
    ∀ (part : CooccurrenceISPartition concreteExpanderCircuit2x2)
      (r : Nat) (fac : LowRankFactorization 2 2 r concreteExpanderCircuit2x2)
      (t : Fin 2 → ℝ),
      2 ≤ r ∧
      dotFinReal (fun i => (concreteExpanderCircuit2x2.layer1W ⟨0, by decide⟩ i : ℝ))
        (fun i => (concreteExpanderCircuit2x2.layer1W ⟨1, by decide⟩ i : ℝ)) = 0 ∧
      sumFinReal (fun i =>
        (sumFinReal (fun j => t j * (concreteExpanderCircuit2x2.layer1W j i : ℝ))) ^ 2) =
      sumFinReal (fun j =>
        t j ^ 2 * l2SqFinReal (fun i => (concreteExpanderCircuit2x2.layer1W j i : ℝ))) :=
  @orthogonal_hadamard_2x2_is_wall1b2_and_orthogonal

def contract_fourier_smoothing_capp_certified_error :
    ∀ (data : FourierSmoothingCAPPData) (eps : ℝ),
      data.epsSmooth + data.epsSpec + data.epsTail ≤ eps →
      |data.fourierEst - data.exactProb| ≤ data.epsSmooth + data.epsSpec + data.epsTail ∧
      |data.fourierEst - data.exactProb| ≤ eps :=
  @fourier_smoothing_capp_certified_error

def contract_fourier_smoothing_decides_capp_promise :
    ∀ (data : FourierSmoothingCAPPData),
      data.epsSmooth + data.epsSpec + data.epsTail < 1 / 6 →
      ((2 / 3 : ℝ) ≤ data.exactProb ∨ data.exactProb ≤ (1 / 3 : ℝ)) →
      (((1 / 2 : ℝ) ≤ data.fourierEst) ↔ ((2 / 3 : ℝ) ≤ data.exactProb)) :=
  @fourier_smoothing_decides_capp_promise

def contract_fourier_truncation_subexp_ops_bound :
    ∀ (mFreq n s1 L s : Nat),
      1 ≤ s → n * s1 + 1 ≤ 2 ^ L → mFreq ≤ 2 ^ (n - s - L) → L + s ≤ n →
      fourierCAPPOps mFreq n s1 ≤ 2 ^ (n - s) ∧ fourierCAPPOps mFreq n s1 < 2 ^ n :=
  @fourier_truncation_subexp_ops_bound

def contract_wall_1b2_depth3_and_fourier_not_entails_general_tc0 :
    ¬ (∀ d v, holdsDepth3AndFourierSeparation d v → generalDepthIndepTC0Target v) :=
  wall_1b2_depth3_and_fourier_not_entails_general_tc0

def contract_wall_1c_not_entails_unconditional_capp :
    ¬ (∀ d v, holdsLowPKtDeobfSeparation d v → unconditionalSPNCappTarget v) :=
  wall_1c_not_entails_unconditional_capp

def contract_gap1_structured_capp_not_entails_general_capp :
    ¬ (∀ d v, holdsStructuredFastCAPP d v → generalPPolyCAPPTarget v) :=
  gap1_structured_capp_not_entails_general_capp

def contract_gap2_nqp_lower_bound_never_entails_np_lower_bound :
    ∀ {sys : ClockedNondetSystem} (spec : MurrayWilliamsNQPSpec)
      (hSubExp : ∀ n : Nat, spec.n0 ≤ n → (spec.logN n) ^ spec.cHier ≤ n)
      (hHier : NTimeHierarchyHyp sys (nqpSimBudget spec) (nqpHierBudget spec))
      (hEW : HasEasyWitness sys spec.C (nqpHierBudget spec) (nqpHierBudget spec))
      (hCL : HasSuccinctCookLevin sys spec.C (nqpHierBudget spec) (nqpFastCappBudget spec)
        (nqpSimBudget spec)),
      (∀ d v, holdsNexpLowerBound d v → npLowerBoundTarget v) →
      ∀ v : Bool, ¬ holdsNexpLowerBound
        { sys := sys, C := spec.C, T_exp := nqpHierBudget spec,
          nexpSeparated := murray_williams_nqp_williams_separation spec hSubExp hHier hEW hCL } v :=
  @gap2_nqp_lower_bound_never_entails_np_lower_bound

def contract_seam_finite_benchmarks_never_entail_eternal_separation :
    ∀ (T : Nat) (cert : SeamBenchmarkRun → Prop),
      Becoming.Kernel.Modal.Closed
        (fun a b => seamBenchmarkPrefix T a = seamBenchmarkPrefix T b) cert →
      ¬ ((∀ r, r.asymptoticSeparated = true → cert r) ∧
         (∀ r, cert r → r.asymptoticSeparated = true)) :=
  @seam_finite_benchmarks_never_entail_eternal_separation

def contract_seam_not_entails_orientation :
    ¬ (∀ d v, seamMechanisticLaw d v → seamOrientationTarget v) :=
  seam_not_entails_orientation

end PnPFrontierBridge.HeadlineContracts
