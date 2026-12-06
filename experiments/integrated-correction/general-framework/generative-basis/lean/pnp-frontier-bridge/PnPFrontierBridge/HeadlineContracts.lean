import PnPFrontierBridge

/-!
# Headline Signature Contracts for `PnPFrontierBridge`

Pins the exact type signatures of key public theorems across all six reconciled modules so
any accidental weakening breaks compilation immediately.
-/

namespace PnPFrontierBridge.HeadlineContracts

open PnPFrontierBridge.SpatialPackingWall
open PnPFrontierBridge.MetaComplexityKt
open PnPFrontierBridge.WilliamsBridge
open PnPFrontierBridge.CatalyticAndConvexityWalls
open PnPFrontierBridge.WhiteBoxTC0FastCAPP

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
      64 ≤ n → 4 ≤ k → k ^ 3 ≤ n → 2 ≤ L → L ≤ n / 8 →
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
      64 ≤ n → 4 ≤ k → k ^ 3 ≤ n → 1 ≤ B → 2 ≤ L → L ≤ n / 8 →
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

end PnPFrontierBridge.HeadlineContracts
