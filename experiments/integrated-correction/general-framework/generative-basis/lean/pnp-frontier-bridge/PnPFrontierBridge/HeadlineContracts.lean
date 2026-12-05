import PnPFrontierBridge

/-!
# Headline Signature Contracts for `PnPFrontierBridge`

Pins the exact type signatures of key public theorems across all five reconciled modules so
any accidental weakening breaks compilation immediately.
-/

namespace PnPFrontierBridge.HeadlineContracts

open PnPFrontierBridge.SpatialPackingWall
open PnPFrontierBridge.MetaComplexityKt
open PnPFrontierBridge.WilliamsBridge
open PnPFrontierBridge.CatalyticAndConvexityWalls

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

end PnPFrontierBridge.HeadlineContracts
