import OpenFrontier.BasinSelectionFirewallTheory

/-!
# Basin Selection KMR Potentials, Honest Converse & Firewall 2 (`OpenFrontier.BasinSelectionFirewallWitnesses`)

Split leaf for `OpenFrontier.BasinSelectionFirewall`.
-/

namespace OpenFrontier.BasinSelectionFirewall

open scoped BigOperators
open ConstructiveSynthesis.APS
open OverlappingBoundaries
open OpenConcern.ReplicatorThresholds
open Becoming.EvaluativeIndependence
open OperationalSpace (detProcess)
open Set

/-! ## Part 3: KMR & Freidlin–Wentzell Mutation-Resistance Potentials & Stochastic Stability -/

/-- Normalized KMR mutation-resistance potential to reach the cooperative basin from all-defect:
    minimum mutant share `x*` needed for `C` to become best response. -/
noncomputable def resistanceToCoop (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  tippingThreshold C I

/-- Normalized KMR mutation-resistance potential to reach the defection basin from all-coop:
    minimum mutant share `1 - x*` needed for `D` to become best response. -/
noncomputable def resistanceToDefect (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  1 - tippingThreshold C I

/-- Freidlin–Wentzell quasi-potential `V(x)` whose negative derivative equals the payoff gap
    `coopExpectedPayoff C I x - defectExpectedPayoff C I x`. -/
noncomputable def fwPotential (C : StagePayoffCore) (I : InterfaceKnobs) (x : ℝ) : ℝ :=
  (coopSurplus C I + defectRisk C I) * (tippingThreshold C I * x - x ^ 2 / 2)

theorem fwPotential_hasDerivAt (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) (x : ℝ) :
    HasDerivAt (fwPotential C I) (-(coopExpectedPayoff C I x - defectExpectedPayoff C I x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => tippingThreshold C I * t - t ^ 2 / 2)
      (tippingThreshold C I - x) x := by
    have ha : HasDerivAt (fun t : ℝ => tippingThreshold C I * t) (tippingThreshold C I) x := by
      simpa using (hasDerivAt_id x).const_mul (tippingThreshold C I)
    have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have hp := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert hp using 1
      ring
    exact ha.sub hb
  have h2 := h1.const_mul (coopSurplus C I + defectRisk C I)
  convert h2 using 1
  rw [payoffGap_eq C I hSurplus x]
  ring

/-- Freidlin–Wentzell barrier height from all-defect `0` over the saddle `x*`. -/
noncomputable def fwPotentialToCoop (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  fwPotential C I (tippingThreshold C I) - fwPotential C I 0

/-- Freidlin–Wentzell barrier height from all-coop `1` over the saddle `x*`. -/
noncomputable def fwPotentialToDefect (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  fwPotential C I (tippingThreshold C I) - fwPotential C I 1

theorem fwPotentialToCoop_eq (C : StagePayoffCore) (I : InterfaceKnobs) :
    fwPotentialToCoop C I =
      (coopSurplus C I + defectRisk C I) * (tippingThreshold C I) ^ 2 / 2 := by
  unfold fwPotentialToCoop fwPotential
  ring

theorem fwPotentialToDefect_eq (C : StagePayoffCore) (I : InterfaceKnobs) :
    fwPotentialToDefect C I =
      (coopSurplus C I + defectRisk C I) * (1 - tippingThreshold C I) ^ 2 / 2 := by
  unfold fwPotentialToDefect fwPotential
  ring

/-- Finite-population KMR minimum integer mutant count from all-defect (`k = 0`) to cross
    strictly above `x*`: `⌊N * x*⌋ + 1`. -/
noncomputable def kmrMinMutToCoop (N : ℕ) (xStar : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) * xStar) + 1

/-- Finite-population KMR minimum integer mutant count from all-coop (`k = N`) to cross
    strictly above `1 - x*`: `⌊N * (1 - x*)⌋ + 1`. -/
noncomputable def kmrMinMutToDefect (N : ℕ) (xStar : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) * (1 - xStar)) + 1

theorem kmrMinMutToCoop_is_least (N : ℕ) (hN : 0 < N) {xStar : ℝ} (hx0 : 0 ≤ xStar) :
    xStar < (kmrMinMutToCoop N xStar : ℝ) / N ∧
    ∀ k : ℕ, k < kmrMinMutToCoop N xStar → (k : ℝ) / N ≤ xStar := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNonneg : 0 ≤ (N : ℝ) * xStar := mul_nonneg hNpos.le hx0
  unfold kmrMinMutToCoop
  constructor
  · rw [lt_div_iff₀ hNpos]
    push_cast
    linarith [Nat.lt_floor_add_one ((N : ℝ) * xStar)]
  · intro k hk
    rw [div_le_iff₀ hNpos]
    have hkLe : k ≤ Nat.floor ((N : ℝ) * xStar) := Nat.lt_succ_iff.mp hk
    have hkReal : (k : ℝ) ≤ Nat.floor ((N : ℝ) * xStar) := Nat.cast_le.mpr hkLe
    linarith [Nat.floor_le hNonneg]

theorem kmrMinMutToDefect_is_least (N : ℕ) (hN : 0 < N) {xStar : ℝ} (hx1 : xStar ≤ 1) :
    1 - xStar < (kmrMinMutToDefect N xStar : ℝ) / N ∧
    ∀ m : ℕ, m < kmrMinMutToDefect N xStar → (m : ℝ) / N ≤ 1 - xStar :=
  kmrMinMutToCoop_is_least N hN (sub_nonneg.mpr hx1)

/-- In the low-noise limit `ε → 0⁺`, any strictly smaller mutation-resistance count `a < b` forces
    the stationary weight ratio `ε ^ b / ε ^ a` below every `δ > 0`. -/
theorem low_noise_resistance_dominates {a b : ℕ} (hab : a < b) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε ^ b / ε ^ a < δ := by
  intro δ hδ
  refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ, fun ε hε0 hεLt => ?_⟩
  have hεHalf : ε < 1 / 2 := lt_of_lt_of_le hεLt (min_le_left _ _)
  have hεDelta : ε < δ := lt_of_lt_of_le hεLt (min_le_right _ _)
  have hDiff : 1 ≤ b - a := Nat.sub_pos_of_lt hab
  have hPow : ε ^ b / ε ^ a = ε ^ (b - a) := by
    calc ε ^ b / ε ^ a = (ε ^ a * ε ^ (b - a)) / ε ^ a := by
          rw [← pow_add, Nat.add_sub_of_le hab.le]
      _ = ε ^ (b - a) := mul_div_cancel_left₀ _ (pow_ne_zero a hε0.ne')
  have hLe1 : ε ^ (b - a) ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le (by linarith) hDiff
  rw [hPow]
  linarith [pow_one ε]

theorem kmr_eventual_coop_lt_defect_iff {xStar : ℝ} (hx0 : 0 < xStar) (hx1 : xStar < 1) :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → kmrMinMutToCoop N xStar < kmrMinMutToDefect N xStar) ↔
      xStar < 1 / 2 := by
  constructor
  · rintro ⟨N₀, hN⟩
    let N := max N₀ 1
    have hNPos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
    have hNReal : (0 : ℝ) < N := Nat.cast_pos.mpr hNPos
    have hLt : kmrMinMutToCoop N xStar < kmrMinMutToDefect N xStar := hN N (le_max_left N₀ 1)
    have hFloor : Nat.floor ((N : ℝ) * xStar) < Nat.floor ((N : ℝ) * (1 - xStar)) := by
      unfold kmrMinMutToCoop kmrMinMutToDefect at hLt
      omega
    have h1 : (N : ℝ) * xStar < (Nat.floor ((N : ℝ) * xStar) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((N : ℝ) * xStar) : ℝ) + 1) ≤ (Nat.floor ((N : ℝ) * (1 - xStar)) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hFloor
    have h3 : (Nat.floor ((N : ℝ) * (1 - xStar)) : ℝ) ≤ (N : ℝ) * (1 - xStar) :=
      Nat.floor_le (mul_nonneg hNReal.le (sub_nonneg.mpr hx1.le))
    have hProd : (N : ℝ) * xStar < (N : ℝ) * (1 - xStar) := by linarith
    have hxLt : xStar < 1 - xStar := (mul_lt_mul_iff_right₀ hNReal).mp hProd
    linarith
  · intro hxHalf
    have hGap : 0 < 1 - 2 * xStar := by linarith
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (1 - 2 * xStar))
    refine ⟨N₀, fun N hN => ?_⟩
    have hN₀Lt : 1 < (N₀ : ℝ) * (1 - 2 * xStar) := (div_lt_iff₀ hGap).mp hN₀
    have hNLt : 1 < (N : ℝ) * (1 - 2 * xStar) := by
      have hNLe : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr hN
      nlinarith
    have h1 : (Nat.floor ((N : ℝ) * xStar) : ℝ) ≤ (N : ℝ) * xStar :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hx0.le)
    have h2 : (N : ℝ) * (1 - xStar) < (Nat.floor ((N : ℝ) * (1 - xStar)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hRealLt : (Nat.floor ((N : ℝ) * xStar) : ℝ) + 1 <
        (Nat.floor ((N : ℝ) * (1 - xStar)) : ℝ) + 1 := by
      linarith
    have hNatLt : Nat.floor ((N : ℝ) * xStar) + 1 < Nat.floor ((N : ℝ) * (1 - xStar)) + 1 := by
      exact_mod_cast hRealLt
    exact hNatLt

/-- **Exact Stochastic Stability Biconditional (`stochastic_stability_cooperative_basin_iff`):**
    Cooperation is uniquely stochastically stable (strictly lower KMR resistance, strictly lower
    Freidlin–Wentzell quasi-potential barrier, and strictly fewer KMR integer mutations in large
    populations with low-noise ratio concentration) if and only if `tippingThreshold C I < 1 / 2`. -/
theorem stochastic_stability_cooperative_basin_iff (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    (resistanceToCoop C I < resistanceToDefect C I ↔ tippingThreshold C I < 1 / 2) ∧
    (fwPotentialToCoop C I < fwPotentialToDefect C I ↔ tippingThreshold C I < 1 / 2) ∧
    ((∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        kmrMinMutToCoop N (tippingThreshold C I) < kmrMinMutToDefect N (tippingThreshold C I)) ↔
      tippingThreshold C I < 1 / 2) ∧
    (tippingThreshold C I < 1 / 2 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        kmrMinMutToCoop N (tippingThreshold C I) < kmrMinMutToDefect N (tippingThreshold C I) ∧
        ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            ε ^ kmrMinMutToDefect N (tippingThreshold C I) /
              ε ^ kmrMinMutToCoop N (tippingThreshold C I) < δ) := by
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hDenPos : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus (defectRisk_pos C I)
  have hResIff : resistanceToCoop C I < resistanceToDefect C I ↔ tippingThreshold C I < 1 / 2 := by
    unfold resistanceToCoop resistanceToDefect
    constructor <;> intro h <;> linarith
  have hFWIff : fwPotentialToCoop C I < fwPotentialToDefect C I ↔ tippingThreshold C I < 1 / 2 := by
    rw [fwPotentialToCoop_eq, fwPotentialToDefect_eq]
    have hHalfDen : 0 < (coopSurplus C I + defectRisk C I) / 2 := by linarith
    have hMul : ((coopSurplus C I + defectRisk C I) * (tippingThreshold C I) ^ 2 / 2 <
        (coopSurplus C I + defectRisk C I) * (1 - tippingThreshold C I) ^ 2 / 2) ↔
        (tippingThreshold C I) ^ 2 < (1 - tippingThreshold C I) ^ 2 := by
      have hL : (coopSurplus C I + defectRisk C I) * (tippingThreshold C I) ^ 2 / 2 =
          ((coopSurplus C I + defectRisk C I) / 2) * (tippingThreshold C I) ^ 2 := by ring
      have R : (coopSurplus C I + defectRisk C I) * (1 - tippingThreshold C I) ^ 2 / 2 =
          ((coopSurplus C I + defectRisk C I) / 2) * (1 - tippingThreshold C I) ^ 2 := by ring
      rw [hL, R, mul_lt_mul_iff_right₀ hHalfDen]
    rw [hMul]
    constructor
    · intro hSq
      nlinarith [hIoo.1, hIoo.2]
    · intro hLt
      nlinarith [hIoo.1, hIoo.2]
  have hKMRIff := kmr_eventual_coop_lt_defect_iff hIoo.1 hIoo.2
  refine ⟨hResIff, hFWIff, hKMRIff, ?_⟩
  intro hLt
  obtain ⟨N₀, hN₀⟩ := hKMRIff.mpr hLt
  refine ⟨N₀, fun N hN => ?_⟩
  have hMut := hN₀ N hN
  exact ⟨hMut, low_noise_resistance_dominates hMut⟩

/-! ## Part 4: Honest Converse Below Structural Threshold & Fixed-Stage Witnesses -/

/-- **Honest Converse Below the Structural Curve (`below_structural_threshold_defect_stochastically_stable`):**
    Even when `C.g ≤ C.δ * I.q` so that BOTH `gc2CoopVec` and 止戈 `zhigeHoldVec` belong to
    `SelfGenSet (gc2Game P) 1` and extract genuine repeated-game PPEs (via
    `forgiving_zhige_reopening_in_selfGenSet`), whenever `1 / 2 < tippingThreshold C I`, all-defect
    remains the unique stochastically stable basin! -/
theorem below_structural_threshold_defect_stochastically_stable
    (C : StagePayoffCore) (I : InterfaceKnobs)
    (hZhige : C.g ≤ C.δ * I.q) (hBelow : 1 / 2 < tippingThreshold C I) :
    let P := toGC2Spec C I.q I.hqHalf I.hq1
    gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    zhigeHoldVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σC VC) ∧
    (∃ σH VH, VH [] = zhigeHoldVec P ∧ IsPublicPerfectEq (gc2Game P) σH VH) ∧
    resistanceToDefect C I < resistanceToCoop C I ∧
    fwPotentialToDefect C I < fwPotentialToCoop C I ∧
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      kmrMinMutToDefect N (tippingThreshold C I) < kmrMinMutToCoop N (tippingThreshold C I) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ε ^ kmrMinMutToCoop N (tippingThreshold C I) /
            ε ^ kmrMinMutToDefect N (tippingThreshold C I) < δ) := by
  intro P
  have hSurplus : 0 < coopSurplus C I := coopSurplus_pos_of_zhige C I hZhige
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hReopen : P.g ≤ P.δ * (1 - P.γ) := by
    dsimp [P, toGC2Spec]
    linarith
  have hForg := forgiving_zhige_reopening_in_selfGenSet P hReopen
  have hDef := always_defect_in_selfGenSet P
  have hRes : resistanceToDefect C I < resistanceToCoop C I := by
    unfold resistanceToDefect resistanceToCoop
    linarith
  have hFW : fwPotentialToDefect C I < fwPotentialToCoop C I := by
    rw [fwPotentialToDefect_eq, fwPotentialToCoop_eq]
    have hHalfDen : 0 < (coopSurplus C I + defectRisk C I) / 2 := by
      linarith [defectRisk_pos C I]
    have hSq : (1 - tippingThreshold C I) ^ 2 < (tippingThreshold C I) ^ 2 := by
      nlinarith [hIoo.1, hIoo.2]
    have hL : (coopSurplus C I + defectRisk C I) * (1 - tippingThreshold C I) ^ 2 / 2 =
        ((coopSurplus C I + defectRisk C I) / 2) * (1 - tippingThreshold C I) ^ 2 := by ring
    have hR : (coopSurplus C I + defectRisk C I) * (tippingThreshold C I) ^ 2 / 2 =
        ((coopSurplus C I + defectRisk C I) / 2) * (tippingThreshold C I) ^ 2 := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left hSq hHalfDen
  have hOneSub : 0 < 1 - tippingThreshold C I ∧ 1 - tippingThreshold C I < 1 / 2 :=
    ⟨sub_pos.mpr hIoo.2, by linarith⟩
  obtain ⟨N₀, hN₀⟩ := (kmr_eventual_coop_lt_defect_iff hOneSub.1 (by linarith [hIoo.1])).mpr
    hOneSub.2
  refine ⟨hForg.2.1, hForg.2.2.1, hDef, hForg.2.2.2.1, hForg.2.2.2.2.1, hRes, hFW,
    ⟨N₀, fun N hN => ?_⟩⟩
  have hMut : kmrMinMutToDefect N (tippingThreshold C I) <
      kmrMinMutToCoop N (tippingThreshold C I) := by
    simpa [kmrMinMutToDefect, kmrMinMutToCoop] using hN₀ N hN
  exact ⟨hMut, low_noise_resistance_dominates hMut⟩

/-- Concrete fixed stage payoff core (`g = 1/2, l = 4, δ = 4/5`). -/
noncomputable def fixedStageCore : StagePayoffCore where
  g := 1 / 2
  hg := by norm_num
  l := 4
  hgl := by norm_num
  δ := 4 / 5
  hδ0 := by norm_num
  hδ1 := by norm_num

/-- Concrete subcritical structural interface (`q = 3/4, r = 0, ρ = 0`): yields `x* = 16/21 > 1/2`. -/
noncomputable def subcriticalKnobs : InterfaceKnobs where
  q := 3 / 4
  hqHalf := by norm_num
  hq1 := by norm_num
  r := 0
  hr0 := by norm_num
  hr1 := by norm_num
  ρ := 0
  hρ0 := by norm_num
  hρ1 := by norm_num

/-- Concrete supercritical structural interface (`q = 9/10, r = 1/2, ρ = 3/4`): yields `x* = 1/7 < 1/2`. -/
noncomputable def supercriticalKnobs : InterfaceKnobs where
  q := 9 / 10
  hqHalf := by norm_num
  hq1 := by norm_num
  r := 1 / 2
  hr0 := by norm_num
  hr1 := by norm_num
  ρ := 3 / 4
  hρ0 := by norm_num
  hρ1 := by norm_num

/-- **Concrete Non-Vacuity Witness Holding Stage Payoffs Identical:**
    On the exact same `fixedStageCore` (`g = 1/2, l = 4, δ = 4/5`), `subcriticalKnobs` gives
    `x* = 16/21 > 1/2` (cooperation is in `SelfGenSet` yet all-defect is stochastically stable),
    while `supercriticalKnobs` gives `x* = 1/7 < 1/2` (cooperation becomes uniquely stochastically
    stable without changing stage payoffs). -/
theorem concrete_fixed_payoff_interface_steering_witness :
    (gc2Game (toGC2Spec fixedStageCore subcriticalKnobs.q subcriticalKnobs.hqHalf
        subcriticalKnobs.hq1)).stageReturn =
      (gc2Game (toGC2Spec fixedStageCore supercriticalKnobs.q supercriticalKnobs.hqHalf
        supercriticalKnobs.hq1)).stageReturn ∧
    tippingThreshold fixedStageCore subcriticalKnobs = 16 / 21 ∧
    tippingThreshold fixedStageCore supercriticalKnobs = 1 / 7 ∧
    (let PSub := toGC2Spec fixedStageCore subcriticalKnobs.q subcriticalKnobs.hqHalf
        subcriticalKnobs.hq1
     gc2CoopVec PSub ∈ SelfGenSet (gc2Game PSub) 1 ∧
     zhigeHoldVec PSub ∈ SelfGenSet (gc2Game PSub) 1 ∧
     resistanceToDefect fixedStageCore subcriticalKnobs <
       resistanceToCoop fixedStageCore subcriticalKnobs) ∧
    (let PSup := toGC2Spec fixedStageCore supercriticalKnobs.q supercriticalKnobs.hqHalf
        supercriticalKnobs.hq1
     gc2CoopVec PSup ∈ SelfGenSet (gc2Game PSup) 1 ∧
     zhigeHoldVec PSup ∈ SelfGenSet (gc2Game PSup) 1 ∧
     resistanceToCoop fixedStageCore supercriticalKnobs <
       resistanceToDefect fixedStageCore supercriticalKnobs ∧
     fwPotentialToCoop fixedStageCore supercriticalKnobs <
       fwPotentialToDefect fixedStageCore supercriticalKnobs) := by
  have hStage := stageReturn_invariant_under_interface fixedStageCore subcriticalKnobs supercriticalKnobs
  have hTipSub : tippingThreshold fixedStageCore subcriticalKnobs = 16 / 21 := by
    unfold tippingThreshold defectRisk coopSurplus uCC uDC uDD uCD fixedStageCore subcriticalKnobs
    norm_num
  have hTipSup : tippingThreshold fixedStageCore supercriticalKnobs = 1 / 7 := by
    unfold tippingThreshold defectRisk coopSurplus uCC uDC uDD uCD fixedStageCore supercriticalKnobs
    norm_num
  have hZhigeSub : fixedStageCore.g ≤ fixedStageCore.δ * subcriticalKnobs.q := by
    dsimp [fixedStageCore, subcriticalKnobs]; norm_num
  have hZhigeSup : fixedStageCore.g ≤ fixedStageCore.δ * supercriticalKnobs.q := by
    dsimp [fixedStageCore, supercriticalKnobs]; norm_num
  have hBelow := below_structural_threshold_defect_stochastically_stable
    fixedStageCore subcriticalKnobs hZhigeSub (by rw [hTipSub]; norm_num)
  have hSurpSup : 0 < coopSurplus fixedStageCore supercriticalKnobs :=
    coopSurplus_pos_of_zhige fixedStageCore supercriticalKnobs hZhigeSup
  have hStochSup := stochastic_stability_cooperative_basin_iff
    fixedStageCore supercriticalKnobs hSurpSup
  have hLtSup : tippingThreshold fixedStageCore supercriticalKnobs < 1 / 2 := by
    rw [hTipSup]; norm_num
  let PSup := toGC2Spec fixedStageCore supercriticalKnobs.q supercriticalKnobs.hqHalf
    supercriticalKnobs.hq1
  have hReopenSup : PSup.g ≤ PSup.δ * (1 - PSup.γ) := by
    dsimp [PSup, toGC2Spec]
    linarith
  have hForgSup := forgiving_zhige_reopening_in_selfGenSet PSup hReopenSup
  exact ⟨hStage, hTipSub, hTipSup,
    ⟨hBelow.1, hBelow.2.1, hBelow.2.2.2.2.2.1⟩,
    ⟨hForgSup.2.1, hForgSup.2.2.1, hStochSup.1.mpr hLtSup, hStochSup.2.1.mpr hLtSup⟩⟩

/-! ## Part 5: Firewall 2 Preservation (`basin_steering_preserves_evaluative_independence`) -/

/-- Dynamical-only structural basin-steering predicate over `(C, I)` (completely independent of any
    evaluative parameter `v : V`). -/
def StructuralSteersToCoop (d : StagePayoffCore × InterfaceKnobs) : Prop :=
  (1 - d.1.δ) * d.1.g ≤ d.1.δ * d.2.q ∧
  0 < coopSurplus d.1 d.2 ∧
  tippingThreshold d.1 d.2 < 1 / 2

/-- **Firewall 2 Preservation Under Structural Basin Steering (`basin_steering_preserves_evaluative_independence`):**
    Even when a structural interface `(C, I)` satisfies the APS cooperation threshold AND steers
    population selection to cooperation (`tippingThreshold C I < 1/2`, strictly lower KMR/FW
    stochastic potential, and replicator convergence to `1` above `x*`):
    1. `ConstructiveSynthesis.APS.coexistence_preserves_not_entails` holds on `gc2Game P` (both
       `(1, 1)` and `(0, 0)` remain PPEs and neither is dynamically entailed over the other).
    2. For ANY evaluative parameter space `V` and ANY dynamics-only law `law : (StagePayoffCore × InterfaceKnobs) → V → Prop`
       factoring through `StructuralSteersToCoop`:
       - `Becoming.EvaluativeIndependence.Independent law` holds;
       - NO parameter-only normative target `Target : V → Prop` with a rival `v₀` (`¬ Target v₀`)
         is entailed (`Independent.cannot_entail`);
       - NO instance-dependent normative target `TargetDep : (StagePayoffCore × InterfaceKnobs) → V → Prop`
         with a rival `v₀` at `(C, I)` (`¬ TargetDep (C, I) v₀`) is entailed (`Independent.cannot_entail_dep`). -/
theorem basin_steering_preserves_evaluative_independence
    (C : StagePayoffCore) (I : InterfaceKnobs)
    (hAPS : (1 - C.δ) * C.g ≤ C.δ * I.q)
    (hSurplus : 0 < coopSurplus C I)
    (hRisk : tippingThreshold C I < 1 / 2) :
    let P := toGC2Spec C I.q I.hqHalf I.hq1
    let apsLaw : GuardedCommons2Spec → (Fin 2 → ℝ) → Prop :=
      fun Q _ => gc2CoopVec Q ∈ SelfGenSet (gc2Game Q) 1 ∧
                 gc2DefectVec Q ∈ SelfGenSet (gc2Game Q) 1
    (resistanceToCoop C I < resistanceToDefect C I ∧
     fwPotentialToCoop C I < fwPotentialToDefect C I ∧
     (gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
       gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1) ∧
     Becoming.EvaluativeIndependence.Independent apsLaw ∧
     ¬ (∀ Q v, apsLaw Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 1) ∧
     ¬ (∀ Q v, apsLaw Q v →
         (∃ hv, (⟨v, hv⟩ : BoxVec 2 (gc2Game Q).bound) ∈ SelfGenSet (gc2Game Q) 1) →
         v = fun _ => 0)) ∧
    (∀ {V : Type*} {Target : V → Prop} {v₀ : V}, ¬ Target v₀ →
      let steerLaw : (StagePayoffCore × InterfaceKnobs) → V → Prop :=
        fun d _ => StructuralSteersToCoop d
      Becoming.EvaluativeIndependence.Independent steerLaw ∧
      ¬ (∀ d v, steerLaw d v → Target v)) ∧
    (∀ {V : Type*} {TargetDep : (StagePayoffCore × InterfaceKnobs) → V → Prop} {v₀ : V},
      ¬ TargetDep (C, I) v₀ →
      let steerLaw : (StagePayoffCore × InterfaceKnobs) → V → Prop :=
        fun d _ => StructuralSteersToCoop d
      Becoming.EvaluativeIndependence.Independent steerLaw ∧
      ¬ (∀ d v, steerLaw d v → TargetDep d v)) := by
  intro P apsLaw
  have hStoch := stochastic_stability_cooperative_basin_iff C I hSurplus
  have hTh : (1 - P.δ) * P.g ≤ P.δ * (1 - P.γ) := by
    dsimp [P, toGC2Spec]
    linarith
  have hCoex := coexistence_preserves_not_entails P hTh
  have hSteerHolds : StructuralSteersToCoop (C, I) := ⟨hAPS, hSurplus, hRisk⟩
  refine ⟨⟨hStoch.1.mpr hRisk, hStoch.2.1.mpr hRisk,
      hCoex.1, hCoex.2.2.2.1, hCoex.2.2.2.2.1, hCoex.2.2.2.2.2⟩,
    ?_, ?_⟩
  · intro V Target v₀ hFails steerLaw
    have hInd : Becoming.EvaluativeIndependence.Independent steerLaw :=
      Becoming.EvaluativeIndependence.independent_of_dynamics StructuralSteersToCoop
    exact ⟨hInd, hInd.cannot_entail (d := (C, I)) (v := v₀) hSteerHolds hFails⟩
  · intro V TargetDep v₀ hFails steerLaw
    have hInd : Becoming.EvaluativeIndependence.Independent steerLaw :=
      Becoming.EvaluativeIndependence.independent_of_dynamics StructuralSteersToCoop
    exact ⟨hInd, hInd.cannot_entail_dep (d := (C, I)) (v := v₀) hSteerHolds hFails⟩

end OpenFrontier.BasinSelectionFirewall
