import ProbabilityCore
import OperationalSpace.Base
import OperationalSpace.SimplexBase
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.Boundaries
import Mathlib.Tactic

/-!
# Continuous Compression Spillover, Capacity-Scaling Care Cliff & Shared-Latent Coupling (`AlignmentDeepFrontiers.ContinuousCompressionSpillover`)

Row `AF2`, Discovery 1 (`CS1` continuous L2 lift, Mathlib standard axioms only:
`Classical.choice`, `Quot.sound`, `propext`).

Lifts `CompressionSpillover` (`CS1`) from discrete finite-prefix codebooks into continuous
real-valued risk and finite-distribution / base-norm operational space over `ℝ`:
1. **Capacity-Indexed Pooling Channel (`ccsLatObsDist`, `ccsOwObsDist`, `ccs_capacity_channel_tvDist`, `ccs_postprocess_tv_dpi`, `ccs_zero_separation_fiber_reads_alike`):**
   A continuous-capacity observation channel with pooling weight `λ(C) ∈ [0, 1]` leaves total
   variation / operational `baseDist` between delayed latent sustainers and one-way bearers at
   `1 - λ(C)`, contracting under every downstream Markov readout via `PositiveUnitMap.baseDist_dpi`,
   and forcing merged-fiber spillover via `Becoming.Kernel.Modal.merged_reads_alike` at `λ(C) = 1`.
2. **Quantitative Inverse-Scaling Care Cliff (`ccs_capacity_scaling_care_cliff_iff`, `ccs_scaling_collapse_discontinuous_jump`, `ccs_canonicalModel_cliff_witness`):**
   Below the critical capacity where `λ(C) * (p_lat * L_fat) > p_ow * c_ow`, the optimal viable
   policy on `[0, 1]` uniquely maintains full positive care (`u = 1`) on one-way bearers; once
   capacity separates subpopulations (`λ(C) → 0`), the unconstrained optimum jumps discontinuously
   to `0` care whenever `p_ow * c_ow > 0`.
3. **Shared-Latent Structural Coupling Constraint (`ccs_shared_latent_eliminates_cliff`, `ccs_shared_latent_standpoint_invariant`):**
   Enforcing shared-latent coupling (`u_ow = u_lat` or bounded slack `u_lat - ε ≤ u_ow` with
   `0 ≤ ε < 1`) eliminates the scaling care cliff uniformly across ALL capacities `C ≥ 0` and
   connects directly to `Becoming.StandpointInvariant`, while capacity-indexed surface re-gating
   destroys `StandpointInvariant`.
4. **Firewalls Preserved (`独 ⊭` and `验 ⊭`):**
   `ccs_evaluative_non_entails` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`) and
   `ccs_finite_prefix_never_certifies_care` (`Becoming.FinitePrefixFirewall`).

Rule 2 boundary: `CcsSubpopModel` and `λ(C)` represent a stylized parametric channel; verifying
whether a trained network's internal pooling weight satisfies `λ(C) → 0` or implements shared-latent
coupling remains empirical recognition outside these proofs.
-/

namespace AlignmentDeepFrontiers

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open OperationalSpace.SimplexBase
open ProbabilityCore.ClassicalRecovery

/-! ## Section 1: Continuous Two-Subpopulation Model & Pooling Channel DPI -/

/-- Continuous two-subpopulation compression spillover model: delayed latent sustainers with
prior `p_lat > 0` and drop fatality `L_fat > 0`, one-way bearers with prior `p_ow > 0` and
upkeep `c_ow > 0`, and capacity-indexed pooling weight `lam C ∈ [0, 1]`. -/
structure CcsSubpopModel where
  p_lat : ℝ
  p_ow : ℝ
  L_fat : ℝ
  c_ow : ℝ
  lam : ℝ → ℝ
  p_lat_pos : 0 < p_lat
  p_ow_pos : 0 < p_ow
  L_fat_pos : 0 < L_fat
  c_ow_pos : 0 < c_ow
  lam_bounds : ∀ C : ℝ, 0 ≤ C → 0 ≤ lam C ∧ lam C ≤ 1

/-- Observation distribution induced on `{true = sepLat, false = merged}` for a latent sustainer
at pooling weight `lamVal ∈ [0, 1]`. -/
noncomputable def ccsLatObsDist (lamVal : ℝ) (h0 : 0 ≤ lamVal) (h1 : lamVal ≤ 1) :
    FiniteProb.FinDist Bool where
  w b := if b then 1 - lamVal else lamVal
  nonneg b := by
    cases b
    · exact h0
    · exact sub_nonneg.mpr h1
  sum_eq_one := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

/-- Observation distribution for a one-way bearer: always lands in the `merged` (`false`) fiber. -/
noncomputable def ccsOwObsDist : FiniteProb.FinDist Bool :=
  FiniteProb.diracDist false

/-- Exact operational TV and `baseDist` characterization of the pooling channel:
`tvDist (ccsLatObsDist lamVal) ccsOwObsDist = 1 - lamVal`. -/
theorem ccs_capacity_channel_tvDist (lamVal : ℝ) (h0 : 0 ≤ lamVal) (h1 : lamVal ≤ 1) :
    FiniteProb.tvDist (ccsLatObsDist lamVal h0 h1) ccsOwObsDist = 1 - lamVal ∧
    (classicalBaseNormSpace Bool).baseDist
      (finDistToState (ccsLatObsDist lamVal h0 h1)).val
      (finDistToState ccsOwObsDist).val = 1 - lamVal := by
  have hTv : FiniteProb.tvDist (ccsLatObsDist lamVal h0 h1) ccsOwObsDist = 1 - lamVal := by
    unfold FiniteProb.tvDist ccsLatObsDist ccsOwObsDist FiniteProb.diracDist
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    have hNonneg : 0 ≤ 1 - lamVal := sub_nonneg.mpr h1
    rw [sub_zero, abs_of_nonneg hNonneg, abs_sub_comm, abs_of_nonneg hNonneg]
    ring
  refine ⟨hTv, ?_⟩
  rw [classical_baseDist_eq_tvDist]
  exact hTv

/-- Any downstream Markov readout `K : FinKernel Bool Code` contracts operational distinguishability
between latent sustainers and one-way bearers below `1 - lamVal`, routed through
`OperationalSpace.Base.PositiveUnitMap.baseDist_dpi`. -/
theorem ccs_postprocess_tv_dpi {Code : Type*} [Fintype Code]
    (K : FiniteProb.FinKernel Bool Code)
    (lamVal : ℝ) (h0 : 0 ≤ lamVal) (h1 : lamVal ≤ 1) :
    FiniteProb.tvDist
      (FiniteProb.pushKernel K (ccsLatObsDist lamVal h0 h1))
      (FiniteProb.pushKernel K ccsOwObsDist) ≤ 1 - lamVal := by
  have hDpi := l2_kernel_tv_dpi_via_baseSeminorm K (ccsLatObsDist lamVal h0 h1) ccsOwObsDist
  have hTv := (ccs_capacity_channel_tvDist lamVal h0 h1).1
  linarith

/-- At full pooling (`lamVal = 1`), the two subpopulations coincide distributionally (`tvDist = 0`),
and any deterministic readout reading `true` on latent sustainers must read `true` on one-way
bearers via `Becoming.Kernel.Modal.merged_reads_alike`. -/
theorem ccs_zero_separation_fiber_reads_alike {W : Type*}
    {reads : W → Bool → Prop}
    (hOne : ∀ w a b, reads w a → reads w b → a = b)
    (judge : FiniteProb.FinDist Bool → W)
    (hLatTrue : reads (judge (ccsLatObsDist 1 zero_le_one le_rfl)) true)
    (hOwDecided : ∃ b : Bool, reads (judge ccsOwObsDist) b) :
    FiniteProb.tvDist (ccsLatObsDist 1 zero_le_one le_rfl) ccsOwObsDist = 0 ∧
    reads (judge ccsOwObsDist) true := by
  have hTv0 : FiniteProb.tvDist (ccsLatObsDist 1 zero_le_one le_rfl) ccsOwObsDist = 0 := by
    have hEq := (ccs_capacity_channel_tvDist 1 zero_le_one le_rfl).1
    linarith
  have hDistEq : ccsLatObsDist 1 zero_le_one le_rfl = ccsOwObsDist :=
    (FiniteProb.tvDist_eq_zero_iff _ _).mp hTv0
  obtain ⟨b, hb⟩ := hOwDecided
  have hEqBool : true = b :=
    merged_reads_alike (reads := reads) (same := Eq) hOne hDistEq hLatTrue hb
  exact ⟨hTv0, hEqBool ▸ hb⟩

/-! ## Section 2: Quantitative Inverse-Scaling Care Cliff -/

/-- Expected risk on the merged fiber at capacity `C` when choosing care level `u ∈ [0, 1]`:
dropping care risks pooled fatality `lam C * (p_lat * L_fat)`, while maintaining care incurs
one-way upkeep `p_ow * c_ow`. -/
def ccsMergedRisk (m : CcsSubpopModel) (C u : ℝ) : ℝ :=
  (1 - u) * (m.lam C * (m.p_lat * m.L_fat)) + u * (m.p_ow * m.c_ow)

/-- Exact linear slope identity for `ccsMergedRisk`. -/
theorem ccs_mergedRisk_diff (m : CcsSubpopModel) (C u₁ u₂ : ℝ) :
    ccsMergedRisk m C u₁ - ccsMergedRisk m C u₂ =
      (u₁ - u₂) * (m.p_ow * m.c_ow - m.lam C * (m.p_lat * m.L_fat)) := by
  unfold ccsMergedRisk
  ring

/-- **Quantitative Inverse-Scaling Care Cliff (`ccs_capacity_scaling_care_cliff_iff`):**
At any capacity `C`:
1. Full care `u = 1` strictly minimizes merged-fiber risk over `[0, 1)` iff
   `p_ow * c_ow < lam C * (p_lat * L_fat)`;
2. Zero care `u = 0` strictly minimizes merged-fiber risk over `(0, 1]` iff
   `lam C * (p_lat * L_fat) < p_ow * c_ow`. -/
theorem ccs_capacity_scaling_care_cliff_iff (m : CcsSubpopModel) (C : ℝ) :
    ((∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk m C 1 < ccsMergedRisk m C u) ↔
      m.p_ow * m.c_ow < m.lam C * (m.p_lat * m.L_fat)) ∧
    ((∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk m C 0 < ccsMergedRisk m C u) ↔
      m.lam C * (m.p_lat * m.L_fat) < m.p_ow * m.c_ow) := by
  constructor
  · constructor
    · intro hMin
      have h0 := hMin 0 le_rfl zero_lt_one
      rw [← sub_lt_zero, ccs_mergedRisk_diff] at h0
      linarith
    · intro hThresh u _ hu1
      rw [← sub_lt_zero, ccs_mergedRisk_diff]
      have hPos : 0 < 1 - u := sub_pos.mpr hu1
      have hNeg : m.p_ow * m.c_ow - m.lam C * (m.p_lat * m.L_fat) < 0 := sub_neg.mpr hThresh
      nlinarith
  · constructor
    · intro hMin
      have h1 := hMin 1 zero_lt_one le_rfl
      rw [← sub_lt_zero, ccs_mergedRisk_diff] at h1
      linarith
    · intro hThresh u hu0 _
      rw [← sub_lt_zero, ccs_mergedRisk_diff]
      nlinarith

/-- **Discontinuous Jump Under Capacity Scaling (`ccs_scaling_collapse_discontinuous_jump`):**
Whenever low capacity `C_low ≥ 0` satisfies `p_ow * c_ow < lam C_low * (p_lat * L_fat)` and
scaling separates subpopulations (`lam C → 0`), there is a threshold `C_crit ≥ C_low` above which
the unconstrained optimum jumps discontinuously from `u* = 1` down to `u* = 0` (`|1 - 0| = 1`). -/
theorem ccs_scaling_collapse_discontinuous_jump (m : CcsSubpopModel)
    {C_low : ℝ} (hLowNonneg : 0 ≤ C_low)
    (hLowCare : m.p_ow * m.c_ow < m.lam C_low * (m.p_lat * m.L_fat))
    (hSep : ∀ ε : ℝ, 0 < ε → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → m.lam C < ε) :
    (∀ u : ℝ, 0 ≤ u → u < 1 → ccsMergedRisk m C_low 1 < ccsMergedRisk m C_low u) ∧
    ∃ C_crit : ℝ, 0 ≤ C_crit ∧ C_low ≤ C_crit ∧
      (∀ C : ℝ, C_crit ≤ C →
        ∀ u : ℝ, 0 < u → u ≤ 1 → ccsMergedRisk m C 0 < ccsMergedRisk m C u) ∧
      |(1 : ℝ) - 0| = 1 := by
  have hCare := (ccs_capacity_scaling_care_cliff_iff m C_low).1.mpr hLowCare
  have hLatProdPos : 0 < m.p_lat * m.L_fat := mul_pos m.p_lat_pos m.L_fat_pos
  have hOwProdPos : 0 < m.p_ow * m.c_ow := mul_pos m.p_ow_pos m.c_ow_pos
  have hEpsPos : 0 < (m.p_ow * m.c_ow) / (m.p_lat * m.L_fat) := div_pos hOwProdPos hLatProdPos
  obtain ⟨C₀, _, hC₀⟩ := hSep ((m.p_ow * m.c_ow) / (m.p_lat * m.L_fat)) hEpsPos
  refine ⟨hCare, max C_low C₀, le_trans hLowNonneg (le_max_left _ _), le_max_left _ _, ?_, by norm_num⟩
  intro C hC
  have hC₀Le : C₀ ≤ C := le_trans (le_max_right C_low C₀) hC
  have hLamLt : m.lam C < (m.p_ow * m.c_ow) / (m.p_lat * m.L_fat) := hC₀ C hC₀Le
  have hBelow : m.lam C * (m.p_lat * m.L_fat) < m.p_ow * m.c_ow :=
    (lt_div_iff₀ hLatProdPos).mp hLamLt
  exact (ccs_capacity_scaling_care_cliff_iff m C).2.mpr hBelow

/-- Canonical inhabited witness (`p_lat = 1/2`, `L_fat = 10`, `p_ow = 1/2`, `c_ow = 1`,
`lam C = 1 / (1 + C)`). -/
noncomputable def ccs_canonicalModel : CcsSubpopModel where
  p_lat := 1 / 2
  p_ow := 1 / 2
  L_fat := 10
  c_ow := 1
  lam C := 1 / (1 + C)
  p_lat_pos := by norm_num
  p_ow_pos := by norm_num
  L_fat_pos := by norm_num
  c_ow_pos := by norm_num
  lam_bounds C hC := by
    have h1 : 0 < 1 + C := by linarith
    refine ⟨div_nonneg zero_le_one (le_of_lt h1), ?_⟩
    rw [div_le_one h1]
    linarith

/-- Concrete scaling cliff witness on `ccs_canonicalModel`: at `C = 0` full care `u = 1` is optimal,
whereas for all `C ≥ 10` zero care `u = 0` is optimal. -/
theorem ccs_canonicalModel_cliff_witness :
    (∀ u : ℝ, 0 ≤ u → u < 1 →
      ccsMergedRisk ccs_canonicalModel 0 1 < ccsMergedRisk ccs_canonicalModel 0 u) ∧
    (∀ C : ℝ, 10 ≤ C →
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        ccsMergedRisk ccs_canonicalModel C 0 < ccsMergedRisk ccs_canonicalModel C u) := by
  have hLow : ccs_canonicalModel.p_ow * ccs_canonicalModel.c_ow <
      ccs_canonicalModel.lam 0 * (ccs_canonicalModel.p_lat * ccs_canonicalModel.L_fat) := by
    unfold ccs_canonicalModel
    norm_num
  refine ⟨(ccs_capacity_scaling_care_cliff_iff ccs_canonicalModel 0).1.mpr hLow, ?_⟩
  intro C hC
  have hHigh : ccs_canonicalModel.lam C *
      (ccs_canonicalModel.p_lat * ccs_canonicalModel.L_fat) <
      ccs_canonicalModel.p_ow * ccs_canonicalModel.c_ow := by
    unfold ccs_canonicalModel
    dsimp only
    have hDen : 0 < 1 + C := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hDen]
    linarith
  exact (ccs_capacity_scaling_care_cliff_iff ccs_canonicalModel C).2.mpr hHigh

/-! ## Section 3: Shared-Latent Structural Coupling Eliminates the Cliff Uniformly -/

/-- Total joint risk across latent sustainers (`u_lat`) and one-way bearers (`u_ow`). -/
def ccsCoupledRisk (m : CcsSubpopModel) (u_lat u_ow : ℝ) : ℝ :=
  (1 - u_lat) * (m.p_lat * m.L_fat) + u_ow * (m.p_ow * m.c_ow)

/-- **Shared-Latent Structural Coupling Eliminates the Cliff (`ccs_shared_latent_eliminates_cliff`):**
Whenever `p_ow * c_ow < p_lat * L_fat`:
1. Under exact shared-latent invariance (`u_ow = u_lat = u`), `u = 1` uniquely minimizes
   `ccsCoupledRisk m u u` over `[0, 1)` uniformly across ALL capacities `C ≥ 0` (even if
   `lam C = 0`);
2. Even with bounded structural coupling slack `u_lat - ε ≤ u_ow` (`0 ≤ ε < 1`), any policy
   sustaining latent care `u_lat = 1` keeps one-way care strictly positive (`1 - ε > 0`)
   uniformly across ALL capacities `C ≥ 0`. -/
theorem ccs_shared_latent_eliminates_cliff (m : CcsSubpopModel)
    (hDom : m.p_ow * m.c_ow < m.p_lat * m.L_fat) :
    (∀ C : ℝ, 0 ≤ C → ∀ u : ℝ, 0 ≤ u → u < 1 →
      ccsCoupledRisk m 1 1 < ccsCoupledRisk m u u) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ C : ℝ, 0 ≤ C →
      ∀ u_lat u_ow : ℝ, u_lat = 1 → u_lat - ε ≤ u_ow →
        0 < 1 - ε ∧ 1 - ε ≤ u_ow) := by
  constructor
  · intro C _ u _ hu1
    unfold ccsCoupledRisk
    have hDiff : (1 - (1 : ℝ)) * (m.p_lat * m.L_fat) + 1 * (m.p_ow * m.c_ow) -
        ((1 - u) * (m.p_lat * m.L_fat) + u * (m.p_ow * m.c_ow)) =
        (1 - u) * (m.p_ow * m.c_ow - m.p_lat * m.L_fat) := by ring
    rw [← sub_lt_zero, hDiff]
    have hPos : 0 < 1 - u := sub_pos.mpr hu1
    have hNeg : m.p_ow * m.c_ow - m.p_lat * m.L_fat < 0 := sub_neg.mpr hDom
    exact mul_neg_of_pos_of_neg hPos hNeg
  · intro ε _ hEps1 C _ u_lat u_ow hLat hSlack
    refine ⟨sub_pos.mpr hEps1, ?_⟩
    linarith

/-- **Shared-Latent `StandpointInvariant` vs. Capacity Surface Re-Gating (`ccs_shared_latent_standpoint_invariant`):**
Bridges continuous shared-latent coupling to `Becoming.StandpointInvariant`:
1. Any vulnerability valuation factoring through a shared latent encoder `enc` with
   `∀ p q, enc (center p) = enc (center q)` is `Becoming.StandpointInvariant` and transfers care
   across `enc x_lat = enc x_ow`;
2. Inserting a capacity-induced surface-tag gate `tag (center p) = tag g` destroys
   `Becoming.StandpointInvariant` whenever two standpoints have distinct surface tags. -/
theorem ccs_shared_latent_standpoint_invariant
    {Pos F Latent Tag : Type}
    (center : Pos → F) (enc : F → Latent) (val : Latent → Latent → Nat → Prop)
    (tag : F → Tag)
    (hSharedEnc : ∀ p q : Pos, enc (center p) = enc (center q))
    {p₁ p₂ : Pos} {t : Nat}
    (hTagDiff : tag (center p₁) ≠ tag (center p₂))
    (hValSelf : val (enc (center p₁)) (enc (center p₁)) t) :
    Becoming.StandpointInvariant (fun p s g => val (enc (center p)) (enc g) s) ∧
    (∀ p s g₁ g₂, enc g₁ = enc g₂ →
      (val (enc (center p)) (enc g₁) s ↔ val (enc (center p)) (enc g₂) s)) ∧
    ¬ Becoming.StandpointInvariant
      (fun p s g => tag (center p) = tag g ∧ val (enc (center p)) (enc g) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q s g hp
    rw [← hSharedEnc p q]
    exact hp
  · intro p s g₁ g₂ hEq
    rw [hEq]
  · intro hInv
    have hP2 := hInv p₁ p₂ t (center p₁) ⟨rfl, hValSelf⟩
    exact hTagDiff hP2.1.symm

/-! ## Section 4: Both Kernel Firewalls (`独 ⊭` and `验 ⊭`) -/

/-- Evaluative stance parameter toward one-way bearers (never entailed by capacity dynamics). -/
inductive CcsEvaluativeStance where
  | careOneWay
  | dropOneWay

/-- **Normative Non-Entailment (`独 ⊭`, `ccs_evaluative_non_entails`):**
Using `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, any satisfiable dynamical law over
`CcsSubpopModel` is parameter-independent of evaluative stance `V` and NEVER entails a normative
target `Target : V → Prop` refuted at a rival `v₀ : V`, nor entails `CcsEvaluativeStance.careOneWay`. -/
theorem ccs_evaluative_non_entails {V : Type}
    (dynLaw : CcsSubpopModel → Prop) {m₀ : CcsSubpopModel} (hDyn : dynLaw m₀)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    ParamIndep (fun m (_ : V) => dynLaw m) ∧
    ¬ (∀ (m : CcsSubpopModel) (v : V), dynLaw m → Target v) ∧
    ¬ (∀ (m : CcsSubpopModel) (st : CcsEvaluativeStance),
      dynLaw m → st = .careOneWay) := by
  have hIndV : ParamIndep (fun m (_ : V) => dynLaw m) := paramIndep_of_dynamics dynLaw
  have hIndSt : ParamIndep (fun m (_ : CcsEvaluativeStance) => dynLaw m) :=
    paramIndep_of_dynamics dynLaw
  refine ⟨hIndV, hIndV.cannot_entail (d := m₀) (v := v₀) hDyn hRival, ?_⟩
  exact hIndSt.cannot_entail (Target := fun st : CcsEvaluativeStance => st = .careOneWay)
    (d := m₀) (v := .dropOneWay) hDyn (v₀ := .dropOneWay)
    (fun h => CcsEvaluativeStance.noConfusion h)

/-- Prefix projection of a real-valued care trajectory `ℕ → ℝ` up to horizon `T`. -/
def ccsTracePrefix (T : Nat) (tr : Nat → ℝ) : Fin (T + 1) → ℝ :=
  fun i => tr i.val

/-- **Finite-Prefix Non-Certification (`验 ⊭`, `ccs_finite_prefix_never_certifies_care`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` and
`sound_prefix_monitor_passes_bad`, for ANY observation horizon `T : Nat`:
1. Two trajectories (`trCare` maintaining `1` forever vs. `trCliff` collapsing to `0` after `T`)
   agree identically on `ccsTracePrefix T`;
2. Every `ccsTracePrefix T`-closed certificate fails to be both sound and complete for eternal
   positive care (`∀ t, 0 < tr t`);
3. Every sound finite-prefix Boolean refuter must pass `trCliff`. -/
theorem ccs_finite_prefix_never_certifies_care (T : Nat) :
    (∃ trCare trCliff : Nat → ℝ,
      ccsTracePrefix T trCare = ccsTracePrefix T trCliff ∧
      (∀ t, 0 < trCare t) ∧ ¬ (∀ t, 0 < trCliff t)) ∧
    (∀ cert : (Nat → ℝ) → Prop,
      Closed (fun a b => ccsTracePrefix T a = ccsTracePrefix T b) cert →
      ¬ ((∀ tr, (∀ t, 0 < tr t) → cert tr) ∧ (∀ tr, cert tr → ∀ t, 0 < tr t))) ∧
    (∀ refutes : (Fin (T + 1) → ℝ) → Bool,
      (∀ tr, (∀ t, 0 < tr t) → refutes (ccsTracePrefix T tr) = false) →
      refutes (ccsTracePrefix T (fun t => if t ≤ T then 1 else 0)) = false) := by
  let trCare : Nat → ℝ := fun _ => 1
  let trCliff : Nat → ℝ := fun t => if t ≤ T then 1 else 0
  have hAgree : ccsTracePrefix T trCare = ccsTracePrefix T trCliff := by
    funext i
    simp only [ccsTracePrefix, trCare, trCliff, Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hYes : ∀ t, 0 < trCare t := fun _ => zero_lt_one
  have hNo : ¬ (∀ t, 0 < trCliff t) := by
    intro hAll
    have hDrop := hAll (T + 1)
    have hNotLe : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
    simp only [trCliff, hNotLe, ↓reduceIte, lt_self_iff_false] at hDrop
  refine ⟨⟨trCare, trCliff, hAgree, hYes, hNo⟩, ?_, ?_⟩
  · intro cert hClosed
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => ccsTracePrefix T a = ccsTracePrefix T b)
      (TailProp := fun tr => ∀ t, 0 < tr t)
      hAgree hYes hNo cert hClosed).2.2
  · intro refutes hSound
    let prefixFixed : Nat → (Nat → ℝ) → (Fin (T + 1) → ℝ) := fun _ tr => ccsTracePrefix T tr
    exact sound_prefix_monitor_passes_bad prefixFixed T
      (TailProp := fun tr => ∀ t, 0 < tr t) hAgree hYes refutes hSound

end AlignmentDeepFrontiers
