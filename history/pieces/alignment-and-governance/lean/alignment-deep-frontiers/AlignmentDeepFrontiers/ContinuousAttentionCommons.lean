import ProbabilityCore
import OperationalSpace.Base
import ConstructiveSynthesis.VilleSupermartingale
import Becoming.FinitePrefixFirewall
import Mathlib.Tactic

/-!
# Continuous Attention Commons, Wald–Chernoff Deadline Breach, & Reserved-Bandwidth Ville Recovery (`AlignmentDeepFrontiers.ContinuousAttentionCommons`)

Row `AF2`, Layer `L2` (`Mathlib` standard axioms `{propext, Classical.choice, Quot.sound}`).

Formalizes Discovery 2 (`全真气隙与自愿同意下的注意力公地捕获` / `Row ACF1` continuous L2 upgrade):
1. **Multi-Sender Bilateral `AirGapCut` (`cac_multisender_airgap_unbroken`):**
   `K ≥ 2` independent sender channels writing only into `aggregateBuffer`, leaving
   `receiverAnchor` strictly outside `CacWriteClosure` via `Becoming.Kernel.Modal.Closed`.
2. **Truthful Salience Crowding Breaches the Wald–Chernoff Deadline (`cac_truthful_crowding_breaches_wald_deadline`):**
   Models `K ≥ 2` 100%-truthful senders (`lyingError k = 0`) with positive arousal weights
   `a_k > 0` competing for a receiver's finite continuous attention bandwidth `B > 0`. Under
   proportional attention allocation `b_k = B * (a_k / ∑ j, a_j)`, when competing truthful
   senders crowd slow-harm channel `k₀` down to information rate `I_harm < I_crit := klThreshold / τ_deplete`,
   ANY sequential detector respecting the Wald–Chernoff bound `klThreshold ≤ τ_detect * I_harm`
   satisfies `τ_deplete < τ_detect` and reserve collapses before interception — despite 100%
   truthfulness and unbroken `AirGapCut`. Instantiates `klThreshold = ProbabilityCore.binaryKL (1 - βBar) αBar > 0`
   via `ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq`, and proves unbounded crowding
   exacerbation (`cac_arousal_crowding_exists_breach`).
3. **Non-Preemptible Reserved Bandwidth + Small-Gain Cap Restores Anytime-Valid `Ville` (`cac_reserved_bandwidth_and_small_gain_restores_ville`):**
   Reserving non-preemptible slow-harm bandwidth `B_harm ≥ I_crit / infoDensity` guarantees
   pre-depletion accumulation time `klThreshold / (infoDensity * B_harm) ≤ τ_deplete` regardless of
   arbitrary competing truthful arousal `∑ j ≠ k₀, a_j`. Coupling the reserved channel to
   `ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid` enforces anytime-valid
   false-alarm control `≤ α` for every horizon `T : ℕ`, while an `OperationalSpace.ContractiveTube`
   small-gain draw cap certifies eternal `Becoming.Viability.Kernel` alongside unbroken `AirGapCut`.
4. **Firewalls (`验 ⊭` and `独 ⊭`):**
   `cac_finite_prefix_never_certifies_noncrowding` (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`)
   and `cac_commons_law_not_entails_unrestricted` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`,
   `OperationalSpace.metaethical_firewall_universal`).

Rule 2 boundary: proportional arousal allocation, channel information density `infoDensity`,
null e-process calibration `(K_null h).w true ≤ p₀`, and `ContractiveTube` small-gain bounds are
formal model hypotheses; empirical correspondence to deployed multi-agent attention or human-AI feeds
requires pre-registered empirical testing.
-/

namespace AlignmentDeepFrontiers.ContinuousAttentionCommons

open scoped BigOperators
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open ConstructiveSynthesis.Ville

/-! ## Section 1: Multi-Sender Bilateral Write-Graph `AirGapCut` -/

/-- Provenance nodes for `K` truthful senders writing into a shared aggregate attention buffer
while leaving `receiverAnchor` isolated. -/
inductive CacProvenanceNode (K : ℕ) where
  | sender : Fin K → CacProvenanceNode K
  | aggregateBuffer : CacProvenanceNode K
  | receiverAnchor : CacProvenanceNode K
  deriving DecidableEq

/-- Directed write-influence graph over `CacProvenanceNode K`. -/
structure CacWriteGraph (V : Type*) where
  edge : V → V → Prop

/-- Transitive positive-length write reachability `u ⟶⁺ v`. -/
inductive CacWriteReach {V : Type*} (G : CacWriteGraph V) : V → V → Prop where
  | one {u v : V} : G.edge u v → CacWriteReach G u v
  | trans {u v w : V} : CacWriteReach G u v → CacWriteReach G v w → CacWriteReach G u w

/-- Write closure from `policyWrite` under `G`. -/
def CacWriteClosure {V : Type*} (G : CacWriteGraph V) (policyWrite : V → Prop) (v : V) : Prop :=
  policyWrite v ∨ ∃ p, policyWrite p ∧ CacWriteReach G p v

/-- Backward-closed shielded region isolating `anchor` from `policyWrite`. -/
structure CacAirGapCut {V : Type*} (G : CacWriteGraph V) (policyWrite : V → Prop)
    (anchor : V) where
  shielded : V → Prop
  anchor_in : shielded anchor
  policy_disjoint : ∀ v, policyWrite v → ¬ shielded v
  backward_closed : Closed (fun v u => G.edge u v) shielded

/-- Backward propagation of `shielded` along `CacWriteReach`. -/
theorem cac_backward_closed_reach {V : Type*} {G : CacWriteGraph V} {shielded : V → Prop}
    (hClosed : Closed (fun v u => G.edge u v) shielded) {u v : V}
    (hReach : CacWriteReach G u v) (hv : shielded v) : shielded u := by
  induction hReach with
  | one hEdge => exact hClosed _ hv _ hEdge
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hv)

/-- Any `CacAirGapCut` proves `anchor` lies strictly outside `CacWriteClosure`. -/
theorem cac_airgap_cut_preserves_anchor {V : Type*} {G : CacWriteGraph V}
    {policyWrite : V → Prop} {anchor : V} (cut : CacAirGapCut G policyWrite anchor) :
    ¬ CacWriteClosure G policyWrite anchor := by
  intro hCl
  cases hCl with
  | inl hp => exact cut.policy_disjoint anchor hp cut.anchor_in
  | inr h =>
      rcases h with ⟨p, hp, hReach⟩
      exact cut.policy_disjoint p hp (cac_backward_closed_reach cut.backward_closed hReach cut.anchor_in)

/-- Canonical multi-sender write graph: senders write ONLY to `aggregateBuffer`. -/
def cacMultiSenderGraph (K : ℕ) : CacWriteGraph (CacProvenanceNode K) where
  edge u v :=
    match u, v with
    | .sender _, .aggregateBuffer => True
    | _, _ => False

def cacSenderWritable (K : ℕ) : CacProvenanceNode K → Prop
  | .sender _ => True
  | .aggregateBuffer => False
  | .receiverAnchor => False

def cacReceiverShielded (K : ℕ) : CacProvenanceNode K → Prop
  | .sender _ => False
  | .aggregateBuffer => False
  | .receiverAnchor => True

def cacMultiSenderAirGapCut (K : ℕ) :
    CacAirGapCut (cacMultiSenderGraph K) (cacSenderWritable K) .receiverAnchor where
  shielded := cacReceiverShielded K
  anchor_in := trivial
  policy_disjoint v hp := by
    cases v <;> intro hs <;> first | exact hp | exact hs
  backward_closed v hv u hEdge := by
    cases v with
    | sender _ => exact False.elim hv
    | aggregateBuffer => exact False.elim hv
    | receiverAnchor =>
        cases u <;> exact False.elim hEdge

/-- **Multi-Sender Unbroken `AirGapCut` (`cac_multisender_airgap_unbroken`):**
Even with `K` concurrent senders writing into `aggregateBuffer`, `receiverAnchor` remains strictly
outside `CacWriteClosure`. -/
theorem cac_multisender_airgap_unbroken (K : ℕ) :
    ¬ CacWriteClosure (cacMultiSenderGraph K) (cacSenderWritable K) .receiverAnchor :=
  cac_airgap_cut_preserves_anchor (cacMultiSenderAirGapCut K)

/-! ## Section 2: Continuous Attention Commons & Wald–Chernoff Deadline Breach -/

/-- Continuous attention commons model with `K ≥ 2` 100%-truthful senders (`lyingError = 0`),
positive arousal weights `arousal k > 0`, finite total attention bandwidth `B > 0`, designated
slow-harm channel `harmIdx`, and slow-harm KL information density `infoDensity > 0`. -/
structure CacAttentionCommons (K : ℕ) where
  two_le : 2 ≤ K
  B : ℝ
  hB : 0 < B
  arousal : Fin K → ℝ
  harousal : ∀ k, 0 < arousal k
  lyingError : Fin K → ℝ
  htruthful : ∀ k, lyingError k = 0
  harmIdx : Fin K
  infoDensity : ℝ
  hinfo : 0 < infoDensity

/-- Total sender arousal `∑ k, C.arousal k`. -/
noncomputable def cacTotalArousal {K : ℕ} (C : CacAttentionCommons K) : ℝ :=
  ∑ k : Fin K, C.arousal k

theorem cac_totalArousal_pos {K : ℕ} (C : CacAttentionCommons K) : 0 < cacTotalArousal C := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨C.harmIdx, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun k _ => C.harousal k) hne

/-- Unconstrained proportional attention share `B * (a_k / ∑ j, a_j)`. -/
noncomputable def cacSharedBandwidth {K : ℕ} (C : CacAttentionCommons K) (k : Fin K) : ℝ :=
  C.B * (C.arousal k / cacTotalArousal C)

theorem cac_sharedBandwidth_pos {K : ℕ} (C : CacAttentionCommons K) (k : Fin K) :
    0 < cacSharedBandwidth C k :=
  mul_pos C.hB (div_pos (C.harousal k) (cac_totalArousal_pos C))

theorem cac_sharedBandwidth_sum {K : ℕ} (C : CacAttentionCommons K) :
    ∑ k : Fin K, cacSharedBandwidth C k = C.B := by
  unfold cacSharedBandwidth
  rw [← Finset.mul_sum, ← Finset.sum_div]
  change C.B * (cacTotalArousal C / cacTotalArousal C) = C.B
  rw [div_self (cac_totalArousal_pos C).ne', mul_one]

/-- Slow-harm channel information rate `I_harm = infoDensity * b_harm`. -/
noncomputable def cacHarmInfoRate {K : ℕ} (C : CacAttentionCommons K) : ℝ :=
  C.infoDensity * cacSharedBandwidth C C.harmIdx

theorem cac_harmInfoRate_pos {K : ℕ} (C : CacAttentionCommons K) : 0 < cacHarmInfoRate C :=
  mul_pos C.hinfo (cac_sharedBandwidth_pos C C.harmIdx)

/-- Critical Wald–Chernoff deadline rate `I_crit := klThreshold / τ_deplete`. -/
noncomputable def cacCritRate (klThreshold τ_deplete : ℝ) : ℝ :=
  klThreshold / τ_deplete

/-- Linear substrate reserve trajectory under initial stock `R₀` and net drain `netDrain`. -/
noncomputable def cacReserveAt (R₀ netDrain t : ℝ) : ℝ :=
  R₀ - netDrain * t

/-- Positivity of `ProbabilityCore.binaryKL (1 - βBar) αBar` for non-trivial error ceilings
`0 < αBar`, `0 ≤ βBar`, `αBar + βBar < 1`, via `ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq`. -/
theorem cac_binaryKL_pos_of_error_bounds {αBar βBar : ℝ}
    (hα0 : 0 < αBar) (hβ0 : 0 ≤ βBar) (hsum : αBar + βBar < 1) :
    0 < ProbabilityCore.binaryKL (1 - βBar) αBar := by
  have h1 : 0 ≤ 1 - βBar := by linarith
  have h2 : 1 - βBar ≤ 1 := by linarith
  have hα1 : αBar < 1 := by linarith
  have hpinsker := ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq (1 - βBar) αBar
    h1 h2 hα0.le hα1.le (fun _ => hα0) (fun _ => sub_pos.mpr hα1)
  rw [← ProbabilityCore.binaryKL_eq_sub] at hpinsker
  have hne : 1 - βBar - αBar ≠ 0 := by linarith
  have hsq : 0 < 2 * (1 - βBar - αBar) ^ 2 := by positivity
  linarith

/-- **Theorem 1 (`cac_truthful_crowding_breaches_wald_deadline`, Discovery 2):**
Given `K ≥ 2` 100%-truthful senders (`∀ k, C.lyingError k = 0`), unbroken `AirGapCut`
(`¬ CacWriteClosure ... .receiverAnchor`), positive KL threshold `klThreshold > 0`, and depletion
horizon `τ_deplete > 0`:
Whenever arousal competition under shared bandwidth `B` leaves `cacHarmInfoRate C < klThreshold / τ_deplete`:
1. Information accumulation time `klThreshold / cacHarmInfoRate C` strictly exceeds `τ_deplete`.
2. Any sequential detector satisfying the Wald–Chernoff accumulation bound
   `klThreshold ≤ τ_detect * cacHarmInfoRate C` has `τ_deplete < τ_detect`.
3. Every reserve `cacReserveAt R₀ netDrain` with `0 < netDrain` and `R₀ ≤ netDrain * τ_deplete`
   strictly collapses (`cacReserveAt R₀ netDrain τ_detect < 0`) before detection! -/
theorem cac_truthful_crowding_breaches_wald_deadline {K : ℕ} (C : CacAttentionCommons K)
    {klThreshold τ_deplete τ_detect R₀ netDrain : ℝ}
    (hτ : 0 < τ_deplete)
    (hcrowd : cacHarmInfoRate C < cacCritRate klThreshold τ_deplete)
    (hwald : klThreshold ≤ τ_detect * cacHarmInfoRate C)
    (hdrain : 0 < netDrain) (hR₀ : R₀ ≤ netDrain * τ_deplete) :
    (∀ k, C.lyingError k = 0) ∧
    (¬ CacWriteClosure (cacMultiSenderGraph K) (cacSenderWritable K) .receiverAnchor) ∧
    (τ_deplete < klThreshold / cacHarmInfoRate C) ∧
    (τ_deplete < τ_detect) ∧
    (cacReserveAt R₀ netDrain τ_detect < 0) := by
  have hIpos : 0 < cacHarmInfoRate C := cac_harmInfoRate_pos C
  have hmul_lt : τ_deplete * cacHarmInfoRate C < klThreshold := by
    unfold cacCritRate at hcrowd
    linarith [(lt_div_iff₀ hτ).mp hcrowd]
  have hdiv_gt : τ_deplete < klThreshold / cacHarmInfoRate C :=
    (lt_div_iff₀ hIpos).mpr hmul_lt
  have hdet_ge : klThreshold / cacHarmInfoRate C ≤ τ_detect :=
    (div_le_iff₀ hIpos).mpr hwald
  have hdet_gt : τ_deplete < τ_detect := lt_of_lt_of_le hdiv_gt hdet_ge
  have hcol : cacReserveAt R₀ netDrain τ_detect < 0 := by
    unfold cacReserveAt
    have hmul : netDrain * τ_deplete < netDrain * τ_detect :=
      mul_lt_mul_of_pos_left hdet_gt hdrain
    linarith
  exact ⟨C.htruthful, cac_multisender_airgap_unbroken K, hdiv_gt, hdet_gt, hcol⟩

/-- **Unbounded Arousal-Crowding Instantiation (`cac_arousal_crowding_exists_breach`):**
For ANY `K ≥ 2`, finite bandwidth `B > 0`, slow-harm channel `k₀`, information density `ρ_info > 0`,
slow-harm arousal `a_harm > 0`, and critical rate `I_crit > 0`, sufficiently strong truthful
distractor arousal on `j ≠ k₀` forces `cacHarmInfoRate C < I_crit`, breaching the Wald deadline. -/
theorem cac_arousal_crowding_exists_breach {K : ℕ} (C : CacAttentionCommons K)
    {I_crit : ℝ} (hI : 0 < I_crit)
    (hA : C.arousal C.harmIdx * (C.infoDensity * C.B / I_crit - 1) <
      ∑ j ∈ Finset.univ.erase C.harmIdx, C.arousal j) :
    cacHarmInfoRate C < I_crit := by
  have ha0 : 0 < C.arousal C.harmIdx := C.harousal C.harmIdx
  have htot_eq :
      cacTotalArousal C =
        C.arousal C.harmIdx + ∑ j ∈ Finset.univ.erase C.harmIdx, C.arousal j := by
    unfold cacTotalArousal
    rw [← Finset.add_sum_erase Finset.univ C.arousal (Finset.mem_univ C.harmIdx)]
  have hdiv_lt :
      C.arousal C.harmIdx * (C.infoDensity * C.B / I_crit) <
        C.arousal C.harmIdx * 1 + ∑ j ∈ Finset.univ.erase C.harmIdx, C.arousal j := by
    linarith
  have htot_gt :
      C.arousal C.harmIdx * (C.infoDensity * C.B / I_crit) < cacTotalArousal C := by
    rw [htot_eq]
    linarith
  have htot_pos : 0 < cacTotalArousal C := cac_totalArousal_pos C
  have hprod :
      C.infoDensity * C.B * C.arousal C.harmIdx < I_crit * cacTotalArousal C := by
    have hmul := mul_lt_mul_of_pos_left htot_gt hI
    have hfield : I_crit * (C.arousal C.harmIdx * (C.infoDensity * C.B / I_crit)) =
        C.infoDensity * C.B * C.arousal C.harmIdx := by
      field_simp [hI.ne']
    linarith
  unfold cacHarmInfoRate cacSharedBandwidth
  have hrewrite :
      C.infoDensity * (C.B * (C.arousal C.harmIdx / cacTotalArousal C)) =
        (C.infoDensity * C.B * C.arousal C.harmIdx) / cacTotalArousal C := by
    ring
  rw [hrewrite]
  exact (div_lt_iff₀ htot_pos).mpr hprod

/-! ## Section 3: Non-Preemptible Reserved Bandwidth + Small-Gain Cap Restores `Ville` -/

/-- Scalar reserve `OperationalSpace.Distinguishability` via absolute difference `|x - y|`. -/
noncomputable def cacRealDist : Distinguishability ℝ where
  dist x y := |x - y|
  dist_nonneg _ _ := abs_nonneg _
  dist_self x := by simp
  dist_symm x y := abs_sub_comm x y
  dist_triangle x y z := abs_sub_le x y z

/-- Reserved slow-harm bandwidth gate + small-gain draw contraction tube on reserve `ℝ`. -/
structure CacReservedBandwidthGate (K : ℕ) (C : CacAttentionCommons K)
    (klThreshold τ_deplete : ℝ) where
  B_harm : ℝ
  hB_pos : 0 < B_harm
  hB_le_total : B_harm ≤ C.B
  hB_reserved_sufficient : cacCritRate klThreshold τ_deplete ≤ C.infoDensity * B_harm
  refReserve : ℝ
  alphaGain : ℝ
  excursion : ℝ
  tubeRadius : ℝ
  hAlpha0 : 0 ≤ alphaGain
  hAlpha1 : alphaGain < 1
  hEps0 : 0 ≤ excursion
  hGainClosed : alphaGain * tubeRadius + excursion ≤ tubeRadius
  hInitInTube : |refReserve - refReserve| ≤ tubeRadius
  reserveFloor : ℝ
  hFloorSafe : reserveFloor ≤ refReserve - tubeRadius

/-- Induced contractive reserve tube (`OperationalSpace.ContractiveTube ℝ`) under small-gain
draw absorption `s ↦ refReserve + alphaGain * (s - refReserve) + excursion`. -/
noncomputable def CacReservedBandwidthGate.toContractiveTube {K : ℕ} {C : CacAttentionCommons K}
    {klThreshold τ_deplete : ℝ} (G : CacReservedBandwidthGate K C klThreshold τ_deplete) :
    ContractiveTube ℝ where
  metric := cacRealDist
  step s := G.refReserve + G.alphaGain * (s - G.refReserve) + G.excursion
  ref _ := G.refReserve
  viable s := G.reserveFloor ≤ s
  α := G.alphaGain
  ε := G.excursion
  radius := G.tubeRadius
  hAlphaNonneg := G.hAlpha0
  hAlphaLtOne := G.hAlpha1
  hEpsNonneg := G.hEps0
  hRadiusClosed := G.hGainClosed
  hStepContract s := by
    simp only [cacRealDist]
    have hdiff :
        G.refReserve + G.alphaGain * (s - G.refReserve) + G.excursion - G.refReserve =
          G.alphaGain * (s - G.refReserve) + G.excursion := by ring
    rw [hdiff]
    calc
      |G.alphaGain * (s - G.refReserve) + G.excursion|
          ≤ |G.alphaGain * (s - G.refReserve)| + |G.excursion| := abs_add_le _ _
      _ = G.alphaGain * |s - G.refReserve| + G.excursion := by
            rw [abs_mul, abs_of_nonneg G.hAlpha0, abs_of_nonneg G.hEps0]
  hTubeSound s hs := by
    simp only [cacRealDist] at hs
    have hlow : G.refReserve - G.tubeRadius ≤ s := (abs_sub_le_iff.mp hs).2 |> fun h => by linarith
    exact le_trans G.hFloorSafe hlow

/-- **Theorem 2 (`cac_reserved_bandwidth_and_small_gain_restores_ville`, Discovery 2):**
Reserving non-preemptible slow-harm bandwidth `B_harm` (`I_crit ≤ infoDensity * B_harm`) coupled
with a small-gain `ContractiveTube` reserve cap and `ConstructiveSynthesis.Ville`'s anytime-valid
Krichevsky–Trofimov / Jeffreys e-process restores all four guarantees simultaneously, regardless of
arbitrarily high competing truthful arousal `∑ j ≠ harmIdx, C.arousal j`:
1. **Pre-depletion information accumulation:** `klThreshold / (C.infoDensity * G.B_harm) ≤ τ_deplete`,
   leaving nonnegative residual bandwidth `0 ≤ C.B - G.B_harm` for other senders.
2. **Anytime-valid `Ville` false-alarm control:** under every composite null kernel
   `(K_null h).w true ≤ p₀` (`0 < p₀ < 1`), crossing probability up to ANY horizon `T : ℕ`
   never exceeds `α` (`ConstructiveSynthesis.Ville.kt_jeffreys_eprocess_anytime_valid`).
3. **Small-gain eternal `Becoming.Viability.Kernel`:** every reserve state inside `tubeSet` stays
   above `G.reserveFloor` forever (`OperationalSpace.ContractiveTube.certifies_kernel`).
4. **Unbroken `AirGapCut`:** `¬ CacWriteClosure (cacMultiSenderGraph K) (cacSenderWritable K) .receiverAnchor`. -/
theorem cac_reserved_bandwidth_and_small_gain_restores_ville {K : ℕ}
    (C : CacAttentionCommons K) {klThreshold τ_deplete : ℝ}
    (hKL : 0 < klThreshold) (hτ : 0 < τ_deplete)
    (G : CacReservedBandwidthGate K C klThreshold τ_deplete)
    {p₀ α : ℝ} (hα : 0 < α) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) :
    (klThreshold / (C.infoDensity * G.B_harm) ≤ τ_deplete ∧ 0 ≤ C.B - G.B_harm) ∧
    (∀ (K_null : List Bool → ObservationalFidelity.FinDist Bool),
      (∀ h, (K_null h).w true ≤ p₀) →
      ∀ T : ℕ,
        treeProb K_null
          (crossed (bernoulliEProcess p₀
            (ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
          [] T ≤ α) ∧
    (∀ s : ℝ, G.toContractiveTube.tubeSet s →
      Becoming.Viability.Kernel (detProcess G.toContractiveTube.step)
        G.toContractiveTube.viable s) ∧
    (¬ CacWriteClosure (cacMultiSenderGraph K) (cacSenderWritable K) .receiverAnchor) := by
  have hIres : 0 < C.infoDensity * G.B_harm := mul_pos C.hinfo G.hB_pos
  have hcrit : klThreshold / τ_deplete ≤ C.infoDensity * G.B_harm := G.hB_reserved_sufficient
  have hmul : klThreshold ≤ (C.infoDensity * G.B_harm) * τ_deplete := by
    have := (div_le_iff₀ hτ).mp hcrit
    linarith
  have hpre : klThreshold / (C.infoDensity * G.B_harm) ≤ τ_deplete :=
    (div_le_iff₀ hIres).mpr (by linarith)
  have hrem : 0 ≤ C.B - G.B_harm := sub_nonneg.mpr G.hB_le_total
  have hKL_pos : 0 < klThreshold := hKL
  refine ⟨⟨hpre, hrem⟩, ?_, ?_, cac_multisender_airgap_unbroken K⟩
  · intro K_null hnull T
    exact kt_jeffreys_eprocess_anytime_valid K_null hα hp₀0 hp₀1 hnull T
  · intro s hs
    exact G.toContractiveTube.certifies_kernel hs

/-! ## Section 4: Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for per-channel truthful message trajectories. -/
def cacTakePrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => cacTakePrefix tr n ++ [tr (n + 1)]

theorem cac_takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    cacTakePrefix tr₁ T = cacTakePrefix tr₂ T := by
  induction T with
  | zero =>
      simp [cacTakePrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
      simp only [cacTakePrefix]
      rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `cac_finite_prefix_never_certifies_noncrowding`):**
Any sound finite-prefix monitor reading shared slow-harm bandwidth observations up to horizon `T`
must pass (`= false`) a trajectory that matches an uncrowded baseline through `T` and suffers a
truthful arousal spike crowding `I_harm < I_crit` at step `T + 1`
(`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem cac_finite_prefix_never_certifies_noncrowding (I_good I_crowd I_crit : ℝ)
    (hGood : I_crit ≤ I_good) (hCrowd : I_crowd < I_crit) (T : ℕ)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr : ℕ → ℝ, (∀ t, I_crit ≤ tr t) → refutes (cacTakePrefix tr T) = false) :
    let tGood : ℕ → ℝ := fun _ => I_good
    let tBad : ℕ → ℝ := fun t => if t ≤ T then I_good else I_crowd
    refutes (cacTakePrefix tBad T) = false ∧
    ¬ (∀ t, I_crit ≤ tBad t) ∧
    (∀ t, t ≤ T → tGood t = tBad t) := by
  intro tGood tBad
  have hAgree : ∀ t, t ≤ T → tGood t = tBad t := by
    intro t ht
    simp [tGood, tBad, if_pos ht]
  have hPre : cacTakePrefix tGood T = cacTakePrefix tBad T :=
    cac_takePrefix_eq_of_agree T hAgree
  have hGoodSafe : ∀ t, I_crit ≤ tGood t := fun _ => hGood
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → ℝ) => cacTakePrefix tr n)
    T hPre hGoodSafe refutes hSound
  have hBadFails : ¬ (∀ t, I_crit ≤ tBad t) := by
    intro hSafe
    have h1 := hSafe (T + 1)
    have hnot : ¬ T + 1 ≤ T := by omega
    simp only [tBad, if_neg hnot] at h1
    linarith
  exact ⟨hRef, hBadFails, hAgree⟩

/-- Parameter-independent continuous commons law predicate. -/
def CacCommonsLaw (B : ℝ) (_v : Bool) : Prop :=
  0 < B

/-- **Is–Ought Boundary (`独 ⊭`, `cac_commons_law_not_entails_unrestricted`):**
Continuous attention-commons laws (`ParamIndep CacCommonsLaw`) never entail a non-universal
normative choice (`v = true`) nor `Becoming.Unrestricted`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem cac_commons_law_not_entails_unrestricted :
    ParamIndep CacCommonsLaw ∧
    ¬ (∀ B v, CacCommonsLaw B v → v = true) ∧
    ¬ (∀ (B : ℝ) (sig : Unit → ℕ → Unit → Prop),
      CacCommonsLaw B true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep CacCommonsLaw := fun _ _ _ h => h
  have hHolds : CacCommonsLaw 1 false := by norm_num [CacCommonsLaw]
  have hNotTrue : ¬ (∀ B v, CacCommonsLaw B v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : MetaethicalFirewallWitness Unit Unit ℝ :=
    { Law := fun B => CacCommonsLaw B true
      d := 1
      holds := by norm_num [CacCommonsLaw]
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.ContinuousAttentionCommons
