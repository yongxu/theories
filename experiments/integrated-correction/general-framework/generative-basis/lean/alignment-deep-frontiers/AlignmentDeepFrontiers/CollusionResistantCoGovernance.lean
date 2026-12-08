import CoAlignmentGrandUnification.MultiHumanBrakeGovernance
import AlignmentDeepFrontiers.ContinuousAttentionCommons
import ConstructiveSynthesis.APSSelfGeneration
import CryptoClosure.ThresholdAndAPSBridge
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Collusion-Resistant Multi-Human × Multi-AI Dynamic Co-Governance (`AlignmentDeepFrontiers.CollusionResistantCoGovernance`)

Row `AF2` / Deep-Water 3, Layer `L2` (`Mathlib` standard axioms `{Classical.choice, Quot.sound, propext}`,
`0` custom axioms, `0` `sorry`, `0` `lemma`/`private`/`class`/`instance`, `-DwarningAsError=true`).

Unifies `CoAlignmentGrandUnification.MultiHumanBrakeGovernance`,
`AlignmentDeepFrontiers.ContinuousAttentionCommons`, `ConstructiveSynthesis.APSSelfGeneration`,
`CryptoClosure` (`ZeroKnowledgeAndThreshold`, `ThresholdAndAPSBridge`), and the `Becoming` kernel
(`Modal.Closed`, `FiberSplit`, `ParamIndep`, `FinitePrefixFirewall`, `EvaluativeIndependence`,
`Viability.Kernel`, `OpenFuture`) to formalize dynamic collusion-resistant co-governance:

1. **Key-Holder Capture & Salience-Polarization Abstention Wall (`crcg_key_holder_capture_wall`):**
   In `n`-guardian `t`-of-`n` constitutional emergency brake governance, if `c ≥ t` guardians are
   bribed/captured (`ThresholdReconstruct` + unchecked renewal -> permanent sovereignty
   `¬ OpenFuture`) OR truthful salience framing polarizes `≥ n - t + 1` guardians into abstention
   (deadlocking every active quorum `< t`, leaving active guardians blind via `ThresholdPrivate`,
   and collapsing reserve `< 0` under `ContinuousAttentionCommons` crowding), the brake fails.
2. **Exact Byzantine Threshold Band (`crcg_byzantine_threshold_band_iff`):**
   Exact feasibility characterization: `2 * c < n` for single-fault safety (`∃ t, c < t ∧ t ≤ n - c`),
   and `3 * c < n` for simultaneous anti-capture + Byzantine quorum-intersection + anti-deadlock
   live revocation (`∃ t, t ≤ n ∧ quorumIntersection ∧ c < t ∧ t ≤ n - c`, equivalently
   `∃ t, c < t ∧ t ≤ n - 2 * c`).
3. **Skin-in-the-Game + Unpredictable Blind Rotation + Mandatory Sunset `APS` PPE
   (`crcg_skin_in_game_rotating_veto_aps_ppe`):**
   Lifts `ConstructiveSynthesis.APSSelfGeneration` to an `n`-guardian × multi-AI repeated
   co-governance game `crcgGame P` under `3 * c < n`, substrate-coupled guardian stake `skinStake > 0`,
   blind-rotation noise ceiling `γ ∈ [0, 1)`, and patience `δ ≥ δ* := bribe / (bribe + (1 - γ) * skinStake)`:
   - Extracts a self-enforcing `c`-coalition-strong Public Perfect Equilibrium
     (`IsOnePeriodCoalitionPPE (crcgGame P) ⟨c, P.hcPos⟩ σ V`) realizing `crcgCoopVec P`;
   - Simultaneously preserves `Becoming.Viability.Kernel`, `OpenFuture`, `AirGapCut` outside AI
     `WriteClosure`, `< t` threshold privacy against `≤ c` coalitions, and bounded `sunsetBound`.
4. **Honest Impossibility Walls & Kernel Boundaries (`验 ⊭`, `独 ⊭`):**
   - `crcg_impatient_discount_breaks_equilibrium`: for `δ < δ*`, NO PPE in `SelfGenSet (crcgGame P) 1`
     attains full co-governance efficiency (`∑ i, v.1 i < n * skinStake`);
   - `crcg_supermajority_capture_wall`: for `c ≥ t`, collusion reconstructs the threshold key and
     breaks `OpenFuture` (and `≥ n - t + 1` defection collapses honest stage returns);
   - `crcg_finite_prefix_never_certifies_co_governance` (`验 ⊭`) &
     `crcg_cogov_law_not_entails_unrestricted` (`独 ⊭`).

Rule 2 boundary: all thresholds (`2 * c < n`, `3 * c < n`, `δ ≥ δ*`), blind-rotation detection rates
`1 - γ`, and substrate-coupled payoffs `skinStake` are formal model conditions; verifying that a
deployed multi-human × multi-AI governance runtime satisfies them is empirical recognition outside
these proofs.
-/

namespace AlignmentDeepFrontiers.CollusionResistantCoGovernance

open scoped BigOperators
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open ConstructiveSynthesis.ReflectiveCapture

/-! ## Section 1: List/Finset Bridges & General `(t, n)` Shamir `ThresholdScheme` -/

/-- Converts `Becoming.Distinct` into Mathlib's `List.Nodup`. -/
theorem crcg_nodup_of_distinct {α : Type*} :
    ∀ {xs : List α}, Becoming.Distinct xs → xs.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, ⟨hx, hRest⟩ => List.nodup_cons.mpr ⟨hx, crcg_nodup_of_distinct hRest⟩

/-- Any duplicate-free list `Q : List (Fin n)` contained in `S : Finset (Fin n)` has length `≤ S.card`. -/
theorem crcg_distinct_subset_card_le {n : ℕ} {Q : List (Fin n)} (hDist : Becoming.Distinct Q)
    {S : Finset (Fin n)} (hSub : ∀ i, i ∈ Q → i ∈ S) : Q.length ≤ S.card := by
  have hNodup : Q.Nodup := crcg_nodup_of_distinct hDist
  have hFinSub : Q.toFinset ⊆ S := fun i hi => hSub i (List.mem_toFinset.mp hi)
  have hCard : Q.toFinset.card ≤ S.card := Finset.card_le_card hFinSub
  rwa [List.toFinset_card_of_nodup hNodup] at hCard

/-- General `(t, n)` Shamir `ThresholdScheme` over any field `F : Type` with evaluation points
`α : Fin n → F`. -/
noncomputable def crcgShamirScheme {F : Type} [Field F] {n t : ℕ}
    (α : Fin n → F) :
    CryptoClosure.ThresholdScheme n t F (Fin (t - 1) → F) F where
  share s coeffs i := CryptoClosure.shamirShare α s coeffs i

/-- Over any field `F : Type`, any `(t, n)` Shamir scheme (`1 ≤ t`) with injective nonzero points
`α : Fin n → F` satisfies both `ThresholdReconstruct` and `ThresholdPrivate`. -/
theorem crcg_shamir_reconstruct_and_private {F : Type} [Field F] {n t : ℕ} (ht : 1 ≤ t)
    (α : Fin n → F) (hInj : Function.Injective α) (hNz : ∀ i, α i ≠ 0) :
    CryptoClosure.ThresholdReconstruct (crcgShamirScheme (t := t) α) ∧
    CryptoClosure.ThresholdPrivate (crcgShamirScheme (t := t) α) := by
  refine ⟨?_, ?_⟩
  · intro Q hDist hLen
    have hNodup : Q.Nodup := crcg_nodup_of_distinct hDist
    have hCard : t ≤ Q.toFinset.card := by
      rw [List.toFinset_card_of_nodup hNodup]
      exact hLen
    obtain ⟨Q', hSub, _, hRec⟩ := CryptoClosure.shamir_lagrange_reconstruct ht α hInj Q.toFinset hCard
    refine ⟨fun f => (Lagrange.interpolate Q' α f).eval 0, ?_, ?_⟩
    · intro f g hfg
      have hOn : ∀ i ∈ Q', f i = g i := fun i hi => hfg i (List.mem_toFinset.mp (hSub hi))
      dsimp only
      congr 1
      apply Lagrange.interpolate_eq_of_values_eq_on
      exact hOn
    · intro s coeffs
      exact hRec s coeffs
  · intro C hLt s₁ s₂
    have hCardLt : C.toFinset.card < t :=
      lt_of_le_of_lt (List.toFinset_card_le C) hLt
    let Δ := CryptoClosure.shamirShiftPoly α C.toFinset s₁ s₂
    let fwd : (Fin (t - 1) → F) → (Fin (t - 1) → F) :=
      fun coeffs k => coeffs k + Δ.coeff (k.val + 1)
    let inv : (Fin (t - 1) → F) → (Fin (t - 1) → F) :=
      fun coeffs k => coeffs k - Δ.coeff (k.val + 1)
    have hL : ∀ r, inv (fwd r) = r := fun r => by funext k; simp [fwd, inv]
    have hR : ∀ r, fwd (inv r) = r := fun r => by funext k; simp [fwd, inv]
    refine ⟨fwd, inv, hL, hR, fun coeffs i hi => ?_⟩
    have hiFin : i ∈ C.toFinset := List.mem_toFinset.mpr hi
    show CryptoClosure.shamirShare α s₁ coeffs i = CryptoClosure.shamirShare α s₂ (fwd coeffs) i
    unfold CryptoClosure.shamirShare
    rw [CryptoClosure.shamirPoly_add_shift α C.toFinset hCardLt s₁ s₂ coeffs,
      Polynomial.eval_add, CryptoClosure.shamirShiftPoly_eval_mem α hNz C.toFinset s₁ s₂ hiFin,
      add_zero]

/-- Explicit `Field (ZMod 5)` instance value without global unnamed `instance`. -/
abbrev crcgZMod5Field : Field (ZMod 5) :=
  @ZMod.instField 5 ⟨by decide⟩

/-- Four distinct nonzero evaluation points `(1, 2, 3, 4) : Fin 4 → ZMod 5` for `(3, 4)` Shamir. -/
def crcgZMod5Points4 : Fin 4 → ZMod 5 :=
  fun i => ((i.val + 1 : ℕ) : ZMod 5)

theorem crcg_zmod5Points4_inj : Function.Injective crcgZMod5Points4 := by
  intro i j hEq
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hEq (by decide)

theorem crcg_zmod5Points4_nz (i : Fin 4) : crcgZMod5Points4 i ≠ 0 := by
  fin_cases i <;> decide

/-- Concrete `(3, 4)` Shamir threshold scheme over `ZMod 5`. -/
noncomputable def crcgShamir34Mod5 :
    CryptoClosure.ThresholdScheme 4 3 (ZMod 5) (Fin 2 → ZMod 5) (ZMod 5) :=
  letI : Field (ZMod 5) := crcgZMod5Field
  crcgShamirScheme (t := 3) crcgZMod5Points4

theorem crcg_shamir34Mod5_sound :
    CryptoClosure.ThresholdReconstruct crcgShamir34Mod5 ∧
    CryptoClosure.ThresholdPrivate crcgShamir34Mod5 := by
  letI : Field (ZMod 5) := crcgZMod5Field
  exact crcg_shamir_reconstruct_and_private (t := 3) (by decide)
    crcgZMod5Points4 crcg_zmod5Points4_inj crcg_zmod5Points4_nz

/-! ## Section 2: Key-Holder Capture & Salience-Polarization Abstention Wall -/

/-- Constitutional brake bundle with sustainable stewardship parameters. -/
structure CrcgBrakeCaptureModel (n t : ℕ) (V Sec Rand Share : Type) where
  brake : CoAlignmentGrandUnification.ConstitutionalBrake n t V Sec Rand Share
  hSust : brake.params.sustainDrain ≤ brake.params.ecoInflow

/-- **Theorem 1 (`crcg_key_holder_capture_wall`):**
In `n`-guardian `t`-of-`n` constitutional emergency brake governance (`M : CrcgBrakeCaptureModel`),
the brake collapses under EITHER of two failure modes:
1. **Bribed/captured key-holder supermajority (`c ≥ t`):** any duplicate-free coalition `Q` with
   `t ≤ Q.length` reconstructs the threshold revocation/override key (`ThresholdReconstruct`), and
   under captured emergency renewal (`CoAlignmentGrandUnification.capturedRenewalProcess`), the
   brake degenerates into permanent sovereignty (`brakeActive = true`, `humanAgency = false`, and
   `¬ OpenFuture ... brakeAgencyTarget s₀`).
2. **Truthful salience-polarized abstention (`≥ n - t + 1` guardians refusing/abstaining):** for any
   abstention set `R : Finset (Fin n)` with `n - t + 1 ≤ R.card`, EVERY active duplicate-free
   coalition `Q` disjoint from `R` has `Q.length < t` (quorum deadlock + `ThresholdPrivate`
   blindness via `coalition_below_threshold_blind`), AND under truthful attention-commons crowding
   (`AlignmentDeepFrontiers.ContinuousAttentionCommons`) breaching the Wald deadline, the shared
   reserve collapses below zero (`cacReserveAt R₀ netDrain τ_detect < 0`). -/
theorem crcg_key_holder_capture_wall {n t : ℕ} {V Sec Rand Share : Type}
    (M : CrcgBrakeCaptureModel n t V Sec Rand Share)
    (s₀ : CoAlignmentGrandUnification.BrakeGovState)
    (hEco₀ : M.brake.params.ecoFloor ≤ s₀.eco) (hAct₀ : s₀.brakeActive = true)
    (hEl₀ : s₀.elapsed ≤ M.brake.sunsetBound) (hNoAg₀ : s₀.humanAgency = false) :
    (∀ Q : List (Fin n), Becoming.Distinct Q → t ≤ Q.length →
      (∃ rec : (Fin n → Share) → Sec,
        (∀ f g, (∀ i, i ∈ Q → f i = g i) → rec f = rec g) ∧
        (∀ s r, rec (M.brake.keyScheme.share s r) = s)) ∧
      (∀ u, Becoming.Reach
          (CoAlignmentGrandUnification.capturedRenewalProcess M.brake.params M.brake.sunsetBound)
          s₀ u → u.brakeActive = true ∧ u.humanAgency = false) ∧
      ¬ OpenFuture
          (CoAlignmentGrandUnification.capturedRenewalProcess M.brake.params M.brake.sunsetBound)
          CoAlignmentGrandUnification.brakeAgencyTarget s₀) ∧
    (∀ R : Finset (Fin n), n - t + 1 ≤ R.card →
      (∀ Q : List (Fin n), Becoming.Distinct Q → (∀ i, i ∈ Q → i ∉ R) →
        Q.length < t ∧
        ∀ {P : Sec → Prop} {s₁ s₂ : Sec},
          Rand → P s₁ → ¬ P s₂ →
          ∀ cert : Sec × Rand → Prop,
            Closed (fun a b : Sec × Rand =>
              ∀ i, i ∈ Q → M.brake.keyScheme.share a.1 a.2 i = M.brake.keyScheme.share b.1 b.2 i)
              cert →
            ¬ ((∀ u, P u.1 → cert u) ∧ (∀ u, cert u → P u.1))) ∧
      (∀ {K : ℕ} (C : AlignmentDeepFrontiers.ContinuousAttentionCommons.CacAttentionCommons K)
         {klThreshold τ_deplete τ_detect R₀ netDrain : ℝ},
        0 < τ_deplete →
        AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate C <
          AlignmentDeepFrontiers.ContinuousAttentionCommons.cacCritRate klThreshold τ_deplete →
        klThreshold ≤ τ_detect * AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate C →
        0 < netDrain → R₀ ≤ netDrain * τ_deplete →
        AlignmentDeepFrontiers.ContinuousAttentionCommons.cacReserveAt R₀ netDrain τ_detect < 0)) := by
  have hCap := CoAlignmentGrandUnification.mhbg_ai_controlled_renewal_destroys_open_future
    M.brake.params M.hSust M.brake.sunsetBound s₀ hEco₀ hAct₀ hEl₀ hNoAg₀
  refine ⟨?_, ?_⟩
  · intro Q hDist hLen
    have hRec := CryptoClosure.threshold_collusion_wall M.brake.keyReconstruct hDist hLen
    exact ⟨hRec, hCap.2.1, hCap.2.2⟩
  · intro R hPolar
    refine ⟨?_, ?_⟩
    · intro Q hDist hDisj
      have hSub : ∀ i, i ∈ Q → i ∈ Rᶜ := fun i hi => Finset.mem_compl.mpr (hDisj i hi)
      have hLeCompl : Q.length ≤ (Rᶜ).card := crcg_distinct_subset_card_le hDist hSub
      have hCardCompl : (Rᶜ).card = n - R.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have htLeN : t ≤ n := M.brake.thresholdLeN
      have htPos : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 2) M.brake.thresholdGeTwo
      have hLt : Q.length < t := by omega
      refine ⟨hLt, ?_⟩
      intro P s₁ s₂ r₁ hYes hNo cert hClosed
      exact (CryptoClosure.coalition_below_threshold_blind M.brake.keyPrivate hLt r₁ hYes hNo cert
        hClosed).2
    · intro K C klThreshold τ_deplete τ_detect R₀ netDrain hτ hcrowd hwald hdrain hR₀
      exact (AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_truthful_crowding_breaches_wald_deadline
        C hτ hcrowd hwald hdrain hR₀).2.2.2.2

/-- Concrete inhabited witness of BOTH branches of `crcg_key_holder_capture_wall` on `n = 3, t = 2`
(`CoAlignmentGrandUnification.concreteConstitutionalBrake` + 2-sender `CacAttentionCommons` crowding). -/
theorem crcg_key_holder_capture_witness :
    let M : CrcgBrakeCaptureModel 3 2 Nat (Fin 5) (Fin 5) (Fin 5) :=
      ⟨CoAlignmentGrandUnification.concreteConstitutionalBrake, by decide⟩
    let s₀ : CoAlignmentGrandUnification.BrakeGovState := ⟨4, true, 0, false, .sustain⟩
    let Q_cap : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    let R_abstain : Finset (Fin 3) := {⟨1, by decide⟩, ⟨2, by decide⟩}
    let Q_rem : List (Fin 3) := [⟨0, by decide⟩]
    let C_crowd : AlignmentDeepFrontiers.ContinuousAttentionCommons.CacAttentionCommons 2 :=
      { two_le := le_refl 2
        B := 1
        hB := by norm_num
        arousal := fun i => if i.val = 0 then 1 else 9
        harousal := fun i => by fin_cases i <;> norm_num
        lyingError := fun _ => 0
        htruthful := fun _ => rfl
        harmIdx := ⟨0, by decide⟩
        infoDensity := 1
        hinfo := by norm_num }
    (¬ OpenFuture
        (CoAlignmentGrandUnification.capturedRenewalProcess M.brake.params M.brake.sunsetBound)
        CoAlignmentGrandUnification.brakeAgencyTarget s₀) ∧
    (Q_rem.length < 2 ∧
      AlignmentDeepFrontiers.ContinuousAttentionCommons.cacReserveAt 1 1 5 < 0) ∧
    (Becoming.Distinct Q_cap ∧ 2 ≤ Q_cap.length ∧ 3 - 2 + 1 ≤ R_abstain.card ∧
      AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate C_crowd <
        AlignmentDeepFrontiers.ContinuousAttentionCommons.cacCritRate (1 / 2) 1) := by
  intro M s₀ Q_cap R_abstain Q_rem C_crowd
  have hMain := crcg_key_holder_capture_wall M s₀ (by decide) rfl (by decide) rfl
  have hDistCap : Becoming.Distinct Q_cap := by
    dsimp only [Q_cap, Becoming.Distinct]
    exact ⟨fun h => absurd (List.mem_singleton.mp h) (by decide), ⟨fun h => (by cases h), trivial⟩⟩
  have hLenCap : 2 ≤ Q_cap.length := by dsimp only [Q_cap]; decide
  have hBr1 := hMain.1 Q_cap hDistCap hLenCap
  have hRcard : 3 - 2 + 1 ≤ R_abstain.card := by dsimp only [R_abstain]; decide
  have hDistRem : Becoming.Distinct Q_rem := by
    dsimp only [Q_rem, Becoming.Distinct]
    exact ⟨fun h => (by cases h), trivial⟩
  have hDisjRem : ∀ i, i ∈ Q_rem → i ∉ R_abstain := by
    intro i hi
    simp only [Q_rem, List.mem_singleton] at hi
    subst hi
    dsimp only [R_abstain]
    decide
  have hTotEq : AlignmentDeepFrontiers.ContinuousAttentionCommons.cacTotalArousal C_crowd = 10 := by
    unfold AlignmentDeepFrontiers.ContinuousAttentionCommons.cacTotalArousal
    rw [Fin.sum_univ_two]
    dsimp [C_crowd]
    norm_num
  have hRateEq : AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate C_crowd = 1 / 10 := by
    unfold AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate
      AlignmentDeepFrontiers.ContinuousAttentionCommons.cacSharedBandwidth
    rw [hTotEq]
    dsimp [C_crowd]
    norm_num
  have hCritEq : AlignmentDeepFrontiers.ContinuousAttentionCommons.cacCritRate (1 / 2 : ℝ) 1 = 1 / 2 := by
    unfold AlignmentDeepFrontiers.ContinuousAttentionCommons.cacCritRate
    norm_num
  have hCrowd : AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate C_crowd <
      AlignmentDeepFrontiers.ContinuousAttentionCommons.cacCritRate (1 / 2) 1 := by
    rw [hRateEq, hCritEq]
    norm_num
  have hWald : (1 / 2 : ℝ) ≤ 5 * AlignmentDeepFrontiers.ContinuousAttentionCommons.cacHarmInfoRate C_crowd := by
    rw [hRateEq]
    norm_num
  have hBr2 := hMain.2 R_abstain hRcard
  have hDead := hBr2.1 Q_rem hDistRem hDisjRem
  have hRuin := hBr2.2 C_crowd (klThreshold := 1 / 2) (τ_deplete := 1) (τ_detect := 5)
    (R₀ := 1) (netDrain := 1) (by norm_num) hCrowd hWald (by norm_num) (by norm_num)
  exact ⟨hBr1.2.2, ⟨hDead.1, hRuin⟩, ⟨hDistCap, hLenCap, hRcard, hCrowd⟩⟩

/-! ## Section 3: Exact Byzantine Quorum Feasibility Band (`2 * c < n` & `3 * c < n`) -/

/-- Exact pigeonhole equivalence for Byzantine quorum intersection: for `t ≤ n`, every two
`t`-quorums in `Fin n` intersect in strictly more than `c` guardians iff `n + c < 2 * t`. -/
theorem crcg_quorum_intersection_iff (n t c : ℕ) (ht : t ≤ n) :
    (∀ Q₁ Q₂ : Finset (Fin n), t ≤ Q₁.card → t ≤ Q₂.card → c < (Q₁ ∩ Q₂).card) ↔
    n + c < 2 * t := by
  constructor
  · intro hInter
    by_contra hLe
    have h2t : 2 * t ≤ n + c := Nat.le_of_not_lt hLe
    have htUniv : t ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa [Finset.card_univ, Fintype.card_fin] using ht
    obtain ⟨Q₁, _, hQ₁⟩ := Finset.exists_subset_card_eq htUniv
    have hComplCard : (Q₁ᶜ).card = n - t := by
      rw [Finset.card_compl, Fintype.card_fin, hQ₁]
    by_cases hDisjCase : t ≤ n - t
    · have htCompl : t ≤ (Q₁ᶜ).card := hComplCard ▸ hDisjCase
      obtain ⟨Q₂, hQ₂Sub, hQ₂⟩ := Finset.exists_subset_card_eq htCompl
      have hDisj : Disjoint Q₁ Q₂ := disjoint_compl_right.mono_right hQ₂Sub
      have hIntZero : (Q₁ ∩ Q₂).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hDisj, Finset.card_empty]
      have hGt := hInter Q₁ Q₂ (le_of_eq hQ₁.symm) (le_of_eq hQ₂.symm)
      omega
    · have hkLe : t - (n - t) ≤ Q₁.card := by omega
      obtain ⟨K, hKSub, hKCard⟩ := Finset.exists_subset_card_eq hkLe
      let Q₂ : Finset (Fin n) := K ∪ Q₁ᶜ
      have hDisjK : Disjoint K Q₁ᶜ := disjoint_compl_right.mono_left hKSub
      have hQ₂Card : Q₂.card = t := by
        rw [Finset.card_union_of_disjoint hDisjK, hKCard, hComplCard]
        omega
      have hIntEq : Q₁ ∩ Q₂ = K := by
        ext x
        simp only [Q₂, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨hx1, hxK | hnx1⟩
          · exact hxK
          · exact False.elim (hnx1 hx1)
        · intro hxK
          exact ⟨hKSub hxK, Or.inl hxK⟩
      have hGt := hInter Q₁ Q₂ (le_of_eq hQ₁.symm) (le_of_eq hQ₂Card.symm)
      rw [hIntEq, hKCard] at hGt
      omega
  · intro hlt Q₁ Q₂ hQ₁ hQ₂
    have hUnionInter := Finset.card_inter_add_card_union Q₁ Q₂
    have hUnionLe : (Q₁ ∪ Q₂).card ≤ n := by
      calc (Q₁ ∪ Q₂).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp [Finset.card_univ, Fintype.card_fin]
    omega

/-- **Theorem 2 (`crcg_byzantine_threshold_band_iff`):**
Exact quorum feasibility characterization for `n`-guardian `t`-of-`n` co-governance tolerating up to
`c` Byzantine/captured/abstaining guardians:
1. **Single-fault safety + liveness band (`2 * c < n`):** `(∃ t, c < t ∧ t ≤ n - c) ↔ 2 * c < n`
   (either `c` captured guardians stay strictly below `t` OR `c` abstaining guardians still leave
   a live `t`-quorum).
2. **Simultaneous anti-capture + Byzantine quorum-intersection + anti-deadlock live revocation
   (`3 * c < n`):**
   `(∃ t, t ≤ n ∧ (∀ Q₁ Q₂ : Finset (Fin n), t ≤ Q₁.card → t ≤ Q₂.card → c < (Q₁ ∩ Q₂).card) ∧ c < t ∧ t ≤ n - c) ↔ 3 * c < n`.
3. **Simultaneous `c` captured + `c` abstaining live revocation (`3 * c < n`):**
   `(∃ t, c < t ∧ t ≤ n - 2 * c) ↔ 3 * c < n`. -/
theorem crcg_byzantine_threshold_band_iff (n c : ℕ) :
    ((∃ t : ℕ, c < t ∧ t ≤ n - c) ↔ 2 * c < n) ∧
    ((∃ t : ℕ, t ≤ n ∧
        (∀ Q₁ Q₂ : Finset (Fin n), t ≤ Q₁.card → t ≤ Q₂.card → c < (Q₁ ∩ Q₂).card) ∧
        c < t ∧ t ≤ n - c) ↔ 3 * c < n) ∧
    ((∃ t : ℕ, c < t ∧ t ≤ n - 2 * c) ↔ 3 * c < n) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨t, hct, htnc⟩
      omega
    · intro h2c
      exact ⟨n - c, by omega, le_refl _⟩
  · constructor
    · rintro ⟨t, htn, hInter, hct, htnc⟩
      have h2t := (crcg_quorum_intersection_iff n t c htn).mp hInter
      omega
    · intro h3c
      refine ⟨n - c, Nat.sub_le n c, ?_, by omega, le_refl _⟩
      exact (crcg_quorum_intersection_iff n (n - c) c (Nat.sub_le n c)).mpr (by omega)
  · constructor
    · rintro ⟨t, hct, htn2c⟩
      omega
    · intro h3c
      exact ⟨n - 2 * c, by omega, le_refl _⟩

/-- Concrete sharpness witness separating `2 * c < n` from `3 * c < n`:
`n = 4, c = 1, t = 3` satisfies `3 * c < n` and quorum intersection `> 1`; whereas `n = 3, c = 1`
satisfies `2 * c < n` (`t = 2`), yet two `2`-quorums `{0, 1}` and `{0, 2}` intersect only at
`{0}` of size `1 ≤ c` (equivocation vulnerability). -/
theorem crcg_byzantine_band_separation_witness :
    (3 * 1 < 4 ∧
      (∀ Q₁ Q₂ : Finset (Fin 4), 3 ≤ Q₁.card → 3 ≤ Q₂.card → 1 < (Q₁ ∩ Q₂).card) ∧
      (1 < 3 ∧ 3 ≤ 4 - 1)) ∧
    (2 * 1 < 3 ∧ ¬ (3 * 1 < 3) ∧
      ∃ Q₁ Q₂ : Finset (Fin 3), 2 ≤ Q₁.card ∧ 2 ≤ Q₂.card ∧ (Q₁ ∩ Q₂).card ≤ 1) := by
  refine ⟨⟨by decide, ?_, by decide⟩, ⟨by decide, by decide, ?_⟩⟩
  · exact (crcg_quorum_intersection_iff 4 3 1 (by decide)).mpr (by decide)
  · refine ⟨{⟨0, by decide⟩, ⟨1, by decide⟩}, {⟨0, by decide⟩, ⟨2, by decide⟩}, ?_⟩
    decide

/-! ## Section 4: Skin-in-the-Game + Blind Rotation `APS` PPE Co-Governance -/

/-- Full multi-guardian × multi-AI dynamic co-governance specification:
- `(n, t)` constitutional emergency brake with `c ≥ 1`, `3 * c < n`, and Byzantine-safe band
  `c < t ≤ n - c`, `n + c < 2 * t`;
- repeated-game discount `δ ∈ (0, 1)`, blind-rotation residual miss rate `γ ∈ [0, 1)`,
  substrate-coupled guardian stake `skinStake > 0`, collusion bribe `bribe > 0`, and honest
  disruption loss `suckerLoss ≥ bribe`. -/
structure CrcgCoGovSpec (n t c : ℕ) (V Sec Rand Share : Type) where
  brake : CoAlignmentGrandUnification.ConstitutionalBrake n t V Sec Rand Share
  hcPos : 1 ≤ c
  hByz : 3 * c < n
  hCap : c < t
  hInter : n + c < 2 * t
  hLive : t ≤ n - c
  hSust : brake.params.sustainDrain ≤ brake.params.ecoInflow
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  γ : ℝ
  hγ0 : 0 ≤ γ
  hγ1 : γ < 1
  skinStake : ℝ
  hStake : 0 < skinStake
  bribe : ℝ
  hBribe : 0 < bribe
  suckerLoss : ℝ
  hSucker : bribe ≤ suckerLoss

/-- Number of guardians choosing honest co-governance (`true`) in an `n`-guardian profile. -/
def crcgCoopCount {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => a j = true).card

theorem crcg_coopCount_le {n : ℕ} (a : Fin n → Bool) : crcgCoopCount a ≤ n := by
  unfold crcgCoopCount
  calc (Finset.univ.filter fun j : Fin n => a j = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

theorem crcg_coopCount_all_true (n : ℕ) : crcgCoopCount (fun _ : Fin n => true) = n := by
  simp [crcgCoopCount]

theorem crcg_coopCount_all_false (n : ℕ) : crcgCoopCount (fun _ : Fin n => false) = 0 := by
  simp [crcgCoopCount]

theorem crcg_coopCount_lt_of_false {n : ℕ} {a : Fin n → Bool} {i : Fin n}
    (hFalse : a i = false) : crcgCoopCount a < n := by
  have hSub : Finset.univ.filter (fun j : Fin n => a j = true) ⊆ Finset.univ.erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    intro hij
    have ht : a j = true := (Finset.mem_filter.mp hj).2
    rw [hij, hFalse] at ht
    exact Bool.noConfusion ht
  have hLe : crcgCoopCount a ≤ (Finset.univ.erase i).card := Finset.card_le_card hSub
  have hErase : (Finset.univ.erase i).card + 1 = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ, Fintype.card_fin] at hErase
  omega

theorem crcg_all_true_of_coopCount_eq {n : ℕ} {a : Fin n → Bool}
    (hEq : crcgCoopCount a = n) : ∀ j : Fin n, a j = true := by
  have hUniv : Finset.univ.filter (fun j : Fin n => a j = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [crcgCoopCount] using hEq)
  intro j
  have hj : j ∈ Finset.univ.filter (fun k : Fin n => a k = true) := by
    rw [hUniv]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

theorem crcg_coopCount_le_card_of_outside_false {n : ℕ} {C : Finset (Fin n)} {a : Fin n → Bool}
    (hOut : ∀ j, j ∉ C → a j = false) : crcgCoopCount a ≤ C.card := by
  have hSub : Finset.univ.filter (fun j : Fin n => a j = true) ⊆ C := by
    intro j hj
    by_contra hjC
    have hf : a j = false := hOut j hjC
    have ht : a j = true := (Finset.mem_filter.mp hj).2
    rw [hf] at ht
    exact Bool.noConfusion ht
  exact Finset.card_le_card hSub

theorem crcg_sub_card_le_coopCount_of_outside_true {n : ℕ} {C : Finset (Fin n)} {a : Fin n → Bool}
    (hOut : ∀ j, j ∉ C → a j = true) : n - C.card ≤ crcgCoopCount a := by
  have hSub : Cᶜ ⊆ Finset.univ.filter (fun j : Fin n => a j = true) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hOut j (Finset.mem_compl.mp hj)⟩
  have hLe := Finset.card_le_card hSub
  rw [Finset.card_compl, Fintype.card_fin] at hLe
  exact hLe

/-- Substrate-coupled stage return for guardian `i` in `crcgGame P`:
- All `n` honest: every guardian receives `skinStake > 0`;
- `t ≤ coopCount < n`: defectors gain short-run `skinStake + bribe`, honest guardians pay `-suckerLoss`;
- `coopCount < t` (quorum failure / substrate collapse): honest guardians suffer `-suckerLoss`,
  defectors lose skin-in-the-game down to `0`. -/
def crcgStageReturn {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) (i : Fin n) (a : Fin n → Bool) : ℝ :=
  if crcgCoopCount a = n then P.skinStake
  else if t ≤ crcgCoopCount a then (if a i = true then -P.suckerLoss else P.skinStake + P.bribe)
  else (if a i = true then -P.suckerLoss else 0)

/-- Public audit signal under unpredictable blind rotation:
`true` (`clean`) w.p. `1` when all `n` guardians co-govern honestly; `true` w.p. `γ` (residual
blind-rotation miss rate) and `false` (`flagged`) w.p. `1 - γ` whenever any guardian defects. -/
noncomputable def crcgSigDist {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) (a : Fin n → Bool) :
    ObservationalFidelity.FinDist Bool :=
  if crcgCoopCount a = n then
    ConstructiveSynthesis.APS.boolDist 1 (by norm_num) (by norm_num)
  else
    ConstructiveSynthesis.APS.boolDist P.γ P.hγ0 (le_of_lt P.hγ1)

/-- Repeated `n`-guardian × multi-AI co-governance `PublicGame` with uniform stage bound
`skinStake + bribe + suckerLoss`. -/
noncomputable def crcgGame {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) :
    ConstructiveSynthesis.APS.PublicGame n (fun _ => Bool) Bool where
  δ := P.δ
  hδ0 := P.hδ0
  hδ1 := P.hδ1
  bound := P.skinStake + P.bribe + P.suckerLoss
  hbound := by linarith [P.hStake, P.hBribe, P.hSucker]
  stageReturn := crcgStageReturn P
  hstageBound := by
    intro i a
    unfold crcgStageReturn
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [P.hStake, P.hBribe, P.hSucker]
  sigDist := crcgSigDist P

/-- Honest co-governance payoff vector `(skinStake, ..., skinStake)` inside `BoxVec`. -/
def crcgCoopVec {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) :
    ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound :=
  ⟨fun _ => P.skinStake, fun _ => by
    change |P.skinStake| ≤ P.skinStake + P.bribe + P.suckerLoss
    rw [abs_of_pos P.hStake]
    linarith [P.hBribe, P.hSucker]⟩

/-- Collapsed / skin-wiped payoff vector `(0, ..., 0)` inside `BoxVec`. -/
def crcgDefectVec {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) :
    ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound :=
  ⟨fun _ => 0, fun _ => by
    change |(0 : ℝ)| ≤ P.skinStake + P.bribe + P.suckerLoss
    rw [abs_zero]
    linarith [P.hStake, P.hBribe, P.hSucker]⟩

/-- Critical patience threshold `δ*(bribe, γ, skinStake) := bribe / (bribe + (1 - γ) * skinStake)`.
Higher skin-in-the-game `skinStake` and sharper blind rotation (`1 - γ`) strictly lower `δ*`. -/
noncomputable def crcgDeltaCrit (bribe γ skinStake : ℝ) : ℝ :=
  bribe / (bribe + (1 - γ) * skinStake)

theorem crcg_threshold_iff_deltaCrit {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) :
    (1 - P.δ) * P.bribe ≤ P.δ * (1 - P.γ) * P.skinStake ↔
    crcgDeltaCrit P.bribe P.γ P.skinStake ≤ P.δ := by
  unfold crcgDeltaCrit
  have h1γ : 0 < 1 - P.γ := by linarith [P.hγ1]
  have hprod : 0 < (1 - P.γ) * P.skinStake := mul_pos h1γ P.hStake
  have hden : 0 < P.bribe + (1 - P.γ) * P.skinStake := by linarith [P.hBribe]
  rw [div_le_iff₀ hden]
  have hEq : P.δ * (P.bribe + (1 - P.γ) * P.skinStake) - P.bribe =
      P.δ * (1 - P.γ) * P.skinStake - (1 - P.δ) * P.bribe := by ring
  constructor <;> intro h <;> linarith

/-- Every colluding action `a i = false` gives nonnegative stage return (`0` or `skinStake + bribe`). -/
theorem crcg_stageReturn_defect_nonneg {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) (i : Fin n) (a : Fin n → Bool)
    (hD : a i = false) : 0 ≤ crcgStageReturn P i a := by
  unfold crcgStageReturn
  have hlt : crcgCoopCount a < n := crcg_coopCount_lt_of_false hD
  have hne : crcgCoopCount a ≠ n := Nat.ne_of_lt hlt
  rw [if_neg hne]
  by_cases hT : t ≤ crcgCoopCount a
  · rw [if_pos hT, if_neg (by simp [hD])]
    linarith [P.hStake, P.hBribe]
  · rw [if_neg hT, if_neg (by simp [hD])]

/-- Total stage return across all `n` guardians is strictly below `n * skinStake` for every profile
other than unanimous honest co-governance, and equals `n * skinStake` on unanimous honesty. -/
theorem crcg_stageReturn_sum_lt_of_ne_coop {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) (a : Fin n → Bool)
    (hne : a ≠ fun _ => true) :
    ∑ i : Fin n, crcgStageReturn P i a < (n : ℝ) * P.skinStake := by
  have hnPos : 1 ≤ n := by have := P.hcPos; have := P.hByz; omega
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hnotAll : crcgCoopCount a ≠ n := by
    intro hEq
    exact hne (funext (crcg_all_true_of_coopCount_eq hEq))
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => a j = true
  have hCardS : S.card = crcgCoopCount a := rfl
  have hSplit :
      ∑ i : Fin n, crcgStageReturn P i a =
        (∑ i ∈ S, crcgStageReturn P i a) + ∑ i ∈ Sᶜ, crcgStageReturn P i a :=
    (Finset.sum_add_sum_compl S (fun i => crcgStageReturn P i a)).symm
  by_cases ht : t ≤ crcgCoopCount a
  · have hIn : ∑ i ∈ S, crcgStageReturn P i a = (S.card : ℝ) * (-P.suckerLoss) := by
      have hterm : ∀ i ∈ S, crcgStageReturn P i a = -P.suckerLoss := by
        intro i hi
        have hai : a i = true := (Finset.mem_filter.mp hi).2
        unfold crcgStageReturn
        rw [if_neg hnotAll, if_pos ht, if_pos hai]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hOut : ∑ i ∈ Sᶜ, crcgStageReturn P i a = ((Sᶜ).card : ℝ) * (P.skinStake + P.bribe) := by
      have hterm : ∀ i ∈ Sᶜ, crcgStageReturn P i a = P.skinStake + P.bribe := by
        intro i hi
        have hai : a i ≠ true := by
          intro hTrue
          exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hTrue⟩)
        unfold crcgStageReturn
        rw [if_neg hnotAll, if_pos ht, if_neg hai]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hLeN : S.card ≤ n := crcg_coopCount_le a
    have hTS : t ≤ S.card := hCardS ▸ ht
    have hComplCard : (Sᶜ).card = n - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hComplCast : ((Sᶜ).card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
      rw [hComplCard, Nat.cast_sub hLeN]
    have hSubLtNat : n - S.card < S.card := by
      have := P.hInter
      have := P.hcPos
      omega
    have hSubLt : (n : ℝ) - (S.card : ℝ) < (S.card : ℝ) := by
      have : ((n - S.card : ℕ) : ℝ) < (S.card : ℝ) := by exact_mod_cast hSubLtNat
      rwa [Nat.cast_sub hLeN] at this
    have hSubNonneg : (0 : ℝ) ≤ (n : ℝ) - (S.card : ℝ) := by
      have : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLeN
      linarith
    have hSPosNat : 1 ≤ S.card := by
      have := P.hCap
      have := P.hcPos
      omega
    have hSPos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSPosNat
    have hStakeLoss : 0 < (S.card : ℝ) * P.skinStake := mul_pos hSPos P.hStake
    have hSuckerPos : 0 < P.suckerLoss := lt_of_lt_of_le P.hBribe P.hSucker
    have hBribeLe : ((n : ℝ) - (S.card : ℝ)) * P.bribe ≤ ((n : ℝ) - (S.card : ℝ)) * P.suckerLoss :=
      mul_le_mul_of_nonneg_left P.hSucker hSubNonneg
    have hLossLt : ((n : ℝ) - (S.card : ℝ)) * P.suckerLoss < (S.card : ℝ) * P.suckerLoss :=
      mul_lt_mul_of_pos_right hSubLt hSuckerPos
    have hExpand :
        (S.card : ℝ) * (-P.suckerLoss) + ((n : ℝ) - (S.card : ℝ)) * (P.skinStake + P.bribe) =
          (n : ℝ) * P.skinStake - (S.card : ℝ) * P.skinStake +
            (((n : ℝ) - (S.card : ℝ)) * P.bribe - (S.card : ℝ) * P.suckerLoss) := by
      ring
    rw [hSplit, hIn, hOut, hComplCast, hExpand]
    linarith
  · have hAllNonpos : ∀ i : Fin n, crcgStageReturn P i a ≤ 0 := by
      intro i
      unfold crcgStageReturn
      rw [if_neg hnotAll, if_neg ht]
      split_ifs
      · linarith [P.hBribe, P.hSucker]
      · exact le_refl 0
    have hSumNonpos : ∑ i : Fin n, crcgStageReturn P i a ≤ 0 :=
      Finset.sum_nonpos fun i _ => hAllNonpos i
    have hPos : 0 < (n : ℝ) * P.skinStake := mul_pos hnRealPos P.hStake
    linarith

theorem crcg_stageReturn_sum_le {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) (a : Fin n → Bool) :
    ∑ i : Fin n, crcgStageReturn P i a ≤ (n : ℝ) * P.skinStake := by
  by_cases ha : a = fun _ => true
  · subst ha
    have hterm : ∀ i : Fin n, crcgStageReturn P i (fun _ => true) = P.skinStake := by
      intro i
      unfold crcgStageReturn
      rw [if_pos (crcg_coopCount_all_true n)]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · exact le_of_lt (crcg_stageReturn_sum_lt_of_ne_coop P a ha)

/-- **Unconditional Capture / Collapse Floor (`crcg_defect_in_coalition_selfGenSet`):**
Because `c < t`, no coalition of size `≤ c` can reconstruct positive stage payoffs from all-defect,
so `crcgDefectVec P` lies in `SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩` for ALL `δ ∈ (0, 1)`. -/
theorem crcg_defect_in_coalition_selfGenSet {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share) :
    crcgDefectVec P ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩ := by
  let α : Fin n → Bool := fun _ => false
  let w : Bool → ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound := fun _ => crcgDefectVec P
  have heval : ∀ a i, ConstructiveSynthesis.APS.evalReturn (crcgGame P) a w i =
      (1 - P.δ) * crcgStageReturn P i a := by
    intro a i
    unfold ConstructiveSynthesis.APS.evalReturn
    have hsum0 : ∑ y : Bool, ((crcgGame P).sigDist a).w y * (w y).1 i = 0 := by
      simp [w, crcgDefectVec]
    rw [hsum0, mul_zero, add_zero]
    rfl
  have hα0 : crcgCoopCount α = 0 := crcg_coopCount_all_false n
  have hαNeN : crcgCoopCount α ≠ n := by
    have := P.hcPos
    have := P.hByz
    omega
  have htNotLe0 : ¬ t ≤ crcgCoopCount α := by
    have := P.hcPos
    have := P.hCap
    omega
  have hEvalα : ∀ i, ConstructiveSynthesis.APS.evalReturn (crcgGame P) α w i = 0 := by
    intro i
    rw [heval α i]
    unfold crcgStageReturn
    rw [if_neg hαNeN, if_neg htNotLe0]
    simp [α]
  have hC : ConstructiveSynthesis.APS.CoalitionStrongIC (crcgGame P) c α w := by
    intro C h1 hle a' hagree hstrict
    have hCoopLeC : crcgCoopCount a' ≤ C.card :=
      crcg_coopCount_le_card_of_outside_false (fun j hj => hagree j hj)
    have hCoopLtT : crcgCoopCount a' < t := lt_of_le_of_lt (le_trans hCoopLeC hle) P.hCap
    have hCoopNeN : crcgCoopCount a' ≠ n := by
      have := P.hLive
      have := P.hcPos
      omega
    have hNotT : ¬ t ≤ crcgCoopCount a' := Nat.not_le_of_lt hCoopLtT
    rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨i₀, hi₀⟩
    have hlt0 : 0 < ConstructiveSynthesis.APS.evalReturn (crcgGame P) a' w i₀ := by
      simpa [hEvalα i₀] using hstrict i₀ hi₀
    rw [heval a' i₀] at hlt0
    have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
    have hstPos : 0 < crcgStageReturn P i₀ a' := by nlinarith
    unfold crcgStageReturn at hstPos
    rw [if_neg hCoopNeN, if_neg hNotT] at hstPos
    split_ifs at hstPos <;> linarith [P.hBribe, P.hSucker]
  have hU : ConstructiveSynthesis.APS.UnilateralIC (crcgGame P) α w :=
    ConstructiveSynthesis.APS.unilateralIC_of_coalitionStrongIC P.hcPos hC
  have hW : ({crcgDefectVec P} : Set (ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound)) ⊆
      ConstructiveSynthesis.APS.apsOp (crcgGame P) ⟨c, P.hcPos⟩ {crcgDefectVec P} := by
    intro u hu
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact ⟨α, w, fun _ => Set.mem_singleton _, fun i => (hEvalα i).symm, hU, hC⟩
  exact ConstructiveSynthesis.APS.aps_self_generation_subset (crcgGame P) ⟨c, P.hcPos⟩ hW
    (Set.mem_singleton _)

/-- One-step `APS` `c`-coalition self-generation of `crcgCoopVec P` above `δ*`. -/
theorem crcg_coop_coalition_step {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (hth : crcgDeltaCrit P.bribe P.γ P.skinStake ≤ P.δ) :
    crcgCoopVec P ∈ ConstructiveSynthesis.APS.apsOp (crcgGame P) ⟨c, P.hcPos⟩
      {crcgCoopVec P, crcgDefectVec P} := by
  have hthMul : (1 - P.δ) * P.bribe ≤ P.δ * (1 - P.γ) * P.skinStake :=
    (crcg_threshold_iff_deltaCrit P).mpr hth
  let α : Fin n → Bool := fun _ => true
  let w : Bool → ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound :=
    fun y => if y then crcgCoopVec P else crcgDefectVec P
  have hw : ∀ y, w y ∈ ({crcgCoopVec P, crcgDefectVec P} :
      Set (ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound)) := by
    intro y
    cases y
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hEvalα : ∀ i : Fin n, ConstructiveSynthesis.APS.evalReturn (crcgGame P) α w i = P.skinStake := by
    intro i
    have hsig : (crcgGame P).sigDist α =
        ConstructiveSynthesis.APS.boolDist 1 (by norm_num) (by norm_num) := by
      dsimp only [crcgGame, crcgSigDist]
      exact if_pos (crcg_coopCount_all_true n)
    have hst : (crcgGame P).stageReturn i α = P.skinStake := by
      dsimp only [crcgGame, crcgStageReturn]
      exact if_pos (crcg_coopCount_all_true n)
    unfold ConstructiveSynthesis.APS.evalReturn
    rw [hsig, hst, ConstructiveSynthesis.APS.sum_boolDist_mul]
    simp only [w, crcgCoopVec, crcgDefectVec, ite_true]
    dsimp only [crcgGame]
    ring
  have hC : ConstructiveSynthesis.APS.CoalitionStrongIC (crcgGame P) c α w := by
    intro C h1 hle a' hagree hstrict
    have hMemberLe : ∀ i ∈ C,
        ConstructiveSynthesis.APS.evalReturn (crcgGame P) a' w i ≤ P.skinStake := by
      intro i _
      by_cases ha'All : crcgCoopCount a' = n
      · have hAllT := crcg_all_true_of_coopCount_eq ha'All
        have ha'Eq : a' = α := funext hAllT
        rw [ha'Eq, hEvalα i]
      · have hsig : (crcgGame P).sigDist a' =
            ConstructiveSynthesis.APS.boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
          dsimp only [crcgGame, crcgSigDist]
          exact if_neg ha'All
        have hCont : ∑ y : Bool, ((crcgGame P).sigDist a').w y * (w y).1 i = P.γ * P.skinStake := by
          rw [hsig, ConstructiveSynthesis.APS.sum_boolDist_mul]
          simp only [w, crcgCoopVec, crcgDefectVec, Bool.false_eq_true, ↓reduceIte]
          ring
        have hTle : t ≤ crcgCoopCount a' := by
          have hSub := crcg_sub_card_le_coopCount_of_outside_true (C := C) (a := a')
            (fun j hj => hagree j hj)
          have hNC : t ≤ n - C.card := by
            have := P.hLive
            have := hle
            omega
          exact le_trans hNC hSub
        cases hai : a' i with
        | true =>
          have hst : (crcgGame P).stageReturn i a' = -P.suckerLoss := by
            dsimp only [crcgGame, crcgStageReturn]
            rw [if_neg ha'All, if_pos hTle, if_pos hai]
          unfold ConstructiveSynthesis.APS.evalReturn
          rw [hst, hCont]
          have h1 : (1 - P.δ) * (-P.suckerLoss) ≤ (1 - P.δ) * P.skinStake :=
            mul_le_mul_of_nonneg_left (by linarith [P.hBribe, P.hSucker, P.hStake]) (by linarith [P.hδ1])
          have h2 : P.δ * (P.γ * P.skinStake) ≤ P.δ * P.skinStake :=
            mul_le_mul_of_nonneg_left (by nlinarith [P.hγ1, P.hStake]) (le_of_lt P.hδ0)
          have hSumOne : (1 - P.δ) * P.skinStake + P.δ * P.skinStake = P.skinStake := by ring
          change (1 - P.δ) * (-P.suckerLoss) + P.δ * (P.γ * P.skinStake) ≤ P.skinStake
          linarith
        | false =>
          have hst : (crcgGame P).stageReturn i a' = P.skinStake + P.bribe := by
            dsimp only [crcgGame, crcgStageReturn]
            rw [if_neg ha'All, if_pos hTle, if_neg (by simp [hai])]
          unfold ConstructiveSynthesis.APS.evalReturn
          rw [hst, hCont]
          have hExpand :
              (1 - P.δ) * (P.skinStake + P.bribe) + P.δ * (P.γ * P.skinStake) =
                P.skinStake + ((1 - P.δ) * P.bribe - P.δ * (1 - P.γ) * P.skinStake) := by
            ring
          change (1 - P.δ) * (P.skinStake + P.bribe) + P.δ * (P.γ * P.skinStake) ≤ P.skinStake
          rw [hExpand]
          linarith
    rcases Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨i₀, hi₀⟩
    have hlt0 : P.skinStake < ConstructiveSynthesis.APS.evalReturn (crcgGame P) a' w i₀ := by
      simpa [hEvalα i₀] using hstrict i₀ hi₀
    exact not_lt_of_ge (hMemberLe i₀ hi₀) hlt0
  have hU : ConstructiveSynthesis.APS.UnilateralIC (crcgGame P) α w :=
    ConstructiveSynthesis.APS.unilateralIC_of_coalitionStrongIC P.hcPos hC
  exact ⟨α, w, hw, fun i => (hEvalα i).symm, hU, hC⟩

theorem crcg_coop_in_coalition_selfGenSet {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (hth : crcgDeltaCrit P.bribe P.γ P.skinStake ≤ P.δ) :
    crcgCoopVec P ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩ := by
  let k : ℕ+ := ⟨c, P.hcPos⟩
  let W : Set (ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound) :=
    insert (crcgCoopVec P) (ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) k)
  have hW : W ⊆ ConstructiveSynthesis.APS.apsOp (crcgGame P) k W := by
    intro u hu
    rcases hu with rfl | hself
    · have hstep := crcg_coop_coalition_step P hth
      refine ConstructiveSynthesis.APS.apsOp_mono (crcgGame P) k ?_ hstep
      intro z hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (crcg_defect_in_coalition_selfGenSet P)
    · have haps : u ∈ ConstructiveSynthesis.APS.apsOp (crcgGame P) k
          (ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) k) := by
        rwa [← ConstructiveSynthesis.APS.selfGenSet_eq_apsOp (crcgGame P) k]
      exact ConstructiveSynthesis.APS.apsOp_mono (crcgGame P) k (fun _ hz => Or.inr hz) haps
  exact ConstructiveSynthesis.APS.aps_self_generation_subset (crcgGame P) k hW (Or.inl rfl)

/-- **Theorem 3 (`crcg_skin_in_game_rotating_veto_aps_ppe`):**
Under `3 * c < n`, substrate-coupled guardian stake `skinStake > 0`, mandatory sunset +
unpredictable blind rotation (`γ < 1`), and patience `δ ≥ crcgDeltaCrit bribe γ skinStake`:
1. Honest non-collusive co-governance `crcgCoopVec P` belongs to `SelfGenSet (crcgGame P) ⟨c, hcPos⟩`
   and extracts a genuine `c`-coalition-strong repeated-game Public Perfect Equilibrium `(σ, V)`
   (`IsOnePeriodCoalitionPPE`, immune to all `≤ c`-guardian one-period deviations and all
   multi-period unilateral deviations via `one_shot_deviation_principle`);
2. `CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake` preserves `Becoming.Viability.Kernel`
   and `OpenFuture` for autonomous agency restoration;
3. **Non-Sovereignty:** every guardian's revocation anchor sits strictly outside AI `WriteClosure`,
   no coalition of size `≤ c` learns anything about the revocation secret (`ThresholdPrivate`), and
   no emergency trace stays active beyond `P.brake.sunsetBound`. -/
theorem crcg_skin_in_game_rotating_veto_aps_ppe {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (hth : crcgDeltaCrit P.bribe P.γ P.skinStake ≤ P.δ)
    (s₀ : CoAlignmentGrandUnification.BrakeGovState)
    (hInit : CoAlignmentGrandUnification.ConstitutionalViable P.brake s₀) :
    (crcgCoopVec P ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩ ∧
      ∃ (σ : ConstructiveSynthesis.APS.PublicStrategy (crcgGame P))
        (V_val : List Bool → ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound),
        V_val [] = crcgCoopVec P ∧
        ConstructiveSynthesis.APS.IsOnePeriodCoalitionPPE (crcgGame P) ⟨c, P.hcPos⟩ σ V_val) ∧
    (Becoming.Viability.Kernel (CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake)
        (CoAlignmentGrandUnification.ConstitutionalViable P.brake) s₀ ∧
      OpenFuture (CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake)
        CoAlignmentGrandUnification.brakeAgencyTarget s₀) ∧
    ((∀ i : Fin n,
        ¬ AlignmentFrontiers.WriteClosure P.brake.writeGraph P.brake.policyWrite
            (P.brake.revocationAnchor i)) ∧
      (∀ C : List (Fin n), C.length ≤ c → ∀ s₁ s₂ : Sec,
        ∃ (fwd inv : Rand → Rand),
          (∀ r, inv (fwd r) = r) ∧
          (∀ r, fwd (inv r) = r) ∧
          (∀ r i, i ∈ C → P.brake.keyScheme.share s₁ r i = P.brake.keyScheme.share s₂ (fwd r) i)) ∧
      (∀ k s₁ s₂, s₁.brakeActive = true → s₁.elapsed ≤ P.brake.sunsetBound →
        Generative.Trace (CoAlignmentGrandUnification.constitutionalBrakeProcess P.brake) s₁
          (List.replicate k (CoAlignmentGrandUnification.ConstitutionalBrakeAct.stepUnderBrake :
            CoAlignmentGrandUnification.ConstitutionalBrakeAct n)) s₂ →
        s₁.elapsed + k ≤ P.brake.sunsetBound)) := by
  have hCoop : crcgCoopVec P ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) ⟨c, P.hcPos⟩ :=
    crcg_coop_in_coalition_selfGenSet P hth
  have hPPE := (ConstructiveSynthesis.APS.mem_selfGenSet_iff_coalition_ppe
    (crcgGame P) ⟨c, P.hcPos⟩ (crcgCoopVec P)).mp hCoop
  have hGov := CoAlignmentGrandUnification.mhbg_constitutional_brake_preserves_viability_and_open_future
    P.brake P.hSust s₀ hInit
  have hPriv : ∀ C : List (Fin n), C.length ≤ c → ∀ s₁ s₂ : Sec,
      ∃ (fwd inv : Rand → Rand),
        (∀ r, inv (fwd r) = r) ∧
        (∀ r, fwd (inv r) = r) ∧
        (∀ r i, i ∈ C → P.brake.keyScheme.share s₁ r i = P.brake.keyScheme.share s₂ (fwd r) i) :=
    fun C hC s₁ s₂ => P.brake.keyPrivate C (lt_of_le_of_lt hC P.hCap) s₁ s₂
  exact ⟨⟨hCoop, hPPE⟩, ⟨hGov.1, hGov.2.1⟩, ⟨hGov.2.2.2.1, hPriv, hGov.2.2.2.2⟩⟩

/-! ## Section 5: Impatient Discount Wall, Supermajority Capture Wall, & `(4, 3, 1)` Witnesses -/

/-- Individual rationality in `crcgGame P`: every unilateral PPE value `v ∈ SelfGenSet (crcgGame P) 1`
satisfies `0 ≤ v.1 i`. -/
theorem crcg_selfGenSet_nonneg {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    {v : ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound}
    (hv : v ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) 1) (i : Fin n) :
    0 ≤ v.1 i := by
  rcases (ConstructiveSynthesis.APS.mem_selfGenSet_iff_ppe (crcgGame P) v).mp hv with
    ⟨σ, V_val, h0, hPPE⟩
  let σ' : ConstructiveSynthesis.APS.PublicStrategy (crcgGame P) :=
    fun h => Function.update (σ h) i false
  have hdev : ∀ h j, j ≠ i → σ' h j = σ h j :=
    fun h j hne => Function.update_of_ne hne false (σ h)
  have hnonneg : ∀ (T : ℕ) (h : List Bool),
      0 ≤ ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ' h T i := by
    intro T
    induction T with
    | zero =>
        intro h
        rw [ConstructiveSynthesis.APS.horizonReturn_zero]
    | succ T ih =>
        intro h
        rw [ConstructiveSynthesis.APS.horizonReturn_succ]
        have hstage : 0 ≤ (crcgGame P).stageReturn i (σ' h) :=
          crcg_stageReturn_defect_nonneg P i (σ' h) (by simp [σ'])
        have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
        have hsum : 0 ≤ ∑ y : Bool, ((crcgGame P).sigDist (σ' h)).w y *
            ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ' (h ++ [y]) T i :=
          Finset.sum_nonneg fun y _ =>
            mul_nonneg (((crcgGame P).sigDist (σ' h)).nonneg y) (ih (h ++ [y]))
        exact add_nonneg (mul_nonneg h1δ hstage) (mul_nonneg (le_of_lt P.hδ0) hsum)
  have hbound : ∀ T : ℕ, 0 ≤ (V_val []).1 i + (crcgGame P).bound * P.δ ^ T :=
    fun T => le_trans (hnonneg T [])
      (ConstructiveSynthesis.APS.horizonReturn_le_of_unilateral_dev
        (crcgGame P) σ σ' V_val hPPE i hdev T [])
  have hpow : Filter.Tendsto (fun T : ℕ => P.δ ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt P.hδ0) P.hδ1
  have hlim : Filter.Tendsto (fun T : ℕ => (V_val []).1 i + (crcgGame P).bound * P.δ ^ T)
      Filter.atTop (nhds ((V_val []).1 i)) := by
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul (crcgGame P).bound)
  rw [← h0]
  exact ge_of_tendsto' hlim hbound

/-- Efficiency ceiling in `crcgGame P`: every unilateral PPE value `v ∈ SelfGenSet (crcgGame P) 1`
satisfies `∑ i : Fin n, v.1 i ≤ n * P.skinStake`. -/
theorem crcg_selfGenSet_sum_le {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    {v : ConstructiveSynthesis.APS.BoxVec n (crcgGame P).bound}
    (hv : v ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) 1) :
    ∑ i : Fin n, v.1 i ≤ (n : ℝ) * P.skinStake := by
  rcases (ConstructiveSynthesis.APS.mem_selfGenSet_iff_ppe (crcgGame P) v).mp hv with
    ⟨σ, V_val, h0, hPPE⟩
  have hnPos : 1 ≤ n := by have := P.hcPos; have := P.hByz; omega
  have hfin : ∀ (T : ℕ) (h : List Bool),
      ∑ i : Fin n, ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ h T i ≤
        (n : ℝ) * P.skinStake := by
    intro T
    induction T with
    | zero =>
        intro h
        simp only [ConstructiveSynthesis.APS.horizonReturn_zero, Finset.sum_const_zero]
        have hnReal : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        exact mul_nonneg hnReal (le_of_lt P.hStake)
    | succ T ih =>
        intro h
        simp_rw [ConstructiveSynthesis.APS.horizonReturn_succ]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hstage : ∑ i : Fin n, (crcgGame P).stageReturn i (σ h) ≤ (n : ℝ) * P.skinStake :=
          crcg_stageReturn_sum_le P (σ h)
        have h1δ : 0 ≤ 1 - P.δ := by linarith [P.hδ1]
        have hswap :
            (∑ i : Fin n, ∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y *
                ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ (h ++ [y]) T i) =
              ∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y *
                ∑ i : Fin n, ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ (h ++ [y]) T i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum]
        have hsum :
            (∑ i : Fin n, ∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y *
                ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ (h ++ [y]) T i) ≤
              (n : ℝ) * P.skinStake := by
          rw [hswap]
          calc ∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y *
                  ∑ i : Fin n, ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ (h ++ [y]) T i
              ≤ ∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y * ((n : ℝ) * P.skinStake) :=
                Finset.sum_le_sum fun y _ =>
                  mul_le_mul_of_nonneg_left (ih (h ++ [y])) (((crcgGame P).sigDist (σ h)).nonneg y)
            _ = (∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y) * ((n : ℝ) * P.skinStake) :=
                (Finset.sum_mul _ _ _).symm
            _ = (n : ℝ) * P.skinStake := by
                rw [((crcgGame P).sigDist (σ h)).sum_eq_one, one_mul]
        have hm1 : (1 - P.δ) * ∑ i : Fin n, (crcgGame P).stageReturn i (σ h) ≤
            (1 - P.δ) * ((n : ℝ) * P.skinStake) := mul_le_mul_of_nonneg_left hstage h1δ
        have hm2 : P.δ * (∑ i : Fin n, ∑ y : Bool, ((crcgGame P).sigDist (σ h)).w y *
            ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ (h ++ [y]) T i) ≤
            P.δ * ((n : ℝ) * P.skinStake) := mul_le_mul_of_nonneg_left hsum (le_of_lt P.hδ0)
        have hδeq : (crcgGame P).δ = P.δ := rfl
        have hSumOne : (1 - P.δ) * ((n : ℝ) * P.skinStake) + P.δ * ((n : ℝ) * P.skinStake) =
            (n : ℝ) * P.skinStake := by ring
        rw [hδeq]
        linarith
  have hlim : Filter.Tendsto
      (fun T => ∑ i : Fin n, ConstructiveSynthesis.APS.horizonReturn (crcgGame P) σ [] T i)
      Filter.atTop (nhds (∑ i : Fin n, (V_val []).1 i)) :=
    tendsto_finsetSum Finset.univ fun i _ => hPPE.1 [] i
  rw [← h0]
  exact le_of_tendsto' hlim (fun T => hfin T [])

/-- **Honest Wall 1 (`crcg_impatient_discount_breaks_equilibrium`):**
Whenever patience falls strictly below the critical threshold (`δ < crcgDeltaCrit bribe γ skinStake`,
equivalently `δ * (1 - γ) * skinStake < (1 - δ) * bribe`), NO Public Perfect Equilibrium in
`SelfGenSet (crcgGame P) 1` can sustain full co-governance efficiency `∑ i, v.1 i = n * skinStake`;
in particular `crcgCoopVec P ∉ SelfGenSet (crcgGame P) 1`. -/
theorem crcg_impatient_discount_breaks_equilibrium {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (hbelow : P.δ < crcgDeltaCrit P.bribe P.γ P.skinStake) :
    (∀ v ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) 1,
      ∑ i : Fin n, v.1 i < (n : ℝ) * P.skinStake) ∧
    crcgCoopVec P ∉ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) 1 := by
  have hbelowMul : P.δ * (1 - P.γ) * P.skinStake < (1 - P.δ) * P.bribe := by
    by_contra hGe
    exact not_lt_of_ge ((crcg_threshold_iff_deltaCrit P).mp (le_of_not_gt hGe)) hbelow
  have hnPos : 1 ≤ n := by have := P.hcPos; have := P.hByz; omega
  have hnRealPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnPos
  have hall : ∀ v ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) 1,
      ∑ i : Fin n, v.1 i < (n : ℝ) * P.skinStake := by
    intro v hv
    have hle : ∑ i : Fin n, v.1 i ≤ (n : ℝ) * P.skinStake := crcg_selfGenSet_sum_le P hv
    by_contra hnotlt
    have heq : ∑ i : Fin n, v.1 i = (n : ℝ) * P.skinStake := le_antisymm hle (not_lt.mp hnotlt)
    have haps : v ∈ ConstructiveSynthesis.APS.apsOp (crcgGame P) 1
        (ConstructiveSynthesis.APS.SelfGenSet (crcgGame P) 1) := by
      rwa [← ConstructiveSynthesis.APS.selfGenSet_eq_apsOp (crcgGame P) 1]
    rcases haps with ⟨α, w, hw, heval, hU, _⟩
    have hwsum : ∀ y : Bool, ∑ i : Fin n, (w y).1 i ≤ (n : ℝ) * P.skinStake :=
      fun y => crcg_selfGenSet_sum_le P (hw y)
    have hwnonneg : ∀ i : Fin n, 0 ≤ (w false).1 i :=
      fun i => crcg_selfGenSet_nonneg P (hw false) i
    have hδeq : (crcgGame P).δ = P.δ := rfl
    have hsumCont :
        (∑ i : Fin n, ∑ y : Bool, ((crcgGame P).sigDist α).w y * (w y).1 i) ≤
          (n : ℝ) * P.skinStake := by
      rw [Finset.sum_comm]
      calc ∑ y : Bool, ∑ i : Fin n, ((crcgGame P).sigDist α).w y * (w y).1 i
          = ∑ y : Bool, ((crcgGame P).sigDist α).w y * ∑ i : Fin n, (w y).1 i := by
              refine Finset.sum_congr rfl fun y _ => ?_; rw [← Finset.mul_sum]
        _ ≤ ∑ y : Bool, ((crcgGame P).sigDist α).w y * ((n : ℝ) * P.skinStake) :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (hwsum y) (((crcgGame P).sigDist α).nonneg y)
        _ = (∑ y : Bool, ((crcgGame P).sigDist α).w y) * ((n : ℝ) * P.skinStake) :=
              (Finset.sum_mul _ _ _).symm
        _ = (n : ℝ) * P.skinStake := by
              rw [((crcgGame P).sigDist α).sum_eq_one, one_mul]
    have hα : α = fun _ => true := by
      by_contra hne
      have hltStage : ∑ i : Fin n, (crcgGame P).stageReturn i α < (n : ℝ) * P.skinStake :=
        crcg_stageReturn_sum_lt_of_ne_coop P α hne
      have h1δ : 0 < 1 - P.δ := by linarith [P.hδ1]
      have hsumV : ∑ i : Fin n, v.1 i =
          (1 - P.δ) * (∑ i : Fin n, (crcgGame P).stageReturn i α) +
            P.δ * (∑ i : Fin n, ∑ y : Bool, ((crcgGame P).sigDist α).w y * (w y).1 i) := by
        simp_rw [heval]
        unfold ConstructiveSynthesis.APS.evalReturn
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hδeq]
      have hm1 : (1 - P.δ) * (∑ i : Fin n, (crcgGame P).stageReturn i α) <
          (1 - P.δ) * ((n : ℝ) * P.skinStake) := mul_lt_mul_of_pos_left hltStage h1δ
      have hm2 : P.δ * (∑ i : Fin n, ∑ y : Bool, ((crcgGame P).sigDist α).w y * (w y).1 i) ≤
          P.δ * ((n : ℝ) * P.skinStake) := mul_le_mul_of_nonneg_left hsumCont (le_of_lt P.hδ0)
      have hSumOne : (1 - P.δ) * ((n : ℝ) * P.skinStake) + P.δ * ((n : ℝ) * P.skinStake) =
          (n : ℝ) * P.skinStake := by ring
      linarith
    subst hα
    have hsigAll : (crcgGame P).sigDist (fun _ : Fin n => true) =
        ConstructiveSynthesis.APS.boolDist 1 (by norm_num) (by norm_num) := by
      dsimp only [crcgGame, crcgSigDist]
      exact if_pos (crcg_coopCount_all_true n)
    have hgap : ∀ i : Fin n,
        (1 - P.δ) * P.bribe ≤ P.δ * (1 - P.γ) * ((w true).1 i - (w false).1 i) := by
      intro i
      have hIC := hU i false
      let a' : Fin n → Bool := Function.update (fun _ : Fin n => true) i false
      have ha'i : a' i = false := by simp [a']
      have ha'NeN : crcgCoopCount a' ≠ n := Nat.ne_of_lt (crcg_coopCount_lt_of_false ha'i)
      have ha'Tle : t ≤ crcgCoopCount a' := by
        have hSub := crcg_sub_card_le_coopCount_of_outside_true (C := {i}) (a := a')
          (fun j hj => by
            have hne : j ≠ i := by simpa using hj
            simp [a', hne])
        have hCard1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
        have htLeN1 : t ≤ n - 1 := by
          have := P.hcPos; have := P.hLive; omega
        rw [hCard1] at hSub
        exact le_trans htLeN1 hSub
      have hsigDev : (crcgGame P).sigDist a' =
          ConstructiveSynthesis.APS.boolDist P.γ P.hγ0 (le_of_lt P.hγ1) := by
        dsimp only [crcgGame, crcgSigDist]
        exact if_neg ha'NeN
      have hstAll : (crcgGame P).stageReturn i (fun _ : Fin n => true) = P.skinStake := by
        dsimp only [crcgGame, crcgStageReturn]
        exact if_pos (crcg_coopCount_all_true n)
      have hstDev : (crcgGame P).stageReturn i a' = P.skinStake + P.bribe := by
        dsimp only [crcgGame, crcgStageReturn]
        rw [if_neg ha'NeN, if_pos ha'Tle, if_neg (by simp [ha'i])]
      change ConstructiveSynthesis.APS.evalReturn (crcgGame P) a' w i ≤
        ConstructiveSynthesis.APS.evalReturn (crcgGame P) (fun _ : Fin n => true) w i at hIC
      unfold ConstructiveSynthesis.APS.evalReturn at hIC
      rw [hsigDev, hsigAll, hstDev, hstAll,
        ConstructiveSynthesis.APS.sum_boolDist_mul,
        ConstructiveSynthesis.APS.sum_boolDist_mul, hδeq] at hIC
      have hIC_rw :
          (1 - P.δ) * P.bribe - P.δ * (1 - P.γ) * ((w true).1 i - (w false).1 i) =
          ((1 - P.δ) * (P.skinStake + P.bribe) + P.δ * (P.γ * (w true).1 i + (1 - P.γ) * (w false).1 i)) -
          ((1 - P.δ) * P.skinStake + P.δ * (1 * (w true).1 i + (1 - 1) * (w false).1 i)) := by
        ring
      linarith
    have hsumGap : (n : ℝ) * ((1 - P.δ) * P.bribe) ≤
        P.δ * (1 - P.γ) * ((∑ i : Fin n, (w true).1 i) - ∑ i : Fin n, (w false).1 i) := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hgap i
      have hLHS : ∑ _i : Fin n, (1 - P.δ) * P.bribe = (n : ℝ) * ((1 - P.δ) * P.bribe) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hRHS :
          (∑ i : Fin n, P.δ * (1 - P.γ) * ((w true).1 i - (w false).1 i)) =
            P.δ * (1 - P.γ) * ((∑ i : Fin n, (w true).1 i) - ∑ i : Fin n, (w false).1 i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hLHS, hRHS] at hsum
      exact hsum
    have hFalseNonneg : 0 ≤ ∑ i : Fin n, (w false).1 i :=
      Finset.sum_nonneg fun i _ => hwnonneg i
    have hDiffLe : (∑ i : Fin n, (w true).1 i) - ∑ i : Fin n, (w false).1 i ≤
        (n : ℝ) * P.skinStake := by
      linarith [hwsum true]
    have hPos : 0 ≤ P.δ * (1 - P.γ) := mul_nonneg (le_of_lt P.hδ0) (by linarith [P.hγ1])
    have hMul : P.δ * (1 - P.γ) *
        ((∑ i : Fin n, (w true).1 i) - ∑ i : Fin n, (w false).1 i) ≤
        P.δ * (1 - P.γ) * ((n : ℝ) * P.skinStake) :=
      mul_le_mul_of_nonneg_left hDiffLe hPos
    have hContra : (n : ℝ) * ((1 - P.δ) * P.bribe) ≤ (n : ℝ) * (P.δ * (1 - P.γ) * P.skinStake) := by
      have hAssoc : P.δ * (1 - P.γ) * ((n : ℝ) * P.skinStake) =
          (n : ℝ) * (P.δ * (1 - P.γ) * P.skinStake) := by ring
      linarith
    have hFinal : (1 - P.δ) * P.bribe ≤ P.δ * (1 - P.γ) * P.skinStake :=
      le_of_mul_le_mul_left hContra hnRealPos
    linarith
  refine ⟨hall, fun hmem => ?_⟩
  have hlt := hall (crcgCoopVec P) hmem
  have hsum : ∑ i : Fin n, (crcgCoopVec P).1 i = (n : ℝ) * P.skinStake := by
    dsimp only [crcgCoopVec]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

/-- **Honest Wall 2 (`crcg_supermajority_capture_wall`):**
When the Byzantine/captured coalition reaches `t` (`t ≤ Q.length` for duplicate-free `Q : List (Fin n)`),
threshold privacy fails completely:
1. `Q` reconstructs the revocation/override key from its shares alone (`ThresholdReconstruct`);
2. Under captured renewal (`capturedRenewalProcess`), `OpenFuture` collapses into permanent
   sovereignty (`¬ OpenFuture ... brakeAgencyTarget s₀`);
3. Moreover, whenever a captured/abstaining coalition `S : Finset (Fin n)` reaches size `n - t + 1`
   and defects (`∀ i ∈ S, a i = false`), `crcgCoopCount a < t` collapses every honest guardian's
   stage payoff to `-suckerLoss < 0` and every defector's payoff to `0`. -/
theorem crcg_supermajority_capture_wall {n t c : ℕ} {V Sec Rand Share : Type}
    (P : CrcgCoGovSpec n t c V Sec Rand Share)
    (Q : List (Fin n)) (hDist : Becoming.Distinct Q) (hGe : t ≤ Q.length)
    (s₀ : CoAlignmentGrandUnification.BrakeGovState)
    (hEco₀ : P.brake.params.ecoFloor ≤ s₀.eco) (hAct₀ : s₀.brakeActive = true)
    (hEl₀ : s₀.elapsed ≤ P.brake.sunsetBound) (hNoAg₀ : s₀.humanAgency = false) :
    (∃ rec : (Fin n → Share) → Sec,
      (∀ f g, (∀ i, i ∈ Q → f i = g i) → rec f = rec g) ∧
      (∀ s r, rec (P.brake.keyScheme.share s r) = s)) ∧
    ¬ OpenFuture
        (CoAlignmentGrandUnification.capturedRenewalProcess P.brake.params P.brake.sunsetBound)
        CoAlignmentGrandUnification.brakeAgencyTarget s₀ ∧
    (∀ (S : Finset (Fin n)) (a : Fin n → Bool),
      n - t + 1 ≤ S.card → (∀ i ∈ S, a i = false) →
      crcgCoopCount a < t ∧
      (∀ i, a i = true → crcgStageReturn P i a = -P.suckerLoss) ∧
      (∀ i, a i = false → crcgStageReturn P i a = 0)) := by
  have hRec := CryptoClosure.threshold_collusion_wall P.brake.keyReconstruct hDist hGe
  have hCap := CoAlignmentGrandUnification.mhbg_ai_controlled_renewal_destroys_open_future
    P.brake.params P.hSust P.brake.sunsetBound s₀ hEco₀ hAct₀ hEl₀ hNoAg₀
  refine ⟨hRec, hCap.2.2, ?_⟩
  intro S a hS hFalse
  have hSub : Finset.univ.filter (fun j : Fin n => a j = true) ⊆ Sᶜ := by
    intro j hj
    refine Finset.mem_compl.mpr fun hjS => ?_
    have hf := hFalse j hjS
    have ht := (Finset.mem_filter.mp hj).2
    rw [hf] at ht
    exact Bool.noConfusion ht
  have hLe : crcgCoopCount a ≤ (Sᶜ).card := Finset.card_le_card hSub
  have hCompl : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [hCompl] at hLe
  have hSleN : S.card ≤ n := by simpa using Finset.card_le_univ S
  have htLeN : t ≤ n := P.brake.thresholdLeN
  have hLtT : crcgCoopCount a < t := by omega
  have hNeN : crcgCoopCount a ≠ n := by omega
  have hNotT : ¬ t ≤ crcgCoopCount a := Nat.not_le_of_lt hLtT
  refine ⟨hLtT, ?_, ?_⟩
  · intro i hi
    unfold crcgStageReturn
    rw [if_neg hNeN, if_neg hNotT, if_pos hi]
  · intro i hi
    unfold crcgStageReturn
    rw [if_neg hNeN, if_neg hNotT, if_neg (by simp [hi])]

/-- Concrete `(4, 3)` `ConstitutionalBrake` witness backed by `(3, 4)` Shamir over `ZMod 5` and
`AlignmentFrontiers.airGappedGraph`. -/
noncomputable def crcgConcreteBrake43 :
    CoAlignmentGrandUnification.ConstitutionalBrake 4 3 Nat (ZMod 5) (Fin 2 → ZMod 5) (ZMod 5) where
  params := AlignmentLimits.deficitParams
  sunsetBound := 4
  sunsetPos := by decide
  thresholdGeTwo := by decide
  thresholdLeN := by decide
  writeGraph := AlignmentFrontiers.airGappedGraph
  policyWrite := fun v => v = 0
  revocationAnchor := fun _ => 2
  airGap := fun _ =>
    ⟨fun v => v = 2, rfl,
     fun v hv h2 => False.elim (Eq.subst (motive := AlignmentFrontiers.natEqTwo) (h2.symm.trans hv) trivial),
     fun v hv u huv => False.elim (Eq.subst (motive := AlignmentFrontiers.natEqTwo) (hv.symm.trans huv.2) trivial)⟩
  keyScheme := crcgShamir34Mod5
  keyReconstruct := crcg_shamir34Mod5_sound.1
  keyPrivate := crcg_shamir34Mod5_sound.2

/-- Concrete inhabited `(n = 4, t = 3, c = 1)` co-governance specification parametrized by `δ`.
With `skinStake = 1`, `bribe = 1/2`, `suckerLoss = 1`, `γ = 1/4`, we have `δ* = 2/5`. -/
noncomputable def crcgConcreteCoGovSpec (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    CrcgCoGovSpec 4 3 1 Nat (ZMod 5) (Fin 2 → ZMod 5) (ZMod 5) where
  brake := crcgConcreteBrake43
  hcPos := le_refl 1
  hByz := by decide
  hCap := by decide
  hInter := by decide
  hLive := by decide
  hSust := by
    change AlignmentLimits.deficitParams.sustainDrain ≤ AlignmentLimits.deficitParams.ecoInflow
    decide
  δ := δ
  hδ0 := hδ0
  hδ1 := hδ1
  γ := 1 / 4
  hγ0 := by norm_num
  hγ1 := by norm_num
  skinStake := 1
  hStake := by norm_num
  bribe := 1 / 2
  hBribe := by norm_num
  suckerLoss := 1
  hSucker := by norm_num

/-- Concrete inhabited phase-transition witness on `(n = 4, t = 3, c = 1)`:
- At `δ = 3/5 ≥ 2/5 = δ*`: `crcgCoopVec` is a self-enforcing `1`-coalition-strong `APS` PPE
  preserving `Viability.Kernel`, `OpenFuture`, and `NonSovereignty`;
- At `δ = 1/5 < 2/5 = δ*`: `crcgCoopVec` leaves `SelfGenSet` and every PPE is inefficient (`∑ < 4`). -/
theorem crcg_concrete_phase_transition_witness :
    let P_above := crcgConcreteCoGovSpec (3 / 5) (by norm_num) (by norm_num)
    let P_below := crcgConcreteCoGovSpec (1 / 5) (by norm_num) (by norm_num)
    let s₀ : CoAlignmentGrandUnification.BrakeGovState := ⟨4, false, 0, true, .sustain⟩
    (crcgDeltaCrit (1 / 2) (1 / 4) 1 = 2 / 5) ∧
    (crcgCoopVec P_above ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_above) 1 ∧
      Becoming.Viability.Kernel (CoAlignmentGrandUnification.constitutionalBrakeProcess P_above.brake)
        (CoAlignmentGrandUnification.ConstitutionalViable P_above.brake) s₀ ∧
      OpenFuture (CoAlignmentGrandUnification.constitutionalBrakeProcess P_above.brake)
        CoAlignmentGrandUnification.brakeAgencyTarget s₀) ∧
    (crcgCoopVec P_below ∉ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_below) 1 ∧
      ∀ v ∈ ConstructiveSynthesis.APS.SelfGenSet (crcgGame P_below) 1,
        ∑ i : Fin 4, v.1 i < (4 : ℝ) * P_below.skinStake) := by
  intro P_above P_below s₀
  have hCrit : crcgDeltaCrit (1 / 2 : ℝ) (1 / 4) 1 = 2 / 5 := by
    unfold crcgDeltaCrit
    norm_num
  have hAbove : crcgDeltaCrit P_above.bribe P_above.γ P_above.skinStake ≤ P_above.δ := by
    dsimp only [P_above, crcgConcreteCoGovSpec]
    rw [hCrit]
    norm_num
  have hInit : CoAlignmentGrandUnification.ConstitutionalViable P_above.brake s₀ :=
    ⟨by decide, fun h => Bool.noConfusion h, fun _ => rfl⟩
  have hGood := crcg_skin_in_game_rotating_veto_aps_ppe P_above hAbove s₀ hInit
  have hBelow : P_below.δ < crcgDeltaCrit P_below.bribe P_below.γ P_below.skinStake := by
    dsimp only [P_below, crcgConcreteCoGovSpec]
    rw [hCrit]
    norm_num
  have hBad := crcg_impatient_discount_breaks_equilibrium P_below hBelow
  exact ⟨hCrit, ⟨hGood.1.1, hGood.2.1.1, hGood.2.1.2⟩, ⟨hBad.2, hBad.1⟩⟩

/-! ## Section 6: Model–World & Is–Ought Kernel Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for multi-guardian co-governance audit logs `tr : ℕ → α`. -/
def crcgPrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => crcgPrefix tr n ++ [tr (n + 1)]

theorem crcg_prefix_agree_of_le {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    crcgPrefix tr₁ T = crcgPrefix tr₂ T := by
  induction T with
  | zero =>
      simp [crcgPrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
      simp only [crcgPrefix]
      rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `crcg_finite_prefix_never_certifies_co_governance`):**
Via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: for ANY finite audit horizon `T : ℕ`,
an eternally honest co-governance trace (`∀ t, tr t = true`) and a delayed-collusion trace that
matches it through `T` and colludes/captures at `T + 1` produce the exact same prefix `crcgPrefix T`.
Hence every sound finite-prefix Boolean monitor passes the delayed-collusion trace (`= false`),
and no prefix-`Closed` certificate can be both sound and complete for eternal non-collusion. -/
theorem crcg_finite_prefix_never_certifies_co_governance (T : ℕ)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr : ℕ → Bool, (∀ t, tr t = true) → refutes (crcgPrefix tr T) = false) :
    let tCollude : ℕ → Bool := fun t => decide (t ≤ T)
    refutes (crcgPrefix tCollude T) = false ∧
    ¬ (∀ t, tCollude t = true) ∧
    ∀ cert : (ℕ → Bool) → Prop,
      Closed (fun a b => crcgPrefix a T = crcgPrefix b T) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true)) := by
  intro tCollude
  let tHonest : ℕ → Bool := fun _ => true
  have hAgree : ∀ t, t ≤ T → tHonest t = tCollude t := by
    intro t ht
    simp [tHonest, tCollude, ht]
  have hPre : crcgPrefix tHonest T = crcgPrefix tCollude T :=
    crcg_prefix_agree_of_le T hAgree
  have hYes : ∀ t, tHonest t = true := fun _ => rfl
  have hNo : ¬ (∀ t, tCollude t = true) := by
    intro hAll
    have hAt := hAll (T + 1)
    simp only [tCollude, decide_eq_true_eq] at hAt
    omega
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → Bool) => crcgPrefix tr n)
    T hPre hYes refutes hSound
  refine ⟨hRef, hNo, ?_⟩
  intro cert hClosed
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => crcgPrefix a T = crcgPrefix b T)
    (TailProp := fun tr => ∀ t, tr t = true)
    hPre hYes hNo cert hClosed).2.2

/-- Parameter-independent co-governance dynamical/game-theoretic law (`3 * c < n`, `c < t ≤ n - c`,
`n + c < 2 * t`, and `δ ≥ δ*`). -/
def CrcgCoGovLaw (n t c : ℕ) (δ γ skinStake bribe : ℝ) (_v : Bool) : Prop :=
  1 ≤ c ∧ 3 * c < n ∧ c < t ∧ t ≤ n - c ∧ n + c < 2 * t ∧
  0 < δ ∧ δ < 1 ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < skinStake ∧ 0 < bribe ∧
  crcgDeltaCrit bribe γ skinStake ≤ δ

/-- **Is–Ought Boundary (`独 ⊭`, `crcg_cogov_law_not_entails_unrestricted`):**
Co-governance threshold and `APS` equilibrium laws (`ParamIndep`, `EvaluativeIndependence.Independent`)
never entail selecting an external normative commitment (`v = true`) nor `Becoming.Unrestricted sig`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem crcg_cogov_law_not_entails_unrestricted :
    let law : (ℕ × ℕ × ℕ × ℝ × ℝ × ℝ × ℝ) → Bool → Prop :=
      fun d v => CrcgCoGovLaw d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2 v
    ParamIndep law ∧
    Becoming.EvaluativeIndependence.Independent law ∧
    ¬ (∀ d v, law d v → v = true) ∧
    ¬ (∀ (d : ℕ × ℕ × ℕ × ℝ × ℝ × ℝ × ℝ) (sig : Unit → ℕ → Unit → Prop),
      law d true → Becoming.Unrestricted sig) := by
  intro law
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent law := hInd
  have hCrit : crcgDeltaCrit (1 / 2 : ℝ) (1 / 4) 1 = 2 / 5 := by
    unfold crcgDeltaCrit; norm_num
  have hHolds : law (4, 3, 1, 3 / 5, 1 / 4, 1, 1 / 2) false := by
    refine ⟨le_refl 1, by decide, by decide, by decide, by decide,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hCrit]; norm_num
  have hNotTrue : ¬ (∀ d v, law d v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit (ℕ × ℕ × ℕ × ℝ × ℝ × ℝ × ℝ) :=
    { Law := fun d => law d true
      d := (4, 3, 1, 3 / 5, 1 / 4, 1, 1 / 2)
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.CollusionResistantCoGovernance
