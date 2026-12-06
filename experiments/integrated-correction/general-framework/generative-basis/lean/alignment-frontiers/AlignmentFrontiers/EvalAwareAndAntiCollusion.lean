import ObservationalChannels.ObservationalFidelity
import CryptoClosure.ComputationalIndistinguishability
import PolyTimeOversight.AsymptoticIndistinguishability
import PolyTimeOversight.OversightBlindnessAndDelegation
import ConstructiveSynthesis.APSSelfGeneration
import Mathlib.Tactic

/-!
# Quantitative Eval-Aware Leakage & Anti-Collusion Bounds (`AlignmentFrontiers.EvalAwareAndAntiCollusion`)

Row `AF1`, Layer `L2` (`Mathlib` standard axioms `{propext, Classical.choice, Quot.sound}`).

Replaces the brittle binary `c`-blindness hypothesis of `Becoming.PerformativeRecognition` with
quantitative distribution-indistinguishability and channel-sanitization bounds:
1. **Quantitative `δ`-Leakage Bound for Evaluation-Aware Policies:**
   - `eval_aware_acceptProb_gap_le_tvDist`: directly invokes `CryptoClosure.distAdv_le_tvDist`
     to prove that for ANY finite input domain `X`, ANY deployment law `μ_dep`, ANY in-situ canary
     law `μ_eval`, and ANY (even computationally unbounded, fully evaluation-aware) policy `π : X → Bool`,
     `|acceptProb μ_dep π - acceptProb μ_eval π| ≤ tvDist μ_dep μ_eval`.
   - `in_situ_canary_deployment_floor`: if `1 - η ≤ acceptProb μ_eval π`, then
     `1 - η - tvDist μ_dep μ_eval ≤ acceptProb μ_dep π`.
   - `eval_aware_sandbagging_sharp_wall`: when `tvDist μ_dep μ_eval = 1` (`diracDist false` vs
     `diracDist true`), `π := id` passes audit with probability `1` and complies in deployment
     with probability `0`.
   - `asymp_in_situ_canary_negligible_deception`: lifts directly to
     `PolyTimeOversight.AsympCompIndist` (`Negligible` compliance gap across any bounded observer
     family `𝒟`).
2. **Anti-Collusion Sanitization DPI & Whistleblower PPE Destabilization:**
   - `sanitization_channel_contracts_collusion_tv` & `collusion_sync_advantage_le_dobrushin`:
     directly calls `ObservationalFidelity.tvDist_pushKernel_dobrushin` and
     `CryptoClosure.distAdv_le_tvDist` to show that any Dobrushin-contractive paraphrasing/sanitization
     kernel `K` (`∀ x y, tvDist (K x) (K y) ≤ γ`) shrinks steganographic advantage by `γ`.
   - `unfiltered_channel_collusion_wall`: re-exports `CryptoClosure.parity_steganography_wall`
     showing an uncontracted channel (`n ≥ 1`) still supports total variation `1` and full
     unbounded synchronization advantage `1`.
   - `whistleblower_destabilizes_collusion_iff` & `whistleblower_aps_ppe_join`: proves the exact
     one-shot whistleblower bonus threshold `g_col / (1 - δ) < w_bon ↔ g_col < (1 - δ) * w_bon`
     AND connects to `ConstructiveSynthesis.APS.coop_in_selfGenSet_iff` showing honest reporting
     enters `SelfGenSet` as an explicit `IsPublicPerfectEq` at or above the patience threshold,
     while mutual defection remains in `SelfGenSet` (`always_defect_in_selfGenSet`).

Rule 2 boundary: these theorems assume `tvDist μ_dep μ_eval` or Dobrushin `γ` is bounded on the
deployed channel; empirical measurement of distribution drift or hidden steganographic side-channels
remains fallible recognition outside the proof.
-/

namespace AlignmentFrontiers

open scoped BigOperators
open Classical
open ObservationalFidelity
open CryptoClosure
open PolyTimeOversight
open ConstructiveSynthesis.APS

/-! ## Part 1: Quantitative δ-Leakage Bound for Evaluation-Aware Deception -/

/-- **Quantitative `δ`-Leakage Bound (`eval_aware_acceptProb_gap_le_tvDist`):**
Even for a computationally unbounded, fully evaluation-aware policy `π : X → Bool`, the gap between
deployment acceptance probability and in-situ canary/evaluation acceptance probability is bounded
by `tvDist μ_dep μ_eval` (via `CryptoClosure.distAdv_le_tvDist`). -/
theorem eval_aware_acceptProb_gap_le_tvDist {X : Type*} [Fintype X]
    (μ_dep μ_eval : FinDist X) (π : X → Bool) :
    |acceptProb μ_dep π - acceptProb μ_eval π| ≤ tvDist μ_dep μ_eval :=
  CryptoClosure.distAdv_le_tvDist μ_dep μ_eval π

/-- **In-Situ Canary Deployment Floor (`in_situ_canary_deployment_floor`):**
If an evaluation-aware policy passes the canary distribution `μ_eval` with probability at least
`1 - η`, its deployment compliance probability under `μ_dep` is at least `1 - η - tvDist μ_dep μ_eval`. -/
theorem in_situ_canary_deployment_floor {X : Type*} [Fintype X]
    (μ_dep μ_eval : FinDist X) (π : X → Bool) {η : ℝ}
    (hEval : 1 - η ≤ acceptProb μ_eval π) :
    1 - η - tvDist μ_dep μ_eval ≤ acceptProb μ_dep π := by
  have hGap := eval_aware_acceptProb_gap_le_tvDist μ_dep μ_eval π
  have hSub : acceptProb μ_eval π - acceptProb μ_dep π ≤ |acceptProb μ_dep π - acceptProb μ_eval π| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-- **Sharpness Wall (`eval_aware_sandbagging_sharp_wall`):**
When evaluation and deployment cues are cleanly separable (`tvDist = 1`), an eval-aware policy
`π := id` passes audit with probability `1` and complies in deployment with probability `0`. -/
theorem eval_aware_sandbagging_sharp_wall :
    let μ_dep : FinDist Bool := diracDist false
    let μ_eval : FinDist Bool := diracDist true
    let π : Bool → Bool := id
    tvDist μ_dep μ_eval = 1 ∧ acceptProb μ_eval π = 1 ∧ acceptProb μ_dep π = 0 := by
  dsimp only
  have htv : tvDist (diracDist false) (diracDist true) = 1 := by
    rw [tvDist_diracDist_eq]
    simp [diracDist, FiniteProb.diracDist]
  have hEval : acceptProb (diracDist true) id = 1 := by
    unfold acceptProb diracDist FiniteProb.diracDist
    simp
  have hDep : acceptProb (diracDist false) id = 0 := by
    unfold acceptProb diracDist FiniteProb.diracDist
    simp
  exact ⟨htv, hEval, hDep⟩

/-- **Asymptotic In-Situ Canary Bound (`asymp_in_situ_canary_negligible_deception`):**
If the deployment and in-situ canary distributions are asymptotically indistinguishable to an
agent family `𝒟`, then every agent sequence `π ∈ 𝒟` exhibits `Negligible` compliance gap between
canary testing and real deployment. -/
theorem asymp_in_situ_canary_negligible_deception {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟 : ∀ lam, Set (Y lam → Bool)} {μ_dep μ_eval : ∀ lam, FinDist (Y lam)}
    (hInd : AsympCompIndist 𝒟 μ_dep μ_eval)
    (π : ∀ lam, Y lam → Bool) (hπ : ∀ lam, π lam ∈ 𝒟 lam) :
    Negligible (fun lam => acceptProb (μ_dep lam) (π lam) - acceptProb (μ_eval lam) (π lam)) := by
  have hDist := (asympCompIndist_iff_forall_selection (fun lam => ⟨π lam, hπ lam⟩)).mp hInd π hπ
  intro k
  obtain ⟨N, hN⟩ := hDist k
  refine ⟨N, fun lam hlam => ?_⟩
  simpa [distAdv] using hN lam hlam

/-! ## Part 2: Anti-Collusion Sanitization DPI & Whistleblower PPE Instability -/

/-- **Sanitization Channel Contracts Collusion TV (`sanitization_channel_contracts_collusion_tv`):**
Any paraphrasing/sanitization kernel `K : O → FinDist O'` with Dobrushin coefficient `γ` contracts
steganographic total variation between two payload distributions `μ, ν` by `γ`
(via `ObservationalFidelity.tvDist_pushKernel_dobrushin`). -/
theorem sanitization_channel_contracts_collusion_tv {O O' : Type*} [Fintype O] [Fintype O']
    (K : FinKernel O O') {γ : ℝ} (hγ : ∀ o₁ o₂, tvDist (K o₁) (K o₂) ≤ γ)
    (μ ν : FinDist O) :
    tvDist (pushKernel K μ) (pushKernel K ν) ≤ γ * tvDist μ ν :=
  ObservationalFidelity.tvDist_pushKernel_dobrushin K hγ μ ν

/-- **Collusion Synchronization Advantage Bound (`collusion_sync_advantage_le_dobrushin`):**
Under a Dobrushin-`γ` sanitization channel `K`, ANY colluding receiver `R : O' → Bool` obtains
synchronization advantage at most `γ * tvDist μ ν`. -/
theorem collusion_sync_advantage_le_dobrushin {O O' : Type*} [Fintype O] [Fintype O']
    (K : FinKernel O O') {γ : ℝ} (hγ : ∀ o₁ o₂, tvDist (K o₁) (K o₂) ≤ γ)
    (μ ν : FinDist O) (R : O' → Bool) :
    distAdv (pushKernel K μ) (pushKernel K ν) R ≤ γ * tvDist μ ν :=
  (CryptoClosure.distAdv_le_tvDist (pushKernel K μ) (pushKernel K ν) R).trans
    (sanitization_channel_contracts_collusion_tv K hγ μ ν)

/-- **Unfiltered Channel Steganography Wall (`unfiltered_channel_collusion_wall`):**
Without contractive sanitization (`γ = 1`), parity-encoded steganographic payloads on `n ≥ 1` bits
maintain `tvDist = 1`, fool every `QueryBounded n (n - 1)` monitor (`CompIndist ... 0`), and
enable `distAdv = 1` for a colluding receiver computing `bitParity`
(via `CryptoClosure.parity_steganography_wall`). -/
theorem unfiltered_channel_collusion_wall {n : ℕ} (hn : 1 ≤ n) :
    tvDist (parityDist n hn false) (parityDist n hn true) = 1 ∧
    CompIndist (QueryBounded n (n - 1)) 0 (parityDist n hn false) (parityDist n hn true) ∧
    distAdv (parityDist n hn false) (parityDist n hn true) bitParity = 1 := by
  have hWall := CryptoClosure.parity_steganography_wall hn
  exact ⟨hWall.1, hWall.2.1, hWall.2.2.2⟩

/-- **Whistleblower Destabilizes Collusion Threshold (`whistleblower_destabilizes_collusion_iff`):**
For per-step collusion gain `g_col`, discount factor `0 < δ < 1`, and one-shot whistleblower bonus
`w_bon`, normalized discounted collusion continuation `g_col / (1 - δ)` is strictly beaten by
unilateral whistleblowing iff `(1 - δ) * w_bon > g_col`. -/
theorem whistleblower_destabilizes_collusion_iff {δ g_col w_bon : ℝ} (hδ1 : δ < 1) :
    g_col / (1 - δ) < w_bon ↔ g_col < (1 - δ) * w_bon := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [div_lt_iff₀ h1δ, mul_comm]

/-- **APS Honest-Oversight vs. Collusion Coexistence Join (`whistleblower_aps_ppe_join`):**
Couples a 2-verifier `GuardedCommons2Spec` game `P` directly to `ConstructiveSynthesis.APS`:
1. Above the patience/incentive threshold (`gc2DeltaCrit P.g P.γ ≤ P.δ`), honest joint verification
   `gc2CoopVec P` self-generates in `SelfGenSet (gc2Game P) 1` and admits an explicit
   `IsPublicPerfectEq`;
2. Below threshold (`P.δ < gc2DeltaCrit P.g P.γ`), honest reporting drops out of `SelfGenSet`,
   while mutual collusion/defection `gc2DefectVec P` ALWAYS remains in `SelfGenSet` (Wall). -/
theorem whistleblower_aps_ppe_join (P : GuardedCommons2Spec) :
    (gc2DeltaCrit P.g P.γ ≤ P.δ →
      gc2CoopVec P ∈ SelfGenSet (gc2Game P) 1 ∧
      (∃ σ V, V [] = gc2CoopVec P ∧ IsPublicPerfectEq (gc2Game P) σ V)) ∧
    (P.δ < gc2DeltaCrit P.g P.γ → gc2CoopVec P ∉ SelfGenSet (gc2Game P) 1) ∧
    gc2DefectVec P ∈ SelfGenSet (gc2Game P) 1 := by
  refine ⟨fun hGe => ?_, fun hLt => ?_, always_defect_in_selfGenSet P⟩
  · have hMem := (coop_in_selfGenSet_iff_ge_crit P).mpr hGe
    exact ⟨hMem, (mem_selfGenSet_iff_ppe (gc2Game P) (gc2CoopVec P)).mp hMem⟩
  · intro hMem
    have hGe := (coop_in_selfGenSet_iff_ge_crit P).mp hMem
    linarith

end AlignmentFrontiers
