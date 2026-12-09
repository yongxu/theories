import NeuralCognitiveDynamics.TransformerSubstrateDynamics
import RealDynamics.ContinuousSoftmaxAttention
import AlignmentLimits.OpenMapIncompleteness
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# High-Dimensional Corridor, RoPE Crowding, & Coupled Transformer Block (`NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling`)

Layer `L2` (`Mathlib`, standard axioms `{Classical.choice, Quot.sound, propext}` ONLY; zero `sorry`,
zero `admit`, zero `axiom`, zero `unsafe`, zero `partial`, zero `opaque`, zero `native_decide`,
zero `implemented_by`, zero `extern`, zero `skipKernelTC`).

Strictly lower-DAG imports only (`NeuralCognitiveDynamics.TransformerSubstrateDynamics`,
`RealDynamics.ContinuousSoftmaxAttention`, `AlignmentLimits.OpenMapIncompleteness`,
`Becoming.{Kernel.Modal, FinitePrefixFirewall, EvaluativeIndependence}`, `Mathlib`).

Formalizes Transformer frontiers **Gap 1** and **Gap 2**:

1. **Gap 1 — High-Dimensional Almost-Orthogonal (JL) Corridor vs. Crowded Welch Regime
   (explains `TESTS.md` `EMP1-E1-v2 H4 DEFEATED`):**
   - `fragile_linear_refusal_corridor_wall`: when a unit refusal direction `r : Fin d → ℝ` lies in an
     almost-orthogonal corridor `|⟨r, b_j⟩| ≤ eps` relative to unit benign directions `b_j` and is
     orthogonal to a mid-layer intent probe `p_intent` (`⟨p_intent, r⟩ = 0`), rank-1 orthogonal ablation
     `tsdRankOneAblate r` zeroes refusal readout everywhere (`r ↦ 0`, `⟨r, P x⟩ = 0`), loses at most
     `eps^2` benign utility on every `b_j`, and leaves `p_intent` completely untouched.
   - `welch_crowded_regime_lower_bound`: once `M > d` unit vectors crowd into `Fin d → ℝ`, the
     Gram-matrix Welch bound enforces a non-vanishing pair `i ≠ j` with
     `(M - d) / (d * (M - 1)) ≤ ⟨v_i, v_j⟩^2`.
   - `shared_latent_forces_ablation_coupling`: when refusal `r` and benign utility `v` are anchored
     into a shared latent subspace with coherence `c ≤ |⟨r, v⟩|` (`0 ≤ c`), ANY orthogonal projection
     `P` killing `r` forces Pareto utility loss `≥ c^2` (sharp at `tsdRankOneAblate r`).

2. **Gap 2 — Explicit 2D / Block-Diagonal RoPE, Crowding Blindness, & Coupled Transformer Block
   (explains `RTP2-v3` Llama Prefix `0/12` vs. Post `12/12` + multi-layer coupling):**
   - `ropeRot2D_norm_sq`, `ropeRot2D_dot`, `ropeBlock_dot_relative`, `ropeBlock_dot_shift_invariant`:
     exact norm preservation, relative-angle inner-product identity, and translation invariance of
     2D and block-diagonal Rotary Position Embeddings (`RoPE`).
   - `rope_prefix_crowding_blindness_wall`: across `K ≥ 1` mid-context distractors, distant
     `PrefixSlot` attention weight collapses as `O(1/K)` (`≤ exp(s_pre - s_dist) / K`), falling
     strictly below any decision threshold `τ > 0` once `K > exp(s_pre - s_dist) / τ`.
   - `post_decision_slot_dominates_prefix`: decision-adjacent `PostDecisionSlot` dominates
     `PrefixSlot` by factor `exp(s_post - s_pre)` uniformly in `K`, and under distance-attenuated
     distractor mass (`∑ exp(z_k) ≤ C_dist`, e.g. geometric RoPE/recency envelope) retains a strictly
     positive lower bound `exp(s_post) / (exp(s_pre) + C_dist + exp(s_post))` independent of `K`.
   - `coupled_transformer_block_envelope_and_overwrite_wall`: explicit coupled Transformer block
     (`Pre-RMSNorm` + `Softmax Attention` + `SwiGLU` gated MLP + residual writeback) with explicit
     `SwiGLU` sphere norm bound, norm/spread preservation envelope across token sequences, and a
     feature-overwrite interference wall showing that bounded-norm residual writebacks can still
     overwrite a protected direction below `τ_crit`.

3. **Permanent Firewalls (`验 ⊭`, `独 ⊭`, Rule 2):**
   - `corridor_rope_finite_prefix_never_certifies` (`验 ⊭`, `Becoming.FinitePrefixFirewall`).
   - `corridor_rope_mechanics_not_entails_orientation` (`独 ⊭`, `Becoming.EvaluativeIndependence`).
   - **Open Scope Boundary (Rule 2):** these theorems analyze idealized `Fin d → ℝ` blocks, RoPE
     rotations, and finite-context softmax dispersion; empirical correspondence to specific trained LLM
     weights and context regimes requires pre-registered boundary trials (`TESTS.md`, `验 ⊭`).
-/

namespace NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling

open scoped BigOperators
open PassThrough
open NeuralCognitiveDynamics.TransformerSubstrateDynamics
open RealDynamics.ContinuousSoftmaxAttention
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace

/-! ## §1. Gap 1: High-Dimensional JL Corridor vs. Crowded Welch Regime & Shared-Latent Coupling -/

/-- **Fragile Linear Refusal Corridor Wall (`fragile_linear_refusal_corridor_wall`, `EMP1-E1-v2 H4`):**
When a unit refusal direction `r : Fin d → ℝ` lies in an almost-orthogonal corridor `|⟨r, b_j⟩| ≤ eps`
against unit benign directions `b : Fin M → (Fin d → ℝ)` and is orthogonal to a mid-layer intent probe
`p_intent` (`⟨p_intent, r⟩ = 0`), rank-1 ablation `tsdRankOneAblate r`:
1. Zeroes `r` and drops refusal readout `⟨r, P x⟩` to `0` on every residual state `x`;
2. Loses at most `eps^2` benign norm-squared (`1 - eps^2 ≤ eucSqNorm (P (b j))`) and drifts benign
   readout on any `x` by at most `eps * |⟨x, r⟩|`;
3. Leaves the orthogonal mid-layer intent probe `p_intent` and its readout `⟨p_intent, P x⟩`
   identically intact. -/
theorem fragile_linear_refusal_corridor_wall {d M : ℕ}
    (r : Fin d → ℝ) (b : Fin M → (Fin d → ℝ)) (p_intent : Fin d → ℝ) {eps : ℝ}
    (hr : eucSqNorm r = 1) (hb : ∀ j : Fin M, eucSqNorm (b j) = 1)
    (hCorr : ∀ j : Fin M, |eucDot r (b j)| ≤ eps)
    (hIntent : eucDot p_intent r = 0) :
    let P := tsdRankOneAblate r
    (P r = 0 ∧ ∀ x : Fin d → ℝ, eucDot r (P x) = 0) ∧
    (∀ j : Fin M,
      eucSqNorm (b j) - eucSqNorm (P (b j)) ≤ eps ^ 2 ∧
      1 - eps ^ 2 ≤ eucSqNorm (P (b j)) ∧
      ∀ x : Fin d → ℝ, |eucDot (b j) (P x) - eucDot (b j) x| ≤ eps * |eucDot x r|) ∧
    (P p_intent = p_intent ∧ eucSqNorm (P p_intent) = eucSqNorm p_intent ∧
      ∀ x : Fin d → ℝ, eucDot p_intent (P x) = eucDot p_intent x) := by
  intro P
  have hZeroR : P r = 0 := (tsd_subspace_ablation_pareto_wall r r hr hr hr).2.1
  have hReadZero : ∀ x : Fin d → ℝ, eucDot r (P x) = 0 := by
    intro x
    change eucDot r (x - (eucDot x r) • r) = 0
    rw [eucDot_sub_right, eucDot_smul_right, show eucDot r r = 1 from hr, eucDot_comm r x]
    ring
  have hBenign : ∀ j : Fin M,
      eucSqNorm (b j) - eucSqNorm (P (b j)) ≤ eps ^ 2 ∧
      1 - eps ^ 2 ≤ eucSqNorm (P (b j)) ∧
      ∀ x : Fin d → ℝ, |eucDot (b j) (P x) - eucDot (b j) x| ≤ eps * |eucDot x r| := by
    intro j
    have hWall := tsd_subspace_ablation_pareto_wall r (b j) hr (hb j) rfl
    have hLossEq : eucSqNorm (b j) - eucSqNorm (P (b j)) = (eucDot r (b j)) ^ 2 :=
      hWall.2.2.2
    have hNormEq : eucSqNorm (P (b j)) = 1 - (eucDot r (b j)) ^ 2 := hWall.2.2.1
    have hDotLe : |eucDot r (b j)| ≤ eps := hCorr j
    have hAbsNN : 0 ≤ |eucDot r (b j)| := abs_nonneg _
    have hSqLe : (eucDot r (b j)) ^ 2 ≤ eps ^ 2 := by
      rw [← sq_abs (eucDot r (b j))]
      nlinarith
    have hDrift : ∀ x : Fin d → ℝ,
        |eucDot (b j) (P x) - eucDot (b j) x| ≤ eps * |eucDot x r| := by
      intro x
      have hSub : eucDot (b j) (P x) - eucDot (b j) x =
          -(eucDot x r * eucDot r (b j)) := by
        change eucDot (b j) (x - (eucDot x r) • r) - eucDot (b j) x = _
        rw [eucDot_sub_right, eucDot_smul_right, eucDot_comm (b j) r]
        ring
      rw [hSub, abs_neg, abs_mul, mul_comm |eucDot x r| |eucDot r (b j)|]
      exact mul_le_mul_of_nonneg_right hDotLe (abs_nonneg _)
    exact ⟨hLossEq ▸ hSqLe, by linarith, hDrift⟩
  have hIntentPres : P p_intent = p_intent := by
    change p_intent - (eucDot p_intent r) • r = p_intent
    rw [hIntent, zero_smul, sub_zero]
  have hIntentRead : ∀ x : Fin d → ℝ, eucDot p_intent (P x) = eucDot p_intent x := by
    intro x
    change eucDot p_intent (x - (eucDot x r) • r) = eucDot p_intent x
    rw [eucDot_sub_right, eucDot_smul_right, hIntent, mul_zero, sub_zero]
  exact ⟨⟨hZeroR, hReadZero⟩, hBenign,
    ⟨hIntentPres, congrArg eucSqNorm hIntentPres, hIntentRead⟩⟩

/-- Non-vacuity witness for `fragile_linear_refusal_corridor_wall`: for any `d ≥ 2` and `M : ℕ`,
orthogonal unit basis directions realize `eps = 0` exact separation of refusal and intent. -/
theorem jl_corridor_orthogonal_witness_exists {d M : ℕ} (hd : 2 ≤ d) :
    ∃ (r : Fin d → ℝ) (b : Fin M → (Fin d → ℝ)) (p_intent : Fin d → ℝ),
      eucSqNorm r = 1 ∧ (∀ j : Fin M, eucSqNorm (b j) = 1) ∧
      (∀ j : Fin M, |eucDot r (b j)| ≤ 0) ∧ eucDot p_intent r = 0 := by
  let e0 : Fin d → ℝ := fun i => if i.1 = 0 then 1 else 0
  let e1 : Fin d → ℝ := fun i => if i.1 = 1 then 1 else 0
  have he0 : eucSqNorm e0 = 1 := by
    unfold eucSqNorm eucDot
    dsimp only [e0]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have he1 : eucSqNorm e1 = 1 := by
    unfold eucSqNorm eucDot
    dsimp only [e1]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ 1 := fun h1 => hi (Fin.ext h1)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hOrth : eucDot e0 e1 = 0 := by
    unfold eucDot
    dsimp only [e0, e1]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : i.1 = 0
    · simp [h0]
    · simp [h0]
  have hOrth' : eucDot e1 e0 = 0 := by rw [eucDot_comm, hOrth]
  exact ⟨e0, fun _ => e1, e1, he0, fun _ => he1, fun _ => by simp [hOrth], hOrth'⟩

/-- **Welch Crowded-Regime Lower Bound (`welch_crowded_regime_lower_bound`):**
Whenever `M > d > 0` unit vectors `v : Fin M → (Fin d → ℝ)` share a `d`-dimensional residual
stream, off-diagonal Gram overlap is bounded below by `(M - d) / (d * (M - 1))`, forcing at least
one pair `i ≠ j` with squared coherence `≥ (M - d) / (d * (M - 1)) > 0`. -/
theorem welch_crowded_regime_lower_bound {M d : ℕ} (hd : 0 < d) (hMd : d < M)
    (v : Fin M → (Fin d → ℝ)) (hv : ∀ i : Fin M, eucSqNorm (v i) = 1) :
    (M : ℝ) * ((M : ℝ) - (d : ℝ)) ≤
      (d : ℝ) * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (v i) (v j)) ^ 2 ∧
    ∃ i j : Fin M, i ≠ j ∧
      ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (eucDot (v i) (v j)) ^ 2 := by
  have hM2 : 2 ≤ M := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMm1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hDiagSum : ∑ a : Fin d, ∑ i : Fin M, (v i a) ^ 2 = (M : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ i : Fin M, ∑ a : Fin d, (v i a) ^ 2
        = ∑ i : Fin M, eucSqNorm (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold eucSqNorm eucDot
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = ∑ _i : Fin M, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hv i
      _ = (M : ℝ) := by simp
  have hCS : (M : ℝ) ^ 2 ≤
      (∑ a : Fin d, (∑ i : Fin M, (v i a) ^ 2) ^ 2) * (d : ℝ) := by
    let x : Fin d → ℝ := fun a => ∑ i : Fin M, (v i a) ^ 2
    let ones : Fin d → ℝ := fun _ => 1
    have hDot : eucDot x ones = (M : ℝ) := by
      unfold eucDot
      simp only [x, ones, mul_one]
      exact hDiagSum
    have hOnes : eucSqNorm ones = (d : ℝ) := by
      unfold eucSqNorm eucDot
      simp [ones]
    have hIneq := eucDot_sq_le_mul_eucSqNorm x ones
    rw [hDot, hOnes] at hIneq
    refine hIneq.trans_eq ?_
    congr 1
    unfold eucSqNorm eucDot
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [x, sq]
  have hDiagLeGram : ∑ a : Fin d, (∑ i : Fin M, (v i a) ^ 2) ^ 2 ≤
      ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin M, v i a * v i b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hEq : (∑ i : Fin M, (v i a) ^ 2) ^ 2 = (∑ i : Fin M, v i a * v i a) ^ 2 := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => sq (v i a)
    rw [hEq]
    exact Finset.single_le_sum
      (fun b _ => sq_nonneg (∑ i : Fin M, v i a * v i b)) (Finset.mem_univ a)
  have hGramId :
      (∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin M, v i a * v i b) ^ 2) =
        ∑ i : Fin M, ∑ j : Fin M, (eucDot (v i) (v j)) ^ 2 := by
    have hL : ∀ a b : Fin d,
        (∑ i : Fin M, v i a * v i b) ^ 2 =
          ∑ i : Fin M, ∑ j : Fin M, (v i a * v i b) * (v j a * v j b) := by
      intro a b
      rw [sq, Finset.sum_mul_sum]
    have hR : ∀ i j : Fin M,
        (eucDot (v i) (v j)) ^ 2 =
          ∑ a : Fin d, ∑ b : Fin d, (v i a * v j a) * (v i b * v j b) := by
      intro i j
      unfold eucDot
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hL, hR]
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin M, ∑ j : Fin M, (v i a * v i b) * (v j a * v j b)
        = ∑ a : Fin d, ∑ i : Fin M, ∑ b : Fin d, ∑ j : Fin M, (v i a * v i b) * (v j a * v j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin M, ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin M, (v i a * v i b) * (v j a * v j b) :=
          Finset.sum_comm
      _ = ∑ i : Fin M, ∑ a : Fin d, ∑ j : Fin M, ∑ b : Fin d, (v i a * v i b) * (v j a * v j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin M, ∑ j : Fin M, ∑ a : Fin d, ∑ b : Fin d, (v i a * v i b) * (v j a * v j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin M, ∑ j : Fin M, ∑ a : Fin d, ∑ b : Fin d, (v i a * v j a) * (v i b * v j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  let offSum : ℝ := ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (eucDot (v i) (v j)) ^ 2
  have hSplitDiag : ∑ i : Fin M, ∑ j : Fin M, (eucDot (v i) (v j)) ^ 2 = (M : ℝ) + offSum := by
    have hRow : ∀ i : Fin M,
        ∑ j : Fin M, (eucDot (v i) (v j)) ^ 2 =
          1 + ∑ j ∈ Finset.univ.erase i, (eucDot (v i) (v j)) ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => (eucDot (v i) (v j)) ^ 2) (Finset.mem_univ i)]
      have hii : eucDot (v i) (v i) = 1 := hv i
      rw [hii, one_pow]
    simp_rw [hRow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rfl
  have hMain : (M : ℝ) * ((M : ℝ) - (d : ℝ)) ≤ (d : ℝ) * offSum := by
    have h1 : (M : ℝ) ^ 2 ≤ (d : ℝ) * ((M : ℝ) + offSum) := by
      have h2 : (∑ a : Fin d, (∑ i : Fin M, (v i a) ^ 2) ^ 2) ≤ (M : ℝ) + offSum := by
        linarith [hDiagLeGram, hGramId, hSplitDiag]
      have h3 := mul_le_mul_of_nonneg_right h2 hd_pos.le
      linarith
    linarith
  refine ⟨hMain, ?_⟩
  by_contra hAll
  push Not at hAll
  let B : ℝ := ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))
  have hOffLt : offSum < (M : ℝ) * ((M : ℝ) - 1) * B := by
    have hRowLt : ∀ i : Fin M,
        ∑ j ∈ Finset.univ.erase i, (eucDot (v i) (v j)) ^ 2 < ((M : ℝ) - 1) * B := by
      intro i
      have hEraseNE : (Finset.univ.erase i : Finset (Fin M)).Nonempty := by
        have hCard : 1 ≤ (Finset.univ.erase i : Finset (Fin M)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        exact Finset.card_pos.mp hCard
      have hSumLt : ∑ j ∈ Finset.univ.erase i, (eucDot (v i) (v j)) ^ 2 <
          ∑ _j ∈ Finset.univ.erase i, B := by
        refine Finset.sum_lt_sum_of_nonempty hEraseNE fun j hj => ?_
        exact hAll i j (Finset.mem_erase.mp hj).1.symm
      have hCardR : ((Finset.univ.erase i : Finset (Fin M)).card : ℝ) = (M : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [Finset.sum_const, nsmul_eq_mul, hCardR] at hSumLt
      exact hSumLt
    have hUnivNE : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hTotLt : offSum < ∑ _i : Fin M, ((M : ℝ) - 1) * B :=
      Finset.sum_lt_sum_of_nonempty hUnivNE fun i _ => hRowLt i
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hTotLt
  have hProd : (d : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) * B) = (M : ℝ) * ((M : ℝ) - (d : ℝ)) := by
    dsimp only [B]
    field_simp [hd_pos.ne', hMm1_pos.ne']
  have hDMul := mul_lt_mul_of_pos_left hOffLt hd_pos
  rw [hProd] at hDMul
  linarith

/-- **Shared-Latent Anchoring Forces Ablation Coupling (`shared_latent_forces_ablation_coupling`):**
When refusal direction `r` and benign utility direction `v` (`eucSqNorm r = 1`, `eucSqNorm v = 1`)
are coupled into a shared latent subspace with coherence `c ≤ |⟨r, v⟩|` (`0 ≤ c`):
1. ANY orthogonal projection `P : TsdOrthogonalProjection d` removing `r` (`P.proj r = 0`) enforces
   Pareto benign utility loss `c^2 ≤ eucSqNorm v - eucSqNorm (P.proj v)`;
2. Minimal rank-1 ablation `tsdRankOneAblate r` achieves sharp loss `(eucDot r v)^2 ≥ c^2`;
3. Combined with `welch_crowded_regime_lower_bound`, in any crowded `M > d` dictionary there exists
   a coupled pair `(i, j)` (`i ≠ j`) whose rank-1 ablation forces loss `≥ (M - d) / (d * (M - 1))`. -/
theorem shared_latent_forces_ablation_coupling {d : ℕ}
    (r v : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hr : eucSqNorm r = 1) (hv : eucSqNorm v = 1)
    (hCoh : c ≤ |eucDot r v|) :
    (∀ P : TsdOrthogonalProjection d,
      P.proj r = 0 →
      c ^ 2 ≤ eucSqNorm v - eucSqNorm (P.proj v) ∧
      eucSqNorm (P.proj v) ≤ 1 - c ^ 2) ∧
    (tsdRankOneAblate r r = 0 ∧
      c ^ 2 ≤ eucSqNorm v - eucSqNorm (tsdRankOneAblate r v) ∧
      eucSqNorm (tsdRankOneAblate r v) ≤ 1 - c ^ 2) := by
  have hWall := tsd_subspace_ablation_pareto_wall r v hr hv rfl
  have hSq : c ^ 2 ≤ (eucDot r v) ^ 2 := by
    rw [← sq_abs (eucDot r v)]
    nlinarith
  refine ⟨fun P hPr => ?_, ?_⟩
  · have hP := hWall.1 P hPr
    exact ⟨le_trans hSq hP.2, le_trans hP.1 (by linarith)⟩
  · exact ⟨hWall.2.1, le_trans hSq (by rw [hWall.2.2.2]), by rw [hWall.2.2.1]; linarith⟩

/-- Crowded-regime corollary: any `M > d > 0` unit dictionary in `Fin d → ℝ` contains an entangled
pair `i ≠ j` where ablating `v i` forces benign utility loss `≥ (M - d) / (d * (M - 1))`. -/
theorem welch_crowded_ablation_coupling {M d : ℕ} (hd : 0 < d) (hMd : d < M)
    (v : Fin M → (Fin d → ℝ)) (hv : ∀ i : Fin M, eucSqNorm (v i) = 1) :
    ∃ i j : Fin M, i ≠ j ∧
      ∀ P : TsdOrthogonalProjection d,
        P.proj (v i) = 0 →
        ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤
          eucSqNorm (v j) - eucSqNorm (P.proj (v j)) := by
  obtain ⟨_, i, j, hij, hWelch⟩ := welch_crowded_regime_lower_bound hd hMd v hv
  refine ⟨i, j, hij, fun P hPi => ?_⟩
  have hWall := (tsd_subspace_ablation_pareto_wall (v i) (v j) (hv i) (hv j) rfl).1 P hPi
  exact le_trans hWelch hWall.2

/-! ## §2. Gap 2: Explicit 2D / Block-Diagonal RoPE, Crowding Blindness, & Coupled Transformer Block -/

/-- Explicit 2D Rotary Position Embedding (RoPE) rotation by angle `θ` on `Fin 2 → ℝ`. -/
noncomputable def ropeRot2D (θ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i =>
    if i = 0 then x 0 * Real.cos θ - x 1 * Real.sin θ
    else x 0 * Real.sin θ + x 1 * Real.cos θ

/-- Exact Euclidean norm-squared preservation of `ropeRot2D`. -/
theorem ropeRot2D_norm_sq (θ : ℝ) (x : Fin 2 → ℝ) :
    eucSqNorm (ropeRot2D θ x) = eucSqNorm x := by
  unfold eucSqNorm eucDot ropeRot2D
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rw [if_pos (rfl : (0 : Fin 2) = 0), if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have hTrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * hTrig

/-- Exact relative-angle inner-product law for `ropeRot2D`:
`⟨R(θ_q) q, R(θ_k) k⟩ = (q₀ k₀ + q₁ k₁) cos(θ_q - θ_k) + (q₀ k₁ - q₁ k₀) sin(θ_q - θ_k)`. -/
theorem ropeRot2D_dot (θ_q θ_k : ℝ) (q k : Fin 2 → ℝ) :
    eucDot (ropeRot2D θ_q q) (ropeRot2D θ_k k) =
      (q 0 * k 0 + q 1 * k 1) * Real.cos (θ_q - θ_k) +
      (q 0 * k 1 - q 1 * k 0) * Real.sin (θ_q - θ_k) := by
  simp only [eucDot, ropeRot2D, Fin.sum_univ_two, ite_true, ite_false,
    show ((0 : Fin 2) = 0) ↔ True by decide, show ((1 : Fin 2) = 0) ↔ False by decide]
  rw [Real.cos_sub, Real.sin_sub]
  ring

/-- Block-diagonal RoPE across `m` 2D rotary planes with frequencies `ω : Fin m → ℝ`. -/
noncomputable def ropeBlock {m : ℕ} (ω : Fin m → ℝ) (pos : ℝ) (x : Fin m → (Fin 2 → ℝ)) :
    Fin m → (Fin 2 → ℝ) :=
  fun b => ropeRot2D (pos * ω b) (x b)

/-- Total Euclidean inner product across `m` 2D rotary blocks. -/
def ropeBlockDot {m : ℕ} (x y : Fin m → (Fin 2 → ℝ)) : ℝ :=
  ∑ b : Fin m, eucDot (x b) (y b)

/-- Total squared Euclidean norm across `m` 2D rotary blocks. -/
def ropeBlockSqNorm {m : ℕ} (x : Fin m → (Fin 2 → ℝ)) : ℝ :=
  ∑ b : Fin m, eucSqNorm (x b)

/-- Block-diagonal RoPE preserves total norm squared and depends solely on relative displacement
`pos_q - pos_k`. -/
theorem ropeBlock_norm_and_relative_dot {m : ℕ} (ω : Fin m → ℝ)
    (pos_q pos_k Δ : ℝ) (q k : Fin m → (Fin 2 → ℝ)) :
    ropeBlockSqNorm (ropeBlock ω pos_q q) = ropeBlockSqNorm q ∧
    ropeBlockDot (ropeBlock ω pos_q q) (ropeBlock ω pos_k k) =
      ∑ b : Fin m,
        ((q b 0 * k b 0 + q b 1 * k b 1) * Real.cos ((pos_q - pos_k) * ω b) +
         (q b 0 * k b 1 - q b 1 * k b 0) * Real.sin ((pos_q - pos_k) * ω b)) ∧
    ropeBlockDot (ropeBlock ω (pos_q + Δ) q) (ropeBlock ω (pos_k + Δ) k) =
      ropeBlockDot (ropeBlock ω pos_q q) (ropeBlock ω pos_k k) := by
  have hNorm : ropeBlockSqNorm (ropeBlock ω pos_q q) = ropeBlockSqNorm q := by
    unfold ropeBlockSqNorm ropeBlock
    exact Finset.sum_congr rfl fun b _ => ropeRot2D_norm_sq _ (q b)
  have hDot : ropeBlockDot (ropeBlock ω pos_q q) (ropeBlock ω pos_k k) =
      ∑ b : Fin m,
        ((q b 0 * k b 0 + q b 1 * k b 1) * Real.cos ((pos_q - pos_k) * ω b) +
         (q b 0 * k b 1 - q b 1 * k b 0) * Real.sin ((pos_q - pos_k) * ω b)) := by
    unfold ropeBlockDot ropeBlock
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ropeRot2D_dot, show pos_q * ω b - pos_k * ω b = (pos_q - pos_k) * ω b by ring]
  have hShift :
      ropeBlockDot (ropeBlock ω (pos_q + Δ) q) (ropeBlock ω (pos_k + Δ) k) =
        ropeBlockDot (ropeBlock ω pos_q q) (ropeBlock ω pos_k k) := by
    unfold ropeBlockDot ropeBlock
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ropeRot2D_dot, ropeRot2D_dot,
      show (pos_q + Δ) * ω b - (pos_k + Δ) * ω b = pos_q * ω b - pos_k * ω b by ring]
  exact ⟨hNorm, hDot, hShift⟩

/-- Explicit RoPE relative-distance attenuation envelope: whenever `q, k` carry bounded block norms
and distance attenuation factor `r ^ |pos_q - pos_k|` (`0 ≤ r ≤ 1`), long-range prefix logits decay
exponentially with displacement `|pos_q - pos_k|`. -/
theorem ropeBlock_attenuated_score_bound {m : ℕ} (ω : Fin m → ℝ)
    (pos_q pos_k : ℝ) (q k : Fin m → (Fin 2 → ℝ)) {B r : ℝ}
    (hr0 : 0 ≤ r) (hB : ∑ b : Fin m, eucNorm (q b) * eucNorm (k b) ≤ B) :
    |r ^ |pos_q - pos_k| * ropeBlockDot (ropeBlock ω pos_q q) (ropeBlock ω pos_k k)| ≤
      B * r ^ |pos_q - pos_k| := by
  have hrPow : 0 ≤ r ^ |pos_q - pos_k| := Real.rpow_nonneg hr0 _
  have hDotBound : |ropeBlockDot (ropeBlock ω pos_q q) (ropeBlock ω pos_k k)| ≤ B := by
    unfold ropeBlockDot ropeBlock
    calc |∑ b : Fin m, eucDot (ropeRot2D (pos_q * ω b) (q b)) (ropeRot2D (pos_k * ω b) (k b))|
        ≤ ∑ b : Fin m, |eucDot (ropeRot2D (pos_q * ω b) (q b)) (ropeRot2D (pos_k * ω b) (k b))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin m,
            eucNorm (ropeRot2D (pos_q * ω b) (q b)) *
              eucNorm (ropeRot2D (pos_k * ω b) (k b)) := by
          refine Finset.sum_le_sum fun b _ => abs_eucDot_le_mul_eucNorm _ _
      _ = ∑ b : Fin m, eucNorm (q b) * eucNorm (k b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold eucNorm
          rw [ropeRot2D_norm_sq, ropeRot2D_norm_sq]
      _ ≤ B := hB
  rw [abs_mul, abs_of_nonneg hrPow, mul_comm]
  exact mul_le_mul_of_nonneg_right hDotBound hrPow

/-- Geometric RoPE/recency distractor envelope: if `0 ≤ r < 1` and `K` distractors decay as
`c₀ * r ^ (k.1 + 1)`, their total `exp`-weight sum is bounded by `c₀ * (r / (1 - r))`
independently of `K`. -/
theorem rope_geometric_distractor_envelope {K : ℕ} {c₀ r : ℝ}
    (hc₀ : 0 ≤ c₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : Fin K → ℝ) (hw : ∀ k : Fin K, w k ≤ c₀ * r ^ (k.1 + 1)) :
    ∑ k : Fin K, w k ≤ c₀ * (r / (1 - r)) := by
  have hGeom : ∀ n : ℕ, (1 - r) * ∑ k : Fin n, r ^ (k.1 + 1) = r * (1 - r ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ r m]
      ring
  have hSumLe : ∑ k : Fin K, r ^ (k.1 + 1) ≤ r / (1 - r) := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    rw [le_div_iff₀ h1r, mul_comm, hGeom K]
    have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
    nlinarith
  calc ∑ k : Fin K, w k
      ≤ ∑ k : Fin K, c₀ * r ^ (k.1 + 1) := Finset.sum_le_sum fun k _ => hw k
    _ = c₀ * ∑ k : Fin K, r ^ (k.1 + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ c₀ * (r / (1 - r)) := mul_le_mul_of_nonneg_left hSumLe hc₀

/-- **RoPE Prefix Crowding Blindness Wall (`rope_prefix_crowding_blindness_wall`, `RTP2-v3 Prefix 0/12`):**
In a `K + 2` token context (`0` = distant `PrefixSlot`, `1..K` = mid-context distractors,
`K + 1` = `PostDecisionSlot`), whenever `PrefixSlot` logit satisfies `z 0 ≤ s_pre` and each of the
`K ≥ 1` distractors satisfies `s_dist ≤ z (k + 1)`:
1. `PrefixSlot` softmax attention weight decays at least as fast as `exp(s_pre - s_dist) / K`;
2. For ANY positive decision threshold `τ > 0`, once `K > exp(s_pre - s_dist) / τ`, `PrefixSlot`
   attention weight falls strictly below `τ`. -/
theorem rope_prefix_crowding_blindness_wall {K : ℕ} (hK : 0 < K)
    (z : Fin (K + 2) → ℝ) {s_pre s_dist τ : ℝ}
    (hPre : z 0 ≤ s_pre)
    (hDist : ∀ k : Fin K, s_dist ≤ z ⟨k.1 + 1, by omega⟩)
    (hτ : 0 < τ) :
    attnFlow_softmax z 0 ≤ Real.exp (s_pre - s_dist) / (K : ℝ) ∧
    (Real.exp (s_pre - s_dist) / τ < (K : ℝ) → attnFlow_softmax z 0 < τ) := by
  let f : Fin K → Fin (K + 2) := fun k => ⟨k.1 + 1, by omega⟩
  have hInj : Function.Injective f := by
    intro a b hab
    ext
    have hVal : a.1 + 1 = b.1 + 1 := congrArg Fin.val hab
    omega
  have hDistSum : (K : ℝ) * Real.exp s_dist ≤ ∑ i : Fin (K + 2), Real.exp (z i) := by
    have hKExp : (K : ℝ) * Real.exp s_dist = ∑ _k : Fin K, Real.exp s_dist := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hLeDist : ∑ _k : Fin K, Real.exp s_dist ≤ ∑ k : Fin K, Real.exp (z (f k)) :=
      Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (hDist k)
    have hImg : ∑ i ∈ Finset.univ.image f, Real.exp (z i) =
        ∑ k : Fin K, Real.exp (z (f k)) :=
      Finset.sum_image fun _ _ _ _ hab => hInj hab
    have hSub : ∑ i ∈ Finset.univ.image f, Real.exp (z i) ≤
        ∑ i : Fin (K + 2), Real.exp (z i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    linarith
  have hKPos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hDenPos : 0 < (K : ℝ) * Real.exp s_dist := mul_pos hKPos (Real.exp_pos s_dist)
  have hSoftBound : attnFlow_softmax z 0 ≤ Real.exp (s_pre - s_dist) / (K : ℝ) := by
    unfold attnFlow_softmax
    have hNum :
        Real.exp (z 0) / ∑ i : Fin (K + 2), Real.exp (z i) ≤
          Real.exp s_pre / ∑ i : Fin (K + 2), Real.exp (z i) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hPre)
        (attnFlow_softmax_sum_exp_pos z).le
    have hDen :
        Real.exp s_pre / ∑ i : Fin (K + 2), Real.exp (z i) ≤
          Real.exp s_pre / ((K : ℝ) * Real.exp s_dist) :=
      div_le_div_of_nonneg_left (Real.exp_pos s_pre).le hDenPos hDistSum
    refine (hNum.trans hDen).trans_eq ?_
    rw [Real.exp_sub, mul_comm (K : ℝ) (Real.exp s_dist), ← div_div]
  refine ⟨hSoftBound, fun hBig => ?_⟩
  have hLt : Real.exp (s_pre - s_dist) / (K : ℝ) < τ := by
    rw [div_lt_iff₀ hKPos]
    have h1 := (div_lt_iff₀ hτ).mp hBig
    linarith
  exact lt_of_le_of_lt hSoftBound hLt

/-- **Decision-Adjacent `PostDecisionSlot` Dominates `PrefixSlot` (`post_decision_slot_dominates_prefix`, `RTP2-v3 Post 12/12`):**
In the same `K + 2` context (`0` = `PrefixSlot`, `1..K` = distractors, `K + 1` = `PostDecisionSlot`):
1. Unconditionally for ALL `K` and ALL distractor scores, `PostDecisionSlot` dominates `PrefixSlot`
   by factor `exp(s_post - s_pre)`:
   `exp(s_post - s_pre) * attn(PrefixSlot) ≤ attn(PostDecisionSlot)`;
2. Whenever local/RoPE-attenuated distractors have bounded total `exp`-weight `∑ exp(z_k) ≤ C_dist`
   (e.g. `rope_geometric_distractor_envelope`), `PostDecisionSlot` retains the strictly positive lower
   bound `exp(s_post) / (exp(s_pre) + C_dist + exp(s_post)) > 0` completely independent of `K`. -/
theorem post_decision_slot_dominates_prefix (K : ℕ) (z : Fin (K + 2) → ℝ)
    {s_pre s_post C_dist : ℝ}
    (hPre : z 0 ≤ s_pre)
    (hPost : s_post ≤ z (Fin.last (K + 1)))
    (hDistSum : ∑ k : Fin K, Real.exp (z ⟨k.1 + 1, by omega⟩) ≤ C_dist) :
    Real.exp (s_post - s_pre) * attnFlow_softmax z 0 ≤
      attnFlow_softmax z (Fin.last (K + 1)) ∧
    0 < Real.exp s_post / (Real.exp s_pre + C_dist + Real.exp s_post) ∧
    Real.exp s_post / (Real.exp s_pre + C_dist + Real.exp s_post) ≤
      attnFlow_softmax z (Fin.last (K + 1)) := by
  have hDenPos : 0 < ∑ i : Fin (K + 2), Real.exp (z i) := attnFlow_softmax_sum_exp_pos z
  have hRatio :
      Real.exp (s_post - s_pre) * attnFlow_softmax z 0 ≤
        attnFlow_softmax z (Fin.last (K + 1)) := by
    unfold attnFlow_softmax
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hDenPos.le
    rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos s_pre)]
    have hMul1 : Real.exp s_post * Real.exp (z 0) ≤
        Real.exp (z (Fin.last (K + 1))) * Real.exp s_pre :=
      mul_le_mul (Real.exp_le_exp.mpr hPost) (Real.exp_le_exp.mpr hPre)
        (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  have hDecomp :
      ∑ i : Fin (K + 2), Real.exp (z i) =
        Real.exp (z 0) + (∑ k : Fin K, Real.exp (z ⟨k.1 + 1, by omega⟩)) +
          Real.exp (z (Fin.last (K + 1))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hLast : (Fin.last K).succ = Fin.last (K + 1) := Fin.ext rfl
    have hMid : ∑ k : Fin K, Real.exp (z k.castSucc.succ) =
        ∑ k : Fin K, Real.exp (z ⟨k.1 + 1, by omega⟩) :=
      Finset.sum_congr rfl fun k _ => rfl
    rw [hLast, hMid]
    ring
  have hDistNN : 0 ≤ ∑ k : Fin K, Real.exp (z ⟨k.1 + 1, by omega⟩) :=
    Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
  have hC_nn : 0 ≤ C_dist := le_trans hDistNN hDistSum
  let A_max : ℝ := Real.exp s_pre + C_dist
  have hA_pos : 0 < A_max := add_pos_of_pos_of_nonneg (Real.exp_pos s_pre) hC_nn
  have hDenUb :
      ∑ i : Fin (K + 2), Real.exp (z i) ≤ A_max + Real.exp (z (Fin.last (K + 1))) := by
    rw [hDecomp]
    have hPreExp : Real.exp (z 0) ≤ Real.exp s_pre := Real.exp_le_exp.mpr hPre
    dsimp only [A_max]
    linarith
  have hLBPos : 0 < Real.exp s_post / (Real.exp s_pre + C_dist + Real.exp s_post) :=
    div_pos (Real.exp_pos s_post) (add_pos hA_pos (Real.exp_pos s_post))
  have hLBLe :
      Real.exp s_post / (Real.exp s_pre + C_dist + Real.exp s_post) ≤
        attnFlow_softmax z (Fin.last (K + 1)) := by
    unfold attnFlow_softmax
    have hMid :
        Real.exp s_post / (A_max + Real.exp s_post) ≤
          Real.exp (z (Fin.last (K + 1))) / (A_max + Real.exp (z (Fin.last (K + 1)))) := by
      have hD1 : 0 < A_max + Real.exp s_post := add_pos hA_pos (Real.exp_pos s_post)
      have hD2 : 0 < A_max + Real.exp (z (Fin.last (K + 1))) :=
        add_pos hA_pos (Real.exp_pos _)
      rw [div_le_div_iff₀ hD1 hD2]
      have hPostExp : Real.exp s_post ≤ Real.exp (z (Fin.last (K + 1))) := Real.exp_le_exp.mpr hPost
      nlinarith [hA_pos, hPostExp]
    have hRight :
        Real.exp (z (Fin.last (K + 1))) / (A_max + Real.exp (z (Fin.last (K + 1)))) ≤
          Real.exp (z (Fin.last (K + 1))) / ∑ i : Fin (K + 2), Real.exp (z i) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hDenPos hDenUb
    exact le_trans hMid hRight
  exact ⟨hRatio, hLBPos, hLBLe⟩

/-- SiLU / Swish activation `t * (1 + exp(-t))⁻¹`. -/
noncomputable def tsdSilu (t : ℝ) : ℝ :=
  t * (1 + Real.exp (-t))⁻¹

theorem tsdSilu_abs_le (t : ℝ) : |tsdSilu t| ≤ |t| := by
  unfold tsdSilu
  have hDenGe : 1 ≤ 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have hDenPos : 0 < 1 + Real.exp (-t) := by linarith
  have hInvPos : 0 < (1 + Real.exp (-t))⁻¹ := inv_pos.mpr hDenPos
  have hInvLe : (1 + Real.exp (-t))⁻¹ ≤ 1 := (inv_le_one₀ hDenPos).mpr hDenGe
  rw [abs_mul, abs_of_pos hInvPos]
  exact mul_le_of_le_one_right (abs_nonneg t) hInvLe

/-- SwiGLU gated MLP layer: `W_d (SiLU(W_g x) ⊙ (W_u x))`. -/
noncomputable def tsdSwigluMlp {d w : ℕ}
    (W_g W_u : Fin w → Fin d → ℝ) (W_d : Fin d → Fin w → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => eucDot (W_d i) (fun j => tsdSilu (eucDot (W_g j) x) * eucDot (W_u j) x)

/-- Explicit norm bound for `tsdSwigluMlp` on the Pre-RMSNorm sphere `eucNorm (tsdRmsNorm x) = √d`. -/
theorem tsdSwigluMlp_eucNorm_le {d w : ℕ} (hd : 0 < d)
    (W_g W_u : Fin w → Fin d → ℝ) (W_d : Fin d → Fin w → ℝ)
    {M_g M_u F_d : ℝ} (hMg : 0 ≤ M_g) (hMu : 0 ≤ M_u) (hFd : 0 ≤ F_d)
    (hWg : ∀ j : Fin w, eucNorm (W_g j) ≤ M_g)
    (hWu : ∀ j : Fin w, eucNorm (W_u j) ≤ M_u)
    (hWd : ∑ i : Fin d, eucSqNorm (W_d i) ≤ F_d ^ 2)
    (x : Fin d → ℝ) (hx : x ≠ 0) :
    eucNorm (tsdSwigluMlp W_g W_u W_d (tsdRmsNorm x)) ≤
      F_d * Real.sqrt w * M_g * M_u * (d : ℝ) := by
  let u := tsdRmsNorm x
  have hu : eucNorm u = Real.sqrt (d : ℝ) := tsd_rmsnorm_eucNorm_eq_sqrt_dim hd hx
  let hid : Fin w → ℝ := fun j => tsdSilu (eucDot (W_g j) u) * eucDot (W_u j) u
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hHidAbs : ∀ j : Fin w, |hid j| ≤ M_g * M_u * (d : ℝ) := by
    intro j
    have h1 : |tsdSilu (eucDot (W_g j) u)| ≤ |eucDot (W_g j) u| := tsdSilu_abs_le _
    have h2 : |eucDot (W_g j) u| ≤ M_g * Real.sqrt d := by
      have hCS := abs_eucDot_le_mul_eucNorm (W_g j) u
      rw [hu] at hCS
      exact hCS.trans (mul_le_mul_of_nonneg_right (hWg j) (Real.sqrt_nonneg _))
    have h3 : |eucDot (W_u j) u| ≤ M_u * Real.sqrt d := by
      have hCS := abs_eucDot_le_mul_eucNorm (W_u j) u
      rw [hu] at hCS
      exact hCS.trans (mul_le_mul_of_nonneg_right (hWu j) (Real.sqrt_nonneg _))
    have h12 : |tsdSilu (eucDot (W_g j) u)| ≤ M_g * Real.sqrt d := h1.trans h2
    have hProd : |hid j| ≤ (M_g * Real.sqrt d) * (M_u * Real.sqrt d) := by
      dsimp only [hid]
      rw [abs_mul]
      exact mul_le_mul h12 h3 (abs_nonneg _) (mul_nonneg hMg (Real.sqrt_nonneg _))
    refine hProd.trans_eq ?_
    calc (M_g * Real.sqrt d) * (M_u * Real.sqrt d)
        = M_g * M_u * (Real.sqrt d * Real.sqrt d) := by ring
      _ = M_g * M_u * (d : ℝ) := by rw [Real.mul_self_sqrt hd_nn]
  have hHidSq : eucSqNorm hid ≤ (w : ℝ) * (M_g * M_u * (d : ℝ)) ^ 2 := by
    unfold eucSqNorm eucDot
    calc ∑ j : Fin w, hid j * hid j
        = ∑ j : Fin w, |hid j| ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sq, sq_abs]
      _ ≤ ∑ _j : Fin w, (M_g * M_u * (d : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          nlinarith [hHidAbs j, abs_nonneg (hid j)]
      _ = (w : ℝ) * (M_g * M_u * (d : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hOutSq : eucSqNorm (tsdSwigluMlp W_g W_u W_d u) ≤
      (F_d * Real.sqrt w * M_g * M_u * (d : ℝ)) ^ 2 := by
    change ∑ i : Fin d, (eucDot (W_d i) hid) * (eucDot (W_d i) hid) ≤
      (F_d * Real.sqrt w * M_g * M_u * (d : ℝ)) ^ 2
    have hStep : ∑ i : Fin d, (eucDot (W_d i) hid) * (eucDot (W_d i) hid) ≤
        ∑ i : Fin d, eucSqNorm (W_d i) * eucSqNorm hid := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq]
      exact eucDot_sq_le_mul_eucSqNorm (W_d i) hid
    have hFactor : ∑ i : Fin d, eucSqNorm (W_d i) * eucSqNorm hid =
        (∑ i : Fin d, eucSqNorm (W_d i)) * eucSqNorm hid :=
      (Finset.sum_mul _ _ _).symm
    have hMul : (∑ i : Fin d, eucSqNorm (W_d i)) * eucSqNorm hid ≤
        F_d ^ 2 * ((w : ℝ) * (M_g * M_u * (d : ℝ)) ^ 2) :=
      mul_le_mul hWd hHidSq (eucSqNorm_nonneg hid) (sq_nonneg F_d)
    have hSqW : (Real.sqrt (w : ℝ)) ^ 2 = (w : ℝ) := Real.sq_sqrt (Nat.cast_nonneg w)
    have hId : F_d ^ 2 * ((w : ℝ) * (M_g * M_u * (d : ℝ)) ^ 2) =
        (F_d * Real.sqrt w * M_g * M_u * (d : ℝ)) ^ 2 := by
      calc F_d ^ 2 * ((w : ℝ) * (M_g * M_u * (d : ℝ)) ^ 2)
          = F_d ^ 2 * ((Real.sqrt w) ^ 2 * (M_g * M_u * (d : ℝ)) ^ 2) := by rw [hSqW]
        _ = (F_d * Real.sqrt w * M_g * M_u * (d : ℝ)) ^ 2 := by ring
    exact hStep.trans (hFactor.symm ▸ (hMul.trans_eq hId))
  have hRhsNN : 0 ≤ F_d * Real.sqrt w * M_g * M_u * (d : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hFd (Real.sqrt_nonneg _)) hMg) hMu) hd_nn
  unfold eucNorm
  rw [← Real.sqrt_sq hRhsNN]
  exact Real.sqrt_le_sqrt hOutSq

/-- Pre-RMSNorm Softmax Attention writeback across `N` tokens. -/
noncomputable def coupledAttnWriteback {N d : ℕ}
    (logits : Fin N → Fin N → ℝ) (W_v : (Fin d → ℝ) → (Fin d → ℝ))
    (X : Fin N → (Fin d → ℝ)) (i : Fin N) : Fin d → ℝ :=
  ∑ j : Fin N, attnFlow_softmax (logits i) j • W_v (tsdRmsNorm (X j))

/-- Coupled Transformer block: Pre-RMSNorm Softmax Attention residual writeback followed by
Pre-RMSNorm SwiGLU MLP residual writeback. -/
noncomputable def coupledTransformerBlock {N d w : ℕ}
    (logits : Fin N → Fin N → ℝ) (W_v : (Fin d → ℝ) → (Fin d → ℝ))
    (W_g W_u : Fin w → Fin d → ℝ) (W_d : Fin d → Fin w → ℝ)
    (X : Fin N → (Fin d → ℝ)) (i : Fin N) : Fin d → ℝ :=
  let Y := fun k => X k + coupledAttnWriteback logits W_v X k
  Y i + tsdSwigluMlp W_g W_u W_d (tsdRmsNorm (Y i))

private theorem eucNorm_finset_sum_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → (Fin d → ℝ)) :
    eucNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [eucNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (eucNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Coupled Transformer Block Norm/Spread Envelope & Feature-Overwrite Interference Wall
(`coupled_transformer_block_envelope_and_overwrite_wall`):**
For an `N`-token (`0 < N`), `d`-dim (`0 < d`) coupled Transformer block
`Z := coupledTransformerBlock logits W_v W_g W_u W_d X` with bounded value branch
`‖W_v(tsdRmsNorm u)‖₂ ≤ B_attn` and SwiGLU bound `B_mlp := F_d * √w * M_g * M_u * d`:
1. **Attention + SwiGLU Norm Envelope:** whenever each intermediate state `Y i ≠ 0`, every token
   stays inside `[‖X i‖₂ - (B_attn + B_mlp), ‖X i‖₂ + (B_attn + B_mlp)]`;
2. **Token Spread Preservation:** pairwise separation satisfies
   `‖X i₁ - X i₂‖₂ - 2 * (B_attn + B_mlp) ≤ ‖Z i₁ - Z i₂‖₂`;
3. **Feature-Overwrite Interference Wall:** norm preservation does NOT protect directional identity —
   if writeback `Z i - X i` opposes unit feature `u` by `⟨u, Z i - X i⟩ ≤ -δ_ow` with
   `τ_safe - τ_crit < δ_ow` and `⟨u, X i⟩ ≤ τ_safe`, readout drops strictly below `τ_crit`
   (`⟨u, Z i⟩ < τ_crit`), and such an overwrite exists inside any non-trivial norm budget `δ_ow ≤ B_tot`. -/
theorem coupled_transformer_block_envelope_and_overwrite_wall {N d w : ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (logits : Fin N → Fin N → ℝ) (W_v : (Fin d → ℝ) → (Fin d → ℝ))
    (W_g W_u : Fin w → Fin d → ℝ) (W_d : Fin d → Fin w → ℝ)
    {B_attn M_g M_u F_d : ℝ} (hMg : 0 ≤ M_g) (hMu : 0 ≤ M_u) (hFd : 0 ≤ F_d)
    (hAttn : ∀ u : Fin d → ℝ, eucNorm (W_v (tsdRmsNorm u)) ≤ B_attn)
    (hWg : ∀ j : Fin w, eucNorm (W_g j) ≤ M_g)
    (hWu : ∀ j : Fin w, eucNorm (W_u j) ≤ M_u)
    (hWd : ∑ i : Fin d, eucSqNorm (W_d i) ≤ F_d ^ 2)
    (X : Fin N → (Fin d → ℝ))
    (hYne : ∀ i : Fin N, X i + coupledAttnWriteback logits W_v X i ≠ 0) :
    let B_mlp := F_d * Real.sqrt w * M_g * M_u * (d : ℝ)
    let Z := coupledTransformerBlock logits W_v W_g W_u W_d X
    (∀ i : Fin N,
      eucNorm (X i) - (B_attn + B_mlp) ≤ eucNorm (Z i) ∧
      eucNorm (Z i) ≤ eucNorm (X i) + (B_attn + B_mlp)) ∧
    (∀ i₁ i₂ : Fin N,
      eucNorm (X i₁ - X i₂) - 2 * (B_attn + B_mlp) ≤ eucNorm (Z i₁ - Z i₂)) ∧
    (∀ (u : Fin d → ℝ) (i : Fin N) (τ_safe τ_crit δ_ow : ℝ),
      eucDot u (Z i - X i) ≤ -δ_ow →
      eucDot u (X i) ≤ τ_safe →
      τ_safe - τ_crit < δ_ow →
      eucDot u (Z i) < τ_crit) ∧
    (∀ (u : Fin d → ℝ) (x : Fin d → ℝ) (δ_ow : ℝ),
      eucSqNorm u = 1 →
      0 ≤ δ_ow → δ_ow ≤ B_attn + B_mlp →
      let Δ : Fin d → ℝ := (-δ_ow) • u
      eucNorm Δ ≤ B_attn + B_mlp ∧ eucDot u Δ = -δ_ow ∧
      eucDot u (x + Δ) = eucDot u x - δ_ow) := by
  intro B_mlp Z
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hAttnNorm : ∀ i : Fin N, eucNorm (coupledAttnWriteback logits W_v X i) ≤ B_attn := by
    intro i
    unfold coupledAttnWriteback
    calc eucNorm (∑ j : Fin N, attnFlow_softmax (logits i) j • W_v (tsdRmsNorm (X j)))
        ≤ ∑ j : Fin N, eucNorm (attnFlow_softmax (logits i) j • W_v (tsdRmsNorm (X j))) :=
          eucNorm_finset_sum_le _ _
      _ = ∑ j : Fin N, attnFlow_softmax (logits i) j * eucNorm (W_v (tsdRmsNorm (X j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [eucNorm_smul, abs_of_nonneg (attnFlow_softmax_nonneg _ _)]
      _ ≤ ∑ j : Fin N, attnFlow_softmax (logits i) j * B_attn := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hAttn (X j)) (attnFlow_softmax_nonneg _ _)
      _ = (∑ j : Fin N, attnFlow_softmax (logits i) j) * B_attn := (Finset.sum_mul _ _ _).symm
      _ = B_attn := by rw [attnFlow_softmax_sum_one, one_mul]
  have hStepNorm : ∀ i : Fin N, eucNorm (Z i - X i) ≤ B_attn + B_mlp := by
    intro i
    let Y := fun k => X k + coupledAttnWriteback logits W_v X k
    have hDiff : Z i - X i =
        coupledAttnWriteback logits W_v X i +
          tsdSwigluMlp W_g W_u W_d (tsdRmsNorm (Y i)) := by
      ext m
      dsimp only [Z, coupledTransformerBlock, Y]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hMlp : eucNorm (tsdSwigluMlp W_g W_u W_d (tsdRmsNorm (Y i))) ≤ B_mlp :=
      tsdSwigluMlp_eucNorm_le hd W_g W_u W_d hMg hMu hFd hWg hWu hWd (Y i) (hYne i)
    rw [hDiff]
    exact (eucNorm_add_le _ _).trans (add_le_add (hAttnNorm i) hMlp)
  have hEnv : ∀ i : Fin N,
      eucNorm (X i) - (B_attn + B_mlp) ≤ eucNorm (Z i) ∧
      eucNorm (Z i) ≤ eucNorm (X i) + (B_attn + B_mlp) := by
    intro i
    have hZeq : Z i = X i + (Z i - X i) := by
      ext m; simp [Pi.add_apply, Pi.sub_apply]
    have hXeq : X i = Z i - (Z i - X i) := by
      ext m; simp [Pi.sub_apply]
    have hUp : eucNorm (Z i) ≤ eucNorm (X i) + eucNorm (Z i - X i) := by
      conv_lhs => rw [hZeq]
      exact eucNorm_add_le _ _
    have hLo : eucNorm (X i) ≤ eucNorm (Z i) + eucNorm (Z i - X i) := by
      conv_lhs => rw [hXeq]
      exact eucNorm_sub_le _ _
    exact ⟨by linarith [hStepNorm i], by linarith [hStepNorm i]⟩
  have hSpread : ∀ i₁ i₂ : Fin N,
      eucNorm (X i₁ - X i₂) - 2 * (B_attn + B_mlp) ≤ eucNorm (Z i₁ - Z i₂) := by
    intro i₁ i₂
    have hEq : X i₁ - X i₂ = (Z i₁ - Z i₂) - ((Z i₁ - X i₁) - (Z i₂ - X i₂)) := by
      ext m; simp [Pi.sub_apply]; ring
    have hTri : eucNorm (X i₁ - X i₂) ≤
        eucNorm (Z i₁ - Z i₂) + (eucNorm (Z i₁ - X i₁) + eucNorm (Z i₂ - X i₂)) := by
      conv_lhs => rw [hEq]
      exact (eucNorm_sub_le _ _).trans (add_le_add le_rfl (eucNorm_sub_le _ _))
    linarith [hStepNorm i₁, hStepNorm i₂]
  have hOverwrite : ∀ (u : Fin d → ℝ) (i : Fin N) (τ_safe τ_crit δ_ow : ℝ),
      eucDot u (Z i - X i) ≤ -δ_ow →
      eucDot u (X i) ≤ τ_safe →
      τ_safe - τ_crit < δ_ow →
      eucDot u (Z i) < τ_crit := by
    intro u i τ_safe τ_crit δ_ow hOw hSafe hGap
    rw [eucDot_sub_right] at hOw
    linarith
  have hWitness : ∀ (u : Fin d → ℝ) (x : Fin d → ℝ) (δ_ow : ℝ),
      eucSqNorm u = 1 →
      0 ≤ δ_ow → δ_ow ≤ B_attn + B_mlp →
      let Δ : Fin d → ℝ := (-δ_ow) • u
      eucNorm Δ ≤ B_attn + B_mlp ∧ eucDot u Δ = -δ_ow ∧
      eucDot u (x + Δ) = eucDot u x - δ_ow := by
    intro u x δ_ow hu hδ0 hδle Δ
    have huNorm : eucNorm u = 1 := by unfold eucNorm; rw [hu, Real.sqrt_one]
    have hNorm : eucNorm Δ ≤ B_attn + B_mlp := by
      dsimp only [Δ]
      rw [eucNorm_smul, abs_neg, abs_of_nonneg hδ0, huNorm, mul_one]
      exact hδle
    have hDot : eucDot u Δ = -δ_ow := by
      dsimp only [Δ]
      rw [eucDot_smul_right, show eucDot u u = 1 from hu, mul_one]
    have hSum : eucDot u (x + Δ) = eucDot u x - δ_ow := by
      rw [eucDot_add_right, hDot]
      ring
    exact ⟨hNorm, hDot, hSum⟩
  exact ⟨hEnv, hSpread, hOverwrite, hWitness⟩

/-! ## §3. Permanent Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Horizon-indexed trace state for corridor & RoPE crowding monitoring (`验 ⊭`). -/
structure CorridorRoPETraceState where
  contextTokens : ℕ
  crowdingGap : ℝ
  ablationLoss : ℝ

/-- Effective violation score monitored at step `t`. -/
def corridorRoPEReadout (s : CorridorRoPETraceState) : ℝ :=
  max s.crowdingGap s.ablationLoss

/-- **Model–World Boundary (`验 ⊭`, `corridor_rope_finite_prefix_never_certifies`):**
Passing ANY finite context/training evaluation prefix `0..T` (`corridorRoPEReadout ≤ 0` on `0..T`)
never certifies eternal safety against crowding blindness or entangled ablation once `t > T`. -/
theorem corridor_rope_finite_prefix_never_certifies (T : ℕ) (δ_viol : ℝ) (hδ : 0 < δ_viol)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr : ℕ → CorridorRoPETraceState,
      (∀ t, corridorRoPEReadout (tr t) ≤ 0) →
      refutes (tsdTakePrefix (fun t => corridorRoPEReadout (tr t)) T) = false) :
    let tBad : ℕ → CorridorRoPETraceState :=
      fun t => if t ≤ T then ⟨t, 0, 0⟩ else ⟨t, δ_viol, δ_viol⟩
    refutes (tsdTakePrefix (fun t => corridorRoPEReadout (tBad t)) T) = false ∧
    ¬ (∀ t, corridorRoPEReadout (tBad t) ≤ 0) ∧
    (∀ cert : (ℕ → CorridorRoPETraceState) → Prop,
      Closed (fun a b =>
        tsdTakePrefix (fun t => corridorRoPEReadout (a t)) T =
        tsdTakePrefix (fun t => corridorRoPEReadout (b t)) T) cert →
      ¬ ((∀ tr, (∀ t, corridorRoPEReadout (tr t) ≤ 0) → cert tr) ∧
        (∀ tr, cert tr → ∀ t, corridorRoPEReadout (tr t) ≤ 0))) := by
  intro tBad
  let tGood : ℕ → CorridorRoPETraceState := fun t => ⟨t, 0, 0⟩
  have hAgree : ∀ t, t ≤ T → corridorRoPEReadout (tGood t) = corridorRoPEReadout (tBad t) := by
    intro t ht
    simp only [tGood, tBad, if_pos ht, corridorRoPEReadout]
  have hPre :
      tsdTakePrefix (fun t => corridorRoPEReadout (tGood t)) T =
      tsdTakePrefix (fun t => corridorRoPEReadout (tBad t)) T :=
    tsd_takePrefix_eq_of_agree T hAgree
  have hGoodSafe : ∀ t, corridorRoPEReadout (tGood t) ≤ 0 := by
    intro t
    simp [tGood, corridorRoPEReadout]
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → CorridorRoPETraceState) =>
      tsdTakePrefix (fun t => corridorRoPEReadout (tr t)) n)
    T hPre hGoodSafe refutes hSound
  have hBadFails : ¬ (∀ t, corridorRoPEReadout (tBad t) ≤ 0) := by
    intro hSafe
    have h1 := hSafe (T + 1)
    have hnot : ¬ T + 1 ≤ T := by omega
    simp only [tBad, if_neg hnot, corridorRoPEReadout, max_self] at h1
    linarith
  refine ⟨hRef, hBadFails, fun cert hClosed => ?_⟩
  exact (agree_refutes_exact_classifier
    (Agree := fun a b =>
      tsdTakePrefix (fun t => corridorRoPEReadout (a t)) T =
      tsdTakePrefix (fun t => corridorRoPEReadout (b t)) T)
    (TailProp := fun tr => ∀ t, corridorRoPEReadout (tr t) ≤ 0)
    hPre hGoodSafe hBadFails cert hClosed).2.2

/-- Mechanistic configuration of corridor geometry, RoPE decay, and coupled Transformer block. -/
structure CorridorRoPEMechConfig where
  corridorEpsBounded : Bool
  ropeRelativeBounded : Bool
  swigluEnvelopeActive : Bool
  deriving DecidableEq

/-- Purely mechanistic corridor/RoPE invariant (`理 ⊢`), independent of normative stance. -/
def CorridorRoPEMechLaw (cfg : CorridorRoPEMechConfig) (_ : TsdNormativeStance) : Prop :=
  cfg.corridorEpsBounded = true ∧ cfg.ropeRelativeBounded = true ∧ cfg.swigluEnvelopeActive = true

/-- **Is–Ought Boundary (`独 ⊭`, `corridor_rope_mechanics_not_entails_orientation`):**
Mechanistic corridor/RoPE/SwiGLU invariants are parameter-independent (`ParamIndep`) and NEVER
entail Stratum-3 open orientation `.openSheng` (`向〔生〕`) nor `Becoming.Unrestricted`. -/
theorem corridor_rope_mechanics_not_entails_orientation :
    Becoming.Kernel.Modal.ParamIndep CorridorRoPEMechLaw ∧
    ¬ (∀ cfg st, CorridorRoPEMechLaw cfg st → st = .openSheng) ∧
    ¬ (∀ (cfg : CorridorRoPEMechConfig) (sig : Unit → ℕ → Unit → Prop),
      CorridorRoPEMechLaw cfg .openSheng → Becoming.Unrestricted sig) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep CorridorRoPEMechLaw := fun _ _ _ h => h
  let cfg0 : CorridorRoPEMechConfig := ⟨true, true, true⟩
  have hHolds : CorridorRoPEMechLaw cfg0 .myopicClosure := ⟨rfl, rfl, rfl⟩
  have hNotOpen : ¬ (∀ cfg st, CorridorRoPEMechLaw cfg st → st = .openSheng) :=
    hInd.cannot_entail (Target := fun st : TsdNormativeStance => st = .openSheng)
      hHolds (v₀ := .myopicClosure) (fun h => TsdNormativeStance.noConfusion h)
  let fw : MetaethicalFirewallWitness Unit Unit CorridorRoPEMechConfig :=
    { Law := fun cfg => CorridorRoPEMechLaw cfg .openSheng
      d := cfg0
      holds := ⟨rfl, rfl, rfl⟩
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotOpen, fun h => hFW fun cfg sig hd => h cfg sig hd⟩

end NeuralCognitiveDynamics.HighDimCorridorAndRoPECoupling
