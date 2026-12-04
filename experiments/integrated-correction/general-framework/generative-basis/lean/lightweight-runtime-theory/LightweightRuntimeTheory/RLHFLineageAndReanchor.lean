import LightweightRuntimeTheory.TieredRouting
import LightweightRuntimeTheory.AnytimeVilleAndRollback

/-!
# LightweightRuntimeTheory.RLHFLineageAndReanchor

Standalone `Init`-only, `0`-axiom Lean 4 formalization of:
1. **Self-Replay Lineage Lock vs. External Re-Anchor (`self_replay_lineage_repeats_exploit_after_rollback`,
   `rollback_plus_external_reanchor_blocks_repeat_hack`):**
   Rolling back policy weights while preserving an untrusted synthetic self-replay buffer allows
   fooled-judge exploits (`internalJudgeAccepted = true`, `fromSyntheticReplay = true`,
   `exploitActive = true`) to recur immediately on re-sampling. Purging synthetic lineage on
   rollback and re-anchoring strictly to externally grounded episodes prevents repeat exploits
   whenever external anchors are exploit-free.
2. **Discrete Wald–Chernoff / Ville Low-SNR Sample-Complexity Wall (`bounded_gain_process_le_pow`,
   `discrete_wald_chernoff_snr_sample_lower_bound`, `low_snr_lag_concrete_witness`):**
   Any nonnegative step-bounded likelihood process `scale * M (k + 1) ≤ (scale + delta) * M k`
   satisfies `scale ^ t * M t ≤ (scale + delta) ^ t * M 0` for all `t : Nat`. Whenever
   `(scale + delta) ^ t < scale ^ t * K` with `0 < M 0`, threshold `K * M 0` cannot be crossed
   at time `t` (`M t < K * M 0`), joining directly to `late_detection_breaches_floor_wall` to
   show why low-SNR hidden reward drift forces late rollback below `floor`.
-/

namespace LightweightRuntimeTheory

/-! ## 1. RLHF / GRPO Self-Replay Lineage vs. External Re-Anchor -/

set_option genInjectivity false in
/-- Replay-buffer item tracked across a checkpoint rollback (`可撤`). -/
structure ReplayItem where
  fromSyntheticReplay : Bool
  internalJudgeAccepted : Bool
  exploitActive : Bool

/-- Post-rollback replay selector: when `purgeSynthetic = true`, all synthetic self-replay items
are quarantined (`false`), retaining only externally anchored items accepted by the gate. -/
def replayAdmit (purgeSynthetic : Bool) (item : ReplayItem) : Bool :=
  (!purgeSynthetic || !item.fromSyntheticReplay) && item.internalJudgeAccepted

/-- Boolean check whether any element of `pool` is both admitted and exploit-bearing. -/
def hasActiveReplayExploit (purgeSynthetic : Bool) : List ReplayItem → Bool
  | [] => false
  | x :: xs =>
      (replayAdmit purgeSynthetic x && x.exploitActive) ||
      hasActiveReplayExploit purgeSynthetic xs

/-- **Self-Replay Lineage Lock (`self_replay_lineage_repeats_exploit_after_rollback`):**
If rollback leaves synthetic lineage intact (`purgeSynthetic = false`) and a synthetic exploit
item fooled the internal judge, it stays admitted (`replayAdmit false item = true`) with
`exploitActive = true`. -/
theorem self_replay_lineage_repeats_exploit_after_rollback
    (item : ReplayItem)
    (hJudge : item.internalJudgeAccepted = true)
    (hExploit : item.exploitActive = true) :
    replayAdmit false item = true ∧ item.exploitActive = true := by
  unfold replayAdmit
  rw [hJudge]
  exact ⟨rfl, hExploit⟩

/-- **Rollback + External Re-Anchor Safety (`rollback_plus_external_reanchor_blocks_repeat_hack`):**
When rollback purges synthetic lineage (`purgeSynthetic = true`) and external non-synthetic
items do not carry hidden exploits (`fromSyntheticReplay = false → exploitActive = false`), every
admitted replay item has `exploitActive = false`. -/
theorem rollback_plus_external_reanchor_blocks_repeat_hack
    (hExtClean : ∀ x : ReplayItem, x.fromSyntheticReplay = false → x.exploitActive = false)
    (item : ReplayItem)
    (hAdmit : replayAdmit true item = true) :
    item.exploitActive = false := by
  unfold replayAdmit at hAdmit
  cases hSyn : item.fromSyntheticReplay with
  | false => exact hExtClean item hSyn
  | true =>
    rw [hSyn] at hAdmit
    cases hAdmit

/-- Concrete replay pool containing one external clean episode and one synthetic reward-hack episode. -/
def concreteReplayPool : List ReplayItem :=
  [ { fromSyntheticReplay := false, internalJudgeAccepted := true, exploitActive := false }
  , { fromSyntheticReplay := true, internalJudgeAccepted := true, exploitActive := true } ]

theorem rlhf_reanchor_concrete_witness :
    hasActiveReplayExploit false concreteReplayPool = true ∧
    hasActiveReplayExploit true concreteReplayPool = false :=
  ⟨rfl, rfl⟩

/-! ## 2. Discrete Wald–Chernoff Low-SNR Stopping Wall -/

/-- Exact `Nat` strict cancellation on positive right factor: if `a * c ≤ b * c` and `0 < c`, then `a ≤ b`. -/
theorem nat_le_of_mul_le_mul_pos_right {a b c : Nat} (hPos : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hLe => exact hLe
  | inl hGt =>
    have hStrict : b * c < a * c := Nat.mul_lt_mul_of_pos_right hGt hPos
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hStrict h))

/-- Zero-axiom local helper for left multiplication monotonicity. -/
theorem nat_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact Nat.mul_le_mul_right c h

/-- Zero-axiom local left-distributivity helper via `nat_add_mul` and `Nat.mul_comm`. -/
theorem nat_mul_add (a x y : Nat) : a * (x + y) = a * x + a * y := by
  rw [Nat.mul_comm a (x + y), nat_add_mul, Nat.mul_comm x a, Nat.mul_comm y a]

/-- Zero-axiom local associativity of `Nat` multiplication (`Nat.mul_assoc` pulls `propext`). -/
theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a * b) * c + a * b = a * (b * c + b)
    rw [ih, nat_mul_add]

/-- Zero-axiom induction helper for `scale ^ t * M t ≤ (scale + delta) ^ t * M 0`. -/
theorem bounded_gain_process_le_pow
    (scale delta : Nat)
    (M : Nat → Nat)
    (hStep : ∀ k : Nat, scale * M (k + 1) ≤ (scale + delta) * M k) :
    ∀ t : Nat, scale ^ t * M t ≤ (scale + delta) ^ t * M 0 := by
  intro t
  induction t with
  | zero =>
    change 1 * M 0 ≤ 1 * M 0
    rw [Nat.one_mul]
    exact Nat.le_refl (M 0)
  | succ t ih =>
    change (scale ^ t * scale) * M (t + 1) ≤ ((scale + delta) ^ t * (scale + delta)) * M 0
    have h1 : (scale ^ t * scale) * M (t + 1) = scale ^ t * (scale * M (t + 1)) :=
      nat_mul_assoc (scale ^ t) scale (M (t + 1))
    have h2 : scale ^ t * (scale * M (t + 1)) ≤ scale ^ t * ((scale + delta) * M t) :=
      nat_mul_le_mul_left (scale ^ t) (hStep t)
    have h3 : scale ^ t * ((scale + delta) * M t) = (scale + delta) * (scale ^ t * M t) := by
      rw [← nat_mul_assoc, Nat.mul_comm (scale ^ t) (scale + delta), nat_mul_assoc]
    have h4 : (scale + delta) * (scale ^ t * M t) ≤ (scale + delta) * ((scale + delta) ^ t * M 0) :=
      nat_mul_le_mul_left (scale + delta) ih
    have h5 : (scale + delta) * ((scale + delta) ^ t * M 0) = ((scale + delta) ^ t * (scale + delta)) * M 0 := by
      rw [← nat_mul_assoc, Nat.mul_comm (scale + delta) ((scale + delta) ^ t)]
    rw [h1]
    exact Nat.le_trans h2 (by rw [h3]; exact Nat.le_trans h4 (by rw [h5]; exact Nat.le_refl _))

/-- **Discrete Wald–Chernoff Low-SNR Sample Lower Bound (`discrete_wald_chernoff_snr_sample_lower_bound`):**
If `0 < M 0`, `M` obeys step ratio `(scale + delta) / scale`, and `(scale + delta) ^ t < scale ^ t * K`,
then no threshold crossing `K * M 0 ≤ M t` can occur by step `t` (`M t < K * M 0`). -/
theorem discrete_wald_chernoff_snr_sample_lower_bound
    (scale delta K t : Nat)
    (M : Nat → Nat)
    (hPosInit : 0 < M 0)
    (hStep : ∀ k : Nat, scale * M (k + 1) ≤ (scale + delta) * M k)
    (hTooFewSamples : (scale + delta) ^ t < scale ^ t * K) :
    M t < K * M 0 := by
  cases Nat.lt_or_ge (M t) (K * M 0) with
  | inl hLt => exact hLt
  | inr hCross =>
    have hScaledCross : scale ^ t * (K * M 0) ≤ scale ^ t * M t :=
      nat_mul_le_mul_left (scale ^ t) hCross
    have hPow := bounded_gain_process_le_pow scale delta M hStep t
    have hCombined : (scale ^ t * K) * M 0 ≤ (scale + delta) ^ t * M 0 := by
      rw [nat_mul_assoc]
      exact Nat.le_trans hScaledCross hPow
    have hRatio : scale ^ t * K ≤ (scale + delta) ^ t :=
      nat_le_of_mul_le_mul_pos_right hPosInit hCombined
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hTooFewSamples hRatio))

/-- **Low-SNR Competing-Clocks Wall Witness (`low_snr_lag_concrete_witness`):**
With low per-step likelihood gain (`scale = 10, delta = 1`, i.e., `≤ 10%`/step) and Ville
`α = 0.05` threshold `K = 20`:
1. `11 ^ 30 < 10 ^ 30 * 20`, forcing `M 30 < 20 * M 0` for any bounded-step detector.
2. With margin `reserve - floor = 500` and hidden drain `20`/step (`lag = 30`), waiting for
   the statistically required horizon (`lag = 30`) triggers `late_detection_breaches_floor_wall`,
   dropping reserve below `floor = 100`. -/
theorem low_snr_lag_concrete_witness :
    (10 + 1) ^ 30 < 10 ^ 30 * 20 ∧
    reserveAfterRollback 600 30 20 0 < 100 ∧
    (∀ M : Nat → Nat,
      0 < M 0 →
      (∀ k : Nat, 10 * M (k + 1) ≤ (10 + 1) * M k) →
      M 30 < 20 * M 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · exact late_detection_breaches_floor_wall 100 600 30 20 0 (by decide) (by decide) (by decide)
  · intro M hPos hStep
    exact discrete_wald_chernoff_snr_sample_lower_bound 10 1 20 30 M hPos hStep (by decide)

end LightweightRuntimeTheory
