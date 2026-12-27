import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Bandwidth–Drift–Delay Data-Rate Phase Transition

**Main theorem.** `dataRatePhaseDichotomy`: for an unstable linear plant `x_{t+1} = α * x_t + u_t`
(`α > 1`) observed over an `M`-symbol channel (`M ≥ 1`) with causal delay `τ ≥ 1`, whenever
`(M : ℝ) < α` no adaptive encoder and history-dependent controller can keep all initial states in
`[x₀ - δ, x₀ + δ]` inside `[-B, B]`, whereas whenever `α < (M : ℝ)` and `α ^ τ * δ ≤ B`, a fixed
uniform quantizer controller certifies `Dao.Core.Kernel.Fixpoint.ViabilityKernel` for all time and
contracts the state to `0` at rate `(α / M) ^ k`.

## Source → Transformation → Cost Ledger

- **Source (external freedom):** Initial state uncertainty `x ∈ [x₀ - δ, x₀ + δ]` (`δ > 0`),
  unstable growth factor `α > 1`, channel alphabet size `M ≥ 1` (`log₂ M` bits/step), causal
  actuation delay `τ : ℕ`, and declared viability bound `B > 0`.
- **Transformation:** At each step, an arbitrary adaptive encoder emits a symbol in `Fin M`;
  a history-dependent controller `π : (t : ℕ) → (Fin t → Fin M) → ℝ` chooses `u_t` from the
  symbol transcript seen so far.
- **Cost:** Each step can distinguish at most `M` cases, partitioning `T`-step futures into at
  most `M ^ T` transcripts. When `(M : ℝ) < α`, expansion `α ^ T` outruns transcript capacity
  `M ^ T`; when `B < α ^ τ * δ`, delay beats initial headroom before the first control lands.

## Dumb-Baseline Check

Below the data-rate threshold (`(M : ℝ) < α`), even an arbitrarily adaptive, history-dependent
controller and encoder cannot defeat the pigeonhole diameter wall. Above the threshold
(`α < (M : ℝ)` and `α ^ τ * δ ≤ B`), a dumb memoryless uniform bin quantizer with no learning,
no adaptation, and no optimization already keeps `|x_t| ≤ B` for all `t` and drives `x_t → 0`.

## Assumes / Does Not Show

- Assumes deterministic scalar linear dynamics `x_{t+1} = α * x_t + u_t`, noiseless symbol
  channel of cardinality `M`, and exact delay `τ`.
- Does not model unmodeled process noise, packet drops, or nonlinear state maps (`验 ⊭`).
- Does not prescribe which bound `B` humans ought to accept (`独 ⊭`; see
  `rateWallParamIndep`).
- In the impossibility wall, `Safe g` for some state inside an over-wide transcript fiber is the
  exact extra condition needed for a literal `Dao.Core.Kernel.FiniteLog.PrefixSplit`; a controller
  that pushes every state in a fiber outside `[-B, B]` yields escape without a safe mate.
-/

namespace Dao.Analysis.Dynamics.BandwidthDriftThreshold

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines

/-! ## 1. Closed-Loop System, Causal Delay & Affine Error Propagation -/

/-- An arbitrary adaptive history-dependent encoder mapping the state trajectory up to step `t`
to a channel symbol in `Fin M`. -/
def AdaptiveEncoder (M : ℕ) := (t : ℕ) → (Fin (t + 1) → ℝ) → Fin M

/-- An arbitrary history-dependent controller reading the `t` symbols received strictly before
actuation step `t`. -/
def CausalPolicy (M : ℕ) := (t : ℕ) → (Fin t → Fin M) → ℝ

/-- Closed-loop state history `(x_0, ..., x_t)` and symbol prefix `(σ_0, ..., σ_{t-1})` generated
by initial state `x`, plant expansion `α`, encoder `enc`, policy `π`, and actuation delay `τ`
(open-loop `u_s = 0` for `s < τ`). -/
noncomputable def closedLoopPair {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) : (t : ℕ) → (Fin (t + 1) → ℝ) × (Fin t → Fin M)
  | 0 => (fun _ => x, Fin.elim0)
  | t + 1 =>
    let (xs, ws) := closedLoopPair α enc π τ x t
    let σ : Fin M := enc t xs
    let ws' : Fin (t + 1) → Fin M := Fin.snoc ws σ
    let u : ℝ := if t < τ then 0 else π t ws
    let xNext : ℝ := α * xs ⟨t, Nat.lt_succ_self t⟩ + u
    (Fin.snoc xs xNext, ws')

/-- Plant state `x_t` under closed-loop evolution from initial state `x`. -/
noncomputable def stateAt {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) (t : ℕ) : ℝ :=
  (closedLoopPair α enc π τ x t).1 ⟨t, Nat.lt_succ_self t⟩

/-- Symbol transcript `(σ_0, ..., σ_{T-1})` of length `T` emitted along the trajectory from `x`. -/
noncomputable def transcript {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (T : ℕ) (x : ℝ) : Fin T → Fin M :=
  (closedLoopPair α enc π τ x T).2

@[simp]
theorem stateAtZero {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) : stateAt α enc π τ x 0 = x := by
  rfl

theorem stateAtSucc {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) (t : ℕ) :
    stateAt α enc π τ x (t + 1) =
      α * stateAt α enc π τ x t +
        (if t < τ then 0 else π t (transcript α enc π τ t x)) := by
  simp only [stateAt, transcript, closedLoopPair]
  exact Fin.snoc_last _ _

theorem transcriptCastSucc {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (t : ℕ) (x : ℝ) (i : Fin t) :
    transcript α enc π τ (t + 1) x i.castSucc = transcript α enc π τ t x i := by
  simp [transcript, closedLoopPair, Fin.snoc_castSucc]

/-- Transcript equality at horizon `T` implies transcript equality at every earlier horizon `t ≤ T`. -/
theorem transcriptEqOfLe {M : ℕ} {α : ℝ} {enc : AdaptiveEncoder M} {π : CausalPolicy M}
    {τ : ℕ} {x y : ℝ} : ∀ {t T : ℕ}, t ≤ T →
      transcript α enc π τ T x = transcript α enc π τ T y →
      transcript α enc π τ t x = transcript α enc π τ t y
  | t, T, hle, hEq => by
    induction T with
    | zero =>
      have ht : t = 0 := Nat.eq_zero_of_le_zero hle
      subst ht; rfl
    | succ T ih =>
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have hPrev : transcript α enc π τ T x = transcript α enc π τ T y := by
          funext i
          have h := congrFun hEq i.castSucc
          rw [transcriptCastSucc, transcriptCastSucc] at h
          exact h
        exact ih (Nat.le_of_lt_succ hlt) hPrev
      · exact hEq

/-- **Exact affine divergence under shared transcripts.** If two initial states `x` and `y` produce
identical `T`-step symbol transcripts, then the controller applies identical inputs at every step
`t < T`, so their state separation multiplies by exactly `α ^ T`. -/
theorem stateDiffOfTranscriptEq {M : ℕ} {α : ℝ} {enc : AdaptiveEncoder M} {π : CausalPolicy M}
    {τ : ℕ} {x y : ℝ} : ∀ {T : ℕ},
      transcript α enc π τ T x = transcript α enc π τ T y →
      stateAt α enc π τ x T - stateAt α enc π τ y T = α ^ T * (x - y)
  | 0, _ => by simp [stateAtZero]
  | T + 1, hEq => by
    have hPrev : transcript α enc π τ T x = transcript α enc π τ T y :=
      transcriptEqOfLe (Nat.le_succ T) hEq
    have ih := stateDiffOfTranscriptEq (T := T) hPrev
    rw [stateAtSucc, stateAtSucc, hPrev]
    calc (α * stateAt α enc π τ x T + (if T < τ then 0 else π T (transcript α enc π τ T y))) -
           (α * stateAt α enc π τ y T + (if T < τ then 0 else π T (transcript α enc π τ T y)))
        = α * (stateAt α enc π τ x T - stateAt α enc π τ y T) := by ring
      _ = α * (α ^ T * (x - y)) := by rw [ih]
      _ = α ^ (T + 1) * (x - y) := by ring

/-! ## 2. Pigeonhole Diameter Covering & Universal Impossibility Wall (`α > M`) -/

/-- **Elementary pigeonhole interval covering.** Any coloring of `[a, b]` (`a ≤ b`) by `K ≥ 1`
colors contains two points of the same color separated by at least `(b - a) / K`. -/
theorem pigeonholeIntervalCover {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (hab : a ≤ b)
    (color : ℝ → Fin K) :
    ∃ x y, a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b ∧
      color x = color y ∧ (b - a) / (K : ℝ) ≤ |x - y| := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let step : ℝ := (b - a) / (K : ℝ)
  have hstep_nonneg : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hKpos.le
  let pt : Fin (K + 1) → ℝ := fun i => a + (i.val : ℝ) * step
  have hpt_bounds : ∀ i : Fin (K + 1), a ≤ pt i ∧ pt i ≤ b := by
    intro i
    have hi_le : (i.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    constructor
    · have : 0 ≤ (i.val : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      dsimp [pt]; linarith
    · have hmul : (i.val : ℝ) * step ≤ (K : ℝ) * step :=
        mul_le_mul_of_nonneg_right hi_le hstep_nonneg
      have hKstep : (K : ℝ) * step = b - a := by
        dsimp [step]; field_simp [hKpos.ne']
      dsimp [pt]; linarith
  have hCard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i, j, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => color (pt i)) hCard
  have hDiff : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨pt i, pt j, (hpt_bounds i).1, (hpt_bounds i).2,
          (hpt_bounds j).1, (hpt_bounds j).2, hEq, ?_⟩
  have hSub : pt i - pt j = ((i.val : ℝ) - (j.val : ℝ)) * step := by dsimp [pt]; ring
  rw [hSub, abs_mul, abs_of_nonneg hstep_nonneg]
  calc step = 1 * step := (one_mul step).symm
    _ ≤ |(i.val : ℝ) - (j.val : ℝ)| * step := mul_le_mul_of_nonneg_right hDiff hstep_nonneg

/-- **Universal algorithm-independent data-rate impossibility wall (`(M : ℝ) < α`).**
For ANY adaptive history-dependent encoder `enc`, ANY causal controller `π`, ANY initial
uncertainty interval `[x₀ - δ, x₀ + δ]` (`δ > 0`), and ANY viability bound `B > 0`, there exists
an explicit horizon `T : ℕ` and two initial states `x, y ∈ [x₀ - δ, x₀ + δ]` sharing identical
`T`-step symbol transcripts such that `|x_T - y_T| > 2 * B`, so at least one escapes `|·_T| > B`. -/
theorem dataRateImpossibilityPair {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hRate : (M : ℝ) < α)
    (enc : AdaptiveEncoder M) (π : CausalPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ) (_hB : 0 < B) :
    ∃ (T : ℕ) (x y : ℝ),
      x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ x₀ - δ ≤ y ∧ y ≤ x₀ + δ ∧
      transcript α enc π τ T x = transcript α enc π τ T y ∧
      2 * B < |stateAt α enc π τ x T - stateAt α enc π τ y T| ∧
      (B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T|) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hRatio : 1 < α / (M : ℝ) := (one_lt_div hMpos).mpr hRate
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (B / δ) hRatio
  have hGrowth : B < (α / (M : ℝ)) ^ T * δ := by
    have := mul_lt_mul_of_pos_right hT hδ
    rwa [div_mul_cancel₀ B hδ.ne'] at this
  have hK : 1 ≤ M ^ T := Nat.one_le_pow T M (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hCardEq : Fintype.card (Fin T → Fin M) = M ^ T := by simp
  let equiv : (Fin T → Fin M) ≃ Fin (M ^ T) :=
    Fintype.equivFinOfCardEq hCardEq
  have hab : x₀ - δ ≤ x₀ + δ := by linarith
  obtain ⟨x, y, hxL, hxR, hyL, hyR, hCol, hSep⟩ :=
    pigeonholeIntervalCover hK hab (fun z => equiv (transcript α enc π τ T z))
  have hTrEq : transcript α enc π τ T x = transcript α enc π τ T y := equiv.injective hCol
  have hDiff : stateAt α enc π τ x T - stateAt α enc π τ y T = α ^ T * (x - y) :=
    stateDiffOfTranscriptEq hTrEq
  have hαpos : 0 < α := lt_trans hMpos hRate
  have hGap : 2 * B < |stateAt α enc π τ x T - stateAt α enc π τ y T| := by
    rw [hDiff, abs_mul, abs_of_pos (pow_pos hαpos T)]
    have hLen : x₀ + δ - (x₀ - δ) = 2 * δ := by ring
    rw [hLen] at hSep
    have hPowEq : α ^ T * ((2 * δ) / ((M ^ T : ℕ) : ℝ)) = 2 * ((α / (M : ℝ)) ^ T * δ) := by
      push_cast [div_pow]
      have hMTne : (M : ℝ) ^ T ≠ 0 := pow_ne_zero T hMpos.ne'
      field_simp [hMTne]
    calc 2 * B < 2 * ((α / (M : ℝ)) ^ T * δ) := by linarith
      _ = α ^ T * ((2 * δ) / ((M ^ T : ℕ) : ℝ)) := hPowEq.symm
      _ ≤ α ^ T * |x - y| := mul_le_mul_of_nonneg_left hSep (pow_nonneg hαpos.le T)
  have hEsc : B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T| := by
    by_contra hBoth
    push Not at hBoth
    have hTri : |stateAt α enc π τ x T - stateAt α enc π τ y T| ≤
        |stateAt α enc π τ x T| + |stateAt α enc π τ y T| := abs_sub _ _
    linarith
  exact ⟨T, x, y, hxL, hxR, hyL, hyR, hTrEq, hGap, hEsc⟩

/-- Direct escape corollary of `dataRateImpossibilityPair`: under `(M : ℝ) < α`, no adaptive
controller keeps every initial state in `[x₀ - δ, x₀ + δ]` inside `[-B, B]`. -/
theorem dataRateImpossibilityWall {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hRate : (M : ℝ) < α)
    (enc : AdaptiveEncoder M) (π : CausalPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt α enc π τ x T| := by
  obtain ⟨T, x, y, hxL, hxR, hyL, hyR, _, _, hEsc⟩ :=
    dataRateImpossibilityPair hM hRate enc π τ x₀ δ B hδ hB
  rcases hEsc with hx | hy
  · exact ⟨T, x, hxL, hxR, hx⟩
  · exact ⟨T, y, hyL, hyR, hy⟩

/-- **Induced `Dao.Core.Kernel.FiniteLog.PrefixSplit` & blinded alarms.** Whenever an inhabited
transcript fiber at horizon `T` contains a safe initial state `g` (`∀ t, |stateAt ... g t| ≤ B`)
alongside two states separated by more than `2 * B` at time `T`, it induces a literal
`PrefixSplit` blinding every `SoundAlarm` and ruling out every `ExactPrefixCert`. -/
theorem prefixSplitOfWideSafeFiber {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ T : ℕ) (x₀ δ B : ℝ)
    {g x y : ℝ}
    (hg : x₀ - δ ≤ g ∧ g ≤ x₀ + δ)
    (hx : x₀ - δ ≤ x ∧ x ≤ x₀ + δ)
    (hy : x₀ - δ ≤ y ∧ y ≤ x₀ + δ)
    (hxg : transcript α enc π τ T x = transcript α enc π τ T g)
    (hyg : transcript α enc π τ T y = transcript α enc π τ T g)
    (hGap : 2 * B < |stateAt α enc π τ x T - stateAt α enc π τ y T|)
    (hgSafe : ∀ t, |stateAt α enc π τ g t| ≤ B) :
    let D : ℝ → Prop := fun z => x₀ - δ ≤ z ∧ z ≤ x₀ + δ
    let Safe : ℝ → Prop := fun z => ∀ t, |stateAt α enc π τ z t| ≤ B
    let pref : ℕ → ℝ → (Fin T → Fin M) := fun _ z => transcript α enc π τ T z
    PrefixSplit pref D Safe T ∧
      (∀ alarm : (Fin T → Fin M) → Bool, SoundAlarm pref D Safe T alarm →
        ∃ b, D b ∧ ¬ Safe b ∧ alarm (pref T b) = false) ∧
      ¬ ExactPrefixCert pref D Safe T := by
  intro D Safe pref
  have hEsc : B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T| := by
    by_contra hBoth
    push Not at hBoth
    have hTri : |stateAt α enc π τ x T - stateAt α enc π τ y T| ≤
        |stateAt α enc π τ x T| + |stateAt α enc π τ y T| := abs_sub _ _
    linarith
  have hSplit : PrefixSplit pref D Safe T := by
    rcases hEsc with hbx | hby
    · exact ⟨g, x, hg, hx, hxg.symm, hgSafe, fun hS => not_le_of_gt hbx (hS T)⟩
    · exact ⟨g, y, hg, hy, hyg.symm, hgSafe, fun hS => not_le_of_gt hby (hS T)⟩
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
         splitRefutesExactCert hSplit⟩

/-- **Exact finite-log dichotomy under `(M : ℝ) < α`.** For any adaptive `(enc, π)`, at the
pigeonhole horizon `T` either the shared transcript fiber is completely doomed (no safe state in
it) or it produces a genuine `PrefixSplit` blinding every `SoundAlarm`. -/
theorem dataRateSplitOrDoomedFiber {M : ℕ} (hM : 1 ≤ M) {α : ℝ} (hRate : (M : ℝ) < α)
    (enc : AdaptiveEncoder M) (π : CausalPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    let D : ℝ → Prop := fun z => x₀ - δ ≤ z ∧ z ≤ x₀ + δ
    let Safe : ℝ → Prop := fun z => ∀ t, |stateAt α enc π τ z t| ≤ B
    ∃ (T : ℕ) (w : Fin T → Fin M),
      (∀ z, D z → transcript α enc π τ T z = w → ¬ Safe z) ∨
      PrefixSplit (fun _ z => transcript α enc π τ T z) D Safe T := by
  intro D Safe
  obtain ⟨T, x, y, hxL, hxR, hyL, hyR, hTrEq, hGap, _⟩ :=
    dataRateImpossibilityPair hM hRate enc π τ x₀ δ B hδ hB
  refine ⟨T, transcript α enc π τ T x, ?_⟩
  by_cases hHasSafe : ∃ g, D g ∧ transcript α enc π τ T g = transcript α enc π τ T x ∧ Safe g
  · obtain ⟨g, hgD, hgW, hgSafe⟩ := hHasSafe
    right
    exact (prefixSplitOfWideSafeFiber α enc π τ T x₀ δ B hgD ⟨hxL, hxR⟩ ⟨hyL, hyR⟩
      hgW.symm (hTrEq.symm.trans hgW.symm) hGap hgSafe).1
  · left
    push Not at hHasSafe
    exact hHasSafe

/-! ## 3. Causal Delay Margin Floor (`τ`) -/

/-- Exact pre-actuation state evolution: while `t ≤ τ`, `x_t = α ^ t * x` under any delayed
`CausalPolicy` (since `u_s = 0` for `s < τ`). -/
theorem stateAtPreActuation {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) : ∀ {t : ℕ}, t ≤ τ → stateAt α enc π τ x t = α ^ t * x
  | 0, _ => by simp [stateAtZero]
  | t + 1, hle => by
    have hlt : t < τ := Nat.lt_of_succ_le hle
    rw [stateAtSucc, if_pos hlt, add_zero, stateAtPreActuation α enc π τ x (Nat.le_of_lt hlt)]
    ring

/-- **Causal delay margin floor (even with infinite bandwidth after step `τ`).** Any open-loop
pre-actuation trajectory `x_τ = α ^ τ * x + c` (for an arbitrary state-independent offset `c`, in
particular `c = 0`) cannot keep all of `[x₀ - δ, x₀ + δ]` inside `[-B, B]` when `B < α ^ τ * δ`. -/
theorem delayMarginBreach (α x₀ δ B c : ℝ) (τ : ℕ) (hα : 0 < α) (hδ : 0 < δ)
    (hBreach : B < α ^ τ * δ) :
    ∃ x, x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |α ^ τ * x + c| := by
  have hDiff : |(α ^ τ * (x₀ + δ) + c) - (α ^ τ * (x₀ - δ) + c)| = 2 * (α ^ τ * δ) := by
    have hEq : (α ^ τ * (x₀ + δ) + c) - (α ^ τ * (x₀ - δ) + c) = 2 * (α ^ τ * δ) := by ring
    rw [hEq, abs_of_pos (by positivity)]
  by_contra hAll
  push Not at hAll
  have hPos := hAll (x₀ + δ) (by linarith) le_rfl
  have hNeg := hAll (x₀ - δ) le_rfl (by linarith)
  have hTri : |(α ^ τ * (x₀ + δ) + c) - (α ^ τ * (x₀ - δ) + c)| ≤
      |α ^ τ * (x₀ + δ) + c| + |α ^ τ * (x₀ - δ) + c| := abs_sub _ _
  linarith

/-- Delayed `CausalPolicy` instantiation of `delayMarginBreach` (at `c = 0`, any bandwidth `M`). -/
theorem causalDelayFloor {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x₀ δ B : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hBreach : B < α ^ τ * δ) :
    ∃ x, x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt α enc π τ x τ| := by
  obtain ⟨x, hxL, hxR, hxB⟩ := delayMarginBreach α x₀ δ B 0 τ hα hδ hBreach
  refine ⟨x, hxL, hxR, ?_⟩
  rw [stateAtPreActuation α enc π τ x le_rfl]
  simpa using hxB

/-- Connection to `Dao.Core.Dissipation.Deadlines`: recoverability `fun t => α ^ t * δ ≤ B` is
`AntitoneNat` for `α ≥ 1`, so any cutoff `N` rules out delay `τ ≥ N` via `CutAt.lateTurnFails`. -/
theorem delayRecoverableAntitone (α δ B : ℝ) (hα : 1 ≤ α) (hδ : 0 ≤ δ) :
    AntitoneNat (fun t => α ^ t * δ ≤ B) := by
  intro m n hmn hn
  have hpow : α ^ m ≤ α ^ n := pow_le_pow_right₀ hα hmn
  exact le_trans (mul_le_mul_of_nonneg_right hpow hδ) hn

theorem delayCutoffBlocksActuation (α δ B : ℝ) (hα : 1 ≤ α) (hδ : 0 ≤ δ) {N τ : ℕ}
    (hCut : CutAt (fun t => α ^ t * δ ≤ B) N) (hLate : N ≤ τ) :
    B < α ^ τ * δ := by
  have hNot := hCut.lateTurnFails (delayRecoverableAntitone α δ B hα hδ) (t := 0) (δ := τ)
    (by simpa using hLate)
  rw [zero_add] at hNot
  exact lt_of_not_ge hNot

/-! ## 4. Dumb Static Uniform Quantizer & Exact Phase Dichotomy -/

/-- Center of the `j`-th equal subinterval partitioning `[-r, r]` into `M` bins. -/
noncomputable def binCenter (M : ℕ) (r : ℝ) (j : Fin M) : ℝ :=
  -r + (2 * (j.val : ℝ) + 1) * (r / (M : ℝ))

/-- Static uniform quantizer mapping `z ∈ [-r, r]` to its containing bin in `Fin M`. -/
noncomputable def uniformBin (M : ℕ) (hM : 1 ≤ M) (r : ℝ) (z : ℝ) : Fin M :=
  if _hr : 0 < r then
    let idx : ℕ := min (M - 1) ⌊((z + r) / (2 * r)) * (M : ℝ)⌋₊
    ⟨idx, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hM) Nat.zero_lt_one)⟩
  else
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM⟩

/-- **Exact uniform quantization error bound.** For `M ≥ 1`, `r ≥ 0`, and `|z| ≤ r`, the distance
from `z` to its quantized bin center is at most `r / M`. -/
theorem uniformQuantizerError {M : ℕ} (hM : 1 ≤ M) {r z : ℝ} (hr : 0 ≤ r) (hz : |z| ≤ r) :
    |z - binCenter M r (uniformBin M hM r z)| ≤ r / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  by_cases hrPos : 0 < r
  · have hBounds := abs_le.mp hz
    let u : ℝ := ((z + r) / (2 * r)) * (M : ℝ)
    have hu_nonneg : 0 ≤ u :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) hMpos.le
    have hu_le : u ≤ (M : ℝ) := by
      have hfrac : (z + r) / (2 * r) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc u = ((z + r) / (2 * r)) * (M : ℝ) := rfl
        _ ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right hfrac hMpos.le
        _ = (M : ℝ) := one_mul _
    have hDiffEq : ∀ j : Fin M,
        z - binCenter M r j = (2 * (r / (M : ℝ))) * (u - ((j.val : ℝ) + 1 / 2)) := by
      intro j
      dsimp [binCenter, u]
      field_simp [hMpos.ne', hrPos.ne']
      ring
    simp only [uniformBin, hrPos, dite_true]
    by_cases hfl : ⌊u⌋₊ < M
    · have hmin : min (M - 1) ⌊u⌋₊ = ⌊u⌋₊ := Nat.min_eq_right (Nat.le_pred_of_lt hfl)
      rw [hDiffEq]; dsimp only
      change |(2 * (r / (M : ℝ))) * (u - ((min (M - 1) ⌊u⌋₊ : ℕ) + 1 / 2))| ≤ r / (M : ℝ)
      rw [hmin]
      have hlo : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nonneg
      have hhi : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have habs : |u - ((⌊u⌋₊ : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos (by positivity)]
      calc (2 * (r / (M : ℝ))) * |u - ((⌊u⌋₊ : ℝ) + 1 / 2)|
          ≤ (2 * (r / (M : ℝ))) * (1 / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = r / (M : ℝ) := by ring
    · have hge : M ≤ ⌊u⌋₊ := Nat.le_of_not_lt hfl
      have hmin : min (M - 1) ⌊u⌋₊ = M - 1 :=
        Nat.min_eq_left (Nat.le_trans (Nat.pred_le M) hge)
      have hu_eq : u = (M : ℝ) := by
        have h1 : (M : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hge
        have h2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nonneg
        linarith
      rw [hDiffEq]; dsimp only
      change |(2 * (r / (M : ℝ))) * (u - ((min (M - 1) ⌊u⌋₊ : ℕ) + 1 / 2))| ≤ r / (M : ℝ)
      rw [hmin, hu_eq]
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
      rw [hcast]
      have hHalf : |(M : ℝ) - ((M : ℝ) - 1 + 1 / 2)| = 1 / 2 := by
        ring_nf; norm_num
      rw [abs_mul, abs_of_pos (by positivity), hHalf]; ring_nf; exact le_rfl
  · have hr0 : r = 0 := le_antisymm (le_of_not_gt hrPos) hr
    subst hr0
    have hz0 : z = 0 := abs_nonpos_iff.mp hz
    subst hz0
    simp [uniformBin, binCenter]

/-- Quantization uncertainty radius schedule at encoder step `k`: `r_k = (α / M) ^ k * δ`. -/
noncomputable def quantRadius (α : ℝ) (M : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  (α / (M : ℝ)) ^ k * δ

/-- Closed-loop state of the plant driven by the dumb static uniform quantizer with delay `τ`. -/
structure QuantizerState where
  t : ℕ
  x : ℝ
  e : ℝ

/-- Action-labelled `Process` representing the closed-loop uniform quantizer controller. -/
noncomputable def quantizerProcess (α δ : ℝ) (M τ : ℕ) (hM : 1 ≤ M) :
    Process QuantizerState (Fin M) where
  step s a s' :=
    if s.t < τ then
      a = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM⟩ ∧
      s' = ⟨s.t + 1, α * s.x, s.e⟩
    else
      let k := s.t - τ
      let d := binCenter M (quantRadius α M δ k) a
      a = uniformBin M hM (quantRadius α M δ k) s.e ∧
      s' = ⟨s.t + 1, α * s.x - α ^ (τ + 1) * d, α * (s.e - d)⟩

/-- Inductive invariant certifying the dumb uniform quantizer controller. -/
def quantizerInv (α δ : ℝ) (M τ : ℕ) (s : QuantizerState) : Prop :=
  if s.t ≤ τ then
    s.x = α ^ s.t * s.e ∧ |s.e| ≤ δ
  else
    s.x = α ^ τ * s.e ∧ |s.e| ≤ quantRadius α M δ (s.t - τ)

/-- **Constructive achievability as a `Dao.Core.Kernel.Fixpoint.ViabilityCert` /
`ViabilityKernel`.** For any `1 ≤ M`, `1 ≤ α ≤ (M : ℝ)`, `δ ≥ 0`, and `α ^ τ * δ ≤ B`, the dumb
static uniform quantizer keeps every reachable state inside `|s.x| ≤ B`. -/
theorem uniformQuantizerViabilityCert {M τ : ℕ} (hM : 1 ≤ M) {α δ B : ℝ}
    (hα1 : 1 ≤ α) (hRate : α ≤ (M : ℝ)) (hδ : 0 ≤ δ) (hMargin : α ^ τ * δ ≤ B) :
    ViabilityCert (quantizerProcess α δ M τ hM) (fun s => |s.x| ≤ B) (quantizerInv α δ M τ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hRatio_le : α / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hRate
  have hRatio_nonneg : 0 ≤ α / (M : ℝ) := div_nonneg hαpos.le hMpos.le
  constructor
  · intro s hK
    dsimp [quantizerInv] at hK
    by_cases hle : s.t ≤ τ
    · rw [if_pos hle] at hK
      rw [hK.1, abs_mul, abs_of_pos (pow_pos hαpos s.t)]
      calc α ^ s.t * |s.e| ≤ α ^ s.t * δ := mul_le_mul_of_nonneg_left hK.2 (pow_nonneg hαpos.le _)
        _ ≤ α ^ τ * δ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα1 hle) hδ
        _ ≤ B := hMargin
    · rw [if_neg hle] at hK
      rw [hK.1, abs_mul, abs_of_pos (pow_pos hαpos τ)]
      have hRadLe : quantRadius α M δ (s.t - τ) ≤ δ := by
        dsimp [quantRadius]
        calc (α / (M : ℝ)) ^ (s.t - τ) * δ ≤ 1 * δ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hRatio_nonneg hRatio_le) hδ
          _ = δ := one_mul δ
      calc α ^ τ * |s.e| ≤ α ^ τ * quantRadius α M δ (s.t - τ) :=
            mul_le_mul_of_nonneg_left hK.2 (pow_nonneg hαpos.le _)
        _ ≤ α ^ τ * δ := mul_le_mul_of_nonneg_left hRadLe (pow_nonneg hαpos.le _)
        _ ≤ B := hMargin
  · intro s a s' hStep hK
    dsimp [quantizerProcess] at hStep
    dsimp [quantizerInv] at hK ⊢
    by_cases hlt : s.t < τ
    · rw [if_pos hlt] at hStep
      obtain ⟨_, rfl⟩ := hStep
      rw [if_pos (Nat.le_of_lt hlt)] at hK
      rw [if_pos (Nat.succ_le_of_lt hlt)]
      exact ⟨by rw [hK.1]; ring, hK.2⟩
    · rw [if_neg hlt] at hStep
      obtain ⟨ha, rfl⟩ := hStep
      have hge : τ ≤ s.t := Nat.le_of_not_lt hlt
      have hNotLe : ¬ (s.t + 1 ≤ τ) := by omega
      rw [if_neg hNotLe]
      have hState : s.x = α ^ τ * s.e ∧ |s.e| ≤ quantRadius α M δ (s.t - τ) := by
        by_cases heq : s.t = τ
        · rw [if_pos (le_of_eq heq)] at hK
          subst heq; simpa [quantRadius] using hK
        · have hNotLe' : ¬ (s.t ≤ τ) := by omega
          rw [if_neg hNotLe'] at hK
          exact hK
      refine ⟨by rw [hState.1]; ring, ?_⟩
      have hErr := uniformQuantizerError hM
        (mul_nonneg (pow_nonneg hRatio_nonneg _) hδ) hState.2
      dsimp only
      rw [ha]
      have hSubEq : s.t + 1 - τ = (s.t - τ) + 1 := by omega
      rw [hSubEq, abs_mul, abs_of_pos hαpos]
      calc α * |s.e - binCenter M (quantRadius α M δ (s.t - τ))
                (uniformBin M hM (quantRadius α M δ (s.t - τ)) s.e)|
          ≤ α * (quantRadius α M δ (s.t - τ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hErr hαpos.le
        _ = quantRadius α M δ ((s.t - τ) + 1) := by
            dsimp [quantRadius]; rw [pow_succ]; ring

/-- Direct `ViabilityKernel` and exponential contraction corollary for the dumb uniform quantizer. -/
theorem uniformQuantizerViable {M τ : ℕ} (hM : 1 ≤ M) {α δ B : ℝ}
    (hα1 : 1 ≤ α) (hRate : α ≤ (M : ℝ)) (hδ : 0 ≤ δ) (hMargin : α ^ τ * δ ≤ B)
    {x₀ : ℝ} (hx₀ : |x₀| ≤ δ) :
    ViabilityKernel (quantizerProcess α δ M τ hM) (fun s => |s.x| ≤ B) ⟨0, x₀, x₀⟩ ∧
    ∀ s, Reach (quantizerProcess α δ M τ hM) ⟨0, x₀, x₀⟩ s → τ ≤ s.t →
      |s.x| ≤ α ^ τ * (α / (M : ℝ)) ^ (s.t - τ) * δ := by
  have hCert := uniformQuantizerViabilityCert hM hα1 hRate hδ hMargin
  have hInit : quantizerInv α δ M τ ⟨0, x₀, x₀⟩ := by
    simp [quantizerInv, hx₀]
  refine ⟨hCert.kernel hInit, ?_⟩
  intro s hReach hge
  have hK : quantizerInv α δ M τ s := hCert.closed.reach hReach hInit
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  dsimp [quantizerInv] at hK
  by_cases heq : s.t = τ
  · rw [if_pos (le_of_eq heq)] at hK
    subst heq
    rw [hK.1, abs_mul, abs_of_pos (pow_pos hαpos _)]
    simpa using mul_le_mul_of_nonneg_left hK.2 (pow_nonneg hαpos.le _)
  · rw [if_neg (by omega)] at hK
    rw [hK.1, abs_mul, abs_of_pos (pow_pos hαpos τ)]
    calc α ^ τ * |s.e| ≤ α ^ τ * quantRadius α M δ (s.t - τ) :=
          mul_le_mul_of_nonneg_left hK.2 (pow_nonneg hαpos.le _)
      _ = α ^ τ * (α / (M : ℝ)) ^ (s.t - τ) * δ := by dsimp [quantRadius]; ring

/-- **Main Theorem — Quantitative Data-Rate Phase Dichotomy.**
Splits the parameter space cleanly at `(M : ℝ) = α`:
1. **Supercritical drift (`(M : ℝ) < α`)**: NO adaptive encoder and NO causal policy can keep
   `[x₀ - δ, x₀ + δ]` inside `[-B, B]` forever.
2. **Pre-actuation delay breach (`B < α ^ τ * δ`)**: even with infinite bandwidth after step `τ`,
   initial uncertainty breaches `B` at step `τ`.
3. **Subcritical drift (`α < (M : ℝ)` and `α ^ τ * δ ≤ B`)**: a dumb static uniform quantizer
   controller yields a `ViabilityKernel` witness keeping `|x_t| ≤ B` for all `t` and contracting
   error strictly by `α / M < 1` per step. -/
theorem dataRatePhaseDichotomy {M τ : ℕ} (hM : 1 ≤ M) {α δ B : ℝ}
    (hα : 1 < α) (hδ : 0 < δ) (hB : 0 < B) :
    ((M : ℝ) < α →
      ∀ (enc : AdaptiveEncoder M) (π : CausalPolicy M) (x₀ : ℝ),
        ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt α enc π τ x T|) ∧
    (B < α ^ τ * δ →
      ∀ (enc : AdaptiveEncoder M) (π : CausalPolicy M) (x₀ : ℝ),
        ∃ x, x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt α enc π τ x τ|) ∧
    (α < (M : ℝ) → α ^ τ * δ ≤ B →
      (α / (M : ℝ) < 1) ∧
      ∀ x₀, |x₀| ≤ δ →
        ViabilityKernel (quantizerProcess α δ M τ hM) (fun s => |s.x| ≤ B) ⟨0, x₀, x₀⟩ ∧
        ∀ s, Reach (quantizerProcess α δ M τ hM) ⟨0, x₀, x₀⟩ s → τ ≤ s.t →
          |s.x| ≤ α ^ τ * (α / (M : ℝ)) ^ (s.t - τ) * δ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  refine ⟨fun hRate enc π x₀ => dataRateImpossibilityWall hM hRate enc π τ x₀ δ B hδ hB,
          fun hDelay enc π x₀ => causalDelayFloor α enc π τ x₀ δ B (lt_trans zero_lt_one hα) hδ hDelay,
          fun hSub hMargin => ⟨(div_lt_one hMpos).mpr hSub, fun x₀ hx₀ =>
            uniformQuantizerViable hM hα.le hSub.le hδ.le hMargin hx₀⟩⟩

/-! ## 5. Sharpness Witnesses & Evaluative Non-Entailment (`独 ⊭`) -/

/-- **Same plant, same delay, same tube: flipping `M = 2` to `M = 4` flips impossibility to
viability** (`α = 3, τ = 1, δ = 1, B = 3`). -/
theorem sharpnessSamePlantWitness :
    (∀ (enc : AdaptiveEncoder 2) (π : CausalPolicy 2),
      ∃ (T : ℕ) (x : ℝ), -1 ≤ x ∧ x ≤ 1 ∧ 3 < |stateAt 3 enc π 1 x T|) ∧
    (∀ x₀ : ℝ, |x₀| ≤ 1 →
      ViabilityKernel (quantizerProcess 3 1 4 1 (by decide)) (fun s => |s.x| ≤ 3) ⟨0, x₀, x₀⟩) := by
  constructor
  · intro enc π
    obtain ⟨T, x, hxL, hxR, hxB⟩ :=
      dataRateImpossibilityWall (M := 2) (by decide) (by norm_num : ((2 : ℕ) : ℝ) < 3)
        enc π 1 0 1 3 (by norm_num) (by norm_num)
    exact ⟨T, x, by linarith, by linarith, hxB⟩
  · intro x₀ hx₀
    exact (uniformQuantizerViable (M := 4) (τ := 1) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀).1

/-- **Concrete `PrefixSplit` witness** (`α = 3, M = 2, τ = 0, δ = 1, B = 1, T = 2`) with a passive
controller and threshold encoder `z ≤ 1 ↦ 1`: states `g = 0` and `b = 1/3` share transcript `[1, 1]`
while `g` stays at `0` forever and `b` escapes to `b_2 = 3 > 1`. -/
theorem concretePrefixSplitWitness :
    let enc : AdaptiveEncoder 2 := fun t xs =>
      if xs ⟨t, Nat.lt_succ_self t⟩ ≤ 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let π : CausalPolicy 2 := fun _ _ => 0
    let D : ℝ → Prop := fun z => -1 ≤ z ∧ z ≤ 1
    let Safe : ℝ → Prop := fun z => ∀ t, |stateAt 3 enc π 0 z t| ≤ 1
    PrefixSplit (fun _ z => transcript 3 enc π 0 2 z) D Safe 2 ∧
      ¬ ExactPrefixCert (fun _ z => transcript 3 enc π 0 2 z) D Safe 2 := by
  intro enc π D Safe
  have hState : ∀ z t, stateAt 3 enc π 0 z t = (3 : ℝ) ^ t * z := by
    intro z t
    induction t with
    | zero => simp [stateAtZero]
    | succ t ih => rw [stateAtSucc]; simp [π, ih]; ring
  have hTrAll : ∀ z, z ≤ 1 → (3 : ℝ) * z ≤ 1 →
      transcript 3 enc π 0 2 z = fun _ => ⟨1, by decide⟩ := by
    intro z hz0 hz1
    have hLast0 : transcript 3 enc π 0 1 z (Fin.last 0) = ⟨1, by decide⟩ := by
      simp only [transcript, closedLoopPair]
      rw [Fin.snoc_last]
      simp [enc, hz0]
    have hLast1 : transcript 3 enc π 0 2 z (Fin.last 1) = ⟨1, by decide⟩ := by
      simp only [transcript, closedLoopPair]
      rw [Fin.snoc_last]
      dsimp only [enc]
      rw [if_pos (by
        rw [show (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
        simp [π, hz1])]
    funext i; fin_cases i
    · have hi : (⟨0, by decide⟩ : Fin 2) = (Fin.last 0).castSucc := rfl
      rw [hi, transcriptCastSucc, hLast0]
    · exact hLast1
  have hTr0 : transcript 3 enc π 0 2 0 = fun _ => ⟨1, by decide⟩ :=
    hTrAll 0 (by norm_num) (by norm_num)
  have hTrB : transcript 3 enc π 0 2 (1 / 3) = fun _ => ⟨1, by decide⟩ :=
    hTrAll (1 / 3) (by norm_num) (by norm_num)
  have hSplit : PrefixSplit (fun _ z => transcript 3 enc π 0 2 z) D Safe 2 :=
    ⟨0, 1 / 3, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
     hTr0.trans hTrB.symm,
     fun t => by rw [hState]; simp,
     fun hS => by
       have h2 := hS 2
       rw [hState] at h2
       norm_num at h2⟩
  exact ⟨hSplit, splitRefutesExactCert hSplit⟩

/-- **`独 ⊭` (`Dao.Core.Kernel.Boundaries.ParamIndep`).** The physical data-rate wall `(M : ℝ) < α`
does not depend on the declared viability tube `B`, so it cannot entail which bound humans ought
to choose. -/
theorem rateWallParamIndep :
    ParamIndep (fun (p : ℝ × ℕ) (_ : ℝ) => (p.2 : ℝ) < p.1) ∧
    ¬ (∀ (p : ℝ × ℕ) (B : ℝ), (p.2 : ℝ) < p.1 → B ≤ 1) := by
  have hInd : ParamIndep (fun (p : ℝ × ℕ) (_ : ℝ) => (p.2 : ℝ) < p.1) :=
    paramIndepOfDynamics (fun p : ℝ × ℕ => (p.2 : ℝ) < p.1)
  exact ⟨hInd, hInd.cannotEntail (d := (3, 2)) (v := (1 : ℝ)) (v₀ := (10 : ℝ))
    (by norm_num) (by norm_num)⟩

end Dao.Analysis.Dynamics.BandwidthDriftThreshold
