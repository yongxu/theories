import Dao.Analysis.Dynamics.BandwidthDriftThreshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Time-Varying Data-Rate Phase Boundary

**Main theorem.** `tvDataRateImpossibilityWall`: for a scalar linear plant
`x_{t+1} = α t * x_t + u_t` with time-varying expansion `α : ℕ → ℝ` (`0 < α t`) and
time-varying channel alphabet `M : ℕ → ℕ` (`1 ≤ M t`), whenever there exists a horizon `T : ℕ`
with `B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ`, no adaptive encoder
and no causal history-dependent policy can keep all initial states in `[x₀ - δ, x₀ + δ]`
inside `[-B, B]`.

This generalizes `Dao.Analysis.Dynamics.BandwidthDriftThreshold` from constant `(α, M)` to
arbitrary time-varying sequences `(α t, M t)`. The phase boundary is governed by the ratio of
cumulative expansion `∏ i : Fin T, α i.val` to cumulative channel alphabet
`∏ i : Fin T, (M i.val : ℝ)`:

* Sub-exponential cumulative capacity (including polynomial/sublinear-bit growth and sparse active
  schedules) fails against constant exponential drift
  (`sublinearCapacityFailsExpDrift`, `polyCapacityFailsExpDrift`,
  `sublinearActiveStepsFailExpDrift`).
* Constant per-step capacity fails against accelerating expansion
  (`constantCapacityFailsAcceleratingDrift`, `factorialDriftFailsConstantChannel`).
* Conversely, when `1 ≤ α t`, the channel keeps pace (`α t ≤ (M t : ℝ)` for `t ≥ τ`), and the
  pre-actuation product stays within `B`, a static time-varying uniform quantizer certifies
  `Dao.Core.Kernel.Fixpoint.ViabilityKernel` for all `t : ℕ` (`tvUniformQuantizerViable`).
* When cumulative expansion saturates (`∏ i : Fin T, α i.val ≤ S` and `S * δ ≤ B`), a zero-bit
  channel (`M t = 1`) with zero control keeps the state inside `[-B, B]` for all `t : ℕ`
  (`saturatedDriftViableWithZeroBits`, `eventualUnitDriftViableWithZeroBits`).

## Source → Transformation → Cost Ledger

- **Source (external freedom):** Initial state uncertainty `x ∈ [x₀ - δ, x₀ + δ]` (`δ > 0`),
  time-varying expansion sequence `α : ℕ → ℝ` (`0 < α t`), time-varying noiseless channel
  alphabet `M : ℕ → ℕ` (`1 ≤ M t`), open-loop blackout `τ : ℕ`, and viability bound `B > 0`.
- **Transformation:** At step `t`, an arbitrary adaptive encoder maps `(x_0, ..., x_t)` to a
  symbol in `Fin (M t)`; a causal policy reads the dependent transcript `(σ_0, ..., σ_{t-1})`
  to choose `u_t`.
- **Cost:** Across `T` steps the transcript takes at most `∏ i : Fin T, M i.val` distinct values,
  while identical transcripts multiply initial state separation by `∏ i : Fin T, α i.val`.
  Whenever cumulative expansion times `δ` exceeds `B` times cumulative alphabet size, at least
  one transcript fiber spans more than `2 * B`.

## Dumb-Baseline Dual Check

In the overflow regime (`B * ∏ M_i < (∏ α_i) * δ`), an arbitrarily adaptive encoder and
history-dependent policy hit the same pigeonhole wall as a passive open-loop controller. In the
matching regime (`α t ≤ (M t : ℝ)` for `t ≥ τ` with `(∏ i : Fin τ, α i.val) * δ ≤ B`), a static
memoryless uniform bin quantizer with no optimization or adaptation already maintains `|x_t| ≤ B`
for all `t : ℕ`. In the saturated regime (`∏ α_i ≤ S` with `S * δ ≤ B`), the zero-bit,
zero-input baseline (`M t = 1`, `u_t = 0`) suffices for all `t : ℕ`.

## Assumes / Does Not Prove

- Assumes deterministic scalar linear dynamics `x_{t+1} = α t * x_t + u_t` and a noiseless
  finite-alphabet channel of size `M t` at step `t`.
- Does not model process noise, dropped symbols, nonlinear maps, or vector plants.
- In `tvUniformQuantizerViable`, the initial `t < τ` steps run open-loop (`u_t = 0`) and each
  step `t ≥ τ` applies a fresh `Fin (M t)` uniform quantization of the current scaled state
  `s.e` (matching the `quantizerProcess` convention of `BandwidthDriftThreshold`), without an
  additional `τ`-step pipeline lag between encoder and actuator after step `τ`.
- Does not prescribe which viability bound `B` ought to be chosen (see `tvRateWallParamIndep`).
- In `tvSplitOrDoomedFiber`, a literal `Dao.Core.Kernel.FiniteLog.PrefixSplit` requires at least
  one trajectory in the over-wide transcript fiber to remain inside `[-B, B]` forever; if none
  does, the entire fiber is doomed.
-/

namespace Dao.Analysis.Dynamics.TimeVaryingDataRate

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Dynamics.BandwidthDriftThreshold

/-! ## 1. Time-Varying Closed-Loop Model & Affine Divergence -/

/-- An arbitrary adaptive history-dependent encoder emitting a symbol in `Fin (M t)` at step `t`. -/
def TimeVaryingEncoder (M : ℕ → ℕ) := (t : ℕ) → (Fin (t + 1) → ℝ) → Fin (M t)

/-- An arbitrary causal history-dependent policy reading the dependent transcript emitted
strictly before step `t`. -/
def TimeVaryingPolicy (M : ℕ → ℕ) := (t : ℕ) → ((i : Fin t) → Fin (M i.val)) → ℝ

/-- Closed-loop state history `(x_0, ..., x_t)` and dependent symbol transcript
`(σ_0, ..., σ_{t-1})` generated from initial state `x` with expansion `α`, encoder `enc`,
policy `π`, and open-loop blackout `τ` (`u_s = 0` for `s < τ`). -/
noncomputable def closedLoopPair {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) :
    (t : ℕ) → (Fin (t + 1) → ℝ) × ((i : Fin t) → Fin (M i.val))
  | 0 => (fun _ => x, fun i => Fin.elim0 i)
  | t + 1 =>
    let (xs, ws) := closedLoopPair α enc π τ x t
    let σ : Fin (M t) := enc t xs
    let ws' : (i : Fin (t + 1)) → Fin (M i.val) :=
      Fin.lastCases (motive := fun i => Fin (M i.val)) σ (fun j => ws j)
    let u : ℝ := if t < τ then 0 else π t ws
    let xNext : ℝ := α t * xs ⟨t, Nat.lt_succ_self t⟩ + u
    (Fin.snoc xs xNext, ws')

/-- Plant state `x_t` under time-varying closed-loop evolution from initial state `x`. -/
noncomputable def stateAt {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (t : ℕ) : ℝ :=
  (closedLoopPair α enc π τ x t).1 ⟨t, Nat.lt_succ_self t⟩

/-- Dependent symbol transcript `(σ_0, ..., σ_{T-1})` of length `T` from initial state `x`. -/
noncomputable def transcript {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (T : ℕ) (x : ℝ) : (i : Fin T) → Fin (M i.val) :=
  (closedLoopPair α enc π τ x T).2

@[simp]
theorem stateAtZero {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) :
    stateAt α enc π τ x 0 = x := by
  rfl

theorem stateAtSucc {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) (t : ℕ) :
    stateAt α enc π τ x (t + 1) =
      α t * stateAt α enc π τ x t +
        (if t < τ then 0 else π t (transcript α enc π τ t x)) := by
  simp only [stateAt, transcript, closedLoopPair]
  exact Fin.snoc_last _ _

theorem transcriptCastSucc {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (t : ℕ) (x : ℝ) (i : Fin t) :
    transcript α enc π τ (t + 1) x i.castSucc = transcript α enc π τ t x i := by
  simp [transcript, closedLoopPair, Fin.lastCases_castSucc]

/-- Transcript equality at horizon `T` implies transcript equality at every earlier step `t ≤ T`. -/
theorem transcriptEqOfLe {M : ℕ → ℕ} {α : ℕ → ℝ} {enc : TimeVaryingEncoder M}
    {π : TimeVaryingPolicy M} {τ : ℕ} {x y : ℝ} : ∀ {t T : ℕ}, t ≤ T →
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

/-- **Exact time-varying affine divergence under shared transcripts.** If two initial states `x`
and `y` generate identical dependent `T`-step transcripts, then their control inputs coincide at
every step `t < T`, so their state separation multiplies by `∏ i : Fin T, α i.val`. -/
theorem tvStateDiffOfTranscriptEq {M : ℕ → ℕ} {α : ℕ → ℝ} {enc : TimeVaryingEncoder M}
    {π : TimeVaryingPolicy M} {τ : ℕ} {x y : ℝ} : ∀ {T : ℕ},
      transcript α enc π τ T x = transcript α enc π τ T y →
      stateAt α enc π τ x T - stateAt α enc π τ y T = (∏ i : Fin T, α i.val) * (x - y)
  | 0, _ => by simp [stateAtZero]
  | T + 1, hEq => by
    have hPrev : transcript α enc π τ T x = transcript α enc π τ T y :=
      transcriptEqOfLe (Nat.le_succ T) hEq
    have ih := tvStateDiffOfTranscriptEq (T := T) hPrev
    rw [stateAtSucc, stateAtSucc, hPrev, Fin.prod_univ_castSucc]
    calc (α T * stateAt α enc π τ x T + (if T < τ then 0 else π T (transcript α enc π τ T y))) -
           (α T * stateAt α enc π τ y T + (if T < τ then 0 else π T (transcript α enc π τ T y)))
        = α T * (stateAt α enc π τ x T - stateAt α enc π τ y T) := by ring
      _ = α T * ((∏ i : Fin T, α i.val) * (x - y)) := by rw [ih]
      _ = ((∏ i : Fin T, α i.val) * α T) * (x - y) := by ring

/-- Exact pre-actuation state evolution: while `t ≤ τ`, `x_t = (∏ i : Fin t, α i.val) * x`. -/
theorem stateAtPreActuation {M : ℕ → ℕ} (α : ℕ → ℝ) (enc : TimeVaryingEncoder M)
    (π : TimeVaryingPolicy M) (τ : ℕ) (x : ℝ) : ∀ {t : ℕ}, t ≤ τ →
      stateAt α enc π τ x t = (∏ i : Fin t, α i.val) * x
  | 0, _ => by simp [stateAtZero]
  | t + 1, hle => by
    have hlt : t < τ := Nat.lt_of_succ_le hle
    rw [stateAtSucc, if_pos hlt, add_zero,
        stateAtPreActuation α enc π τ x (Nat.le_of_lt hlt), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-! ## 2. Pigeonhole Wall & Finite-Log Split Dichotomy -/

/-- Fixed-horizon pigeonhole pair witness: if `B * ∏ M_i < (∏ α_i) * δ` at horizon `T`, two
initial states in `[x₀ - δ, x₀ + δ]` share identical `T`-step transcripts yet separate by more
than `2 * B` at step `T`. -/
theorem tvDataRateImpossibilityPairAt {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ T : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ)
    (hExceed : B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ) :
    ∃ (x y : ℝ),
      x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ x₀ - δ ≤ y ∧ y ≤ x₀ + δ ∧
      transcript α enc π τ T x = transcript α enc π τ T y ∧
      2 * B < |stateAt α enc π τ x T - stateAt α enc π τ y T| ∧
      (B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T|) := by
  let K : ℕ := ∏ i : Fin T, M i.val
  have hK : 1 ≤ K := Finset.one_le_prod' fun i _ => hM i.val
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hKcast : (K : ℝ) = ∏ i : Fin T, (M i.val : ℝ) := by
    simp [K, Nat.cast_prod]
  have hCardEq : Fintype.card ((i : Fin T) → Fin (M i.val)) = K := by
    simp [K, Fintype.card_pi]
  let equiv : ((i : Fin T) → Fin (M i.val)) ≃ Fin K := Fintype.equivFinOfCardEq hCardEq
  have hab : x₀ - δ ≤ x₀ + δ := by linarith
  obtain ⟨x, y, hxL, hxR, hyL, hyR, hCol, hSep⟩ :=
    pigeonholeIntervalCover hK hab (fun z => equiv (transcript α enc π τ T z))
  have hTrEq : transcript α enc π τ T x = transcript α enc π τ T y := equiv.injective hCol
  have hDiff : stateAt α enc π τ x T - stateAt α enc π τ y T = (∏ i : Fin T, α i.val) * (x - y) :=
    tvStateDiffOfTranscriptEq hTrEq
  have hProdPos : 0 < ∏ i : Fin T, α i.val := Finset.prod_pos fun i _ => hα i.val
  have hGap : 2 * B < |stateAt α enc π τ x T - stateAt α enc π τ y T| := by
    rw [hDiff, abs_mul, abs_of_pos hProdPos]
    have hLen : x₀ + δ - (x₀ - δ) = 2 * δ := by ring
    rw [hLen] at hSep
    have hMul : 2 * B * (K : ℝ) < 2 * ((∏ i : Fin T, α i.val) * δ) := by
      rw [hKcast]; linarith
    have hDiv : 2 * B < (∏ i : Fin T, α i.val) * ((2 * δ) / (K : ℝ)) := by
      have := (lt_div_iff₀ hKpos).mpr hMul
      calc 2 * B < 2 * ((∏ i : Fin T, α i.val) * δ) / (K : ℝ) := this
        _ = (∏ i : Fin T, α i.val) * ((2 * δ) / (K : ℝ)) := by ring
    exact lt_of_lt_of_le hDiv (mul_le_mul_of_nonneg_left hSep hProdPos.le)
  have hEsc : B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T| := by
    by_contra hBoth
    push Not at hBoth
    have hTri : |stateAt α enc π τ x T - stateAt α enc π τ y T| ≤
        |stateAt α enc π τ x T| + |stateAt α enc π τ y T| := abs_sub _ _
    linarith
  exact ⟨x, y, hxL, hxR, hyL, hyR, hTrEq, hGap, hEsc⟩

/-- **Time-varying data-rate pair impossibility.** Whenever some horizon `T` satisfies
`B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ`, every adaptive encoder and
causal policy creates two indistinguishable initial states separated by more than `2 * B` at `T`. -/
theorem tvDataRateImpossibilityPair {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ)
    (hExceed : ∃ T : ℕ, B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ) :
    ∃ (T : ℕ) (x y : ℝ),
      x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ x₀ - δ ≤ y ∧ y ≤ x₀ + δ ∧
      transcript α enc π τ T x = transcript α enc π τ T y ∧
      2 * B < |stateAt α enc π τ x T - stateAt α enc π τ y T| ∧
      (B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T|) := by
  obtain ⟨T, hT⟩ := hExceed
  obtain ⟨x, y, h⟩ := tvDataRateImpossibilityPairAt hM hα enc π τ T x₀ δ B hδ hT
  exact ⟨T, x, y, h⟩

/-- **Time-varying data-rate impossibility wall.** Whenever some horizon `T` satisfies
`B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ`, no adaptive encoder and no
causal policy keeps all of `[x₀ - δ, x₀ + δ]` inside `[-B, B]`. -/
theorem tvDataRateImpossibilityWall {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ)
    (hExceed : ∃ T : ℕ, B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt α enc π τ x T| := by
  obtain ⟨T, x, y, hxL, hxR, hyL, hyR, _, _, hEsc⟩ :=
    tvDataRateImpossibilityPair hM hα enc π τ x₀ δ B hδ hExceed
  rcases hEsc with hx | hy
  · exact ⟨T, x, hxL, hxR, hx⟩
  · exact ⟨T, y, hyL, hyR, hy⟩

/-- **Exact finite-log dichotomy for time-varying plants.** At an overflowing horizon `T`, either
the shared transcript fiber contains no trajectory remaining inside `[-B, B]` forever, or it
induces a literal `Dao.Core.Kernel.FiniteLog.PrefixSplit` that blinds every `SoundAlarm` and
refutes every `ExactPrefixCert`. -/
theorem tvSplitOrDoomedFiber {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ)
    (hExceed : ∃ T : ℕ, B * (∏ i : Fin T, (M i.val : ℝ)) < (∏ i : Fin T, α i.val) * δ) :
    let D : ℝ → Prop := fun z => x₀ - δ ≤ z ∧ z ≤ x₀ + δ
    let Keep : ℝ → Prop := fun z => ∀ t, |stateAt α enc π τ z t| ≤ B
    ∃ (T : ℕ) (w : (i : Fin T) → Fin (M i.val)),
      (∀ z, D z → transcript α enc π τ T z = w → ¬ Keep z) ∨
      (PrefixSplit (fun _ z => transcript α enc π τ T z) D Keep T ∧
        (∀ alarm : ((i : Fin T) → Fin (M i.val)) → Bool,
          SoundAlarm (fun _ z => transcript α enc π τ T z) D Keep T alarm →
            ∃ b, D b ∧ ¬ Keep b ∧ alarm (transcript α enc π τ T b) = false) ∧
        ¬ ExactPrefixCert (fun _ z => transcript α enc π τ T z) D Keep T) := by
  intro D Keep
  obtain ⟨T, x, y, hxL, hxR, hyL, hyR, hTrEq, hGap, _⟩ :=
    tvDataRateImpossibilityPair hM hα enc π τ x₀ δ B hδ hExceed
  refine ⟨T, transcript α enc π τ T x, ?_⟩
  by_cases hHas : ∃ g, D g ∧ transcript α enc π τ T g = transcript α enc π τ T x ∧ Keep g
  · obtain ⟨g, hgD, hgW, hgKeep⟩ := hHas
    right
    have hEsc : B < |stateAt α enc π τ x T| ∨ B < |stateAt α enc π τ y T| := by
      by_contra hBoth
      push Not at hBoth
      have hTri : |stateAt α enc π τ x T - stateAt α enc π τ y T| ≤
          |stateAt α enc π τ x T| + |stateAt α enc π τ y T| := abs_sub _ _
      linarith
    have hSplit : PrefixSplit (fun _ z => transcript α enc π τ T z) D Keep T := by
      rcases hEsc with hbx | hby
      · exact ⟨g, x, hgD, ⟨hxL, hxR⟩, hgW, hgKeep, fun hK => not_le_of_gt hbx (hK T)⟩
      · exact ⟨g, y, hgD, ⟨hyL, hyR⟩, hgW.trans hTrEq, hgKeep, fun hK => not_le_of_gt hby (hK T)⟩
    exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
           splitRefutesExactCert hSplit⟩
  · left
    push Not at hHas
    exact hHas

/-! ## 3. Sharp Overflow Corollaries -/

/-- **Sub-exponential cumulative capacity fails constant exponential drift.** Whenever
`∏ i : Fin T, (M i.val : ℝ) ≤ C * β ^ T` with `0 < C` and `0 < β < α`, every adaptive encoder
and causal policy escapes `[-B, B]` in finite time. -/
theorem sublinearCapacityFailsExpDrift {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α β C : ℝ} (hβ : 0 < β) (hβα : β < α) (_hC : 0 < C)
    (hCap : ∀ T : ℕ, (∏ i : Fin T, (M i.val : ℝ)) ≤ C * β ^ T)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt (fun _ => α) enc π τ x T| := by
  have hα : 0 < α := lt_trans hβ hβα
  have hRatio : 1 < α / β := (one_lt_div hβ).mpr hβα
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt ((B * C) / δ) hRatio
  apply tvDataRateImpossibilityWall hM (fun _ => hα) enc π τ x₀ δ B hδ
  refine ⟨T, ?_⟩
  have h1 : B * C < (α / β) ^ T * δ := by
    have := mul_lt_mul_of_pos_right hT hδ
    rwa [div_mul_cancel₀ (B * C) hδ.ne'] at this
  have hβT : 0 < β ^ T := pow_pos hβ T
  have h2 : B * (C * β ^ T) < α ^ T * δ := by
    have := mul_lt_mul_of_pos_right h1 hβT
    rw [div_pow] at this
    have hEq : α ^ T / β ^ T * δ * β ^ T = α ^ T * δ := by
      field_simp [hβT.ne']
    rw [hEq] at this
    linarith
  have h3 : B * (∏ i : Fin T, (M i.val : ℝ)) ≤ B * (C * β ^ T) :=
    mul_le_mul_of_nonneg_left (hCap T) hB.le
  calc B * (∏ i : Fin T, (M i.val : ℝ)) ≤ B * (C * β ^ T) := h3
    _ < α ^ T * δ := h2
    _ = (∏ _i : Fin T, α) * δ := by simp

/-- **Polynomial cumulative capacity (logarithmic cumulative bits) fails constant exponential
drift.** If `∏ i : Fin T, (M i.val : ℝ) ≤ C * ((T + 1 : ℝ) ^ k)`, escape occurs in finite time
for any `α > 1`. -/
theorem polyCapacityFailsExpDrift {M : ℕ → ℕ} (hM : ∀ t, 1 ≤ M t)
    {α C : ℝ} {k : ℕ} (hα : 1 < α) (hC : 0 < C)
    (hCap : ∀ T : ℕ, (∏ i : Fin T, (M i.val : ℝ)) ≤ C * ((T + 1 : ℝ) ^ k))
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt (fun _ => α) enc π τ x T| := by
  have hTend := tendsto_pow_const_div_const_pow_of_one_lt k hα
  have hPos : 0 < δ / (B * C * (2 : ℝ) ^ k) := by positivity
  have hEv := hTend.eventually (gt_mem_nhds hPos)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  let T : ℕ := max N 1
  have hTN : N ≤ T := le_max_left N 1
  have hT1 : 1 ≤ T := le_max_right N 1
  have hSmall : (T : ℝ) ^ k / α ^ T < δ / (B * C * (2 : ℝ) ^ k) := hN T hTN
  have hαT : 0 < α ^ T := pow_pos (lt_trans zero_lt_one hα) T
  have hDen : 0 < B * C * (2 : ℝ) ^ k := by positivity
  have hCore : B * C * (2 : ℝ) ^ k * (T : ℝ) ^ k < α ^ T * δ := by
    have h1 := (div_lt_div_iff₀ hαT hDen).mp hSmall
    linarith
  have hStep : (T + 1 : ℝ) ≤ 2 * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    linarith
  have hPowLe : (T + 1 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (T : ℝ) ^ k := by
    calc (T + 1 : ℝ) ^ k ≤ (2 * (T : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hStep k
      _ = (2 : ℝ) ^ k * (T : ℝ) ^ k := mul_pow 2 (T : ℝ) k
  apply tvDataRateImpossibilityWall hM (fun _ => lt_trans zero_lt_one hα) enc π τ x₀ δ B hδ
  refine ⟨T, ?_⟩
  calc B * (∏ i : Fin T, (M i.val : ℝ))
      ≤ B * (C * ((T + 1 : ℝ) ^ k)) := mul_le_mul_of_nonneg_left (hCap T) hB.le
    _ ≤ B * (C * ((2 : ℝ) ^ k * (T : ℝ) ^ k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowLe hC.le) hB.le
    _ = B * C * (2 : ℝ) ^ k * (T : ℝ) ^ k := by ring
    _ < α ^ T * δ := hCore
    _ = (∏ _i : Fin T, α) * δ := by simp

/-- **Sparse active-bit channels fail exponential drift.** When `M t ≤ M₀` with `M t = 1` on most
steps so that `s * #{i < T | 1 < M i.val} ≤ T + s * k` for some `s ≥ 1` with `(M₀ : ℝ) < α ^ s`,
no adaptive encoder and causal policy prevents escape. -/
theorem sublinearActiveStepsFailExpDrift {M : ℕ → ℕ} {M₀ s k : ℕ}
    (hM : ∀ t, 1 ≤ M t) (hM₀ : 1 ≤ M₀) (hUpper : ∀ t, M t ≤ M₀)
    {α : ℝ} (hα : 1 < α) (hs : 1 ≤ s) (hRate : (M₀ : ℝ) < α ^ s)
    (hSparse : ∀ n : ℕ,
      (Finset.univ.filter (fun i : Fin (s * n) => 1 < M i.val)).card ≤ n + k)
    (enc : TimeVaryingEncoder M) (π : TimeVaryingPolicy M) (τ : ℕ)
    (x₀ δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt (fun _ => α) enc π τ x T| := by
  have _ := hs
  have hM₀pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM₀)
  have hRatio : 1 < α ^ s / (M₀ : ℝ) := (one_lt_div hM₀pos).mpr hRate
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B * (M₀ : ℝ) ^ k / δ) hRatio
  let T : ℕ := s * n
  have hProdBound : (∏ i : Fin T, (M i.val : ℝ)) ≤ (M₀ : ℝ) ^ (n + k) := by
    let active : Finset (Fin T) := Finset.univ.filter (fun i : Fin T => 1 < M i.val)
    have hSplit : (∏ i : Fin T, (M i.val : ℝ)) =
        (∏ i ∈ active, (M i.val : ℝ)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin T => ¬ 1 < M i.val), (M i.val : ℝ)) := by
      exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin T => 1 < M i.val) _).symm
    have hOne : (∏ i ∈ Finset.univ.filter (fun i : Fin T => ¬ 1 < M i.val), (M i.val : ℝ)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hEq : M i.val = 1 := Nat.le_antisymm hi (hM i.val)
      simp [hEq]
    have hAct : (∏ i ∈ active, (M i.val : ℝ)) ≤ (M₀ : ℝ) ^ active.card := by
      calc (∏ i ∈ active, (M i.val : ℝ))
          ≤ ∏ _i ∈ active, (M₀ : ℝ) := Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _)
              (fun i _ => by exact_mod_cast hUpper i.val)
        _ = (M₀ : ℝ) ^ active.card := by simp
    have hM₀ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
    calc (∏ i : Fin T, (M i.val : ℝ))
        = (∏ i ∈ active, (M i.val : ℝ)) := by rw [hSplit, hOne, mul_one]
      _ ≤ (M₀ : ℝ) ^ active.card := hAct
      _ ≤ (M₀ : ℝ) ^ (n + k) := pow_le_pow_right₀ hM₀ge1 (hSparse n)
  apply tvDataRateImpossibilityWall hM (fun _ => lt_trans zero_lt_one hα) enc π τ x₀ δ B hδ
  refine ⟨T, ?_⟩
  have h1 : B * (M₀ : ℝ) ^ k < (α ^ s / (M₀ : ℝ)) ^ n * δ := by
    have := mul_lt_mul_of_pos_right hn hδ
    rwa [div_mul_cancel₀ (B * (M₀ : ℝ) ^ k) hδ.ne'] at this
  have hM₀n : 0 < (M₀ : ℝ) ^ n := pow_pos hM₀pos n
  have h2 : B * (M₀ : ℝ) ^ (n + k) < α ^ T * δ := by
    have := mul_lt_mul_of_pos_right h1 hM₀n
    rw [div_pow] at this
    have hEq : (α ^ s) ^ n / (M₀ : ℝ) ^ n * δ * (M₀ : ℝ) ^ n = α ^ T * δ := by
      have hPow : (α ^ s) ^ n = α ^ T := by dsimp [T]; rw [← pow_mul]
      rw [hPow]; field_simp [hM₀n.ne']
    rw [hEq] at this
    calc B * (M₀ : ℝ) ^ (n + k) = B * (M₀ : ℝ) ^ k * (M₀ : ℝ) ^ n := by rw [pow_add]; ring
      _ < α ^ T * δ := this
  calc B * (∏ i : Fin T, (M i.val : ℝ)) ≤ B * (M₀ : ℝ) ^ (n + k) :=
        mul_le_mul_of_nonneg_left hProdBound hB.le
    _ < α ^ T * δ := h2
    _ = (∏ _i : Fin T, α) * δ := by simp

/-- **Constant per-step capacity fails accelerating expansion.** For any fixed channel alphabet
`M₀ ≥ 1` (linear cumulative bits) and any expansion sequence `α t → ∞` (`∀ K, ∃ T₀, ∀ t ≥ T₀,
K ≤ α t`), every adaptive encoder and causal policy escapes `[-B, B]` in finite time. -/
theorem constantCapacityFailsAcceleratingDrift {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    {α : ℕ → ℝ} (hα : ∀ t, 0 < α t)
    (hAccel : ∀ K : ℝ, ∃ T₀ : ℕ, ∀ t, T₀ ≤ t → K ≤ α t)
    (enc : TimeVaryingEncoder (fun _ => M₀)) (π : TimeVaryingPolicy (fun _ => M₀))
    (τ : ℕ) (x₀ δ B : ℝ) (hδ : 0 < δ) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧ B < |stateAt α enc π τ x T| := by
  have hM₀pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM₀)
  obtain ⟨T₀, hT₀⟩ := hAccel (2 * (M₀ : ℝ))
  let P₀ : ℝ := ∏ i : Fin T₀, α i.val
  have hP₀pos : 0 < P₀ := Finset.prod_pos fun i _ => hα i.val
  let C₀ : ℝ := (M₀ : ℝ) ^ T₀
  have hC₀pos : 0 < C₀ := pow_pos hM₀pos T₀
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((B * C₀) / (P₀ * δ)) (by norm_num : (1 : ℝ) < 2)
  let T : ℕ := T₀ + n
  have hProdSplit : (∏ i : Fin T, α i.val) = P₀ * (∏ i : Fin n, α (T₀ + i.val)) := by
    dsimp [T, P₀]
    rw [Fin.prod_univ_add]
    simp
  have hTail : (2 * (M₀ : ℝ)) ^ n ≤ ∏ i : Fin n, α (T₀ + i.val) := by
    calc (2 * (M₀ : ℝ)) ^ n = ∏ _i : Fin n, (2 * (M₀ : ℝ)) := by simp
      _ ≤ ∏ i : Fin n, α (T₀ + i.val) :=
          Finset.prod_le_prod (fun _ _ => by positivity)
            (fun i _ => hT₀ (T₀ + i.val) (Nat.le_add_right T₀ i.val))
  have hM₀prod : (∏ _i : Fin T, (M₀ : ℝ)) = C₀ * (M₀ : ℝ) ^ n := by
    dsimp [T, C₀]; simp [pow_add]
  apply tvDataRateImpossibilityWall (fun _ => hM₀) hα enc π τ x₀ δ B hδ
  refine ⟨T, ?_⟩
  have h1 : B * C₀ < P₀ * δ * (2 : ℝ) ^ n := by
    have hPδ : 0 < P₀ * δ := mul_pos hP₀pos hδ
    have := mul_lt_mul_of_pos_right hn hPδ
    rw [div_mul_cancel₀ (B * C₀) hPδ.ne'] at this
    linarith
  have hM₀n : 0 < (M₀ : ℝ) ^ n := pow_pos hM₀pos n
  calc B * (∏ _i : Fin T, (M₀ : ℝ))
      = (B * C₀) * (M₀ : ℝ) ^ n := by rw [hM₀prod]; ring
    _ < (P₀ * δ * (2 : ℝ) ^ n) * (M₀ : ℝ) ^ n := mul_lt_mul_of_pos_right h1 hM₀n
    _ = P₀ * (2 * (M₀ : ℝ)) ^ n * δ := by rw [mul_pow]; ring
    _ ≤ P₀ * (∏ i : Fin n, α (T₀ + i.val)) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTail hP₀pos.le) hδ.le
    _ = (∏ i : Fin T, α i.val) * δ := by rw [hProdSplit]

/-- Concrete accelerating-drift witness: `α t = (t + 2 : ℝ)` defeats every constant per-step
channel `M₀ ≥ 1` in finite time. -/
theorem factorialDriftFailsConstantChannel {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (enc : TimeVaryingEncoder (fun _ => M₀)) (π : TimeVaryingPolicy (fun _ => M₀))
    (τ : ℕ) (x₀ δ B : ℝ) (hδ : 0 < δ) :
    ∃ (T : ℕ) (x : ℝ), x₀ - δ ≤ x ∧ x ≤ x₀ + δ ∧
      B < |stateAt (fun t => (t + 2 : ℝ)) enc π τ x T| := by
  apply constantCapacityFailsAcceleratingDrift hM₀ (fun t => by positivity) _ enc π τ x₀ δ B hδ
  intro K
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge K
  refine ⟨T₀, fun t ht => ?_⟩
  have h1 : (T₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

/-! ## 4. Constructive Converses (Matching Capacity & Saturated Drift) -/

/-- Time-varying quantization radius at active step `k` (after the open-loop blackout `τ`). -/
noncomputable def tvQuantRadius (α : ℕ → ℝ) (M : ℕ → ℕ) (δ : ℝ) (τ k : ℕ) : ℝ :=
  (∏ i : Fin k, (α (τ + i.val) / (M (τ + i.val) : ℝ))) * δ

theorem tvQuantRadiusZero (α : ℕ → ℝ) (M : ℕ → ℕ) (δ : ℝ) (τ : ℕ) :
    tvQuantRadius α M δ τ 0 = δ := by
  simp [tvQuantRadius]

theorem tvQuantRadiusSucc (α : ℕ → ℝ) (M : ℕ → ℕ) (δ : ℝ) (τ k : ℕ) :
    tvQuantRadius α M δ τ (k + 1) =
      (α (τ + k) / (M (τ + k) : ℝ)) * tvQuantRadius α M δ τ k := by
  dsimp [tvQuantRadius]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

theorem tvQuantRadiusNonneg {α : ℕ → ℝ} {M : ℕ → ℕ} {δ : ℝ} {τ : ℕ}
    (hα : ∀ t, 0 ≤ α t) (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ tvQuantRadius α M δ τ k :=
  mul_nonneg (Finset.prod_nonneg fun i _ => div_nonneg (hα (τ + i.val)) (Nat.cast_nonneg _)) hδ

theorem tvQuantRadiusLe {α : ℕ → ℝ} {M : ℕ → ℕ} {δ : ℝ} {τ : ℕ}
    (hM : ∀ t, 1 ≤ M t) (hα : ∀ t, 0 ≤ α t) (hPace : ∀ t, τ ≤ t → α t ≤ (M t : ℝ))
    (hδ : 0 ≤ δ) (k : ℕ) :
    tvQuantRadius α M δ τ k ≤ δ := by
  have hProdLe : (∏ i : Fin k, (α (τ + i.val) / (M (τ + i.val) : ℝ))) ≤ 1 := by
    calc (∏ i : Fin k, (α (τ + i.val) / (M (τ + i.val) : ℝ)))
        ≤ ∏ _i : Fin k, (1 : ℝ) := Finset.prod_le_prod
            (fun i _ => div_nonneg (hα (τ + i.val)) (Nat.cast_nonneg _))
            (fun i _ => by
              have hMpos : (0 : ℝ) < (M (τ + i.val) : ℝ) :=
                by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM (τ + i.val)))
              exact (div_le_one hMpos).mpr (hPace (τ + i.val) (Nat.le_add_right τ i.val)))
      _ = 1 := by simp
  calc tvQuantRadius α M δ τ k
      ≤ 1 * δ := mul_le_mul_of_nonneg_right hProdLe hδ
    _ = δ := one_mul δ

/-- Action-labelled `Process` for the static time-varying uniform quantizer. For `s.t < τ` the
plant runs open-loop; for `s.t ≥ τ` the action carries the step-matched symbol in `Fin (M s.t)`. -/
noncomputable def tvQuantizerProcess (α : ℕ → ℝ) (M : ℕ → ℕ) (δ : ℝ) (τ : ℕ)
    (hM : ∀ t, 1 ≤ M t) : Process QuantizerState (Σ t : ℕ, Fin (M t)) where
  step s a s' :=
    ∃ ha1 : a.1 = s.t,
      if s.t < τ then
        a.2.val = 0 ∧
        s' = ⟨s.t + 1, α s.t * s.x, s.e⟩
      else
        let r := tvQuantRadius α M δ τ (s.t - τ)
        let d := binCenter (M s.t) r (ha1 ▸ a.2)
        let Pτ := ∏ i : Fin τ, α i.val
        (a.2 : ℕ) = (uniformBin (M s.t) (hM s.t) r s.e).val ∧
        s' = ⟨s.t + 1, α s.t * s.x - Pτ * α s.t * d, α s.t * (s.e - d)⟩

/-- Inductive invariant certifying the time-varying uniform quantizer. -/
def tvQuantizerInv (α : ℕ → ℝ) (M : ℕ → ℕ) (δ : ℝ) (τ : ℕ) (s : QuantizerState) : Prop :=
  if s.t ≤ τ then
    s.x = (∏ i : Fin s.t, α i.val) * s.e ∧ |s.e| ≤ δ
  else
    s.x = (∏ i : Fin τ, α i.val) * s.e ∧ |s.e| ≤ tvQuantRadius α M δ τ (s.t - τ)

/-- Helper: `binCenter` depends only on the natural-number index of the bin. -/
private theorem binCenterConcur {m : ℕ} (r : ℝ) {j₁ j₂ : Fin m} (h : j₁.val = j₂.val) :
    binCenter m r j₁ = binCenter m r j₂ := by
  have hj : j₁ = j₂ := Fin.ext h
  rw [hj]

/-- **Constructive time-varying uniform quantizer certificate.** Whenever `1 ≤ α t` for all `t`,
`α t ≤ (M t : ℝ)` for all `t ≥ τ`, and `(∏ i : Fin τ, α i.val) * δ ≤ B`, the static time-varying
uniform quantizer satisfies `Dao.Core.Kernel.Fixpoint.ViabilityCert`. -/
theorem tvUniformQuantizerViabilityCert {α : ℕ → ℝ} {M : ℕ → ℕ} {δ B : ℝ} {τ : ℕ}
    (hM : ∀ t, 1 ≤ M t) (hα1 : ∀ t, 1 ≤ α t)
    (hPace : ∀ t, τ ≤ t → α t ≤ (M t : ℝ)) (hδ : 0 ≤ δ)
    (hMargin : (∏ i : Fin τ, α i.val) * δ ≤ B) :
    ViabilityCert (tvQuantizerProcess α M δ τ hM) (fun s => |s.x| ≤ B)
      (tvQuantizerInv α M δ τ) := by
  have hαpos : ∀ t, 0 < α t := fun t => lt_of_lt_of_le zero_lt_one (hα1 t)
  have hProdMonotone : ∀ {a b : ℕ}, a ≤ b →
      (∏ i : Fin a, α i.val) ≤ (∏ i : Fin b, α i.val) := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Fin.prod_univ_add]
    have hTailGe1 : 1 ≤ ∏ i : Fin c, α (a + i.val) := by
      calc (1 : ℝ) = ∏ _i : Fin c, (1 : ℝ) := by simp
        _ ≤ ∏ i : Fin c, α (a + i.val) :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => hα1 (a + i.val))
    have hHeadNonneg : 0 ≤ ∏ i : Fin a, α i.val := Finset.prod_nonneg fun i _ => (hαpos i.val).le
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    calc (∏ i : Fin a, α i.val) = (∏ i : Fin a, α i.val) * 1 := (mul_one _).symm
      _ ≤ (∏ i : Fin a, α i.val) * (∏ i : Fin c, α (a + i.val)) :=
          mul_le_mul_of_nonneg_left hTailGe1 hHeadNonneg
  constructor
  · intro s hK
    dsimp [tvQuantizerInv] at hK
    by_cases hle : s.t ≤ τ
    · rw [if_pos hle] at hK
      have hPpos : 0 < ∏ i : Fin s.t, α i.val := Finset.prod_pos fun i _ => hαpos i.val
      rw [hK.1, abs_mul, abs_of_pos hPpos]
      calc (∏ i : Fin s.t, α i.val) * |s.e|
          ≤ (∏ i : Fin s.t, α i.val) * δ := mul_le_mul_of_nonneg_left hK.2 hPpos.le
        _ ≤ (∏ i : Fin τ, α i.val) * δ := mul_le_mul_of_nonneg_right (hProdMonotone hle) hδ
        _ ≤ B := hMargin
    · rw [if_neg hle] at hK
      have hPpos : 0 < ∏ i : Fin τ, α i.val := Finset.prod_pos fun i _ => hαpos i.val
      rw [hK.1, abs_mul, abs_of_pos hPpos]
      have hRadLe : tvQuantRadius α M δ τ (s.t - τ) ≤ δ :=
        tvQuantRadiusLe hM (fun t => (hαpos t).le) hPace hδ (s.t - τ)
      calc (∏ i : Fin τ, α i.val) * |s.e|
          ≤ (∏ i : Fin τ, α i.val) * tvQuantRadius α M δ τ (s.t - τ) :=
            mul_le_mul_of_nonneg_left hK.2 hPpos.le
        _ ≤ (∏ i : Fin τ, α i.val) * δ := mul_le_mul_of_nonneg_left hRadLe hPpos.le
        _ ≤ B := hMargin
  · intro s a s' hStep hK
    dsimp [tvQuantizerProcess] at hStep
    obtain ⟨ha1, hBranch⟩ := hStep
    dsimp [tvQuantizerInv] at hK ⊢
    by_cases hlt : s.t < τ
    · rw [if_pos hlt] at hBranch
      obtain ⟨_, rfl⟩ := hBranch
      rw [if_pos (Nat.le_of_lt hlt)] at hK
      rw [if_pos (Nat.succ_le_of_lt hlt)]
      exact ⟨by rw [hK.1, Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring, hK.2⟩
    · rw [if_neg hlt] at hBranch
      obtain ⟨haVal, rfl⟩ := hBranch
      have hge : τ ≤ s.t := Nat.le_of_not_lt hlt
      have hNotLe : ¬ (s.t + 1 ≤ τ) := by omega
      rw [if_neg hNotLe]
      have hState : s.x = (∏ i : Fin τ, α i.val) * s.e ∧
          |s.e| ≤ tvQuantRadius α M δ τ (s.t - τ) := by
        by_cases heq : s.t = τ
        · rw [if_pos (le_of_eq heq)] at hK
          subst heq
          simpa [tvQuantRadiusZero] using hK
        · rw [if_neg (by omega)] at hK
          exact hK
      refine ⟨by rw [hState.1]; ring, ?_⟩
      have hRnonneg : 0 ≤ tvQuantRadius α M δ τ (s.t - τ) :=
        tvQuantRadiusNonneg (fun t => (hαpos t).le) hδ (s.t - τ)
      have hErr := uniformQuantizerError (hM s.t) hRnonneg hState.2
      dsimp only
      have hCastVal : ((ha1 ▸ a.2 : Fin (M s.t)).val) = (a.2 : ℕ) := by
        cases a with
        | mk t σ =>
          dsimp only at ha1
          subst ha1
          rfl
      have hBinEq : binCenter (M s.t) (tvQuantRadius α M δ τ (s.t - τ)) (ha1 ▸ a.2) =
          binCenter (M s.t) (tvQuantRadius α M δ τ (s.t - τ))
            (uniformBin (M s.t) (hM s.t) (tvQuantRadius α M δ τ (s.t - τ)) s.e) := by
        apply binCenterConcur
        exact hCastVal.trans haVal
      rw [hBinEq]
      have hSubEq : s.t + 1 - τ = (s.t - τ) + 1 := by omega
      have hAddEq : τ + (s.t - τ) = s.t := by omega
      rw [hSubEq, abs_mul, abs_of_pos (hαpos s.t)]
      calc α s.t * |s.e - binCenter (M s.t) (tvQuantRadius α M δ τ (s.t - τ))
                (uniformBin (M s.t) (hM s.t) (tvQuantRadius α M δ τ (s.t - τ)) s.e)|
          ≤ α s.t * (tvQuantRadius α M δ τ (s.t - τ) / (M s.t : ℝ)) :=
            mul_le_mul_of_nonneg_left hErr (hαpos s.t).le
        _ = (α s.t / (M s.t : ℝ)) * tvQuantRadius α M δ τ (s.t - τ) := by ring
        _ = (α (τ + (s.t - τ)) / (M (τ + (s.t - τ)) : ℝ)) *
              tvQuantRadius α M δ τ (s.t - τ) := by rw [hAddEq]
        _ = tvQuantRadius α M δ τ ((s.t - τ) + 1) := (tvQuantRadiusSucc α M δ τ (s.t - τ)).symm

/-- **Matching-capacity viability kernel (works even for accelerating `α t`).** If `1 ≤ α t`,
`α t ≤ (M t : ℝ)` for all `t ≥ τ`, and `(∏ i : Fin τ, α i.val) * δ ≤ B`, then the static
time-varying uniform quantizer certifies `ViabilityKernel` and keeps `|s.x| ≤ B` for all reachable
states (including arbitrary `t : ℕ`). -/
theorem tvUniformQuantizerViable {α : ℕ → ℝ} {M : ℕ → ℕ} {δ B : ℝ} {τ : ℕ}
    (hM : ∀ t, 1 ≤ M t) (hα1 : ∀ t, 1 ≤ α t)
    (hPace : ∀ t, τ ≤ t → α t ≤ (M t : ℝ)) (hδ : 0 ≤ δ)
    (hMargin : (∏ i : Fin τ, α i.val) * δ ≤ B)
    {x₀ : ℝ} (hx₀ : |x₀| ≤ δ) :
    ViabilityKernel (tvQuantizerProcess α M δ τ hM) (fun s => |s.x| ≤ B) ⟨0, x₀, x₀⟩ ∧
    ∀ s, Reach (tvQuantizerProcess α M δ τ hM) ⟨0, x₀, x₀⟩ s → τ ≤ s.t →
      |s.x| ≤ (∏ i : Fin τ, α i.val) * tvQuantRadius α M δ τ (s.t - τ) := by
  have hCert := tvUniformQuantizerViabilityCert hM hα1 hPace hδ hMargin
  have hInit : tvQuantizerInv α M δ τ ⟨0, x₀, x₀⟩ := by
    simp [tvQuantizerInv, hx₀]
  have hαpos : ∀ t, 0 < α t := fun t => lt_of_lt_of_le zero_lt_one (hα1 t)
  refine ⟨hCert.kernel hInit, ?_⟩
  intro s hReach hge
  have hK : tvQuantizerInv α M δ τ s := hCert.closed.reach hReach hInit
  have hPpos : 0 < ∏ i : Fin τ, α i.val := Finset.prod_pos fun i _ => hαpos i.val
  dsimp [tvQuantizerInv] at hK
  by_cases heq : s.t = τ
  · rw [if_pos (le_of_eq heq)] at hK
    subst heq
    rw [hK.1, abs_mul, abs_of_pos hPpos, Nat.sub_self, tvQuantRadiusZero]
    exact mul_le_mul_of_nonneg_left hK.2 hPpos.le
  · rw [if_neg (by omega)] at hK
    rw [hK.1, abs_mul, abs_of_pos hPpos]
    exact mul_le_mul_of_nonneg_left hK.2 hPpos.le

/-- **Zero-bit viability under saturated cumulative drift.** If `∏ i : Fin T, α i.val ≤ S` for
all `T : ℕ` and `S * δ ≤ B`, then the trivial zero-bit channel `M t = 1` with zero control
`u_t = 0` keeps `|x_t| ≤ B` for every `t : ℕ` and every `x ∈ [-δ, δ]`. -/
theorem saturatedDriftViableWithZeroBits {α : ℕ → ℝ} {S δ B : ℝ}
    (hα : ∀ t, 0 < α t)
    (hSat : ∀ T : ℕ, (∏ i : Fin T, α i.val) ≤ S)
    (hMargin : S * δ ≤ B)
    (enc : TimeVaryingEncoder (fun _ => 1)) (τ : ℕ)
    {x : ℝ} (hx : |x| ≤ δ) (t : ℕ) :
    |stateAt α enc (fun _ _ => 0) τ x t| ≤ B := by
  have hExact : ∀ n : ℕ, stateAt α enc (fun _ _ => 0) τ x n = (∏ i : Fin n, α i.val) * x := by
    intro n
    induction n with
    | zero => simp [stateAtZero]
    | succ n ih =>
      rw [stateAtSucc, ih, Fin.prod_univ_castSucc]
      simp
      ring
  have hPpos : 0 < ∏ i : Fin t, α i.val := Finset.prod_pos fun i _ => hα i.val
  have hδ : 0 ≤ δ := le_trans (abs_nonneg x) hx
  rw [hExact t, abs_mul, abs_of_pos hPpos]
  calc (∏ i : Fin t, α i.val) * |x|
      ≤ (∏ i : Fin t, α i.val) * δ := mul_le_mul_of_nonneg_left hx hPpos.le
    _ ≤ S * δ := mul_le_mul_of_nonneg_right (hSat t) hδ
    _ ≤ B := hMargin

/-- Special case of `saturatedDriftViableWithZeroBits`: when `1 ≤ α t` for `t < T₀`,
`α t = 1` for `t ≥ T₀`, and `(∏ i : Fin T₀, α i.val) * δ ≤ B`, zero bits suffice forever. -/
theorem eventualUnitDriftViableWithZeroBits {α : ℕ → ℝ} {T₀ : ℕ} {δ B : ℝ}
    (hα1 : ∀ t, t < T₀ → 1 ≤ α t)
    (hUnit : ∀ t, T₀ ≤ t → α t = 1)
    (hMargin : (∏ i : Fin T₀, α i.val) * δ ≤ B)
    (enc : TimeVaryingEncoder (fun _ => 1)) (τ : ℕ)
    {x : ℝ} (hx : |x| ≤ δ) (t : ℕ) :
    |stateAt α enc (fun _ _ => 0) τ x t| ≤ B := by
  have hαpos : ∀ s, 0 < α s := by
    intro s
    by_cases hs : s < T₀
    · exact lt_of_lt_of_le zero_lt_one (hα1 s hs)
    · rw [hUnit s (Nat.le_of_not_lt hs)]; exact zero_lt_one
  have hSat : ∀ T : ℕ, (∏ i : Fin T, α i.val) ≤ ∏ i : Fin T₀, α i.val := by
    intro T
    by_cases hle : T ≤ T₀
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Fin.prod_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      have hTail : 1 ≤ ∏ i : Fin c, α (T + i.val) := by
        calc (1 : ℝ) = ∏ _i : Fin c, (1 : ℝ) := by simp
          _ ≤ ∏ i : Fin c, α (T + i.val) := by
              apply Finset.prod_le_prod (fun _ _ => zero_le_one)
              intro i _
              by_cases hi : T + i.val < T + c
              · exact hα1 _ hi
              · rw [hUnit _ (Nat.le_of_not_lt hi)]
      have hHead : 0 ≤ ∏ i : Fin T, α i.val := Finset.prod_nonneg fun i _ => (hαpos i.val).le
      calc (∏ i : Fin T, α i.val) = (∏ i : Fin T, α i.val) * 1 := (mul_one _).symm
        _ ≤ (∏ i : Fin T, α i.val) * (∏ i : Fin c, α (T + i.val)) :=
            mul_le_mul_of_nonneg_left hTail hHead
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
      rw [Fin.prod_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      have hTail : (∏ i : Fin c, α (T₀ + i.val)) = 1 :=
        Finset.prod_eq_one fun i _ => hUnit (T₀ + i.val) (Nat.le_add_right T₀ i.val)
      rw [hTail, mul_one]
  exact saturatedDriftViableWithZeroBits hαpos hSat hMargin enc τ hx t

/-! ## 5. Evaluative Non-Entailment -/

/-- The asymptotic time-varying rate-overflow predicate
`∀ C, ∃ T, C * ∏ M_i < ∏ α_i` does not depend on the declared viability bound `B`, so by
`Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` it cannot entail any choice of bound `B`. -/
theorem tvRateWallParamIndep :
    ParamIndep (fun (p : (ℕ → ℝ) × (ℕ → ℕ)) (_ : ℝ) =>
      ∀ C : ℝ, ∃ T : ℕ, C * (∏ i : Fin T, (p.2 i.val : ℝ)) < ∏ i : Fin T, p.1 i.val) ∧
    ¬ (∀ (p : (ℕ → ℝ) × (ℕ → ℕ)) (B : ℝ),
      (∀ C : ℝ, ∃ T : ℕ, C * (∏ i : Fin T, (p.2 i.val : ℝ)) < ∏ i : Fin T, p.1 i.val) →
      B ≤ 1) := by
  let R : (ℕ → ℝ) × (ℕ → ℕ) → Prop :=
    fun p => ∀ C : ℝ, ∃ T : ℕ, C * (∏ i : Fin T, (p.2 i.val : ℝ)) < ∏ i : Fin T, p.1 i.val
  have hInd : ParamIndep (fun p (_ : ℝ) => R p) := paramIndepOfDynamics R
  have hWitness : R (fun t => (t + 2 : ℝ), fun _ => 2) := by
    intro C
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((4 * C) / 6) (by norm_num : (1 : ℝ) < 2)
    refine ⟨2 + n, ?_⟩
    have hLhs : (∏ _i : Fin (2 + n), ((2 : ℕ) : ℝ)) = 4 * (2 : ℝ) ^ n := by
      simp [pow_add]; norm_num
    have hRhs : 6 * (4 : ℝ) ^ n ≤ ∏ i : Fin (2 + n), ((i.val : ℝ) + 2) := by
      rw [Fin.prod_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      have hHead : (∏ i : Fin 2, ((i.val : ℝ) + 2)) = 6 := by
        simp [Fin.prod_univ_two]; norm_num
      have hTail : (4 : ℝ) ^ n ≤ ∏ i : Fin n, (((2 + i.val : ℕ) : ℝ) + 2) := by
        calc (4 : ℝ) ^ n = ∏ _i : Fin n, (4 : ℝ) := by simp
          _ ≤ ∏ i : Fin n, (((2 + i.val : ℕ) : ℝ) + 2) :=
              Finset.prod_le_prod (fun _ _ => by norm_num)
                (fun i _ => by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val])
      rw [hHead]
      linarith
    have h1 : 4 * C < 6 * (2 : ℝ) ^ n := by
      have := mul_lt_mul_of_pos_right hn (by norm_num : (0 : ℝ) < 6)
      linarith
    have h2 : C * (4 * (2 : ℝ) ^ n) < 6 * (4 : ℝ) ^ n := by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have := mul_lt_mul_of_pos_right h1 h2n
      have hPow : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      linarith
    calc C * (∏ _i : Fin (2 + n), ((2 : ℕ) : ℝ))
        = C * (4 * (2 : ℝ) ^ n) := by rw [hLhs]
      _ < 6 * (4 : ℝ) ^ n := h2
      _ ≤ ∏ i : Fin (2 + n), ((i.val : ℝ) + 2) := hRhs
  exact ⟨hInd, hInd.cannotEntail (d := (fun t => (t + 2 : ℝ), fun _ => 2))
    (v := (1 : ℝ)) (v₀ := (10 : ℝ)) hWitness (by norm_num)⟩

end Dao.Analysis.Dynamics.TimeVaryingDataRate
