import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Dissipation.Deadlines
import Dao.Analysis.Dynamics.BandwidthDriftThreshold
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Causal Simulation Closure and Multivariate Data-Rate Phase Transition

**Main theorem.** `multivariateDataRateWall`: when `d` unstable linear modes
`x_{t+1} i = α i * x_t i + u_t i` (`1 < α i`) share a single `M`-symbol/step adaptive feedback
channel (`M ≥ 1`), whenever `(M : ℝ) < ∏ i : Fin d, α i`, no adaptive history-dependent encoder
and causal controller can keep every initial state in the box `∀ i, x₀ i - δ ≤ x i ∧ x i ≤ x₀ i + δ`
(`δ > 0`) inside the viability tube `∀ i, |x_t i| ≤ B` (`B > 0`).

This module establishes four connected results building on
`Dao.Analysis.Dynamics.BandwidthDriftThreshold`:

1. **Causal simulation closure (`quantizerRealizesClosedLoop`).** For actuation delay `τ ≥ 1`,
   `Dao.Analysis.Dynamics.BandwidthDriftThreshold.quantizerProcess` is realized step-for-step by an
   explicit adaptive encoder `quantizerEncoder` and causal policy `quantizerPolicy` whose
   `Dao.Analysis.Dynamics.BandwidthDriftThreshold.stateAt` trajectory matches the process state for
   every `t : ℕ`, with `quantizerPolicy` reading strictly the single symbol emitted `τ` steps
   earlier.
2. **Multivariate product-rate wall (`multivariateDataRateWall`,
   `multivariateSplitOrDoomedFiber`).** Using an elementary measure-free `d`-dimensional grid
   pigeonhole theorem (`pigeonholeBoxCover`) over the `M ^ T` transcripts, any channel with
   `(M : ℝ) < ∏ i, α i` forces divergence beyond `2 * B` along some coordinate, yielding either a
   doomed transcript fiber or a literal `Dao.Core.Kernel.FiniteLog.PrefixSplit`.
3. **Individually controllable, jointly escaping witness
   (`individuallyControllableJointlyEscapes`).** For `d = 2`, `α = ![2, 2]`, `M = 3`, `τ = 1`,
   `δ = 1`, `B = 2`, each coordinate alone is provably viable forever via
   `Dao.Analysis.Dynamics.BandwidthDriftThreshold.uniformQuantizerViable` (since `2 < 3`), yet no
   shared adaptive controller can keep both coordinates inside `[-2, 2]` (since `2 * 2 = 4 > 3`).
4. **Product quantizer achievability and parameter independence (`productQuantizerViable`,
   `multivariateRateWallParamIndep`).** Whenever `M` factors into per-coordinate budgets
   `∏ i, m i ≤ M` with `α i ≤ (m i : ℝ)` and `(α i) ^ τ * δ ≤ B`, a static product uniform quantizer
   certifies `Dao.Core.Kernel.Fixpoint.ViabilityKernel` for all time and contracts each coordinate
   by `(α i / m i) ^ (t - τ)`.

## Source → Transformation → Cost Ledger

- **Source (external freedom):** Initial box uncertainty `|x i - x₀ i| ≤ δ` (`δ > 0`) across `d`
  unstable modes `α i > 1`, a single shared `M`-symbol/step channel (`M ≥ 1`), causal delay `τ`,
  and declared tube bound `B > 0`.
- **Transformation:** An arbitrary adaptive encoder maps the full state history in `Fin d → ℝ` to
  `Fin M`, and an arbitrary causal policy maps the symbol history to a control vector in
  `Fin d → ℝ` (allowing arbitrary dynamic bit allocation across coordinates).
- **Cost:** Each step supplies at most `M` distinct symbols, splitting `T`-step futures into at
  most `M ^ T` transcripts, while box volume expands by `(∏ i, α i) ^ T`. When
  `(M : ℝ) < ∏ i, α i`, no dynamic allocation prevents some coordinate from escaping `[-B, B]`.

## Dumb-Baseline Check

Below the product threshold (`(M : ℝ) < ∏ i, α i`), even full history-dependent dynamic bit
allocation across all coordinates fails the pigeonhole wall. Above a factorized threshold
(`∏ i, m i ≤ M`, `α i < (m i : ℝ)`, `(α i) ^ τ * δ ≤ B`), a dumb static product uniform quantizer
with fixed per-coordinate bins and zero adaptation keeps all coordinates inside `[-B, B]` forever
and drives every coordinate exponentially to `0`.

## Assumes / Does Not Show

- Assumes deterministic decoupled diagonal linear dynamics `x_{t+1} i = α i * x_t i + u_t i`,
  noiseless `M`-symbol feedback, and exact causal delay `τ`.
- In `quantizerRealizesClosedLoop`, because the scalar plant is deterministic without process
  noise, `quantizerEncoder` computes `quantErrSeq` from `x₀ = xs 0`; `quantizerPolicy` still reads
  strictly the single delayed symbol `ws (t - τ)`.
- Does not model process noise, packet drops, or cross-coordinate coupling (`验 ⊭`).
- Does not determine which viability tube `B` humans ought to require (`独 ⊭`; see
  `multivariateRateWallParamIndep`).
-/

namespace Dao.Analysis.Dynamics.MultivariateDataRateWall

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Dissipation.Deadlines
open Dao.Analysis.Dynamics.BandwidthDriftThreshold

/-! ## 1. Causal Simulation Closure for `quantizerProcess` (`τ ≥ 1`) -/

/-- Closed-loop initial state `xs 0 = x` is preserved at every step `t`. -/
theorem closedLoopPairInit {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) : ∀ t : ℕ, (closedLoopPair α enc π τ x t).1 ⟨0, Nat.zero_lt_succ t⟩ = x
  | 0 => rfl
  | t + 1 => by
    simp only [closedLoopPair]
    have hEq : (⟨0, Nat.zero_lt_succ (t + 1)⟩ : Fin (t + 2)) =
        (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1)).castSucc := rfl
    rw [hEq, Fin.snoc_castSucc]
    exact closedLoopPairInit α enc π τ x t

/-- The `k`-th symbol in any `T`-step transcript (`k < T`) is the symbol emitted by `enc k` on the
prefix state history of length `k + 1`. -/
theorem transcriptAt {M : ℕ} (α : ℝ) (enc : AdaptiveEncoder M) (π : CausalPolicy M)
    (τ : ℕ) (x : ℝ) : ∀ {k T : ℕ} (hk : k < T),
    transcript α enc π τ T x ⟨k, hk⟩ = enc k (closedLoopPair α enc π τ x k).1
  | k, 0, hk => absurd hk (Nat.not_lt_zero k)
  | k, T + 1, hk => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · have hEq : (⟨k, hk⟩ : Fin (T + 1)) = (⟨k, hlt⟩ : Fin T).castSucc := rfl
      rw [hEq, transcriptCastSucc]
      exact transcriptAt α enc π τ x hlt
    · have hEq : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hEq]
      simp only [transcript, closedLoopPair]
      exact Fin.snoc_last _ _

/-- Deterministic quantization residual sequence `e_k` for the static uniform quantizer starting
from initial state `x₀`. -/
noncomputable def quantErrSeq (α δ : ℝ) (M : ℕ) (hM : 1 ≤ M) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 =>
    let e := quantErrSeq α δ M hM x₀ k
    let d := binCenter M (quantRadius α M δ k) (uniformBin M hM (quantRadius α M δ k) e)
    α * (e - d)

/-- Deterministic trajectory of `quantizerProcess` starting from `⟨0, x₀, x₀⟩`. -/
noncomputable def quantizerStateSeq (α δ : ℝ) (M τ : ℕ) (hM : 1 ≤ M) (x₀ : ℝ) :
    ℕ → QuantizerState
  | 0 => ⟨0, x₀, x₀⟩
  | t + 1 =>
    let s := quantizerStateSeq α δ M τ hM x₀ t
    if t < τ then
      ⟨t + 1, α * s.x, s.e⟩
    else
      let k := t - τ
      let d := binCenter M (quantRadius α M δ k) (uniformBin M hM (quantRadius α M δ k) s.e)
      ⟨t + 1, α * s.x - α ^ (τ + 1) * d, α * (s.e - d)⟩

@[simp]
theorem quantizerStateSeq_t (α δ : ℝ) (M τ : ℕ) (hM : 1 ≤ M) (x₀ : ℝ) :
    ∀ t : ℕ, (quantizerStateSeq α δ M τ hM x₀ t).t = t
  | 0 => rfl
  | t + 1 => by
    simp only [quantizerStateSeq]
    split_ifs <;> rfl

theorem quantizerStateSeq_e (α δ : ℝ) (M τ : ℕ) (hM : 1 ≤ M) (x₀ : ℝ) :
    ∀ t : ℕ, (quantizerStateSeq α δ M τ hM x₀ t).e = quantErrSeq α δ M hM x₀ (t - τ)
  | 0 => by simp [quantizerStateSeq, quantErrSeq]
  | t + 1 => by
    simp only [quantizerStateSeq]
    by_cases hlt : t < τ
    · rw [if_pos hlt]
      have h1 : t - τ = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
      have h2 : t + 1 - τ = 0 := Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hlt)
      rw [h2, ← h1]
      exact quantizerStateSeq_e α δ M τ hM x₀ t
    · rw [if_neg hlt]
      have hge : τ ≤ t := Nat.le_of_not_lt hlt
      have hSub : t + 1 - τ = (t - τ) + 1 := by omega
      rw [hSub, quantErrSeq]
      dsimp only
      rw [quantizerStateSeq_e α δ M τ hM x₀ t]

/-- Append one step to a `Trace`. -/
private theorem traceSnoc {S A : Type*} {P : Process S A} {s t u : S} {as : List A} {a : A}
    (hTr : Trace P s as t) (hStep : P.step t a u) : Trace P s (as ++ [a]) u := by
  induction hTr with
  | nil _ => exact .cons hStep (.nil _)
  | cons h _ ih => exact .cons h (ih hStep)

/-- Every state of `quantizerStateSeq` is reached by `quantizerProcess` from `⟨0, x₀, x₀⟩`. -/
theorem quantizerStateSeqReach (α δ : ℝ) (M τ : ℕ) (hM : 1 ≤ M) (x₀ : ℝ) :
    ∀ t : ℕ, Reach (quantizerProcess α δ M τ hM) ⟨0, x₀, x₀⟩ (quantizerStateSeq α δ M τ hM x₀ t)
  | 0 => ⟨[], .nil _⟩
  | t + 1 => by
    obtain ⟨as, hTr⟩ := quantizerStateSeqReach α δ M τ hM x₀ t
    let s := quantizerStateSeq α δ M τ hM x₀ t
    have hst : s.t = t := quantizerStateSeq_t α δ M τ hM x₀ t
    by_cases hlt : t < τ
    · let a : Fin M := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM⟩
      have hStep : (quantizerProcess α δ M τ hM).step s a (quantizerStateSeq α δ M τ hM x₀ (t + 1)) := by
        simp only [quantizerProcess, hst, hlt, if_true, quantizerStateSeq, s, a]
        exact ⟨trivial, trivial⟩
      exact ⟨as ++ [a], traceSnoc hTr hStep⟩
    · let a : Fin M := uniformBin M hM (quantRadius α M δ (t - τ)) s.e
      have hStep : (quantizerProcess α δ M τ hM).step s a (quantizerStateSeq α δ M τ hM x₀ (t + 1)) := by
        simp only [quantizerProcess, hst, hlt, if_false, quantizerStateSeq, s, a]
        exact ⟨trivial, trivial⟩
      exact ⟨as ++ [a], traceSnoc hTr hStep⟩

/-- `quantizerProcess` is deterministic: every reachable state equals `quantizerStateSeq` at its
time index `s.t`. -/
theorem quantizerProcessReachEq (α δ : ℝ) (M τ : ℕ) (hM : 1 ≤ M) (x₀ : ℝ)
    {s : QuantizerState} (hReach : Reach (quantizerProcess α δ M τ hM) ⟨0, x₀, x₀⟩ s) :
    s = quantizerStateSeq α δ M τ hM x₀ s.t := by
  obtain ⟨as, hTr⟩ := hReach
  have hDet : ∀ {u v : QuantizerState} {bs : List (Fin M)},
      Trace (quantizerProcess α δ M τ hM) u bs v →
      ∀ n : ℕ, u = quantizerStateSeq α δ M τ hM x₀ n →
      v = quantizerStateSeq α δ M τ hM x₀ v.t := by
    intro u v bs hT
    induction hT with
    | nil s₀ =>
      intro n hu
      have hnt : s₀.t = n := by rw [hu, quantizerStateSeq_t]
      rw [hnt]; exact hu
    | @cons p q r a rest hStep _ ih =>
      intro n hp
      apply ih (n + 1)
      have hpn : p.t = n := by rw [hp, quantizerStateSeq_t]
      dsimp [quantizerProcess] at hStep
      by_cases hlt : p.t < τ
      · rw [if_pos hlt] at hStep
        rw [hStep.2, hp]
        have hlt' : n < τ := hpn ▸ hlt
        simp only [quantizerStateSeq, hlt', if_true, quantizerStateSeq_t]
      · rw [if_neg hlt] at hStep
        rw [hStep.2, hStep.1, hp]
        have hlt' : ¬ n < τ := hpn ▸ hlt
        simp only [quantizerStateSeq, hlt', if_false, quantizerStateSeq_t]
  exact hDet hTr 0 rfl

/-- Explicit adaptive encoder realizing `quantizerProcess`: at step `k`, it quantizes residual
`quantErrSeq α δ M hM x₀ k` into `Fin M`. -/
noncomputable def quantizerEncoder (α δ : ℝ) (M : ℕ) (hM : 1 ≤ M) : AdaptiveEncoder M :=
  fun k xs =>
    let x₀ := xs ⟨0, Nat.zero_lt_succ k⟩
    uniformBin M hM (quantRadius α M δ k) (quantErrSeq α δ M hM x₀ k)

/-- Explicit causal policy realizing `quantizerProcess` for delay `τ ≥ 1`: at step `t ≥ τ`, it
reads strictly the single symbol `ws ⟨t - τ, _⟩` emitted `τ` steps earlier. -/
noncomputable def quantizerPolicy (α δ : ℝ) (M τ : ℕ) : CausalPolicy M :=
  fun t ws =>
    if h : t - τ < t then
      - α ^ (τ + 1) * binCenter M (quantRadius α M δ (t - τ)) (ws ⟨t - τ, h⟩)
    else 0

/-- **Causal simulation closure.** For every delay `τ ≥ 1`, the static uniform quantizer process
`quantizerProcess` is literally realized by `(quantizerEncoder, quantizerPolicy)`: for every time
`t : ℕ`, the closed-loop state `stateAt` coincides with `(quantizerStateSeq ... t).x`, every
reachable process state `s` satisfies `s.x = stateAt ... s.t`, and every symbol read by
`quantizerPolicy` at step `t ≥ τ` is the symbol emitted at step `t - τ`. -/
theorem quantizerRealizesClosedLoop {M τ : ℕ} (hM : 1 ≤ M) (hτ : 1 ≤ τ)
    (α δ x₀ : ℝ) :
    let enc := quantizerEncoder α δ M hM
    let π := quantizerPolicy α δ M τ
    (∀ t : ℕ,
      stateAt α enc π τ x₀ t = (quantizerStateSeq α δ M τ hM x₀ t).x) ∧
    (∀ s : QuantizerState,
      Reach (quantizerProcess α δ M τ hM) ⟨0, x₀, x₀⟩ s →
      s.x = stateAt α enc π τ x₀ s.t ∧
      s.e = quantErrSeq α δ M hM x₀ (s.t - τ)) ∧
    (∀ t : ℕ, τ ≤ t →
      π t (transcript α enc π τ t x₀) =
        - α ^ (τ + 1) *
          binCenter M (quantRadius α M δ (t - τ))
            (uniformBin M hM (quantRadius α M δ (t - τ)) (quantErrSeq α δ M hM x₀ (t - τ)))) := by
  intro enc π
  have hPolicy : ∀ t : ℕ, τ ≤ t →
      π t (transcript α enc π τ t x₀) =
        - α ^ (τ + 1) *
          binCenter M (quantRadius α M δ (t - τ))
            (uniformBin M hM (quantRadius α M δ (t - τ)) (quantErrSeq α δ M hM x₀ (t - τ))) := by
    intro t ht
    have hlt : t - τ < t := Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hτ ht))
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
    simp only [π, quantizerPolicy, hlt, dite_true]
    rw [transcriptAt α enc π τ x₀ hlt]
    simp only [enc, quantizerEncoder, closedLoopPairInit]
  have hState : ∀ t : ℕ, stateAt α enc π τ x₀ t = (quantizerStateSeq α δ M τ hM x₀ t).x := by
    intro t
    induction t with
    | zero => simp [stateAtZero, quantizerStateSeq]
    | succ t ih =>
      rw [stateAtSucc, ih]
      simp only [quantizerStateSeq]
      by_cases hlt : t < τ
      · simp [hlt]
      · have hge : τ ≤ t := Nat.le_of_not_lt hlt
        rw [if_neg hlt, if_neg hlt, hPolicy t hge]
        dsimp only
        rw [quantizerStateSeq_e α δ M τ hM x₀ t]
        ring
  refine ⟨hState, ?_, hPolicy⟩
  intro s hReach
  have hEq := quantizerProcessReachEq α δ M τ hM x₀ hReach
  constructor
  · rw [hState s.t, ← hEq]
  · rw [← quantizerStateSeq_e α δ M τ hM x₀ s.t, ← hEq]

/-- Direct closed-loop viability corollary transferring `uniformQuantizerViable` to the actual
`(AdaptiveEncoder, CausalPolicy)` trajectory `stateAt`. -/
theorem quantizerClosedLoopViable {M τ : ℕ} (hM : 1 ≤ M) (hτ : 1 ≤ τ) {α δ B x₀ : ℝ}
    (hα1 : 1 ≤ α) (hRate : α ≤ (M : ℝ)) (hδ : 0 ≤ δ) (hMargin : α ^ τ * δ ≤ B)
    (hx₀ : |x₀| ≤ δ) :
    let enc := quantizerEncoder α δ M hM
    let π := quantizerPolicy α δ M τ
    (∀ t : ℕ, |stateAt α enc π τ x₀ t| ≤ B) ∧
    (∀ t : ℕ, τ ≤ t → |stateAt α enc π τ x₀ t| ≤ α ^ τ * (α / (M : ℝ)) ^ (t - τ) * δ) := by
  intro enc π
  obtain ⟨hViab, hContr⟩ := uniformQuantizerViable hM hα1 hRate hδ hMargin hx₀
  obtain ⟨hState, _, _⟩ := quantizerRealizesClosedLoop hM hτ α δ x₀
  constructor
  · intro t
    rw [hState t]
    exact hViab (quantizerStateSeq α δ M τ hM x₀ t) (quantizerStateSeqReach α δ M τ hM x₀ t)
  · intro t ht
    rw [hState t]
    have h := hContr (quantizerStateSeq α δ M τ hM x₀ t)
      (quantizerStateSeqReach α δ M τ hM x₀ t) (by simpa using ht)
    simpa using h

/-! ## 2. Multivariate Plant & Measure-Free Product-Rate Impossibility Wall -/

/-- Adaptive history-dependent encoder mapping a `d`-dimensional state history to a single shared
channel symbol in `Fin M`. -/
def MultiEncoder (d M : ℕ) := (t : ℕ) → (Fin (t + 1) → Fin d → ℝ) → Fin M

/-- Causal history-dependent controller reading the shared `Fin M` transcript and emitting a
`d`-dimensional actuation vector (allowing arbitrary dynamic bit allocation across coordinates). -/
def MultiPolicy (d M : ℕ) := (t : ℕ) → (Fin t → Fin M) → (Fin d → ℝ)

/-- Closed-loop state history and shared symbol transcript for `d` decoupled unstable modes
`x_{t+1} i = α i * x_t i + u_t i` under delay `τ`. -/
noncomputable def multiClosedLoopPair {d M : ℕ} (α : Fin d → ℝ) (enc : MultiEncoder d M)
    (π : MultiPolicy d M) (τ : ℕ) (x : Fin d → ℝ) :
    (t : ℕ) → (Fin (t + 1) → Fin d → ℝ) × (Fin t → Fin M)
  | 0 => (fun _ => x, Fin.elim0)
  | t + 1 =>
    let (xs, ws) := multiClosedLoopPair α enc π τ x t
    let σ : Fin M := enc t xs
    let ws' : Fin (t + 1) → Fin M := Fin.snoc ws σ
    let u : Fin d → ℝ := if t < τ then fun _ => 0 else π t ws
    let xNext : Fin d → ℝ := fun i => α i * xs ⟨t, Nat.lt_succ_self t⟩ i + u i
    (Fin.snoc xs xNext, ws')

/-- Multivariate plant state `x_t : Fin d → ℝ`. -/
noncomputable def multiStateAt {d M : ℕ} (α : Fin d → ℝ) (enc : MultiEncoder d M)
    (π : MultiPolicy d M) (τ : ℕ) (x : Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  (multiClosedLoopPair α enc π τ x t).1 ⟨t, Nat.lt_succ_self t⟩

/-- Shared symbol transcript of length `T` emitted by `enc`. -/
noncomputable def multiTranscript {d M : ℕ} (α : Fin d → ℝ) (enc : MultiEncoder d M)
    (π : MultiPolicy d M) (τ T : ℕ) (x : Fin d → ℝ) : Fin T → Fin M :=
  (multiClosedLoopPair α enc π τ x T).2

@[simp]
theorem multiStateAtZero {d M : ℕ} (α : Fin d → ℝ) (enc : MultiEncoder d M)
    (π : MultiPolicy d M) (τ : ℕ) (x : Fin d → ℝ) :
    multiStateAt α enc π τ x 0 = x := rfl

theorem multiStateAtSucc {d M : ℕ} (α : Fin d → ℝ) (enc : MultiEncoder d M)
    (π : MultiPolicy d M) (τ : ℕ) (x : Fin d → ℝ) (t : ℕ) (i : Fin d) :
    multiStateAt α enc π τ x (t + 1) i =
      α i * multiStateAt α enc π τ x t i +
        (if t < τ then 0 else π t (multiTranscript α enc π τ t x) i) := by
  simp only [multiStateAt, multiTranscript, multiClosedLoopPair]
  change Fin.snoc (α := fun _ => Fin d → ℝ) _ _ (Fin.last (t + 1)) i = _
  rw [Fin.snoc_last]
  split_ifs <;> rfl

theorem multiTranscriptCastSucc {d M : ℕ} (α : Fin d → ℝ) (enc : MultiEncoder d M)
    (π : MultiPolicy d M) (τ t : ℕ) (x : Fin d → ℝ) (i : Fin t) :
    multiTranscript α enc π τ (t + 1) x i.castSucc = multiTranscript α enc π τ t x i := by
  simp [multiTranscript, multiClosedLoopPair, Fin.snoc_castSucc]

theorem multiTranscriptEqOfLe {d M : ℕ} {α : Fin d → ℝ} {enc : MultiEncoder d M}
    {π : MultiPolicy d M} {τ : ℕ} {x y : Fin d → ℝ} : ∀ {t T : ℕ}, t ≤ T →
      multiTranscript α enc π τ T x = multiTranscript α enc π τ T y →
      multiTranscript α enc π τ t x = multiTranscript α enc π τ t y
  | t, T, hle, hEq => by
    induction T with
    | zero =>
      have ht : t = 0 := Nat.eq_zero_of_le_zero hle
      subst ht; rfl
    | succ T ih =>
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · have hPrev : multiTranscript α enc π τ T x = multiTranscript α enc π τ T y := by
          funext i
          have h := congrFun hEq i.castSucc
          rw [multiTranscriptCastSucc, multiTranscriptCastSucc] at h
          exact h
        exact ih (Nat.le_of_lt_succ hlt) hPrev
      · exact hEq

/-- **Coordinatewise affine divergence under shared transcripts.** Identical `T`-step transcripts
produce identical control vectors at every step `t < T`, multiplying separation in each mode `i`
by exactly `(α i) ^ T`. -/
theorem multiStateDiffOfTranscriptEq {d M : ℕ} {α : Fin d → ℝ} {enc : MultiEncoder d M}
    {π : MultiPolicy d M} {τ : ℕ} {x y : Fin d → ℝ} : ∀ {T : ℕ},
      multiTranscript α enc π τ T x = multiTranscript α enc π τ T y →
      ∀ i : Fin d,
        multiStateAt α enc π τ x T i - multiStateAt α enc π τ y T i =
          (α i) ^ T * (x i - y i)
  | 0, _, i => by simp [multiStateAtZero]
  | T + 1, hEq, i => by
    have hPrev := multiTranscriptEqOfLe (Nat.le_succ T) hEq
    have ih := multiStateDiffOfTranscriptEq (T := T) hPrev i
    rw [multiStateAtSucc, multiStateAtSucc, hPrev]
    calc (α i * multiStateAt α enc π τ x T i +
            (if T < τ then 0 else π T (multiTranscript α enc π τ T y) i)) -
           (α i * multiStateAt α enc π τ y T i +
            (if T < τ then 0 else π T (multiTranscript α enc π τ T y) i))
        = α i * (multiStateAt α enc π τ x T i - multiStateAt α enc π τ y T i) := by ring
      _ = α i * ((α i) ^ T * (x i - y i)) := by rw [ih]
      _ = (α i) ^ (T + 1) * (x i - y i) := by ring

/-- **Measure-free `d`-dimensional grid pigeonhole.** Any `K`-coloring of the closed box
`∏ i, [x₀ i - δ, x₀ i + δ]` (`δ > 0`) with grid subdivisions `n i ≥ 1` satisfying
`K < ∏ i, (n i + 1)` contains two points sharing the same color separated by at least `2 * δ / n i`
along some coordinate `i`. -/
theorem pigeonholeBoxCover {d K : ℕ} {x₀ : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (n : Fin d → ℕ) (hn : ∀ i, 1 ≤ n i) (hCard : K < ∏ i : Fin d, (n i + 1))
    (color : (Fin d → ℝ) → Fin K) :
    ∃ (x y : Fin d → ℝ) (i : Fin d),
      (∀ j, x₀ j - δ ≤ x j ∧ x j ≤ x₀ j + δ) ∧
      (∀ j, x₀ j - δ ≤ y j ∧ y j ≤ x₀ j + δ) ∧
      color x = color y ∧
      2 * δ / (n i : ℝ) ≤ |x i - y i| := by
  let step : Fin d → ℝ := fun j => 2 * δ / (n j : ℝ)
  have hstep_pos : ∀ j, 0 < step j := fun j =>
    div_pos (by linarith) (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hn j)))
  let pt : (∀ j : Fin d, Fin (n j + 1)) → (Fin d → ℝ) :=
    fun idx j => x₀ j - δ + ((idx j).val : ℝ) * step j
  have hpt_bounds : ∀ (idx : ∀ j : Fin d, Fin (n j + 1)) (j : Fin d),
      x₀ j - δ ≤ pt idx j ∧ pt idx j ≤ x₀ j + δ := by
    intro idx j
    have hnj_pos : (0 : ℝ) < (n j : ℝ) :=
      by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hn j))
    have hle : ((idx j).val : ℝ) ≤ (n j : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ (idx j).isLt)
    constructor
    · have : 0 ≤ ((idx j).val : ℝ) * step j :=
        mul_nonneg (Nat.cast_nonneg _) (hstep_pos j).le
      dsimp [pt]; linarith
    · have hmul : ((idx j).val : ℝ) * step j ≤ (n j : ℝ) * step j :=
        mul_le_mul_of_nonneg_right hle (hstep_pos j).le
      have hProd : (n j : ℝ) * step j = 2 * δ := by
        dsimp [step]; field_simp [hnj_pos.ne']
      dsimp [pt]; linarith
  have hFCard : Fintype.card (Fin K) < Fintype.card (∀ j : Fin d, Fin (n j + 1)) := by
    simpa [Fintype.card_pi] using hCard
  obtain ⟨a, b, hne, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun idx => color (pt idx)) hFCard
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hDiff : 1 ≤ |((a i).val : ℝ) - ((b i).val : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have h1 : ((a i).val : ℝ) + 1 ≤ ((b i).val : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h1 : ((b i).val : ℝ) + 1 ≤ ((a i).val : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨pt a, pt b, i, hpt_bounds a, hpt_bounds b, hEq, ?_⟩
  have hSub : pt a i - pt b i = (((a i).val : ℝ) - ((b i).val : ℝ)) * step i := by
    dsimp [pt]; ring
  rw [hSub, abs_mul, abs_of_pos (hstep_pos i)]
  calc step i = 1 * step i := (one_mul _).symm
    _ ≤ |((a i).val : ℝ) - ((b i).val : ℝ)| * step i :=
      mul_le_mul_of_nonneg_right hDiff (hstep_pos i).le

/-- **Multivariate product-rate impossibility pair.** Whenever `(M : ℝ) < ∏ i, α i` with `1 < α i`
and `M ≥ 1`, any adaptive encoder and causal policy sharing that single `M`-symbol channel leaves
some pair of initial states sharing a `T`-step transcript separated by more than `2 * B` along some
coordinate `i`. -/
theorem multivariateDataRatePair {d M : ℕ} (hM : 1 ≤ M) {α : Fin d → ℝ}
    (hα : ∀ i, 1 < α i) (hRate : (M : ℝ) < ∏ i : Fin d, α i)
    (enc : MultiEncoder d M) (π : MultiPolicy d M) (τ : ℕ)
    (x₀ : Fin d → ℝ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (T : ℕ) (x y : Fin d → ℝ) (i : Fin d),
      (∀ j, x₀ j - δ ≤ x j ∧ x j ≤ x₀ j + δ) ∧
      (∀ j, x₀ j - δ ≤ y j ∧ y j ≤ x₀ j + δ) ∧
      multiTranscript α enc π τ T x = multiTranscript α enc π τ T y ∧
      2 * B < |multiStateAt α enc π τ x T i - multiStateAt α enc π τ y T i| ∧
      (B < |multiStateAt α enc π τ x T i| ∨ B < |multiStateAt α enc π τ y T i|) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hProdPos : 0 < ∏ i : Fin d, α i :=
    Finset.prod_pos fun i _ => lt_trans zero_lt_one (hα i)
  have hRatio : 1 < (∏ i : Fin d, α i) / (M : ℝ) := (one_lt_div hMpos).mpr hRate
  obtain ⟨T0, hT0⟩ := pow_unbounded_of_one_lt ((B / δ) ^ d) hRatio
  have hCoordT : ∀ i : Fin d, ∃ Ti : ℕ, 1 < (α i) ^ Ti * (δ / B) := by
    intro i
    obtain ⟨Ti, hTi⟩ := pow_unbounded_of_one_lt (B / δ) (hα i)
    refine ⟨Ti, ?_⟩
    have hPos : 0 < δ / B := div_pos hδ hB
    have hMul := mul_lt_mul_of_pos_right hTi hPos
    rwa [show (B / δ) * (δ / B) = 1 by field_simp [hδ.ne', hB.ne']] at hMul
  choose Tc hTc using hCoordT
  let T : ℕ := max T0 (Finset.univ.sup Tc)
  have hT_ge0 : T0 ≤ T := le_max_left _ _
  have hT_gec : ∀ i : Fin d, Tc i ≤ T := fun i =>
    le_trans (Finset.le_sup (f := Tc) (Finset.mem_univ i)) (le_max_right _ _)
  let r : Fin d → ℝ := fun i => (α i) ^ T * (δ / B)
  have hr_gt1 : ∀ i : Fin d, 1 < r i := fun i => by
    have hpow : (α i) ^ (Tc i) ≤ (α i) ^ T := pow_le_pow_right₀ (hα i).le (hT_gec i)
    exact lt_of_lt_of_le (hTc i) (mul_le_mul_of_nonneg_right hpow (div_pos hδ hB).le)
  let n : Fin d → ℕ := fun i => ⌈r i⌉₊ - 1
  have hn_pos : ∀ i : Fin d, 1 ≤ n i := fun i => by
    have hceil : 2 ≤ ⌈r i⌉₊ := by
      have h1 : 1 < ⌈r i⌉₊ := Nat.lt_ceil.mpr (by simpa using hr_gt1 i)
      omega
    dsimp [n]; omega
  have hn_lt : ∀ i : Fin d, (n i : ℝ) < r i := fun i => by
    have hceil_pos : 1 ≤ ⌈r i⌉₊ := by
      have := hn_pos i; dsimp [n] at this; omega
    have hlt : n i < ⌈r i⌉₊ := by dsimp [n]; omega
    exact Nat.lt_ceil.mp hlt
  have hProdBound : (M : ℝ) ^ T < ∏ i : Fin d, ((n i + 1 : ℕ) : ℝ) := by
    have hPowGrowth : (B / δ) ^ d < ((∏ i : Fin d, α i) / (M : ℝ)) ^ T :=
      lt_of_lt_of_le hT0 (pow_le_pow_right₀ hRatio.le hT_ge0)
    have hClear : (M : ℝ) ^ T < (∏ i : Fin d, α i) ^ T * (δ / B) ^ d := by
      have hMTpos : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMpos T
      have hDBpos : (0 : ℝ) < (δ / B) ^ d := pow_pos (div_pos hδ hB) d
      have h1 := mul_lt_mul_of_pos_right hPowGrowth (mul_pos hMTpos hDBpos)
      rw [div_pow (∏ i : Fin d, α i) (M : ℝ) T] at h1
      have hLHS : (B / δ) ^ d * ((M : ℝ) ^ T * (δ / B) ^ d) = (M : ℝ) ^ T := by
        have hInv : (B / δ) ^ d * (δ / B) ^ d = 1 := by
          rw [← mul_pow]; simp [show (B / δ) * (δ / B) = 1 by field_simp [hδ.ne', hB.ne']]
        calc (B / δ) ^ d * ((M : ℝ) ^ T * (δ / B) ^ d)
            = (M : ℝ) ^ T * ((B / δ) ^ d * (δ / B) ^ d) := by ring
          _ = (M : ℝ) ^ T := by rw [hInv, mul_one]
      have hRHS : (∏ i : Fin d, α i) ^ T / (M : ℝ) ^ T * ((M : ℝ) ^ T * (δ / B) ^ d) =
          (∏ i : Fin d, α i) ^ T * (δ / B) ^ d := by
        field_simp [hMTpos.ne']
      rwa [hLHS, hRHS] at h1
    have hProdEq : (∏ i : Fin d, α i) ^ T * (δ / B) ^ d = ∏ i : Fin d, r i := by
      dsimp [r]
      rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const, Finset.card_fin]
    have hLeCeil : ∏ i : Fin d, r i ≤ ∏ i : Fin d, ((n i + 1 : ℕ) : ℝ) := by
      apply Finset.prod_le_prod
      · intro i _; linarith [hr_gt1 i]
      · intro i _
        have hceil_pos : 1 ≤ ⌈r i⌉₊ := by
          have := hn_pos i; dsimp [n] at this; omega
        have hEq : n i + 1 = ⌈r i⌉₊ := by dsimp [n]; omega
        rw [hEq]
        exact Nat.le_ceil (r i)
    exact lt_of_lt_of_le (hProdEq ▸ hClear) hLeCeil
  have hCardNat : M ^ T < ∏ i : Fin d, (n i + 1) := by
    exact_mod_cast hProdBound
  have hCardEq : Fintype.card (Fin T → Fin M) = M ^ T := by simp
  let equiv : (Fin T → Fin M) ≃ Fin (M ^ T) := Fintype.equivFinOfCardEq hCardEq
  obtain ⟨x, y, i, hxB, hyB, hCol, hSep⟩ :=
    pigeonholeBoxCover hδ n hn_pos hCardNat (fun z => equiv (multiTranscript α enc π τ T z))
  have hTrEq : multiTranscript α enc π τ T x = multiTranscript α enc π τ T y := equiv.injective hCol
  have hDiff := multiStateDiffOfTranscriptEq hTrEq i
  have hαpos : 0 < α i := lt_trans zero_lt_one (hα i)
  have hni_pos : (0 : ℝ) < (n i : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hn_pos i))
  have hGap : 2 * B < |multiStateAt α enc π τ x T i - multiStateAt α enc π τ y T i| := by
    rw [hDiff, abs_mul, abs_of_pos (pow_pos hαpos T)]
    have hStrict : 2 * B < (α i) ^ T * (2 * δ / (n i : ℝ)) := by
      have h1 : (n i : ℝ) < (α i) ^ T * (δ / B) := hn_lt i
      have h2 : (n i : ℝ) * B < (α i) ^ T * δ := by
        have := mul_lt_mul_of_pos_right h1 hB
        calc (n i : ℝ) * B < (α i) ^ T * (δ / B) * B := this
          _ = (α i) ^ T * δ := by field_simp [hB.ne']
      have h3 : B < (α i) ^ T * δ / (n i : ℝ) := (lt_div_iff₀ hni_pos).mpr (by linarith)
      have hEq : (α i) ^ T * (2 * δ / (n i : ℝ)) = 2 * ((α i) ^ T * δ / (n i : ℝ)) := by ring
      rw [hEq]; linarith
    exact lt_of_lt_of_le hStrict (mul_le_mul_of_nonneg_left hSep (pow_nonneg hαpos.le T))
  have hEsc : B < |multiStateAt α enc π τ x T i| ∨ B < |multiStateAt α enc π τ y T i| := by
    by_contra hBoth
    push Not at hBoth
    have hTri := abs_sub (multiStateAt α enc π τ x T i) (multiStateAt α enc π τ y T i)
    linarith
  exact ⟨T, x, y, i, hxB, hyB, hTrEq, hGap, hEsc⟩

/-- **Main Theorem — Multivariate Data-Rate Impossibility Wall.** Whenever
`(M : ℝ) < ∏ i : Fin d, α i`, no adaptive encoder and causal controller sharing one `M`-symbol
channel can keep every initial state in the box `∀ j, x₀ j - δ ≤ x j ∧ x j ≤ x₀ j + δ` inside the
viability tube `∀ i, |x_t i| ≤ B`. -/
theorem multivariateDataRateWall {d M : ℕ} (hM : 1 ≤ M) {α : Fin d → ℝ}
    (hα : ∀ i, 1 < α i) (hRate : (M : ℝ) < ∏ i : Fin d, α i)
    (enc : MultiEncoder d M) (π : MultiPolicy d M) (τ : ℕ)
    (x₀ : Fin d → ℝ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    ∃ (T : ℕ) (x : Fin d → ℝ) (i : Fin d),
      (∀ j, x₀ j - δ ≤ x j ∧ x j ≤ x₀ j + δ) ∧
      B < |multiStateAt α enc π τ x T i| := by
  obtain ⟨T, x, y, i, hxB, hyB, _, _, hEsc⟩ :=
    multivariateDataRatePair hM hα hRate enc π τ x₀ δ B hδ hB
  rcases hEsc with hx | hy
  · exact ⟨T, x, i, hxB, hx⟩
  · exact ⟨T, y, i, hyB, hy⟩

/-- **Finite-log dichotomy for the multivariate plant.** Under `(M : ℝ) < ∏ i, α i`, at the
pigeonhole horizon `T` either the shared transcript fiber contains no safe trajectory at all, or
it induces a genuine `Dao.Core.Kernel.FiniteLog.PrefixSplit` blinding every `SoundAlarm` and
refuting every `ExactPrefixCert`. -/
theorem multivariateSplitOrDoomedFiber {d M : ℕ} (hM : 1 ≤ M) {α : Fin d → ℝ}
    (hα : ∀ i, 1 < α i) (hRate : (M : ℝ) < ∏ i : Fin d, α i)
    (enc : MultiEncoder d M) (π : MultiPolicy d M) (τ : ℕ)
    (x₀ : Fin d → ℝ) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B) :
    let D : (Fin d → ℝ) → Prop := fun z => ∀ j, x₀ j - δ ≤ z j ∧ z j ≤ x₀ j + δ
    let Safe : (Fin d → ℝ) → Prop := fun z => ∀ t i, |multiStateAt α enc π τ z t i| ≤ B
    ∃ (T : ℕ) (w : Fin T → Fin M),
      (∀ z, D z → multiTranscript α enc π τ T z = w → ¬ Safe z) ∨
      (PrefixSplit (fun _ z => multiTranscript α enc π τ T z) D Safe T ∧
        (∀ alarm : (Fin T → Fin M) → Bool,
          SoundAlarm (fun _ z => multiTranscript α enc π τ T z) D Safe T alarm →
          ∃ b, D b ∧ ¬ Safe b ∧ alarm (multiTranscript α enc π τ T b) = false) ∧
        ¬ ExactPrefixCert (fun _ z => multiTranscript α enc π τ T z) D Safe T) := by
  intro D Safe
  obtain ⟨T, x, y, i, hxD, hyD, hTrEq, hGap, hEsc⟩ :=
    multivariateDataRatePair hM hα hRate enc π τ x₀ δ B hδ hB
  refine ⟨T, multiTranscript α enc π τ T x, ?_⟩
  by_cases hHasSafe : ∃ g, D g ∧ multiTranscript α enc π τ T g = multiTranscript α enc π τ T x ∧ Safe g
  · obtain ⟨g, hgD, hgW, hgSafe⟩ := hHasSafe
    right
    have hSplit : PrefixSplit (fun _ z => multiTranscript α enc π τ T z) D Safe T := by
      rcases hEsc with hbx | hby
      · exact ⟨g, x, hgD, hxD, hgW, hgSafe, fun hS => not_le_of_gt hbx (hS T i)⟩
      · exact ⟨g, y, hgD, hyD, hgW.trans hTrEq, hgSafe, fun hS => not_le_of_gt hby (hS T i)⟩
    exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
           splitRefutesExactCert hSplit⟩
  · left
    push Not at hHasSafe
    exact hHasSafe

/-! ## 3. Coupled-Budget Sharpness Witness (`d = 2, α = ![2, 2], M = 3`) -/

/-- **Individually controllable, jointly escaping.** For two identical unstable modes
`α = ![2, 2]`, delay `τ = 1`, initial box radius `δ = 1`, viability bound `B = 2`, and shared channel
alphabet `M = 3`:
1. **Each mode alone IS provably controllable forever** via `uniformQuantizerViable` (since
   `α i = 2 < 3 = M` and `2 ^ 1 * 1 = 2 ≤ 2 = B`), with strict contraction factor `2 / 3 < 1`.
2. **Yet jointly (`∏ i, α i = 4 > 3 = M`), NO adaptive history-dependent encoder and causal
   controller** sharing that `3`-symbol channel can keep both modes inside `[-2, 2]`. -/
theorem individuallyControllableJointlyEscapes :
    let α : Fin 2 → ℝ := ![2, 2]
    (∀ (i : Fin 2) (x₀ : ℝ), |x₀| ≤ 1 →
      ViabilityKernel (quantizerProcess (α i) 1 3 1 (by decide)) (fun s => |s.x| ≤ 2) ⟨0, x₀, x₀⟩ ∧
      ∀ s, Reach (quantizerProcess (α i) 1 3 1 (by decide)) ⟨0, x₀, x₀⟩ s → 1 ≤ s.t →
        |s.x| ≤ (α i) ^ 1 * (α i / (3 : ℝ)) ^ (s.t - 1) * 1) ∧
    (∀ (enc : MultiEncoder 2 3) (π : MultiPolicy 2 3),
      ∃ (T : ℕ) (x : Fin 2 → ℝ) (i : Fin 2),
        (∀ j, -1 ≤ x j ∧ x j ≤ 1) ∧
        2 < |multiStateAt α enc π 1 x T i|) := by
  intro α
  constructor
  · intro i x₀ hx₀
    have hαi : α i = 2 := by fin_cases i <;> simp [α]
    rw [hαi]
    exact uniformQuantizerViable (M := 3) (τ := 1) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀
  · intro enc π
    have hα : ∀ i : Fin 2, 1 < α i := fun i => by fin_cases i <;> norm_num [α]
    have hProd : ((3 : ℕ) : ℝ) < ∏ i : Fin 2, α i := by
      rw [Fin.prod_univ_two]
      norm_num [α]
    obtain ⟨T, x, i, hxB, hxEsc⟩ :=
      multivariateDataRateWall (M := 3) (by decide) hα hProd enc π 1 (fun _ => 0) 1 2
        (by norm_num) (by norm_num)
    exact ⟨T, x, i, fun j => by have h := hxB j; exact ⟨by linarith, by linarith⟩, hxEsc⟩

/-! ## 4. Product Quantizer Achievability & Evaluative Non-Entailment (`独 ⊭`) -/

/-- Joint state of the static product uniform quantizer across `d` decoupled unstable modes. -/
structure ProductQuantizerState (d : ℕ) where
  t : ℕ
  x : Fin d → ℝ
  e : Fin d → ℝ

/-- Action-labelled `Process` running `d` independent static uniform quantizers over a single
`M`-symbol channel via a fixed budget packing `pack : (∀ i : Fin d, Fin (m i)) ↪ Fin M`. -/
noncomputable def productQuantizerProcess {d M : ℕ} (hM : 1 ≤ M) (α : Fin d → ℝ) (δ : ℝ)
    (m : Fin d → ℕ) (hm : ∀ i, 1 ≤ m i) (τ : ℕ)
    (pack : (∀ i : Fin d, Fin (m i)) ↪ Fin M) :
    Process (ProductQuantizerState d) (Fin M) where
  step s a s' :=
    if s.t < τ then
      a = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM⟩ ∧
      s' = ⟨s.t + 1, fun i => α i * s.x i, s.e⟩
    else
      let k := s.t - τ
      let tuple : ∀ i : Fin d, Fin (m i) :=
        fun i => uniformBin (m i) (hm i) (quantRadius (α i) (m i) δ k) (s.e i)
      let dVec : Fin d → ℝ :=
        fun i => binCenter (m i) (quantRadius (α i) (m i) δ k) (tuple i)
      a = pack tuple ∧
      s' = ⟨s.t + 1,
            fun i => α i * s.x i - (α i) ^ (τ + 1) * dVec i,
            fun i => α i * (s.e i - dVec i)⟩

/-- Coordinatewise inductive invariant for the static product uniform quantizer. -/
def productQuantizerInv {d : ℕ} (α : Fin d → ℝ) (δ : ℝ) (m : Fin d → ℕ) (τ : ℕ)
    (s : ProductQuantizerState d) : Prop :=
  ∀ i : Fin d, quantizerInv (α i) δ (m i) τ ⟨s.t, s.x i, s.e i⟩

/-- **Product quantizer viability certificate.** When `∏ i, m i ≤ M`, `1 ≤ α i ≤ m i`, and
`(α i) ^ τ * δ ≤ B` for every coordinate `i`, there is an explicit static budget packing
`pack : (∀ i, Fin (m i)) ↪ Fin M` certifying `ViabilityKernel` for the product quantizer process
forever, with coordinatewise exponential error contraction `(α i / m i) ^ (t - τ)`. -/
theorem productQuantizerViable {d M τ : ℕ} (hM : 1 ≤ M) {α : Fin d → ℝ} {δ B : ℝ}
    (m : Fin d → ℕ) (hm : ∀ i, 1 ≤ m i) (hBudget : ∏ i : Fin d, m i ≤ M)
    (hα1 : ∀ i, 1 ≤ α i) (hRate : ∀ i, α i ≤ (m i : ℝ)) (hδ : 0 ≤ δ)
    (hMargin : ∀ i, (α i) ^ τ * δ ≤ B)
    {x₀ : Fin d → ℝ} (hx₀ : ∀ i, |x₀ i| ≤ δ) :
    ∃ pack : (∀ i : Fin d, Fin (m i)) ↪ Fin M,
      ViabilityKernel (productQuantizerProcess hM α δ m hm τ pack)
        (fun s => ∀ i, |s.x i| ≤ B) ⟨0, x₀, x₀⟩ ∧
      ∀ s, Reach (productQuantizerProcess hM α δ m hm τ pack) ⟨0, x₀, x₀⟩ s → τ ≤ s.t →
        ∀ i, |s.x i| ≤ (α i) ^ τ * (α i / (m i : ℝ)) ^ (s.t - τ) * δ := by
  have hCardLe : Fintype.card (∀ i : Fin d, Fin (m i)) ≤ M := by
    simpa [Fintype.card_pi] using hBudget
  let pack : (∀ i : Fin d, Fin (m i)) ↪ Fin M :=
    (Fintype.equivFinOfCardEq rfl).toEmbedding.trans (Fin.castLEEmb hCardLe)
  have hCert : ViabilityCert (productQuantizerProcess hM α δ m hm τ pack)
      (fun s => ∀ i, |s.x i| ≤ B) (productQuantizerInv α δ m τ) := by
    constructor
    · intro s hK i
      exact (uniformQuantizerViabilityCert (hm i) (hα1 i) (hRate i) hδ (hMargin i)).within
        ⟨s.t, s.x i, s.e i⟩ (hK i)
    · intro s a s' hStep hK i
      have hCoord := uniformQuantizerViabilityCert (hm i) (hα1 i) (hRate i) hδ (hMargin i)
      dsimp [productQuantizerProcess] at hStep
      by_cases hlt : s.t < τ
      · rw [if_pos hlt] at hStep
        obtain ⟨_, rfl⟩ := hStep
        have hSubStep : (quantizerProcess (α i) δ (m i) τ (hm i)).step
            ⟨s.t, s.x i, s.e i⟩ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hm i)⟩
            ⟨s.t + 1, α i * s.x i, s.e i⟩ := by
          simp [quantizerProcess, hlt]
        exact hCoord.closed _ _ _ hSubStep (hK i)
      · rw [if_neg hlt] at hStep
        obtain ⟨_, rfl⟩ := hStep
        let ai : Fin (m i) := uniformBin (m i) (hm i) (quantRadius (α i) (m i) δ (s.t - τ)) (s.e i)
        let di : ℝ := binCenter (m i) (quantRadius (α i) (m i) δ (s.t - τ)) ai
        have hSubStep : (quantizerProcess (α i) δ (m i) τ (hm i)).step
            ⟨s.t, s.x i, s.e i⟩ ai
            ⟨s.t + 1, α i * s.x i - (α i) ^ (τ + 1) * di, α i * (s.e i - di)⟩ := by
          simp [quantizerProcess, hlt, ai, di]
        exact hCoord.closed _ _ _ hSubStep (hK i)
  have hInit : productQuantizerInv α δ m τ ⟨0, x₀, x₀⟩ := fun i => by
    simp [quantizerInv, hx₀ i]
  refine ⟨pack, hCert.kernel hInit, ?_⟩
  intro s hReach hge i
  have hK : quantizerInv (α i) δ (m i) τ ⟨s.t, s.x i, s.e i⟩ :=
    hCert.closed.reach hReach hInit i
  have hαpos : 0 < α i := lt_of_lt_of_le zero_lt_one (hα1 i)
  dsimp [quantizerInv] at hK
  by_cases heq : s.t = τ
  · rw [if_pos (le_of_eq heq)] at hK
    have hK' : s.x i = (α i) ^ τ * s.e i ∧ |s.e i| ≤ δ := by
      simpa [heq] using hK
    rw [heq, Nat.sub_self, pow_zero, mul_one, hK'.1, abs_mul, abs_of_pos (pow_pos hαpos τ)]
    exact mul_le_mul_of_nonneg_left hK'.2 (pow_nonneg hαpos.le τ)
  · rw [if_neg (by omega)] at hK
    rw [hK.1, abs_mul, abs_of_pos (pow_pos hαpos τ)]
    calc (α i) ^ τ * |s.e i| ≤ (α i) ^ τ * quantRadius (α i) (m i) δ (s.t - τ) :=
          mul_le_mul_of_nonneg_left hK.2 (pow_nonneg hαpos.le τ)
      _ = (α i) ^ τ * (α i / (m i : ℝ)) ^ (s.t - τ) * δ := by dsimp [quantRadius]; ring

/-- **Joint sharpness comparison on `α = ![2, 2], τ = 1, δ = 1, B = 2`.** With `M = 9` factoring as
`3 × 3`, the dumb static product quantizer keeps both modes inside `[-2, 2]` forever and contracts
each coordinate strictly at rate `2 / 3 < 1`, contrasting with `M = 3` in
`individuallyControllableJointlyEscapes`. -/
theorem productQuantizerWitness (x₀ : Fin 2 → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) :
    ∃ pack : (∀ i : Fin 2, Fin ((![3, 3] : Fin 2 → ℕ) i)) ↪ Fin 9,
      ViabilityKernel (productQuantizerProcess (by decide) ![2, 2] 1 ![3, 3]
        (fun i => by fin_cases i <;> decide) 1 pack)
        (fun s => ∀ i, |s.x i| ≤ 2) ⟨0, x₀, x₀⟩ ∧
      ∀ s, Reach (productQuantizerProcess (by decide) ![2, 2] 1 ![3, 3]
        (fun i => by fin_cases i <;> decide) 1 pack) ⟨0, x₀, x₀⟩ s → 1 ≤ s.t →
        ∀ i, |s.x i| ≤ (2 : ℝ) * ((2 : ℝ) / 3) ^ (s.t - 1) := by
  obtain ⟨pack, hV, hC⟩ := productQuantizerViable (d := 2) (M := 9) (τ := 1) (by decide)
    (α := ![2, 2]) (δ := 1) (B := 2) ![3, 3]
    (fun i => by fin_cases i <;> decide)
    (by rw [Fin.prod_univ_two]; norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
    hx₀
  refine ⟨pack, hV, fun s hR hge i => ?_⟩
  have h := hC s hR hge i
  fin_cases i <;> simpa using h

/-- **`独 ⊭` (`Dao.Core.Kernel.Boundaries.ParamIndep`).** The multivariate product-rate wall
`(M : ℝ) < ∏ i : Fin d, α i` does not depend on the declared viability tube `B : ℝ`, so it cannot
entail which bound `B` humans ought to accept (witnessed at `d = 2, α = ![2, 2], M = 3`). -/
theorem multivariateRateWallParamIndep :
    ParamIndep (fun (p : (Fin 2 → ℝ) × ℕ) (_ : ℝ) => (p.2 : ℝ) < ∏ i : Fin 2, p.1 i) ∧
    ¬ (∀ (p : (Fin 2 → ℝ) × ℕ) (B : ℝ), (p.2 : ℝ) < ∏ i : Fin 2, p.1 i → B ≤ 1) := by
  have hInd : ParamIndep (fun (p : (Fin 2 → ℝ) × ℕ) (_ : ℝ) => (p.2 : ℝ) < ∏ i : Fin 2, p.1 i) :=
    paramIndepOfDynamics (fun p : (Fin 2 → ℝ) × ℕ => (p.2 : ℝ) < ∏ i : Fin 2, p.1 i)
  have hHolds : ((3 : ℕ) : ℝ) < ∏ i : Fin 2, (![2, 2] : Fin 2 → ℝ) i := by
    rw [Fin.prod_univ_two]
    norm_num
  exact ⟨hInd, hInd.cannotEntail (d := (![2, 2], 3)) (v := (1 : ℝ)) (v₀ := (10 : ℝ))
    hHolds (by norm_num)⟩

end Dao.Analysis.Dynamics.MultivariateDataRateWall
