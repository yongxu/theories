import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Mathlib.Tactic

/-!
# Real-Affine Calibration Renewal & Co-Shift Blindness

**Main theorem.** `allSignsTransferIff`: every `(p, s)` preserves its sign under
`signal old current p s` if and only if `current.bias = old.bias` and `0 < old.gain * current.gain`.

Clean `Std3` Mathlib port of `archive/v1-final`:
`experiments/integrated-correction/general-framework/generative-basis/lean/universal-ethics/evolution-connectionism/CalibrationRenewal.lean`
plus the `Channel` (`gain`, `bias`, `raw`) core from `CalibratedUpdater.lean`, grounded in
`Dao.Core.Kernel.{Observation,FiniteLog}`.

## Honest Standing & Scope Caveats

This module assumes **externally supplied, trusted calibration references `0` and `1`**, and an
**affine channel** `x ↦ gain * x + bias`. Dropping either assumption destroys the guarantee:
- A non-affine curve can agree with the identity channel at both `0` and `1` yet invert signs
  elsewhere (`nonaffineReferenceAlias`).
- A co-shift of the channel after calibration horizon `T` is undetectable by any sound alarm
  reading only the `T`-prefix (`coShiftAlarmPassesBad`, via `FiniteLog.splitPassesBad`).

For the complementary question — what can and cannot be anchored *without* trusted external
references — see `AnchorFreeCalibration` in the higher layer.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Dao.Analysis.Dynamics.AffineCalibrationRenewal

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog

/-! ## 1. Affine Channel & Two-Reference Completeness -/

/-- A real-affine readout channel `x ↦ gain * x + bias`. -/
structure Channel where
  gain : ℝ
  bias : ℝ

/-- Raw channel output at input `x`. -/
def raw (c : Channel) (x : ℝ) : ℝ := c.gain * x + c.bias

/-- **Two references (`0` and `1`) completely determine an affine channel.** -/
theorem twoReferencesComplete (old current : Channel) :
    (raw old 0 = raw current 0 ∧ raw old 1 = raw current 1) ↔
      ∀ p, raw old p = raw current p := by
  constructor
  · rintro ⟨h0, h1⟩ p
    have hb : old.bias = current.bias := by simpa [raw] using h0
    have hg : old.gain = current.gain := by dsimp [raw] at h1; linarith
    simp [raw, hb, hg]
  · intro h; exact ⟨h 0, h 1⟩

/-- Reference-calibrated comparison signal between `old` calibration references and a `current`
reading of input `p` against target sign `s`. -/
def signal (old current : Channel) (p s : ℝ) : ℝ :=
  s * (raw old 1 - raw old 0) * (raw current p - raw old 0)

theorem referenceSignal (c : Channel) (p s : ℝ) :
    signal c c p s = c.gain ^ 2 * (s * p) := by
  dsimp [signal, raw]; ring

/-- Closed-form decomposition into gain-product scaling and bias-drift offset. -/
theorem signalExpansion (old current : Channel) (p s : ℝ) :
    signal old current p s =
      (old.gain * current.gain) * (s * p) + old.gain * (current.bias - old.bias) * s := by
  dsimp [signal, raw]; ring

/-! ## 2. Exact Sign-Transfer Characterization -/

/-- **Exact characterization of sign transfer across calibration epochs.**
Every `(p, s)` preserves its sign under `signal old current p s` iff the bias is unchanged and
the old and current gains agree in sign (`0 < old.gain * current.gain`). -/
theorem allSignsTransferIff (old current : Channel) (hg : old.gain ≠ 0) :
    (∀ p s, (0 < signal old current p s ↔ 0 < s * p)) ↔
      current.bias = old.bias ∧ 0 < old.gain * current.gain := by
  constructor
  · intro h
    have h0 := h 0 1
    have hn := h 0 (-1)
    rw [signalExpansion] at h0 hn
    have hz : old.gain * (current.bias - old.bias) = 0 := by
      norm_num at h0 hn
      linarith
    have hb : current.bias = old.bias := by
      have := (mul_eq_zero.mp hz).resolve_left hg
      linarith
    refine ⟨hb, ?_⟩
    have hp := (h 1 1).2 (by norm_num)
    simpa [signalExpansion, hb] using hp
  · rintro ⟨hb, hp⟩ p s
    rw [signalExpansion]
    simp only [hb, sub_self, mul_zero, zero_mul, add_zero]
    exact mul_pos_iff_of_pos_left hp

/-- Checking only reference `0` misses sign inversion (`gain = 1` vs `gain = -1`). -/
theorem zeroReferenceBlind :
    raw (⟨1, 0⟩ : Channel) 0 = raw (⟨-1, 0⟩ : Channel) 0 ∧
    raw (⟨1, 0⟩ : Channel) 1 ≠ raw (⟨-1, 0⟩ : Channel) 1 := by
  norm_num [raw]

/-- A pure positive gain scaling (`1 → 2`, unchanged bias `0`) preserves all signs. -/
theorem positiveGainChangePreservesSigns :
    ∀ p s, (0 < signal (⟨1, 0⟩ : Channel) (⟨2, 0⟩ : Channel) p s ↔ 0 < s * p) :=
  (allSignsTransferIff ⟨1, 0⟩ ⟨2, 0⟩ (by norm_num)).2 (by norm_num)

/-! ## 3. Local Readout & Failure Witnesses -/

/-- Decidable local sign readout using acquired reference values `zero` and `one`. -/
noncomputable def localReport (zero one : Option ℝ) (observed sign : ℝ) : Option Bool := by
  classical
  exact match zero, one with
    | some z, some o => if o = z then none else some (decide (0 < sign * (o - z) * (observed - z)))
    | _, _ => none

theorem acquiredLocalExact (c : Channel) (p s : ℝ) (hg : c.gain ≠ 0) :
    localReport (some (raw c 0)) (some (raw c 1)) (raw c p) s =
      some (decide (0 < s * p)) := by
  classical
  have hd : raw c 1 ≠ raw c 0 := by simp [raw, hg]
  have he : (0 < s * (raw c 1 - raw c 0) * (raw c p - raw c 0)) ↔ 0 < s * p := by
    change 0 < signal c c p s ↔ 0 < s * p
    rw [referenceSignal]
    exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hg)
  simp only [localReport, if_neg hd, he]

/-- **Failure 1 (constant channel).** A zero-gain channel cannot distinguish `0` from `1`, so
`localReport` returns `none` and `raw` exhibits a `FiberSplit` on any distinguishing predicate. -/
theorem constantChannelUnresolved (c : Channel) (p s : ℝ) (hg : c.gain = 0) :
    localReport (some (raw c 0)) (some (raw c 1)) (raw c p) s = none := by
  simp [localReport, raw, hg]

theorem constantChannelFiberSplit (bias : ℝ) :
    FiberSplit (raw ⟨0, bias⟩) (fun p => 0 < p) :=
  ⟨1, -1, by simp [raw], by norm_num, by norm_num⟩

/-- **Failure 2 (mixed-epoch / bias-drift false success).** Reusing reference `0` from `⟨1, 0⟩`
and reference `1` from `⟨1, 2⟩` falsely reports `true` on input `p = -1` with sign `s = 1`. -/
theorem mixedEpochFalseSuccess :
    localReport (some (raw (⟨1, 0⟩ : Channel) 0))
      (some (raw (⟨1, 2⟩ : Channel) 1)) (raw (⟨1, 2⟩ : Channel) (-1)) 1 = some true ∧
    ¬ (0 < (1 : ℝ) * (-1)) := by
  classical
  norm_num [localReport, raw]

/-- **Failure 3 (non-affine aliasing).** A quadratic channel can match the identity channel at
both trusted references `0` and `1` yet invert the sign at `-1`. -/
def curvedReading (p : ℝ) : ℝ := p * (2 * p - 1)

theorem nonaffineReferenceAlias :
    curvedReading 0 = raw (⟨1, 0⟩ : Channel) 0 ∧
    curvedReading 1 = raw (⟨1, 0⟩ : Channel) 1 ∧
    localReport (some (curvedReading 0)) (some (curvedReading 1))
      (curvedReading (-1)) 1 = some true ∧
    ¬ (0 < (1 : ℝ) * (-1)) := by
  classical
  norm_num [curvedReading, raw, localReport]

/-! ## 4. Late Drift & Co-Shift Blindness via `FiniteLog.splitPassesBad` -/

/-- Trajectory of affine channels over discrete time. -/
abbrev ChannelStream := ℕ → Channel

/-- Prefix of raw reference observations `(raw (cs t) 0, raw (cs t) 1)` through horizon `T`. -/
def refPrefix (T : ℕ) (cs : ChannelStream) : List (ℝ × ℝ) :=
  (List.range (T + 1)).map fun t => (raw (cs t) 0, raw (cs t) 1)

/-- Constant unshifted stream (reference epoch). -/
def steadyStream : ChannelStream := fun _ => ⟨1, 0⟩

/-- Late sign-inverting drift stream: matches `steadyStream` through horizon `T`, then flips gain
from `+1` to `-1` at `T + 1`. -/
def lateDriftStream (T : ℕ) : ChannelStream :=
  fun t => if t ≤ T then ⟨1, 0⟩ else ⟨-1, 0⟩

/-- Validity property: every future step preserves signs relative to `⟨1, 0⟩`. -/
def AllFutureSignsValid (cs : ChannelStream) : Prop :=
  ∀ t p s, 0 < signal ⟨1, 0⟩ (cs t) p s ↔ 0 < s * p

/-- **Failure 4 (late drift after calibration).** `lateDriftStream T` passes every check at
`t ≤ T` yet fails sign transfer at `t = T + 1`. -/
theorem lateDriftAfterCalibration (T : ℕ) :
    (∀ t, t ≤ T → ∀ p s, 0 < signal ⟨1, 0⟩ (lateDriftStream T t) p s ↔ 0 < s * p) ∧
    ¬ AllFutureSignsValid (lateDriftStream T) := by
  constructor
  · intro t ht
    simp only [lateDriftStream, if_pos ht]
    exact (allSignsTransferIff ⟨1, 0⟩ ⟨1, 0⟩ (by norm_num)).2 (by norm_num)
  · intro hAll
    have hBad := hAll (T + 1) 1 1
    have hNeg : ¬ (T + 1 ≤ T) := by omega
    simp only [lateDriftStream, if_neg hNeg] at hBad
    rw [signalExpansion] at hBad
    norm_num at hBad

theorem steadyStreamSafe : AllFutureSignsValid steadyStream :=
  fun _ => (allSignsTransferIff ⟨1, 0⟩ ⟨1, 0⟩ (by norm_num)).2 (by norm_num)

theorem lateDriftPrefixEq (T : ℕ) :
    refPrefix T steadyStream = refPrefix T (lateDriftStream T) := by
  simp only [refPrefix]
  refine List.map_congr_left fun t ht => ?_
  have hle : t ≤ T := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
  simp [steadyStream, lateDriftStream, hle]

/-- `PrefixSplit` witnessing co-shift blindness at every calibration horizon `T`. -/
theorem coShiftPrefixSplit (T : ℕ) :
    PrefixSplit refPrefix
      (fun cs => cs = steadyStream ∨ cs = lateDriftStream T)
      AllFutureSignsValid T :=
  ⟨steadyStream, lateDriftStream T, .inl rfl, .inr rfl, lateDriftPrefixEq T,
   steadyStreamSafe, (lateDriftAfterCalibration T).2⟩

/-- **Co-shift blindness (`FiniteLog.splitPassesBad`).** Every sound alarm reading only the
`T`-prefix of calibration reference readings stays silent on `lateDriftStream T`, which flips
signs right after the calibration horizon. -/
theorem coShiftAlarmPassesBad (T : ℕ) (alarm : List (ℝ × ℝ) → Bool)
    (hSound : SoundAlarm refPrefix
      (fun cs => cs = steadyStream ∨ cs = lateDriftStream T)
      AllFutureSignsValid T alarm) :
    ∃ cs, (cs = steadyStream ∨ cs = lateDriftStream T) ∧
      ¬ AllFutureSignsValid cs ∧ alarm (refPrefix T cs) = false :=
  splitPassesBad (coShiftPrefixSplit T) alarm hSound

end Dao.Analysis.Dynamics.AffineCalibrationRenewal
