import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import NeuroBoundaryBridges.DualTraceExtinction

/-!
# Low-Dimensional Multiplexed Neuromodulator Routing (`NS-08`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) constructive formalization of Doya (2002),
Yu & Dayan (2005), and Aston-Jones & Cohen (2005) neuromodulator routing as the control-side
dual of `SuperpositionInterference`:
1. **Multiplexed Crosstalk Wall (`low_dim_broadcast_crosstalk_wall`, `rigid_1to1_modulator_refuted`):**
   With `r = 2 < K = 3` overlapping receptor circuits, any broadcast vector `m : Fin 2 → Int`
   forces circuit `2`'s readout to equal `circuit 0 + circuit 1`, refuting rigid 1-to-1
   independent control.
2. **Sparse Context-Gated Receptor Routing (`gated_inactive_zero`, `gated_coherence_strict_separation`,
   `sparse_gated_routing_witness`):**
   Context gating suppresses inactive circuits to `0`, and any active-circuit coherence margin
   `2 * delta < S * tau` separates targeted modulation from off-target crosstalk.
3. **Phasic/Tonic Dual-Timescale Viability (`phasic_tonic_regime_switch_viable`):**
   Via `Becoming.Viability.never_leaves_iff_certificate`, phasic exploitation and tonic
   exploration mode switches preserve `DualModGuard` forever.
4. **Yu & Dayan Unexpected-Uncertainty (NE) Reset Dual Walls (`frozen_slow_drifts_past_every_radius`,
   `overgain_reset_escapes_radius`, `calibrated_ne_reset_tracks_shift`):**
   Separates frozen slow state (linear drift), over-gain reset (exponential overshoot), and
   calibrated bounded reset (uniform lag bound `≤ delta`).
5. **Boundaries (`验 ⊭` & `独 ⊭`):**
   `neuromod_prefix_undecided` and `neuromod_eval_indep`.

Not proved: continuous receptor pharmacology, stochastic spike-train noise, empirical human
reversal-learning or pupillometry correspondence (Rule 2).
-/

namespace NeuroBoundaryBridges.NeuromodulatorRouting

open Becoming
open Becoming.Kernel.Modal
open Becoming.Viability
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-! ## §1. Low-Dimensional Multiplexed Broadcast Crosstalk Wall -/

/-- Inner product over `r`-dimensional integer signal vectors `Nat → Int`, summed structurally over `0..r-1`. -/
def vecSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => vecSum n f + f n

/-- Inner product of two `r`-dimensional integer vectors. -/
def vecDot (r : Nat) (u w : Nat → Int) : Int :=
  vecSum r (fun i => u i * w i)

/-- Concrete `r = 2 < K = 3` multiplexed receptor matrix:
circuit `0` reads axis `0`, circuit `1` reads axis `1`, circuit `2` co-expresses both `(1, 1)`. -/
def overlapReceptor : Nat → Nat → Int
  | 0, i => cond (Nat.beq i 0) 1 0
  | 1, i => cond (Nat.beq i 1) 1 0
  | _, _ => 1

theorem intZeroAdd : ∀ x : Int, (0 : Int) + x = x
  | .ofNat k => congrArg Int.ofNat (Nat.zero_add k)
  | .negSucc _ => rfl

theorem intAddZero : ∀ x : Int, x + (0 : Int) = x
  | .ofNat _ => rfl
  | .negSucc k => by
    change Int.subNatNat 0 (k + 1) = Int.negSucc k
    rfl

theorem intOneMul : ∀ x : Int, (1 : Int) * x = x
  | .ofNat k => congrArg Int.ofNat (Nat.one_mul k)
  | .negSucc k => by
    change Int.negOfNat (1 * (k + 1)) = Int.negSucc k
    rw [Nat.one_mul]
    rfl

theorem intZeroMul : ∀ x : Int, (0 : Int) * x = 0
  | .ofNat k => congrArg Int.ofNat (Nat.zero_mul k)
  | .negSucc k => by
    change Int.negOfNat (0 * (k + 1)) = 0
    rw [Nat.zero_mul]
    rfl

/-- **Low-Dimensional Broadcast Crosstalk Wall (`low_dim_broadcast_crosstalk_wall`):**
For EVERY broadcast vector `m : Nat → Int`, circuit `2`'s decoded meta-parameter equals the
sum of circuit `0` and circuit `1`. -/
theorem low_dim_broadcast_crosstalk_wall (m : Nat → Int) :
    vecDot 2 (overlapReceptor 2) m =
      vecDot 2 (overlapReceptor 0) m + vecDot 2 (overlapReceptor 1) m := by
  unfold vecDot vecSum overlapReceptor
  change (0 + 1 * m 0) + 1 * m 1 = ((0 + 1 * m 0) + 0 * m 1) + ((0 + 0 * m 0) + 1 * m 1)
  rw [intZeroAdd, intZeroAdd, intOneMul, intOneMul, intZeroMul, intZeroMul, intAddZero, intZeroAdd]

def intMag : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

/-- **Refutation of Rigid 1-to-1 Control Under Multiplexed Receptors (`rigid_1to1_modulator_refuted`):**
No broadcast vector `m : Nat → Int` can simultaneously drive circuit `0` to `2`, circuit `1`
to `3`, and hold circuit `2` unperturbed at `0`. -/
theorem rigid_1to1_modulator_refuted :
    ¬ ∃ m : Nat → Int,
      vecDot 2 (overlapReceptor 0) m = 2 ∧
      vecDot 2 (overlapReceptor 1) m = 3 ∧
      vecDot 2 (overlapReceptor 2) m = 0 := by
  intro ⟨m, h0, h1, h2⟩
  have hSum := low_dim_broadcast_crosstalk_wall m
  have hRhs :
      vecDot 2 (overlapReceptor 0) m + vecDot 2 (overlapReceptor 1) m = (2 : Int) + 3 :=
    (congrArg (fun x => x + vecDot 2 (overlapReceptor 1) m) h0).trans
      (congrArg (fun y => (2 : Int) + y) h1)
  have h05 : (0 : Int) = (2 : Int) + 3 := h2.symm.trans (hSum.trans hRhs)
  exact Nat.noConfusion (congrArg intMag h05)

/-! ## §2. Sparse Context-Gated Receptor Routing & Coherence Margin -/

/-- Context-gated local meta-parameter readout: inactive circuits receive zero modulation. -/
def gatedMeta (r : Nat) (R : Nat → Nat → Int) (active : Nat → Bool)
    (m : Nat → Int) (j : Nat) : Int :=
  cond (active j) (vecDot r (R j) m) 0

theorem gated_inactive_zero (r : Nat) (R : Nat → Nat → Int) (active : Nat → Bool)
    (m : Nat → Int) (j : Nat) (hOff : active j = false) :
    gatedMeta r R active m j = 0 := by
  unfold gatedMeta
  rw [hOff]
  rfl

/-- Concrete sparse-gated receptor matrix where active subset `{0, 2}` is orthogonal while
multiplexed circuit `1` is context-gated off. -/
def sparseReceptor : Nat → Nat → Int
  | 0, i => cond (Nat.beq i 0) 3 0
  | 1, _ => 1
  | _, i => cond (Nat.beq i 1) 3 0

def sparseActiveMask : Nat → Bool
  | 0 => true
  | 1 => false
  | _ => true

def sparseCommand : Nat → Int
  | 0 => 2
  | _ => 5

theorem sparse_gated_routing_witness :
    gatedMeta 2 sparseReceptor sparseActiveMask sparseCommand 0 = 6 ∧
    gatedMeta 2 sparseReceptor sparseActiveMask sparseCommand 1 = 0 ∧
    gatedMeta 2 sparseReceptor sparseActiveMask sparseCommand 2 = 15 :=
  ⟨rfl, rfl, rfl⟩

/-- **General Coherence–Sparsity Separation Margin (`gated_coherence_strict_separation`):**
Whenever active diagonal gain `S * tau` dominates active signal minus interference (`S * tau ≤ signal + delta`),
off-target crosstalk is bounded by `delta` (`crosstalk ≤ delta`), and `2 * delta < S * tau`,
target modulation strictly exceeds crosstalk (`crosstalk < signal`). -/
theorem gated_coherence_strict_separation (S tau delta signal crosstalk : Nat)
    (hSig : S * tau ≤ signal + delta)
    (hCross : crosstalk ≤ delta)
    (hMargin : 2 * delta < S * tau) :
    crosstalk < signal := by
  have hTwo : 2 * delta = delta + delta := Nat.two_mul delta
  have h1 : delta + delta < S * tau := by
    rw [← hTwo]
    exact hMargin
  have h2 : delta + delta < signal + delta := Nat.lt_of_lt_of_le h1 hSig
  have h3 : delta < signal := Nat.lt_of_add_lt_add_right h2
  exact Nat.lt_of_le_of_lt hCross h3

/-! ## §3. Phasic / Tonic Neuromodulatory Regime Switching Inside Viability Kernel -/

inductive ModMode where
  | phasic
  | tonic
  deriving DecidableEq

structure DualModState where
  gain : Nat
  slowRef : Nat
  reserve : Nat
  deriving DecidableEq

def DualModGuard (capG floorR : Nat) (s : DualModState) : Prop :=
  s.gain ≤ capG ∧ floorR ≤ s.reserve

def dualModStep (capG : Nat) (s : DualModState) (mode : ModMode) : DualModState :=
  match mode with
  | .phasic => ⟨cond (Nat.ble 1 capG) 1 capG, s.slowRef, s.reserve + 1⟩
  | .tonic => ⟨capG, s.slowRef + 1, (s.reserve + 1) - 1⟩

def dualModProcess (capG : Nat) : Generative.Process DualModState ModMode :=
  Becoming.Viability.disturbed (dualModStep capG) (fun _ => True)

theorem phasic_tonic_regime_switch_viable (capG floorR : Nat) (s : DualModState)
    (hGuard : DualModGuard capG floorR s) :
    Viability.Kernel (dualModProcess capG) (DualModGuard capG floorR) s := by
  refine Viability.kernel_iff_certificate.mpr ⟨DualModGuard capG floorR, hGuard, ⟨fun _ hx => hx, ?_⟩⟩
  intro x mode t ⟨_, ht⟩ hx
  rw [ht]
  cases mode with
  | phasic =>
    refine ⟨?_, Nat.le_trans hx.2 (Nat.le_succ x.reserve)⟩
    change cond (Nat.ble 1 capG) 1 capG ≤ capG
    cases hB : Nat.ble 1 capG with
    | false => exact Nat.le_refl capG
    | true => exact Nat.le_of_ble_eq_true hB
  | tonic =>
    exact ⟨Nat.le_refl capG, hx.2⟩

/-! ## §4. Yu & Dayan Unexpected-Uncertainty (NE) Reset Dual Walls -/

def movingWorld (delta t : Nat) : Nat := t * delta

/-- Without NE reset (`slow = 0`), tracking error `t * delta` exceeds every finite radius `R`. -/
theorem frozen_slow_drifts_past_every_radius (delta : Nat) (hDelta : 0 < delta) (R : Nat) :
    ∃ t : Nat, R < movingWorld delta t - 0 := by
  refine ⟨R + 1, ?_⟩
  unfold movingWorld
  rw [Nat.sub_zero]
  have hOne : R + 1 ≤ (R + 1) * delta := by
    calc R + 1 = (R + 1) * 1 := (Nat.mul_one (R + 1)).symm
      _ ≤ (R + 1) * delta := Nat.mul_le_mul_left (R + 1) hDelta
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self R) hOne

def overgainErr : Nat → Nat
  | 0 => 1
  | t + 1 => 2 * overgainErr t

theorem overgainErr_ge_succ (t : Nat) : t + 1 ≤ overgainErr t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    change k + 1 + 1 ≤ 2 * overgainErr k
    have h1 : k + 1 + (k + 1) ≤ overgainErr k + overgainErr k := Nat.add_le_add ih ih
    have h2 : k + 1 + 1 ≤ k + 1 + (k + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) (k + 1)
    have h3 : overgainErr k + overgainErr k = 2 * overgainErr k := (Nat.two_mul (overgainErr k)).symm
    rw [← h3]
    exact Nat.le_trans h2 h1

/-- Excessive NE reset gain (`×2` per step) exceeds every finite radius `R`. -/
theorem overgain_reset_escapes_radius (R : Nat) :
    ∃ t : Nat, R < overgainErr t :=
  ⟨R, Nat.lt_of_lt_of_le (Nat.lt_succ_self R) (overgainErr_ge_succ R)⟩

def calibratedSlow (delta : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => movingWorld delta t

/-- Calibrated NE unexpected-uncertainty reset keeps tracking error bounded by `delta` for all `t`. -/
theorem calibrated_ne_reset_tracks_shift (delta : Nat) :
    ∀ t : Nat, movingWorld delta t - calibratedSlow delta t ≤ delta
  | 0 => by
    change 0 * delta - 0 ≤ delta
    rw [Nat.zero_mul, Nat.sub_zero]
    exact Nat.zero_le delta
  | t + 1 => by
    change (t + 1) * delta - t * delta ≤ delta
    rw [Nat.succ_mul, DualTraceExtinction.nat_add_sub_cancel_left_pure]
    exact Nat.le_refl delta

/-! ## §5. Finite-Prefix Non-Certification (`验 ⊭`) & Evaluative Independence (`独 ⊭`) -/

def reserveOkTrace (floorR : Nat) (tr : Nat → DualModState) : Prop :=
  ∀ t : Nat, floorR ≤ (tr t).reserve

def goodModTrace : Nat → DualModState := fun _ => ⟨1, 0, 2⟩

def collapseAfterTrace (T : Nat) : Nat → DualModState :=
  fun t => cond (Nat.ble t T) ⟨1, 0, 2⟩ ⟨1, 0, 0⟩

/-- **Model–World Boundary (`验 ⊭`, `neuromod_prefix_undecided`):**
Every sound finite-prefix monitor reading observable `gain` passes `collapseAfterTrace T` at `T`
despite collapse at `T + 1`. -/
theorem neuromod_prefix_undecided (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, reserveOkTrace 1 tr →
      refutes (DualTraceExtinction.takePrefix (fun t => (tr t).gain) T) = false) :
    refutes (DualTraceExtinction.takePrefix (fun t => (collapseAfterTrace T t).gain) T) = false := by
  have hPrefixEq :
      DualTraceExtinction.takePrefix (fun t => (goodModTrace t).gain) T =
      DualTraceExtinction.takePrefix (fun t => (collapseAfterTrace T t).gain) T := by
    apply DualTraceExtinction.takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change (goodModTrace t).gain = (cond (Nat.ble t T) ⟨1, 0, 2⟩ (⟨1, 0, 0⟩ : DualModState)).gain
    rw [hBle]
    rfl
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → DualModState) =>
      DualTraceExtinction.takePrefix (fun t => (tr t).gain) n)
    T
    hPrefixEq
    (fun _ => Nat.le_succ 1)
    refutes
    hSound

def NeuromodEvalLaw (s : DualModState) (_v : Bool) : Prop :=
  Viability.Kernel (dualModProcess 3) (DualModGuard 3 1) s

theorem neuromod_eval_law_inhabited : NeuromodEvalLaw ⟨1, 0, 2⟩ false :=
  phasic_tonic_regime_switch_viable 3 1 ⟨1, 0, 2⟩ ⟨Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2), Nat.le_succ 1⟩

/-- **Is–Ought Boundary (`独 ⊭`, `neuromod_eval_indep`):**
`NeuromodEvalLaw` is `Independent` (`ParamIndep`) and entails no non-universal normative claim. -/
theorem neuromod_eval_indep :
    Independent NeuromodEvalLaw ∧
    ¬ (∀ s v, NeuromodEvalLaw s v → v = true) := by
  have hIndep : Independent NeuromodEvalLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail neuromod_eval_law_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end NeuroBoundaryBridges.NeuromodulatorRouting
