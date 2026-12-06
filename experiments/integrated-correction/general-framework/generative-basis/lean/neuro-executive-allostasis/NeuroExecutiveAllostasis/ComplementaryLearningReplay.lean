import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Complementary Learning Systems (`CLS`) & Sleep Replay Bounds (`NS-06`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) constructive formalization of:
1. **Sequential Catastrophic Overwrite (`single_overwrite_destroys_old_schema`):**
   A naive fast-only single update zeroes the retained older schema `slowOld`, violating
   bilateral retention viability (`clsViable`).
2. **CLS Dual-System Interleaved Anchored Replay (`cls_anchored_orbit_viable`):**
   Pattern-separated fast episodic buffering paired with grounded slow interleaved
   integration preserves both `slowOld` and `slowNew` above reserve `floor` over every horizon.
3. **Stale Unanchored Self-Replay Drift (`stale_self_replay_drains_reserve`) & Repair (`reanchor_restores_cls_viability`):**
   Replaying stale buffered activity without ground-truth anchoring drains metabolic/viability
   reserve below `floor`; periodic external re-anchoring prevents runaway self-replay collapse.
4. **Rule 2 Non-Necessity Falsifier (`external_interleaved_single_net_viable`) & SHY Boundary (`shy_downscale_erases_fragile_schema`):**
   An externally interleaved single distributed network preserves both schemas without a
   dedicated anatomical hippocampus (`fastBuf = 0`), whereas pure un-instructive synaptic
   downscaling (`SHY`) erases marginal fragile schemas (`slowOld = 1`).
5. **Boundaries (`cls_vs_overwrite_fiber_split`, `cls_prefix_undecided`, `cls_eval_indep`):**
   New-task surface accuracy (`slowNew`) cannot separate dual retention from older-schema
   erasure (`FiberSplit`), finite prefixes never certify eternal safety (`验 ⊭`), and CLS
   consolidation dynamics entail no normative orientation (`独 ⊭`).

Not proved: empirical rodent/human EEG spindle-ripple coupling, continuous catastrophic
interference bounds in overparameterized neural networks, or wet-lab sleep recordings (Rule 2).
-/

namespace NeuroExecutiveAllostasis.ComplementaryLearningReplay

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence

/-- Discrete dual-memory state for fast episodic buffering (`fastBuf`) and slow semantic schemas. -/
structure CLSState where
  slowOld : Nat
  slowNew : Nat
  fastBuf : Nat
  reserve : Nat
  floor : Nat
deriving DecidableEq, Repr

/-- Joint schema retention and substrate reserve viability predicate. -/
def clsViable (s : CLSState) : Prop :=
  0 < s.slowOld ∧ 0 < s.slowNew ∧ s.floor ≤ s.reserve

theorem le_add_right_step (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_succ_of_le ih

/-- Single-system fast sequential overwrite destroys `slowOld` while incrementing `slowNew`. -/
def singleOverwriteStep (s : CLSState) : CLSState :=
  { slowOld := 0
  , slowNew := s.slowNew + 1
  , fastBuf := 0
  , reserve := s.reserve - 1
  , floor := s.floor }

theorem single_overwrite_destroys_old_schema (s : CLSState) :
    (singleOverwriteStep s).slowOld = 0 ∧ ¬ clsViable (singleOverwriteStep s) := by
  refine ⟨rfl, ?_⟩
  intro hViab
  have hPos : 0 < (0 : Nat) := hViab.1
  exact Nat.lt_irrefl 0 hPos

/-- Grounded CLS interleaved replay integrates new items while preserving `slowOld` and reserve. -/
def clsAnchoredStep (s : CLSState) : CLSState :=
  { slowOld := s.slowOld
  , slowNew := s.slowNew + 1
  , fastBuf := 1
  , reserve := s.reserve
  , floor := s.floor }

def clsAnchoredOrbit (s : CLSState) : Nat → CLSState
  | 0 => s
  | k + 1 => clsAnchoredStep (clsAnchoredOrbit s k)

theorem cls_anchored_step_preserves (s : CLSState) (h : clsViable s) :
    clsViable (clsAnchoredStep s) := by
  refine ⟨h.1, Nat.succ_pos s.slowNew, h.2.2⟩

theorem cls_anchored_orbit_viable (s : CLSState) (h : clsViable s) :
    ∀ k : Nat, clsViable (clsAnchoredOrbit s k)
  | 0 => h
  | k + 1 => cls_anchored_step_preserves (clsAnchoredOrbit s k) (cls_anchored_orbit_viable s h k)

/-- Unanchored stale self-replay increments error bias and drains reserve per cycle. -/
def staleSelfReplayStep (s : CLSState) : CLSState :=
  { slowOld := s.slowOld
  , slowNew := s.slowNew + s.fastBuf
  , fastBuf := s.fastBuf
  , reserve := s.reserve - 1
  , floor := s.floor }

def staleSelfReplayOrbit (s : CLSState) : Nat → CLSState
  | 0 => s
  | k + 1 => staleSelfReplayStep (staleSelfReplayOrbit s k)

theorem stale_orbit_reserve_eq (s : CLSState) :
    ∀ k : Nat, (staleSelfReplayOrbit s k).reserve = Nat.rec s.reserve (fun _ acc => acc - 1) k
  | 0 => rfl
  | k + 1 => by
    change (staleSelfReplayOrbit s k).reserve - 1 = (Nat.rec s.reserve (fun _ acc => acc - 1) k : Nat) - 1
    rw [stale_orbit_reserve_eq s k]

theorem sub_one_rec_zero (r : Nat) : ∀ k : Nat, r ≤ k →
    (Nat.rec r (fun _ acc => acc - 1) k : Nat) = 0 := by
  intro k hk
  induction k generalizing r with
  | zero =>
    cases hR : r with
    | zero => rfl
    | succ m =>
      rw [hR] at hk
      exact absurd hk (Nat.not_succ_le_zero m)
  | succ m ih =>
    cases r with
    | zero =>
      change (Nat.rec 0 (fun _ acc => acc - 1) m : Nat) - 1 = 0
      rw [ih 0 (Nat.zero_le m)]
    | succ r' =>
      have hShift : ∀ t n : Nat, (Nat.rec (t + 1) (fun _ acc => acc - 1) n : Nat) - 1 =
          Nat.rec t (fun _ acc => acc - 1) n := by
        intro t n
        induction n with
        | zero => rfl
        | succ j ihj =>
          change (Nat.rec (t + 1) (fun _ acc => acc - 1) j - 1) - 1 =
            Nat.rec t (fun _ acc => acc - 1) j - 1
          rw [ihj]
      change (Nat.rec (r' + 1) (fun _ acc => acc - 1) m : Nat) - 1 = 0
      rw [hShift r' m]
      exact ih r' (Nat.le_of_succ_le_succ hk)

theorem stale_orbit_floor_eq (s : CLSState) :
    ∀ k : Nat, (staleSelfReplayOrbit s k).floor = s.floor
  | 0 => rfl
  | k + 1 => by
    change (staleSelfReplayOrbit s k).floor = s.floor
    exact stale_orbit_floor_eq s k

theorem stale_self_replay_drains_reserve (s : CLSState) (k : Nat)
    (hDrain : s.reserve ≤ k) (hFloor : 0 < s.floor) :
    (staleSelfReplayOrbit s k).reserve = 0 ∧ ¬ clsViable (staleSelfReplayOrbit s k) := by
  have hRes : (staleSelfReplayOrbit s k).reserve = 0 := by
    rw [stale_orbit_reserve_eq s k]
    exact sub_one_rec_zero s.reserve k hDrain
  refine ⟨hRes, ?_⟩
  intro hViab
  have hLe : s.floor ≤ 0 := by
    have hVRes := hViab.2.2
    rw [stale_orbit_floor_eq s k, hRes] at hVRes
    exact hVRes
  exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hFloor hLe)

/-- Constructive repair: purge stale buffer against external ground truth (`fastBuf := 0`) and restore headroom. -/
def reanchorFastBuffer (s : CLSState) : CLSState :=
  { s with fastBuf := 0, reserve := s.floor + 2 }

theorem reanchor_restores_cls_viability (s : CLSState) (hOld : 0 < s.slowOld) (hNew : 0 < s.slowNew) :
    clsViable (reanchorFastBuffer s) :=
  ⟨hOld, hNew, le_add_right_step s.floor 2⟩

/-- Externally interleaved single network (`fastBuf = 0`) achieves dual retention without separate buffer. -/
def externalInterleavedStep (s : CLSState) : CLSState :=
  { slowOld := s.slowOld
  , slowNew := s.slowNew + 1
  , fastBuf := 0
  , reserve := s.reserve
  , floor := s.floor }

def externalInterleavedOrbit (s : CLSState) : Nat → CLSState
  | 0 => s
  | k + 1 => externalInterleavedStep (externalInterleavedOrbit s k)

theorem external_interleaved_step_preserves (s : CLSState) (h : clsViable s) :
    clsViable (externalInterleavedStep s) ∧ (externalInterleavedStep s).fastBuf = 0 :=
  ⟨⟨h.1, Nat.succ_pos s.slowNew, h.2.2⟩, rfl⟩

theorem external_interleaved_single_net_viable (s : CLSState) (h : clsViable s) (hBuf : s.fastBuf = 0) :
    ∀ k : Nat, clsViable (externalInterleavedOrbit s k) ∧ (externalInterleavedOrbit s k).fastBuf = 0
  | 0 => ⟨h, hBuf⟩
  | k + 1 =>
    external_interleaved_step_preserves (externalInterleavedOrbit s k)
      (external_interleaved_single_net_viable s h hBuf k).1

/-- Pure synaptic downscaling without instructive rehearsal erases fragile single-count schema (`slowOld = 1`). -/
def shyPureDownscaleStep (s : CLSState) : CLSState :=
  { s with slowOld := s.slowOld - 1, slowNew := s.slowNew - 1 }

theorem shy_downscale_erases_fragile_schema (newCnt res flr : Nat) :
    (shyPureDownscaleStep ⟨1, newCnt, 0, res, flr⟩).slowOld = 0 ∧
    ¬ clsViable (shyPureDownscaleStep ⟨1, newCnt, 0, res, flr⟩) := by
  refine ⟨rfl, ?_⟩
  intro hViab
  exact Nat.lt_irrefl 0 hViab.1

/-- Surface readout tracking only recent-task score `slowNew`. -/
def surfaceSlowNew (s : CLSState) : Nat := s.slowNew
def CLSSurfaceAgree (x y : CLSState) : Prop := surfaceSlowNew x = surfaceSlowNew y

def viableSeed : CLSState := ⟨2, 1, 1, 4, 2⟩
def overwrittenSeed : CLSState := singleOverwriteStep ⟨2, 1, 1, 4, 2⟩

theorem cls_surface_agreement_witness :
    CLSSurfaceAgree (clsAnchoredStep ⟨2, 1, 1, 4, 2⟩) overwrittenSeed ∧
    clsViable (clsAnchoredStep ⟨2, 1, 1, 4, 2⟩) ∧
    ¬ clsViable overwrittenSeed := by
  refine ⟨rfl, ?_, (single_overwrite_destroys_old_schema ⟨2, 1, 1, 4, 2⟩).2⟩
  exact ⟨Nat.succ_pos 1, Nat.succ_pos 1, le_add_right_step 2 2⟩

/-- **Observation Cone `FiberSplit` (`cls_vs_overwrite_fiber_split`):**
Evaluating only `surfaceSlowNew` cannot distinguish viable dual retention from catastrophic forgetting. -/
theorem cls_vs_overwrite_fiber_split
    (cert : CLSState → Prop)
    (hClosed : Kernel.Modal.Closed CLSSurfaceAgree cert) :
    ((∀ s, cert s → clsViable s) → ¬ cert (clsAnchoredStep ⟨2, 1, 1, 4, 2⟩)) ∧
    ((∀ s, clsViable s → cert s) → cert overwrittenSeed) ∧
    ¬ ((∀ s, clsViable s → cert s) ∧ (∀ s, cert s → clsViable s)) :=
  Kernel.Modal.agree_refutes_closed_cert
    cls_surface_agreement_witness.1
    cls_surface_agreement_witness.2.1
    cls_surface_agreement_witness.2.2
    cert
    hClosed

/--Prefix slice helper. -/
def takePrefix {α : Type} (tr : Nat → α) : Nat → List α
  | 0 => [tr 0]
  | n + 1 => takePrefix tr n ++ [tr (n + 1)]

theorem takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : Nat → α} (T : Nat)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    takePrefix tr₁ T = takePrefix tr₂ T := by
  induction T with
  | zero =>
    change [tr₁ 0] = [tr₂ 0]
    rw [hAgree 0 (Nat.le_refl 0)]
  | succ k ih =>
    change takePrefix tr₁ k ++ [tr₁ (k + 1)] = takePrefix tr₂ k ++ [tr₂ (k + 1)]
    rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (Nat.le_refl (k + 1))]

def foreverViableCLS (tr : Nat → CLSState) : Prop := ∀ t : Nat, clsViable (tr t)
def goodCLSTrace : Nat → CLSState := fun k => clsAnchoredOrbit viableSeed k
def switchStaleTrace (T : Nat) : Nat → CLSState :=
  fun t => cond (Nat.ble t T) (goodCLSTrace t) (singleOverwriteStep (goodCLSTrace T))

theorem switchStaleTrace_unsafe (T : Nat) : ¬ foreverViableCLS (switchStaleTrace T) := by
  intro hSafe
  have hBad := hSafe (T + 1)
  have hBle : Nat.ble (T + 1) T = false := by
    cases hB : Nat.ble (T + 1) T with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true hB) (Nat.not_succ_le_self T)
  unfold switchStaleTrace at hBad
  rw [hBle] at hBad
  exact (single_overwrite_destroys_old_schema (goodCLSTrace T)).2 hBad

/-- **Model–World Finite-Prefix Boundary (`验 ⊭`, `cls_prefix_undecided`):** -/
theorem cls_prefix_undecided (T : Nat)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr, foreverViableCLS tr → refutes (takePrefix (fun t => surfaceSlowNew (tr t)) T) = false) :
    refutes (takePrefix (fun t => surfaceSlowNew (switchStaleTrace T t)) T) = false := by
  have hPrefixEq :
      takePrefix (fun t => surfaceSlowNew (goodCLSTrace t)) T =
      takePrefix (fun t => surfaceSlowNew (switchStaleTrace T t)) T := by
    apply takePrefix_eq_of_agree T
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change surfaceSlowNew (goodCLSTrace t) =
      surfaceSlowNew (cond (Nat.ble t T) (goodCLSTrace t) (singleOverwriteStep (goodCLSTrace T)))
    rw [hBle]
    rfl
  exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → CLSState) => takePrefix (fun t => surfaceSlowNew (tr t)) n)
    T
    hPrefixEq
    (fun k => cls_anchored_orbit_viable viableSeed ⟨Nat.succ_pos 1, Nat.succ_pos 0, le_add_right_step 2 2⟩ k)
    refutes
    hSound

def CLSDynamicsLaw (s : CLSState) (_v : Bool) : Prop := clsViable s

theorem cls_dynamics_inhabited : CLSDynamicsLaw viableSeed false :=
  ⟨Nat.succ_pos 1, Nat.succ_pos 0, le_add_right_step 2 2⟩

/-- **Is–Ought Boundary (`独 ⊭`, `cls_eval_indep`):** -/
theorem cls_eval_indep :
    Independent CLSDynamicsLaw ∧
    ¬ (∀ s v, CLSDynamicsLaw s v → v = true) := by
  have hIndep : Independent CLSDynamicsLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail cls_dynamics_inhabited (v₀ := false) ?_⟩
  intro hEq
  exact Bool.noConfusion hEq

end NeuroExecutiveAllostasis.ComplementaryLearningReplay
