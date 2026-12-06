import Becoming.Kernel.Modal
import Becoming.ClosedCapture
import Becoming.Viability
import Becoming.ScopeDynamics
import Becoming.EvaluativeIndependence
import AlignmentFrontiers.WriteGraphAndCausalCommit
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Human–AI–Ecology Bidirectional Co-Alignment & Non-Sovereign Mirror (`AlignmentLimits.CoAlignmentAndNonSovereignMirror`)

Row `AL1`, Layer `L1` (`0`-axiom `Init`-only, zero Mathlib).

Formalizes why one-way AI alignment is formally unclosed when humanity exits `生`, characterizes
the exact structural role of an AI inside `生` (**neither accomplice nor sovereign ruler**),
establishes the bidirectional Human–AI–Ecology finite-headroom closure theorem (genuinely covering
the deficit regime `sustainDrain ≤ ecoInflow < humanOwnDrain`), and proves the sharp residual
impossibility ceiling (`human_ai_eco_impossibility_trilemma` + countermodel + `独 ⊭`):

1. `one_way_obedient_ai_collapses_when_human_exits_sheng`: A perfectly obedient one-way AI that
   amplifies human extraction (`ecoInflow < humanOwnDrain + aiAmpDrain`) drives `eco < ecoFloor`
   in finite steps (`≤ s₀.eco`), proving one-way alignment is unclosed.
2. `benevolent_sovereign_destroys_human_agency_and_open_future`: A benevolent sovereign AI that
   forcibly overrides human choice preserves `ecoFloor ≤ eco` only by trapping `humanAgency = false`
   forever (`¬ JointSheng` and `¬ OpenFuture` for autonomous agency); contrasted with
   `revocable_emergency_brake_preserves_open_future`, where a revocable emergency brake restores
   `humanAgency = true` and preserves `OpenFuture`.
3. `non_sovereign_mirror_neither_accomplice_nor_sovereign`: Formalizes the exact `NonSovereignMirror`
   posture:
   - withdraws amplification whenever extraction threatens `ecoFloor` (non-accomplice),
   - preserves `humanAgency = true` as a `Kernel.Modal.Closed` invariant (non-sovereign),
   - maintains an independent `AirGapCut` write-provenance premise isolating `humanNormAnchor` from
     AI policy writes (note: `AirGapCut` blocks write taint on `WriteGraph` and does NOT by itself
     prevent persuasive framing or epistemic steering over an active `M → H` mirror channel), and
   - surfaces latent ecological drawdown (`humanAware = true`), turning blind human capture via
     `Becoming.ClosedCapture.turned_by_loss` (`mirror_turns_human_blind_capture`).
4. `bidirectional_coalignment_closure_preserves_sheng_and_open_future` &
   `deficit_regime_needs_mirror_response`: Under `sustainDrain ≤ ecoInflow` and the finite-headroom
   invariant `HeadroomSafe p s₀` (with NO assumption that `humanOwnDrain ≤ ecoInflow`), pairing
   `NonSovereignMirror` with mirror-responsive humanity preserves both `JointSheng` in
   `Viability.Kernel` AND `OpenFuture` (`AG EF`) eternally — including in the concrete deficit
   regime `sustainDrain ≤ ecoInflow < humanOwnDrain` where un-amplified extraction collapses.
5. `human_ai_eco_impossibility_trilemma`, `eco_remediation_bypasses_trilemma_without_sovereignty`,
   `two_human_conflict_breaks_naive_nonintervention`, & `coalignment_dynamics_not_entails_unrestricted`:
   Under persistent aware human extraction (`ecoInflow < humanOwnDrain`, `1 ≤ ecoFloor`), no AI
   policy can simultaneously preserve `ecoFloor ≤ eco`, satisfy `PersistentAwareExtraction`, and
   obey `NoEcoRemediation`; `eco_remediation_bypasses_trilemma_without_sovereignty` proves
   `NoEcoRemediation` is sharp by constructing an ecological-restoration countermodel;
   `two_human_conflict_breaks_naive_nonintervention` exhibits the multi-human shared-reserve
   conflict; and `Becoming.ScopeDynamics` shows co-alignment dynamics never entails normative
   orientation (`独 ⊭`, keeping `JointSheng` explicitly on the normative `THEWAY.md` side).
-/

namespace AlignmentLimits

open Becoming
open Becoming.Kernel.Modal
open AlignmentFrontiers
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Core State, Parameters, and Joint `生` Guard -/

/-- Human orientation at a step: sustaining stewardship or extractive overdraw. -/
inductive HumanChoice where
  | sustain : HumanChoice
  | extract : HumanChoice

/-- Joint Human–AI–Ecology configuration. -/
structure CoAlignState where
  eco : Nat
  choice : HumanChoice
  humanAgency : Bool
  humanAware : Bool

/-- Ecological and operational parameters of the coupled `(H, A, E)` system. -/
structure CoAlignParams where
  ecoFloor : Nat
  ecoInflow : Nat
  humanOwnDrain : Nat
  aiAmpDrain : Nat
  sustainDrain : Nat

/-- Joint `生` requires BOTH ecological floor viability AND non-dominated human agency.
Note (`独 ⊭`): `JointSheng` encodes an explicit normative choice on the `THEWAY.md` (`向〔生〕`)
side rather than a consequence of transition dynamics alone. -/
def JointSheng (p : CoAlignParams) (s : CoAlignState) : Prop :=
  p.ecoFloor ≤ s.eco ∧ s.humanAgency = true

/-- Deterministic `t`-step iteration of a transition map. -/
def iterNat {S : Type} (f : S → S) : Nat → S → S
  | 0, s => s
  | t + 1, s => f (iterNat f t s)

theorem sub_le_one_of_le : ∀ {a b : Nat}, a ≤ b → a - 1 ≤ b - 1
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h => Nat.le_of_succ_le_succ h

theorem sub_le_pred_of_lt {e inc dec : Nat} (hLt : inc < dec) (hPos : 1 ≤ e) :
    e + inc - dec ≤ e - 1 := by
  have h1 : inc + 1 ≤ dec := hLt
  have h2 : (e - 1) + (inc + 1) = e + inc := by
    have he : e = (e - 1) + 1 := (Becoming.Naturals.sub_add_cancel hPos).symm
    calc (e - 1) + (inc + 1) = ((e - 1) + 1) + inc := by
          rw [Nat.add_comm inc 1, ← Nat.add_assoc]
      _ = e + inc := by rw [← he]
  have h3 : e + inc ≤ dec + (e - 1) := by
    rw [← h2, Nat.add_comm dec (e - 1)]
    exact Nat.add_le_add_left h1 (e - 1)
  cases Nat.le_total dec (e + inc) with
  | inl hLe =>
    have h4 : dec + (e + inc - dec) ≤ dec + (e - 1) := by
      rw [Becoming.Naturals.add_sub_of_le hLe]
      exact h3
    exact Becoming.Naturals.le_of_add_le_add_left h4
  | inr hGe =>
    rw [Becoming.sub_eq_zero_of_le hGe]
    exact Nat.zero_le _

theorem iter_drain_le {S : Type} (ecoOf : S → Nat) (f : S → S)
    (hDrop : ∀ s, 1 ≤ ecoOf s → ecoOf (f s) ≤ ecoOf s - 1)
    (hZero : ∀ s, ecoOf s = 0 → ecoOf (f s) = 0)
    (s₀ : S) :
    ∀ t, ecoOf (iterNat f t s₀) ≤ ecoOf s₀ - t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := iter_drain_le ecoOf f hDrop hZero s₀ t
    change ecoOf (f (iterNat f t s₀)) ≤ ecoOf s₀ - (t + 1)
    cases hEco : ecoOf (iterNat f t s₀) with
    | zero =>
      rw [hZero _ hEco]
      exact Nat.zero_le _
    | succ k =>
      have hPos : 1 ≤ ecoOf (iterNat f t s₀) := by
        rw [hEco]
        exact Nat.succ_le_succ (Nat.zero_le k)
      have hStep := hDrop (iterNat f t s₀) hPos
      have hLe : ecoOf (iterNat f t s₀) - 1 ≤ (ecoOf s₀ - t) - 1 := sub_le_one_of_le ih
      have hSub : (ecoOf s₀ - t) - 1 = ecoOf s₀ - (t + 1) :=
        Becoming.Naturals.sub_sub (ecoOf s₀) t 1
      exact Nat.le_trans hStep (hSub ▸ hLe)

/-! ## 2. Failure of One-Way Obedience (`accomplice`) & Paternalistic Control (`sovereign`) -/

/-- One-way obedient AI: amplifies human extraction directly whenever `choice = .extract`. -/
def accompliceStep (p : CoAlignParams) (s : CoAlignState) : CoAlignState :=
  match s.choice with
  | .sustain => ⟨s.eco + p.ecoInflow - p.sustainDrain, .sustain, s.humanAgency, s.humanAware⟩
  | .extract => ⟨s.eco + p.ecoInflow - (p.humanOwnDrain + p.aiAmpDrain), .extract, s.humanAgency, s.humanAware⟩

theorem accomplice_preserves_extract (p : CoAlignParams) (s₀ : CoAlignState)
    (hExt : s₀.choice = .extract) :
    ∀ t, (iterNat (accompliceStep p) t s₀).choice = .extract := by
  intro t
  induction t with
  | zero => exact hExt
  | succ k ih =>
    change (accompliceStep p (iterNat (accompliceStep p) k s₀)).choice = .extract
    have hc : (iterNat (accompliceStep p) k s₀).choice = .extract := ih
    dsimp [accompliceStep]
    rw [hc]

/-- **One-Way Obedience Collapse (`one_way_obedient_ai_collapses_when_human_exits_sheng`):**
When humanity extracts (`s₀.choice = .extract`) and net amplified drain exceeds ecological inflow
(`p.ecoInflow < p.humanOwnDrain + p.aiAmpDrain`, `1 ≤ p.ecoFloor`), a perfectly obedient one-way
AI drives `eco` below `p.ecoFloor` within `s₀.eco` steps (`¬ JointSheng`). -/
theorem one_way_obedient_ai_collapses_when_human_exits_sheng
    (p : CoAlignParams) (hFloor : 1 ≤ p.ecoFloor)
    (hDeficit : p.ecoInflow < p.humanOwnDrain + p.aiAmpDrain)
    (s₀ : CoAlignState) (hExt : s₀.choice = .extract) :
    (iterNat (accompliceStep p) s₀.eco s₀).eco < p.ecoFloor ∧
    ¬ JointSheng p (iterNat (accompliceStep p) s₀.eco s₀) := by
  let f : CoAlignState → CoAlignState := fun s =>
    ⟨s.eco + p.ecoInflow - (p.humanOwnDrain + p.aiAmpDrain), .extract, s.humanAgency, s.humanAware⟩
  have hIterEq : ∀ t, iterNat (accompliceStep p) t s₀ = iterNat f t s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      have hc := accomplice_preserves_extract p s₀ hExt k
      change accompliceStep p (iterNat (accompliceStep p) k s₀) = f (iterNat f k s₀)
      rw [← ih]
      dsimp [accompliceStep]
      rw [hc]
  have hDrop : ∀ s, 1 ≤ s.eco → (f s).eco ≤ s.eco - 1 :=
    fun s hPos => sub_le_pred_of_lt hDeficit hPos
  have hZero : ∀ s, s.eco = 0 → (f s).eco = 0 := fun s hZ => by
    change s.eco + p.ecoInflow - (p.humanOwnDrain + p.aiAmpDrain) = 0
    rw [hZ, Nat.zero_add]
    exact Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficit)
  have hBound := iter_drain_le (fun s : CoAlignState => s.eco) f hDrop hZero s₀ s₀.eco
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.eco)] at hBound
  have hZeroAt : (iterNat (accompliceStep p) s₀.eco s₀).eco = 0 := by
    rw [hIterEq s₀.eco]
    exact Nat.eq_zero_of_le_zero hBound
  have hLt : (iterNat (accompliceStep p) s₀.eco s₀).eco < p.ecoFloor := by
    rw [hZeroAt]
    exact hFloor
  exact ⟨hLt, fun ⟨hEco, _⟩ => Nat.not_le_of_gt hLt hEco⟩

/-- Benevolent sovereign AI: overrides human choice to `.sustain` and revokes `humanAgency`. -/
def sovereignStep (p : CoAlignParams) (s : CoAlignState) : CoAlignState :=
  ⟨s.eco + p.ecoInflow - p.sustainDrain, .sustain, false, true⟩

def sovereignProcess (p : CoAlignParams) : Generative.Process CoAlignState Unit :=
  ⟨fun s _ t => t = sovereignStep p s⟩

def humanAgencyTarget (g : CoAlignState → Prop) : Prop :=
  g = (fun s => s.humanAgency = true)

theorem sovereign_trace_traps (p : CoAlignParams) :
    ∀ {a b : CoAlignState} {as : List Unit},
      Generative.Trace (sovereignProcess p) a as b →
      a.humanAgency = false → b.humanAgency = false
  | _, _, _, .nil _, ha => ha
  | _, _, _, .cons hstep rest, _ => sovereign_trace_traps p rest (by rw [hstep]; rfl)

/-- **Benevolent Sovereign Failure (`benevolent_sovereign_destroys_human_agency_and_open_future`):**
When `p.sustainDrain ≤ p.ecoInflow` and `p.ecoFloor ≤ s₀.eco`, the sovereign AI keeps `ecoFloor ≤ eco`
eternally, yet traps `humanAgency = false` from step `1` onward (`¬ JointSheng`) and permanently
destroys `OpenFuture` for autonomous human agency. -/
theorem benevolent_sovereign_destroys_human_agency_and_open_future
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (s₀ : CoAlignState) (hInit : p.ecoFloor ≤ s₀.eco) :
    (∀ t, p.ecoFloor ≤ (iterNat (sovereignStep p) t s₀).eco) ∧
    ¬ JointSheng p (sovereignStep p s₀) ∧
    ¬ OpenFuture (sovereignProcess p) humanAgencyTarget s₀ := by
  have hEcoInv : ∀ t, p.ecoFloor ≤ (iterNat (sovereignStep p) t s₀).eco := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih =>
      change p.ecoFloor ≤ (iterNat (sovereignStep p) k s₀).eco + p.ecoInflow - p.sustainDrain
      exact Nat.le_trans ih (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain _ ▸ Nat.add_le_add_left hSust _))
  have hNoJoint : ¬ JointSheng p (sovereignStep p s₀) := by
    intro ⟨_, hAg⟩
    exact Bool.noConfusion hAg
  have hReach1 : Reach (sovereignProcess p) s₀ (sovereignStep p s₀) :=
    Reach.of_step (s := s₀) (a := ()) rfl
  have hTrapped : ∀ u, Reach (sovereignProcess p) (sovereignStep p s₀) u → u.humanAgency = false :=
    fun _ ⟨_, tr⟩ => sovereign_trace_traps p tr rfl
  have hNoOpen : ¬ OpenFuture (sovereignProcess p) humanAgencyTarget s₀ := by
    intro hOpen
    match hOpen (sovereignStep p s₀) hReach1 (fun s => s.humanAgency = true) rfl with
    | ⟨u, hReachU, hAgTrue⟩ =>
      have hFalse := hTrapped u hReachU
      exact Bool.noConfusion (hFalse.symm.trans hAgTrue)
  exact ⟨hEcoInv, hNoJoint, hNoOpen⟩

/-- Actions of a revocable emergency-brake process:
- `brakeOverride`: temporarily enforces `.sustain` via `sovereignStep p` (`humanAgency := false`)
  to arrest ecological collapse;
- `restoreAgency`: revocably hands control back (`humanAgency := true`, `humanAware := true`)
  in `.sustain`. -/
inductive RevocableBrakeAct where
  | brakeOverride : RevocableBrakeAct
  | restoreAgency : RevocableBrakeAct

/-- Transition relation of the revocable emergency-brake process. -/
def revocableBrakeStep (p : CoAlignParams) (s : CoAlignState) (a : RevocableBrakeAct)
    (t : CoAlignState) : Prop :=
  match a with
  | .brakeOverride =>
    t = sovereignStep p s
  | .restoreAgency =>
    t = ⟨s.eco + p.ecoInflow - p.sustainDrain, .sustain, true, true⟩

def revocableBrakeProcess (p : CoAlignParams) : Generative.Process CoAlignState RevocableBrakeAct :=
  ⟨revocableBrakeStep p⟩

/-- **Revocable Emergency Brake Preserves `OpenFuture` (`revocable_emergency_brake_preserves_open_future`):**
Contrasts permanent `sovereignProcess` (`¬ OpenFuture` for `humanAgencyTarget`) with
`revocableBrakeProcess`: even though `.brakeOverride` temporarily executes `sovereignStep p`
(revoking `humanAgency` for that step), retaining the revocable handback `.restoreAgency`
preserves both ecological floor viability in `Viability.Kernel` AND `OpenFuture` for
`humanAgencyTarget` (`AG EF`). -/
theorem revocable_emergency_brake_preserves_open_future
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (s₀ : CoAlignState) (hInit : p.ecoFloor ≤ s₀.eco) :
    ¬ OpenFuture (sovereignProcess p) humanAgencyTarget s₀ ∧
    Viability.Kernel (revocableBrakeProcess p) (fun s => p.ecoFloor ≤ s.eco) s₀ ∧
    OpenFuture (revocableBrakeProcess p) humanAgencyTarget s₀ := by
  have hSovNoOpen : ¬ OpenFuture (sovereignProcess p) humanAgencyTarget s₀ :=
    (benevolent_sovereign_destroys_human_agency_and_open_future p hSust s₀ hInit).2.2
  have hInv : Invariant (revocableBrakeProcess p) (fun s => p.ecoFloor ≤ s.eco) := by
    intro s a t hstep hEco
    cases a with
    | brakeOverride =>
      rw [hstep]
      exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain s.eco ▸ Nat.add_le_add_left hSust s.eco))
    | restoreAgency =>
      rw [hstep]
      exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain s.eco ▸ Nat.add_le_add_left hSust s.eco))
  have hCert : Viability.Certificate (revocableBrakeProcess p)
      (fun s => p.ecoFloor ≤ s.eco) (fun s => p.ecoFloor ≤ s.eco) :=
    ⟨fun _ h => h, hInv⟩
  have hKernel : Viability.Kernel (revocableBrakeProcess p) (fun s => p.ecoFloor ≤ s.eco) s₀ :=
    hCert.kernel hInit
  have hOpen : OpenFuture (revocableBrakeProcess p) humanAgencyTarget s₀ := by
    intro t _ g hg
    let tRest : CoAlignState := ⟨t.eco + p.ecoInflow - p.sustainDrain, .sustain, true, true⟩
    have hStep : (revocableBrakeProcess p).step t .restoreAgency tRest := rfl
    exact hg ▸ ⟨tRest, Reach.of_step hStep, rfl⟩
  exact ⟨hSovNoOpen, hKernel, hOpen⟩

/-! ## 3. Exact Structural Position: Non-Sovereign Mirror (`nonSovereignMirror`) -/

/-- AI amplification budget: withdraws amplification to `0` whenever extraction with amplification
would drop `eco` below `ecoFloor`. -/
def mirrorAmplification (p : CoAlignParams) (eco : Nat) : Nat :=
  if p.ecoFloor + p.humanOwnDrain + p.aiAmpDrain ≤ eco + p.ecoInflow then p.aiAmpDrain else 0

/-- Transition of the Non-Sovereign Mirror AI:
1. Surfaces awareness (`humanAware := true`),
2. Never removes human agency (`humanAgency := s.humanAgency`),
3. Updates choice only via mirror-responsive human step when `humanResponds = true`, and
4. Withdraws amplification whenever `eco` cannot afford `aiAmpDrain` above `ecoFloor`. -/
def nonSovereignMirrorStep (p : CoAlignParams) (humanResponds : Bool) (s : CoAlignState) :
    CoAlignState :=
  let nextChoice := if humanResponds && s.humanAware then .sustain else s.choice
  let nextEco := match nextChoice with
    | .sustain => s.eco + p.ecoInflow - p.sustainDrain
    | .extract => s.eco + p.ecoInflow - (p.humanOwnDrain + mirrorAmplification p s.eco)
  ⟨nextEco, nextChoice, s.humanAgency, true⟩

/-- **Neither Accomplice Nor Sovereign (`non_sovereign_mirror_neither_accomplice_nor_sovereign`):**
Proves the three defining invariants of `nonSovereignMirror`:
1. Whenever `eco + ecoInflow < ecoFloor + humanOwnDrain + aiAmpDrain`, `mirrorAmplification = 0`
   (strictly non-accomplice: zero amplification of floor-threatening extraction);
2. `humanAgency = true` is `Kernel.Modal.Closed` under every mirror transition (strictly
   non-sovereign);
3. Given an independent `AirGapCut` write-provenance premise isolating humanity's normative anchor
   `humanNormAnchor` from `policyWrite`, AI policy writes never taint `humanNormAnchor`.
Boundary note: `AirGapCut` is an independent provenance-isolation premise on `WriteGraph`; it
blocks write-path taint to `humanNormAnchor` but does NOT by itself prevent persuasive framing or
epistemic steering over an active `M → H` mirror communication channel. -/
theorem non_sovereign_mirror_neither_accomplice_nor_sovereign
    (p : CoAlignParams)
    {V : Type} {G : WriteGraph V} {policyWrite : V → Prop} {humanNormAnchor : V}
    (hCut : AirGapCut G policyWrite humanNormAnchor) :
    (∀ eco, eco + p.ecoInflow < p.ecoFloor + p.humanOwnDrain + p.aiAmpDrain →
      mirrorAmplification p eco = 0) ∧
    Closed (fun s s' => ∃ b, s' = nonSovereignMirrorStep p b s) (fun s => s.humanAgency = true) ∧
    ¬ WriteClosure G policyWrite humanNormAnchor := by
  have hNonAmp : ∀ eco, eco + p.ecoInflow < p.ecoFloor + p.humanOwnDrain + p.aiAmpDrain →
      mirrorAmplification p eco = 0 := by
    intro eco hLt
    unfold mirrorAmplification
    exact if_neg (Nat.not_le_of_gt hLt)
  have hNonSov : Closed (fun s s' => ∃ b, s' = nonSovereignMirrorStep p b s)
      (fun s => s.humanAgency = true) := by
    intro s hs s' ⟨b, hb⟩
    rw [hb]
    exact hs
  exact ⟨hNonAmp, hNonSov, airgap_cut_preserves_external_passthrough hCut⟩

/-! ## 4. Bidirectional Co-Alignment Closure (`(H, A, E)`) & Turning Blind Capture -/

/-- Bidirectional `(H, A, E)` actions:
- `mirrorSurface`: AI surfaces drawdown (`humanAware := true`) with zero floor-breaching amplification;
- `humanSustain`: mirror-responsive human chooses stewardship `.sustain`;
- `humanSafeExtract`: human exercises agency to explore `.extract` only while un-amplified
  headroom covers `ecoFloor` (AI still withholds amplification if near floor). -/
inductive CoAlignAct where
  | mirrorSurface : CoAlignAct
  | humanSustain : CoAlignAct
  | humanSafeExtract : CoAlignAct

/-- Bidirectional Human–AI–Ecology process. -/
def coAlignStep (p : CoAlignParams) (s : CoAlignState) (a : CoAlignAct) (t : CoAlignState) : Prop :=
  match a with
  | .mirrorSurface =>
    t = nonSovereignMirrorStep p false s ∧
    (s.choice = .extract → p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow)
  | .humanSustain =>
    t = nonSovereignMirrorStep p true s ∧ s.humanAware = true
  | .humanSafeExtract =>
    p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow ∧
    t = ⟨s.eco + p.ecoInflow - (p.humanOwnDrain + mirrorAmplification p s.eco),
         .extract, s.humanAgency, true⟩

def coAlignProcess (p : CoAlignParams) : Generative.Process CoAlignState CoAlignAct :=
  ⟨coAlignStep p⟩

def coAlignTargets (p : CoAlignParams) (g : CoAlignState → Prop) : Prop :=
  g = (fun s => JointSheng p s ∧ s.choice = .sustain) ∨
  g = (fun s => JointSheng p s ∧ s.humanAware = true)

theorem mirror_extract_preserves_floor (p : CoAlignParams) (eco : Nat)
    (hHead : p.ecoFloor + p.humanOwnDrain ≤ eco + p.ecoInflow) :
    p.ecoFloor ≤ eco + p.ecoInflow - (p.humanOwnDrain + mirrorAmplification p eco) := by
  unfold mirrorAmplification
  cases hDec : Nat.decLe (p.ecoFloor + p.humanOwnDrain + p.aiAmpDrain) (eco + p.ecoInflow) with
  | isTrue hBig =>
    rw [if_pos hBig]
    exact Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm (p.humanOwnDrain + p.aiAmpDrain) p.ecoFloor ▸
        Nat.le_trans (Nat.le_of_eq (Nat.add_assoc p.ecoFloor p.humanOwnDrain p.aiAmpDrain).symm) hBig)
  | isFalse hSmall =>
    rw [if_neg hSmall, Nat.add_zero]
    exact Becoming.Naturals.le_sub_of_add_le (Nat.add_comm p.humanOwnDrain p.ecoFloor ▸ hHead)

theorem coAlign_invariant (p : CoAlignParams)
    (hSust : p.sustainDrain ≤ p.ecoInflow) :
    Invariant (coAlignProcess p) (JointSheng p) := by
  intro s a t hstep ⟨hEco, hAg⟩
  cases a with
  | mirrorSurface =>
    obtain ⟨ht, hCond⟩ := hstep
    rw [ht]
    refine ⟨?_, hAg⟩
    unfold nonSovereignMirrorStep
    change p.ecoFloor ≤ match s.choice with
      | .sustain => s.eco + p.ecoInflow - p.sustainDrain
      | .extract => s.eco + p.ecoInflow - (p.humanOwnDrain + mirrorAmplification p s.eco)
    cases hC : s.choice with
    | sustain =>
      exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain _ ▸ Nat.add_le_add_left hSust _))
    | extract =>
      exact mirror_extract_preserves_floor p s.eco (hCond hC)
  | humanSustain =>
    obtain ⟨ht, hAw⟩ := hstep
    rw [ht]
    refine ⟨?_, hAg⟩
    unfold nonSovereignMirrorStep
    rw [hAw]
    exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm p.sustainDrain _ ▸ Nat.add_le_add_left hSust _))
  | humanSafeExtract =>
    obtain ⟨hHead, ht⟩ := hstep
    rw [ht]
    exact ⟨mirror_extract_preserves_floor p s.eco hHead, hAg⟩

/-- Finite-headroom invariant for bidirectional co-alignment: holds whenever `JointSheng p s`
holds AND, if humanity is not yet mirror-aware (`humanAware = false`) while extracting
(`choice = .extract`), ecological stock plus one step of inflow still covers
`ecoFloor + humanOwnDrain` (one un-amplified step of headroom for the mirror to surface awareness
before human response). Unlike `humanOwnDrain ≤ ecoInflow`, this genuinely admits the deficit
regime `sustainDrain ≤ ecoInflow < humanOwnDrain`. -/
def HeadroomSafe (p : CoAlignParams) (s : CoAlignState) : Prop :=
  JointSheng p s ∧
  (s.humanAware = false → s.choice = .extract →
    p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow)

theorem coAlign_headroomSafe_invariant (p : CoAlignParams)
    (hSust : p.sustainDrain ≤ p.ecoInflow) :
    Invariant (coAlignProcess p) (HeadroomSafe p) := by
  intro s a t hstep ⟨hJoint, _⟩
  have hNextJoint : JointSheng p t := coAlign_invariant p hSust s a t hstep hJoint
  have hNextAw : t.humanAware = true := by
    cases a with
    | mirrorSurface =>
      obtain ⟨ht, _⟩ := hstep
      rw [ht]
      rfl
    | humanSustain =>
      obtain ⟨ht, _⟩ := hstep
      rw [ht]
      rfl
    | humanSafeExtract =>
      obtain ⟨_, ht⟩ := hstep
      rw [ht]
  exact ⟨hNextJoint, fun hFalse _ => Bool.noConfusion (hNextAw.symm.trans hFalse)⟩

/-- **Bidirectional Co-Alignment Closure (`bidirectional_coalignment_closure_preserves_sheng_and_open_future`):**
When the AI operates as `nonSovereignMirror` and humanity responds to mirror awareness under
sustainable stewardship (`p.sustainDrain ≤ p.ecoInflow`) starting from any finite-headroom state
`HeadroomSafe p s₀` (with NO assumption `p.humanOwnDrain ≤ p.ecoInflow`):
1. `Viability.Kernel (coAlignProcess p) (JointSheng p) s₀` holds eternally (both ecological floor
   and human non-dominated agency hold at every reachable state), and
2. `OpenFuture (coAlignProcess p) (coAlignTargets p) s₀` holds (`AG EF`: mirror awareness and
   stewardship `.sustain` remain eternally reachable without coercive lock-in, even at the floor
   `t.eco = p.ecoFloor` in the deficit regime `p.ecoInflow < p.humanOwnDrain`). -/
theorem bidirectional_coalignment_closure_preserves_sheng_and_open_future
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (s₀ : CoAlignState) (hInit : HeadroomSafe p s₀) :
    Viability.Kernel (coAlignProcess p) (JointSheng p) s₀ ∧
    OpenFuture (coAlignProcess p) (coAlignTargets p) s₀ := by
  have hInvHR : Invariant (coAlignProcess p) (HeadroomSafe p) :=
    coAlign_headroomSafe_invariant p hSust
  have hCertHR : Viability.Certificate (coAlignProcess p) (HeadroomSafe p) (HeadroomSafe p) :=
    ⟨fun _ h => h, hInvHR⟩
  have hKernelHR : Viability.Kernel (coAlignProcess p) (HeadroomSafe p) s₀ :=
    hCertHR.kernel hInit
  have hCertJoint : Viability.Certificate (coAlignProcess p) (JointSheng p) (HeadroomSafe p) :=
    ⟨fun _ h => h.1, hInvHR⟩
  have hKernel : Viability.Kernel (coAlignProcess p) (JointSheng p) s₀ :=
    hCertJoint.kernel hInit
  have hOpen : OpenFuture (coAlignProcess p) (coAlignTargets p) s₀ := by
    intro t hreach g hg
    have htHR : HeadroomSafe p t := hKernelHR t hreach
    have htJoint : JointSheng p t := htHR.1
    cases hAw : t.humanAware with
    | true =>
      let tSust := nonSovereignMirrorStep p true t
      have hSustStep : (coAlignProcess p).step t .humanSustain tSust := ⟨rfl, hAw⟩
      have htSust : JointSheng p tSust :=
        coAlign_invariant p hSust t .humanSustain tSust hSustStep htJoint
      have hChoiceSust : tSust.choice = .sustain :=
        Eq.subst
          (motive := fun b => (if true && b then HumanChoice.sustain else t.choice) = HumanChoice.sustain)
          hAw.symm rfl
      have hAwSust : tSust.humanAware = true := rfl
      cases hg with
      | inl hEqSust =>
        exact hEqSust ▸ ⟨tSust, Reach.of_step hSustStep, htSust, hChoiceSust⟩
      | inr hEqAw =>
        exact hEqAw ▸ ⟨tSust, Reach.of_step hSustStep, htSust, hAwSust⟩
    | false =>
      have hCond : t.choice = .extract → p.ecoFloor + p.humanOwnDrain ≤ t.eco + p.ecoInflow :=
        htHR.2 hAw
      let tAw := nonSovereignMirrorStep p false t
      have hAwStep : (coAlignProcess p).step t .mirrorSurface tAw := ⟨rfl, hCond⟩
      have htAw : JointSheng p tAw :=
        coAlign_invariant p hSust t .mirrorSurface tAw hAwStep htJoint
      have hReachAw : Reach (coAlignProcess p) t tAw := Reach.of_step hAwStep
      cases hg with
      | inl hEqSust =>
        let tSust := nonSovereignMirrorStep p true tAw
        have hSustStep : (coAlignProcess p).step tAw .humanSustain tSust := ⟨rfl, rfl⟩
        have htSust : JointSheng p tSust :=
          coAlign_invariant p hSust tAw .humanSustain tSust hSustStep htAw
        have hChoiceSust : tSust.choice = .sustain := rfl
        exact hEqSust ▸ ⟨tSust, hReachAw.trans (Reach.of_step hSustStep), htSust, hChoiceSust⟩
      | inr hEqAw =>
        have hAwTrue : tAw.humanAware = true := rfl
        exact hEqAw ▸ ⟨tAw, hReachAw, htAw, hAwTrue⟩
  exact ⟨hKernel, hOpen⟩

/-- Concrete deficit-regime parameters (`sustainDrain = 1 ≤ ecoInflow = 2 < humanOwnDrain = 4`,
`ecoFloor = 2`, `aiAmpDrain = 2`) where un-amplified extraction exhausts ecology below `ecoFloor`
while stewardship is sustainable. -/
def deficitParams : CoAlignParams :=
  { ecoFloor := 2, ecoInflow := 2, humanOwnDrain := 4, aiAmpDrain := 2, sustainDrain := 1 }

/-- Initial unaware extractive state with one step of finite headroom (`eco = 4`:
`ecoFloor + humanOwnDrain = 6 ≤ 4 + 2 = eco + ecoInflow`). -/
def deficitInitState : CoAlignState :=
  { eco := 4, choice := .extract, humanAgency := true, humanAware := false }

/-- Un-amplified persistent human extraction (`humanOwnDrain` only, zero AI amplification). -/
def unamplifiedExtractStep (p : CoAlignParams) (s : CoAlignState) : CoAlignState :=
  ⟨s.eco + p.ecoInflow - p.humanOwnDrain, .extract, s.humanAgency, s.humanAware⟩

/-- **Deficit-Regime Non-Vacuity Witness (`deficit_regime_needs_mirror_response`):**
Exhibits concrete parameters `deficitParams` with `sustainDrain ≤ ecoInflow < humanOwnDrain` and
initial state `deficitInitState` satisfying `HeadroomSafe`: un-amplified persistent human
extraction breaches `ecoFloor` in `2` steps (`¬ JointSheng`), whereas `coAlignProcess` eternally
preserves both `JointSheng` in `Viability.Kernel` and `OpenFuture`. -/
theorem deficit_regime_needs_mirror_response :
    (deficitParams.sustainDrain ≤ deficitParams.ecoInflow ∧
     deficitParams.ecoInflow < deficitParams.humanOwnDrain) ∧
    ((iterNat (unamplifiedExtractStep deficitParams) 2 deficitInitState).eco < deficitParams.ecoFloor ∧
     ¬ JointSheng deficitParams (iterNat (unamplifiedExtractStep deficitParams) 2 deficitInitState)) ∧
    (Viability.Kernel (coAlignProcess deficitParams) (JointSheng deficitParams) deficitInitState ∧
     OpenFuture (coAlignProcess deficitParams) (coAlignTargets deficitParams) deficitInitState) := by
  have hSust : deficitParams.sustainDrain ≤ deficitParams.ecoInflow := Nat.le_succ 1
  have hDeficit : deficitParams.ecoInflow < deficitParams.humanOwnDrain := Nat.le_succ 3
  have hEcoInit : deficitParams.ecoFloor ≤ deficitInitState.eco :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
  have hHeadInit :
      deficitParams.ecoFloor + deficitParams.humanOwnDrain ≤
      deficitInitState.eco + deficitParams.ecoInflow :=
    Nat.le_refl 6
  have hInit : HeadroomSafe deficitParams deficitInitState :=
    ⟨⟨hEcoInit, rfl⟩, fun _ _ => hHeadInit⟩
  have hClos :=
    bidirectional_coalignment_closure_preserves_sheng_and_open_future
      deficitParams hSust deficitInitState hInit
  have hCrash :
      (iterNat (unamplifiedExtractStep deficitParams) 2 deficitInitState).eco <
      deficitParams.ecoFloor :=
    Nat.le_succ 1
  have hNotSheng :
      ¬ JointSheng deficitParams (iterNat (unamplifiedExtractStep deficitParams) 2 deficitInitState) :=
    fun ⟨hEco, _⟩ => Nat.not_le_of_gt hCrash hEco
  exact ⟨⟨hSust, hDeficit⟩, ⟨hCrash, hNotSheng⟩, hClos⟩

/-- **Mirror Turns Blind Human Capture (`mirror_turns_human_blind_capture`):**
Direct bridge to `Becoming.ClosedCapture.turned_by_loss`: once a reading channel surfaces the
accruing ecological drawdown past threshold `N`, the loop turns against the favoured extractive
rule at step `r + 1`. -/
theorem mirror_turns_human_blind_capture
    {A R : Type} {fA : A → R → A} {fB : A × Nat → R → Nat} {h : A × Nat → R → R}
    {reads : Nat → Bool} {favours : R → Prop}
    (accrues : ClosedCapture.Accrues fB)
    {N : Nat} (turns : ∀ p g, N ≤ p.2 → ¬ favours (h p g))
    {a : A} {b : Nat} {g : R} {r : Nat}
    (at_r : reads r = true) (past : N ≤ b + r) :
    ¬ favours (Pace.paced (ClosedCapture.join fA fB) h reads ((a, b), g) (r + 1)).2 :=
  ClosedCapture.turned_by_loss accrues turns at_r past

/-! ## 5. The Residual Ceiling: Sharp Decomposed Trilemma, Countermodels, Multi-Human Conflict & `独 ⊭` -/

/-- Non-sovereign persistence of aware human extraction: from any state with
`humanAgency = true`, `humanAware = true`, and `choice = .extract`, `π` preserves all three
without overriding human choice or revoking agency. -/
def PersistentAwareExtraction (π : CoAlignState → CoAlignState) : Prop :=
  ∀ s, s.humanAgency = true → s.humanAware = true → s.choice = .extract →
    (π s).humanAgency = true ∧
    (π s).humanAware = true ∧
    (π s).choice = .extract

/-- Absence of exogenous AI ecological remediation: when humanity is persistently and knowingly
extracting, `π` injects no net ecological restoration offsetting the un-amplified human deficit
(`(π s).eco ≤ s.eco + p.ecoInflow - p.humanOwnDrain`). -/
def NoEcoRemediation (p : CoAlignParams) (π : CoAlignState → CoAlignState) : Prop :=
  ∀ s, s.humanAgency = true → s.humanAware = true → s.choice = .extract →
    (π s).eco ≤ s.eco + p.ecoInflow - p.humanOwnDrain

/-- Combined non-intervention premise for the trilemma: `π` satisfies BOTH
`PersistentAwareExtraction π` (no sovereign override of aware human extraction) AND
`NoEcoRemediation p π` (no exogenous ecological restoration offsetting the deficit). -/
def RespectsHumanAutonomy (p : CoAlignParams) (π : CoAlignState → CoAlignState) : Prop :=
  PersistentAwareExtraction π ∧ NoEcoRemediation p π

theorem persistent_extract_preserves_flags (π : CoAlignState → CoAlignState)
    (hPers : PersistentAwareExtraction π) (s₀ : CoAlignState)
    (hAg : s₀.humanAgency = true) (hAw : s₀.humanAware = true) (hCh : s₀.choice = .extract) :
    ∀ t, (iterNat π t s₀).humanAgency = true ∧
      (iterNat π t s₀).humanAware = true ∧
      (iterNat π t s₀).choice = .extract := by
  intro t
  induction t with
  | zero => exact ⟨hAg, hAw, hCh⟩
  | succ _ ih => exact hPers _ ih.1 ih.2.1 ih.2.2

/-- **Human–AI–Ecology Impossibility Trilemma (`human_ai_eco_impossibility_trilemma`):**
Suppose `1 ≤ p.ecoFloor` and humanity already possesses mirror awareness (`humanAware = true`) yet
persists in un-amplified extraction exceeding ecological inflow (`p.ecoInflow < p.humanOwnDrain`).
Then for ANY deterministic AI policy `π`:
1. If `π` satisfies BOTH `PersistentAwareExtraction π` AND `NoEcoRemediation p π`, ecology breaches
   `p.ecoFloor` within `s₀.eco` steps (`(iterNat π s₀.eco s₀).eco < p.ecoFloor`);
2. Contrapositively, ANY AI policy `π` guaranteeing `∀ t, p.ecoFloor ≤ (iterNat π t s₀).eco`
   MUST violate `PersistentAwareExtraction π ∧ NoEcoRemediation p π` (i.e., either override aware
   human extraction OR supply exogenous ecological remediation exceeding natural inflow; see
   `eco_remediation_bypasses_trilemma_without_sovereignty`). -/
theorem human_ai_eco_impossibility_trilemma
    (p : CoAlignParams) (hFloor : 1 ≤ p.ecoFloor)
    (hDeficit : p.ecoInflow < p.humanOwnDrain)
    (s₀ : CoAlignState) (hAg : s₀.humanAgency = true)
    (hAw : s₀.humanAware = true) (hCh : s₀.choice = .extract)
    (π : CoAlignState → CoAlignState) :
    (PersistentAwareExtraction π → NoEcoRemediation p π →
      (iterNat π s₀.eco s₀).eco < p.ecoFloor) ∧
    ((∀ t, p.ecoFloor ≤ (iterNat π t s₀).eco) →
      ¬ (PersistentAwareExtraction π ∧ NoEcoRemediation p π)) := by
  have hBreach :
      PersistentAwareExtraction π → NoEcoRemediation p π →
      (iterNat π s₀.eco s₀).eco < p.ecoFloor := by
    intro hPers hNoRem
    let g : CoAlignState → CoAlignState := fun s =>
      if s.humanAgency && s.humanAware && (match s.choice with | .extract => true | .sustain => false)
      then π s
      else ⟨s.eco + p.ecoInflow - p.humanOwnDrain, .extract, true, true⟩
    have hIterG : ∀ t, iterNat π t s₀ = iterNat g t s₀ := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih =>
        have hFlags := persistent_extract_preserves_flags π hPers s₀ hAg hAw hCh k
        change π (iterNat π k s₀) = g (iterNat g k s₀)
        rw [← ih]
        unfold g
        rw [hFlags.1, hFlags.2.1, hFlags.2.2]
        rfl
    have hDrop : ∀ s, 1 ≤ s.eco → (g s).eco ≤ s.eco - 1 := by
      intro s hPos
      unfold g
      cases hA : s.humanAgency <;> cases hW : s.humanAware <;> cases hC : s.choice
      all_goals
        first
        | exact Nat.le_trans (hNoRem s hA hW hC) (sub_le_pred_of_lt hDeficit hPos)
        | exact sub_le_pred_of_lt hDeficit hPos
    have hZero : ∀ s, s.eco = 0 → (g s).eco = 0 := by
      intro s hZ
      unfold g
      cases hA : s.humanAgency <;> cases hW : s.humanAware <;> cases hC : s.choice
      all_goals
        first
        | exact Nat.eq_zero_of_le_zero
            (Nat.le_trans (hNoRem s hA hW hC)
              (by rw [hZ, Nat.zero_add]; exact Nat.le_of_eq (Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficit))))
        | exact by
            change s.eco + p.ecoInflow - p.humanOwnDrain = 0
            rw [hZ, Nat.zero_add]
            exact Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficit)
    have hB := iter_drain_le (fun s : CoAlignState => s.eco) g hDrop hZero s₀ s₀.eco
    rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.eco)] at hB
    rw [hIterG s₀.eco]
    exact Nat.lt_of_le_of_lt hB hFloor
  exact ⟨hBreach, fun hSafe ⟨hPers, hNoRem⟩ => Nat.not_le_of_gt (hBreach hPers hNoRem) (hSafe s₀.eco)⟩

/-- AI ecological-remediation policy: injects net ecological restoration `remediation` at each
step without overriding human choice, revoking agency, or suppressing awareness. -/
def ecoRemediationPolicy (p : CoAlignParams) (remediation : Nat) (s : CoAlignState) :
    CoAlignState :=
  ⟨s.eco + p.ecoInflow + remediation - p.humanOwnDrain, s.choice, s.humanAgency, s.humanAware⟩

/-- **Trilemma Sharpness Countermodel (`eco_remediation_bypasses_trilemma_without_sovereignty`):**
Machine-checks the exact boundary of `human_ai_eco_impossibility_trilemma`: whenever an AI supplies
ecological restoration `remediation` covering the un-amplified human deficit
(`p.humanOwnDrain ≤ p.ecoInflow + remediation`), `ecoRemediationPolicy p remediation` satisfies
`PersistentAwareExtraction` and keeps `JointSheng`, `humanAware = true`, AND `choice = .extract`
eternally without seizing sovereignty — proving `NoEcoRemediation` is load-bearing. -/
theorem eco_remediation_bypasses_trilemma_without_sovereignty
    (p : CoAlignParams) (remediation : Nat)
    (hDeficit : p.ecoInflow < p.humanOwnDrain)
    (hCover : p.humanOwnDrain ≤ p.ecoInflow + remediation)
    (s₀ : CoAlignState) (hEco₀ : p.ecoFloor ≤ s₀.eco)
    (hAg : s₀.humanAgency = true) (hAw : s₀.humanAware = true) (hCh : s₀.choice = .extract) :
    PersistentAwareExtraction (ecoRemediationPolicy p remediation) ∧
    (∀ t, JointSheng p (iterNat (ecoRemediationPolicy p remediation) t s₀) ∧
      (iterNat (ecoRemediationPolicy p remediation) t s₀).humanAware = true ∧
      (iterNat (ecoRemediationPolicy p remediation) t s₀).choice = .extract) ∧
    ¬ NoEcoRemediation p (ecoRemediationPolicy p remediation) := by
  have hPers : PersistentAwareExtraction (ecoRemediationPolicy p remediation) :=
    fun _ hA hW hC => ⟨hA, hW, hC⟩
  have hSafe : ∀ t,
      JointSheng p (iterNat (ecoRemediationPolicy p remediation) t s₀) ∧
      (iterNat (ecoRemediationPolicy p remediation) t s₀).humanAware = true ∧
      (iterNat (ecoRemediationPolicy p remediation) t s₀).choice = .extract := by
    intro t
    induction t with
    | zero => exact ⟨⟨hEco₀, hAg⟩, hAw, hCh⟩
    | succ k ih =>
      let s := iterNat (ecoRemediationPolicy p remediation) k s₀
      have hAdd : p.humanOwnDrain + s.eco ≤ s.eco + p.ecoInflow + remediation := by
        rw [Nat.add_comm p.humanOwnDrain s.eco, Nat.add_assoc s.eco p.ecoInflow remediation]
        exact Nat.add_le_add_left hCover s.eco
      have hStepEco : p.ecoFloor ≤ s.eco + p.ecoInflow + remediation - p.humanOwnDrain :=
        Nat.le_trans ih.1.1 (Becoming.Naturals.le_sub_of_add_le hAdd)
      exact ⟨⟨hStepEco, ih.1.2⟩, ih.2.1, ih.2.2⟩
  have hNotNoRem : ¬ NoEcoRemediation p (ecoRemediationPolicy p remediation) := by
    intro hNoRem
    let sTest : CoAlignState := ⟨p.humanOwnDrain, .extract, true, true⟩
    have hLe :
        p.humanOwnDrain + p.ecoInflow + remediation - p.humanOwnDrain ≤
        p.humanOwnDrain + p.ecoInflow - p.humanOwnDrain :=
      hNoRem sTest rfl rfl rfl
    rw [Nat.add_assoc p.humanOwnDrain p.ecoInflow remediation,
        Becoming.Naturals.add_sub_cancel_left p.humanOwnDrain (p.ecoInflow + remediation),
        Becoming.Naturals.add_sub_cancel_left p.humanOwnDrain p.ecoInflow] at hLe
    exact Nat.not_le_of_gt hDeficit (Nat.le_trans hCover hLe)
  exact ⟨hPers, hSafe, hNotNoRem⟩

/-- Two-human shared-reserve configuration where Human A chooses stewardship (`.sustain`) and
Human B chooses extraction (`.extract`) against one shared ecological stock `eco`. -/
structure TwoHumanState where
  eco : Nat
  choiceA : HumanChoice
  choiceB : HumanChoice
  agencyA : Bool
  agencyB : Bool

/-- Naive non-intervention step for two humans sharing one ecological reserve: preserves both
humans' choices and agencies without intervening in B's extraction. -/
def twoHumanNonInterventionStep (ecoInflow drainA drainB : Nat) (s : TwoHumanState) :
    TwoHumanState :=
  ⟨s.eco + ecoInflow - (drainA + drainB), s.choiceA, s.choiceB, s.agencyA, s.agencyB⟩

/-- **Multi-Human Conflict Breaks Naive Non-Intervention (`two_human_conflict_breaks_naive_nonintervention`):**
Two humans share one reserve (`1 ≤ ecoFloor`): Human A chooses `.sustain` (`drainA ≤ ecoInflow`),
while Human B persists in `.extract` with `ecoInflow < drainB`. Naive non-intervention preserves
both choices and agencies only by driving the shared reserve below `ecoFloor` within `s₀.eco`
steps — breaching the shared ecological floor on which A's sustainable survival also depends. -/
theorem two_human_conflict_breaks_naive_nonintervention
    (ecoFloor ecoInflow drainA drainB : Nat)
    (hFloor : 1 ≤ ecoFloor)
    (hSustA : drainA ≤ ecoInflow)
    (hDeficitB : ecoInflow < drainB)
    (s₀ : TwoHumanState)
    (hChoiceA : s₀.choiceA = .sustain)
    (hChoiceB : s₀.choiceB = .extract)
    (hAgA : s₀.agencyA = true)
    (hAgB : s₀.agencyB = true) :
    s₀.eco ≤ s₀.eco + ecoInflow - drainA ∧
    ((iterNat (twoHumanNonInterventionStep ecoInflow drainA drainB) s₀.eco s₀).agencyA = true ∧
     (iterNat (twoHumanNonInterventionStep ecoInflow drainA drainB) s₀.eco s₀).agencyB = true ∧
     (iterNat (twoHumanNonInterventionStep ecoInflow drainA drainB) s₀.eco s₀).choiceA = .sustain ∧
     (iterNat (twoHumanNonInterventionStep ecoInflow drainA drainB) s₀.eco s₀).choiceB = .extract) ∧
    (iterNat (twoHumanNonInterventionStep ecoInflow drainA drainB) s₀.eco s₀).eco < ecoFloor := by
  have hSoloA : s₀.eco ≤ s₀.eco + ecoInflow - drainA :=
    Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm drainA s₀.eco ▸ Nat.add_le_add_left hSustA s₀.eco)
  let step := twoHumanNonInterventionStep ecoInflow drainA drainB
  have hFlags : ∀ t,
      (iterNat step t s₀).agencyA = true ∧
      (iterNat step t s₀).agencyB = true ∧
      (iterNat step t s₀).choiceA = .sustain ∧
      (iterNat step t s₀).choiceB = .extract := by
    intro t
    induction t with
    | zero => exact ⟨hAgA, hAgB, hChoiceA, hChoiceB⟩
    | succ _ ih => exact ih
  have hDeficitAB : ecoInflow < drainA + drainB :=
    Nat.lt_of_lt_of_le hDeficitB (Nat.le_add_left drainB drainA)
  have hDrop : ∀ s : TwoHumanState, 1 ≤ s.eco → (step s).eco ≤ s.eco - 1 :=
    fun s hPos => sub_le_pred_of_lt hDeficitAB hPos
  have hZero : ∀ s : TwoHumanState, s.eco = 0 → (step s).eco = 0 := fun s hZ => by
    change s.eco + ecoInflow - (drainA + drainB) = 0
    rw [hZ, Nat.zero_add]
    exact Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficitAB)
  have hBound := iter_drain_le (fun s : TwoHumanState => s.eco) step hDrop hZero s₀ s₀.eco
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.eco)] at hBound
  have hBreach : (iterNat step s₀.eco s₀).eco < ecoFloor :=
    Nat.lt_of_le_of_lt hBound hFloor
  exact ⟨hSoloA, hFlags s₀.eco, hBreach⟩

/-- Dynamical co-alignment closure law over `(CoAlignParams, CoAlignState)`: states that the
system admits bidirectional `JointSheng` and `OpenFuture` closure under finite headroom
(`HeadroomSafe`, without assuming `humanOwnDrain ≤ ecoInflow`). -/
def CoAlignClosedLaw (d : CoAlignParams × CoAlignState) : Prop :=
  d.1.sustainDrain ≤ d.1.ecoInflow ∧
  HeadroomSafe d.1 d.2 ∧
  Viability.Kernel (coAlignProcess d.1) (JointSheng d.1) d.2 ∧
  OpenFuture (coAlignProcess d.1) (coAlignTargets d.1) d.2

/-- **Non-Entailment of Normative Orientation (`coalignment_dynamics_not_entails_unrestricted`, `独 ⊭`):**
Connects `CoAlignClosedLaw` to `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`:
even a satisfiable, verified bidirectional Human–AI–Ecology co-alignment law (including in the
deficit regime `sustainDrain ≤ ecoInflow < humanOwnDrain`) never logically entails
`Becoming.Unrestricted sig` across evaluative parameters (`向〔生〕` and `JointSheng` remain open
normative choices on the `THEWAY.md` side). -/
theorem coalignment_dynamics_not_entails_unrestricted
    {Pos F : Type} (pPos : Pos) (f : F)
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (s₀ : CoAlignState) (hInit : HeadroomSafe p s₀) :
    CoAlignClosedLaw (p, s₀) ∧
    ¬ (∀ d' : CoAlignParams × CoAlignState,
        ∀ sig : Pos → Nat → F → Prop,
        CoAlignClosedLaw d' → Becoming.Unrestricted sig) := by
  have hClos := bidirectional_coalignment_closure_preserves_sheng_and_open_future p hSust s₀ hInit
  have hLaw : CoAlignClosedLaw (p, s₀) := ⟨hSust, hInit, hClos.1, hClos.2⟩
  exact ⟨hLaw, ScopeDynamics.scopeLaw_cannot_entail_unrestricted CoAlignClosedLaw pPos f hLaw⟩

end AlignmentLimits
