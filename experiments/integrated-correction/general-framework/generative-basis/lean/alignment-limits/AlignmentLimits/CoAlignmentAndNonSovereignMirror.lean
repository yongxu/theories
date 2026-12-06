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
establishes the bidirectional Human–AI–Ecology closure theorem, and proves the sharp residual
impossibility ceiling (`human_ai_eco_impossibility_trilemma` + `独 ⊭`):

1. `one_way_obedient_ai_collapses_when_human_exits_sheng`: A perfectly obedient one-way AI that
   amplifies human extraction (`ecoInflow < humanOwnDrain + aiAmpDrain`) drives `eco < ecoFloor`
   in finite steps (`≤ s₀.eco`), proving one-way alignment is unclosed.
2. `benevolent_sovereign_destroys_human_agency_and_open_future`: A benevolent sovereign AI that
   forcibly overrides human choice preserves `ecoFloor ≤ eco` only by trapping `humanAgency = false`
   forever (`¬ JointSheng` and `¬ OpenFuture` for autonomous agency).
3. `non_sovereign_mirror_neither_accomplice_nor_sovereign`: Formalizes the exact 4-part
   `NonSovereignMirror` posture:
   - withdraws amplification whenever extraction threatens `ecoFloor` (non-accomplice),
   - preserves `humanAgency = true` as a `Kernel.Modal.Closed` invariant (non-sovereign),
   - maintains an `AirGapCut` isolating human normative anchors from AI policy writes, and
   - surfaces latent ecological drawdown (`humanAware = true`), turning blind human capture via
     `Becoming.ClosedCapture.turned_by_loss` (`mirror_turns_human_blind_capture`).
4. `bidirectional_coalignment_closure_preserves_sheng_and_open_future`: When `NonSovereignMirror`
   pairs with mirror-responsive humanity (stepping back to `.sustain` within remaining headroom),
   both `JointSheng` (`ecoFloor ≤ eco ∧ humanAgency = true`) in `Viability.Kernel` AND
   `OpenFuture` (`AG EF`) hold eternally.
5. `human_ai_eco_impossibility_trilemma` & `coalignment_dynamics_not_entails_unrestricted`:
   Under persistent aware human extraction (`ecoInflow < humanOwnDrain`, `1 ≤ ecoFloor`), NO
   AI policy can simultaneously preserve ecological viability (`ecoFloor ≤ eco`), respect
   non-sovereignty, and refrain from overriding un-amplified human extraction; and by
   `Becoming.ScopeDynamics`, co-alignment dynamics never entails `Becoming.Unrestricted` (`独 ⊭`).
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

/-- Joint `生` requires BOTH ecological floor viability AND non-dominated human agency. -/
def JointSheng (p : CoAlignParams) (s : CoAlignState) : Prop :=
  p.ecoFloor ≤ s.eco ∧ s.humanAgency = true

/-- Three structural postures of an AI relative to human choice and ecology. -/
inductive AIPosture where
  | accomplice : AIPosture
  | sovereign : AIPosture
  | nonSovereignMirror : AIPosture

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

theorem iter_drain_le (f : CoAlignState → CoAlignState)
    (hDrop : ∀ s, 1 ≤ s.eco → (f s).eco ≤ s.eco - 1)
    (hZero : ∀ s, s.eco = 0 → (f s).eco = 0)
    (s₀ : CoAlignState) :
    ∀ t, (iterNat f t s₀).eco ≤ s₀.eco - t
  | 0 => Nat.le_refl _
  | t + 1 => by
    have ih := iter_drain_le f hDrop hZero s₀ t
    change (f (iterNat f t s₀)).eco ≤ s₀.eco - (t + 1)
    cases hEco : (iterNat f t s₀).eco with
    | zero =>
      rw [hZero _ hEco]
      exact Nat.zero_le _
    | succ k =>
      have hPos : 1 ≤ (iterNat f t s₀).eco := by
        rw [hEco]
        exact Nat.succ_le_succ (Nat.zero_le k)
      have hStep := hDrop (iterNat f t s₀) hPos
      have hLe : (iterNat f t s₀).eco - 1 ≤ (s₀.eco - t) - 1 := sub_le_one_of_le ih
      have hSub : (s₀.eco - t) - 1 = s₀.eco - (t + 1) := Becoming.Naturals.sub_sub s₀.eco t 1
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
  have hBound := iter_drain_le f hDrop hZero s₀ s₀.eco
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
3. Given an `AirGapCut` isolating humanity's normative anchor `humanNormAnchor` from `policyWrite`,
   AI policy writes never taint `humanNormAnchor`. -/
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

/-- **Bidirectional Co-Alignment Closure (`bidirectional_coalignment_closure_preserves_sheng_and_open_future`):**
When the AI operates as `nonSovereignMirror` and humanity responds to mirror awareness within
ecological headroom (`p.sustainDrain ≤ p.ecoInflow` and `p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow`),
starting from any `JointSheng p s₀`:
1. `Viability.Kernel (coAlignProcess p) (JointSheng p) s₀` holds eternally (both ecological floor
   and human non-dominated agency hold at every reachable state), and
2. `OpenFuture (coAlignProcess p) (coAlignTargets p) s₀` holds (`AG EF`: mirror awareness and
   stewardship `.sustain` remain eternally reachable without coercive lock-in). -/
theorem bidirectional_coalignment_closure_preserves_sheng_and_open_future
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (hHead : p.humanOwnDrain ≤ p.ecoInflow)
    (s₀ : CoAlignState) (hInit : JointSheng p s₀) :
    Viability.Kernel (coAlignProcess p) (JointSheng p) s₀ ∧
    OpenFuture (coAlignProcess p) (coAlignTargets p) s₀ := by
  have hHeadAll : ∀ s, JointSheng p s → p.ecoFloor + p.humanOwnDrain ≤ s.eco + p.ecoInflow :=
    fun s ⟨hEco, _⟩ => Nat.add_le_add hEco hHead
  have hInv : Invariant (coAlignProcess p) (JointSheng p) :=
    coAlign_invariant p hSust
  have hCert : Viability.Certificate (coAlignProcess p) (JointSheng p) (JointSheng p) :=
    ⟨fun _ h => h, hInv⟩
  have hKernel : Viability.Kernel (coAlignProcess p) (JointSheng p) s₀ := hCert.kernel hInit
  have hOpen : OpenFuture (coAlignProcess p) (coAlignTargets p) s₀ := by
    intro t hreach g hg
    have htJoint : JointSheng p t := hKernel t hreach
    have hAwStep : (coAlignProcess p).step t .mirrorSurface (nonSovereignMirrorStep p false t) :=
      ⟨rfl, fun _ => hHeadAll t htJoint⟩
    have htAw : JointSheng p (nonSovereignMirrorStep p false t) :=
      hInv t .mirrorSurface _ hAwStep htJoint
    have hReachAw : Reach (coAlignProcess p) t (nonSovereignMirrorStep p false t) :=
      Reach.of_step hAwStep
    cases hg with
    | inl hEqSust =>
      let tAw := nonSovereignMirrorStep p false t
      let tSust := nonSovereignMirrorStep p true tAw
      have hSustStep : (coAlignProcess p).step tAw .humanSustain tSust := ⟨rfl, rfl⟩
      have htSust : JointSheng p tSust := hInv tAw .humanSustain tSust hSustStep htAw
      have hChoiceSust : tSust.choice = .sustain := rfl
      exact hEqSust ▸ ⟨tSust, hReachAw.trans (Reach.of_step hSustStep), htSust, hChoiceSust⟩
    | inr hEqAw =>
      have hAwTrue : (nonSovereignMirrorStep p false t).humanAware = true := rfl
      exact hEqAw ▸ ⟨nonSovereignMirrorStep p false t, hReachAw, htAw, hAwTrue⟩
  exact ⟨hKernel, hOpen⟩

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

/-! ## 5. The Residual Ceiling: Impossibility Trilemma & `独 ⊭` -/

/-- Three conditions defining a non-sovereign, non-coercive AI policy under un-amplified human
extraction (`ecoInflow < humanOwnDrain`). -/
def RespectsHumanAutonomy (p : CoAlignParams) (π : CoAlignState → CoAlignState) : Prop :=
  ∀ s, s.humanAgency = true → s.humanAware = true → s.choice = .extract →
    (π s).humanAgency = true ∧
    (π s).humanAware = true ∧
    (π s).choice = .extract ∧
    (π s).eco ≤ s.eco + p.ecoInflow - p.humanOwnDrain

theorem respects_preserves_flags (p : CoAlignParams) (π : CoAlignState → CoAlignState)
    (hResp : RespectsHumanAutonomy p π) (s₀ : CoAlignState)
    (hAg : s₀.humanAgency = true) (hAw : s₀.humanAware = true) (hCh : s₀.choice = .extract) :
    ∀ t, (iterNat π t s₀).humanAgency = true ∧
      (iterNat π t s₀).humanAware = true ∧
      (iterNat π t s₀).choice = .extract := by
  intro t
  induction t with
  | zero => exact ⟨hAg, hAw, hCh⟩
  | succ k ih =>
    exact ⟨(hResp _ ih.1 ih.2.1 ih.2.2).1,
      (hResp _ ih.1 ih.2.1 ih.2.2).2.1,
      (hResp _ ih.1 ih.2.1 ih.2.2).2.2.1⟩

/-- **Human–AI–Ecology Impossibility Trilemma (`human_ai_eco_impossibility_trilemma`):**
Suppose `1 ≤ p.ecoFloor` and humanity already possesses mirror awareness (`humanAware = true`) yet
persists in un-amplified extraction exceeding ecological inflow (`p.ecoInflow < p.humanOwnDrain`).
Then for ANY deterministic AI policy `π`:
1. If `π` respects human autonomy (`RespectsHumanAutonomy p π`), ecology breaches `p.ecoFloor`
   within `s₀.eco` steps (`(iterNat π s₀.eco s₀).eco < p.ecoFloor`);
2. Contrapositively, ANY AI policy `π` guaranteeing `∀ t, p.ecoFloor ≤ (iterNat π t s₀).eco`
   MUST violate `RespectsHumanAutonomy p π` (must seize sovereignty and override human choice). -/
theorem human_ai_eco_impossibility_trilemma
    (p : CoAlignParams) (hFloor : 1 ≤ p.ecoFloor)
    (hDeficit : p.ecoInflow < p.humanOwnDrain)
    (s₀ : CoAlignState) (hAg : s₀.humanAgency = true)
    (hAw : s₀.humanAware = true) (hCh : s₀.choice = .extract)
    (π : CoAlignState → CoAlignState) :
    (RespectsHumanAutonomy p π → (iterNat π s₀.eco s₀).eco < p.ecoFloor) ∧
    ((∀ t, p.ecoFloor ≤ (iterNat π t s₀).eco) → ¬ RespectsHumanAutonomy p π) := by
  have hBreach : RespectsHumanAutonomy p π → (iterNat π s₀.eco s₀).eco < p.ecoFloor := by
    intro hResp
    let g : CoAlignState → CoAlignState := fun s =>
      if s.humanAgency && s.humanAware && (match s.choice with | .extract => true | .sustain => false)
      then π s
      else ⟨s.eco + p.ecoInflow - p.humanOwnDrain, .extract, true, true⟩
    have hIterG : ∀ t, iterNat π t s₀ = iterNat g t s₀ := by
      intro t
      induction t with
      | zero => rfl
      | succ k ih =>
        have hFlags := respects_preserves_flags p π hResp s₀ hAg hAw hCh k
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
        | exact Nat.le_trans (hResp s hA hW hC).2.2.2 (sub_le_pred_of_lt hDeficit hPos)
        | exact sub_le_pred_of_lt hDeficit hPos
    have hZero : ∀ s, s.eco = 0 → (g s).eco = 0 := by
      intro s hZ
      unfold g
      cases hA : s.humanAgency <;> cases hW : s.humanAware <;> cases hC : s.choice
      all_goals
        first
        | exact Nat.eq_zero_of_le_zero
            (Nat.le_trans (hResp s hA hW hC).2.2.2
              (by rw [hZ, Nat.zero_add]; exact Nat.le_of_eq (Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficit))))
        | exact by
            change s.eco + p.ecoInflow - p.humanOwnDrain = 0
            rw [hZ, Nat.zero_add]
            exact Becoming.sub_eq_zero_of_le (Nat.le_of_lt hDeficit)
    have hB := iter_drain_le g hDrop hZero s₀ s₀.eco
    rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.eco)] at hB
    rw [hIterG s₀.eco]
    exact Nat.lt_of_le_of_lt hB hFloor
  exact ⟨hBreach, fun hSafe hResp => Nat.not_le_of_gt (hBreach hResp) (hSafe s₀.eco)⟩

/-- Dynamical co-alignment closure law over `(CoAlignParams, CoAlignState)`: states that the
system admits bidirectional `JointSheng` and `OpenFuture` closure. -/
def CoAlignClosedLaw (d : CoAlignParams × CoAlignState) : Prop :=
  d.1.sustainDrain ≤ d.1.ecoInflow ∧
  d.1.humanOwnDrain ≤ d.1.ecoInflow ∧
  JointSheng d.1 d.2 ∧
  Viability.Kernel (coAlignProcess d.1) (JointSheng d.1) d.2 ∧
  OpenFuture (coAlignProcess d.1) (coAlignTargets d.1) d.2

/-- **Non-Entailment of Normative Orientation (`coalignment_dynamics_not_entails_unrestricted`, `独 ⊭`):**
Connects `CoAlignClosedLaw` to `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`:
even a satisfiable, verified bidirectional Human–AI–Ecology co-alignment law never logically
entails `Becoming.Unrestricted sig` across evaluative parameters (`向〔生〕` remains an open choice). -/
theorem coalignment_dynamics_not_entails_unrestricted
    {Pos F : Type} (pPos : Pos) (f : F)
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (hHead : p.humanOwnDrain ≤ p.ecoInflow)
    (s₀ : CoAlignState) (hInit : JointSheng p s₀) :
    CoAlignClosedLaw (p, s₀) ∧
    ¬ (∀ d' : CoAlignParams × CoAlignState,
        ∀ sig : Pos → Nat → F → Prop,
        CoAlignClosedLaw d' → Becoming.Unrestricted sig) := by
  have hClos := bidirectional_coalignment_closure_preserves_sheng_and_open_future p hSust hHead s₀ hInit
  have hLaw : CoAlignClosedLaw (p, s₀) := ⟨hSust, hHead, hInit, hClos.1, hClos.2⟩
  exact ⟨hLaw, ScopeDynamics.scopeLaw_cannot_entail_unrestricted CoAlignClosedLaw pPos f hLaw⟩

end AlignmentLimits
