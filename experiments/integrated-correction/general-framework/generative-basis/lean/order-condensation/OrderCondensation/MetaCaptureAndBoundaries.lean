import OrderCondensation.AwakeningPhaseTransition
import Becoming.Kernel.Modal
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.Boundaries
import Becoming.EvaluativeIndependence
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Level-2 Meta-Capture, `OPEN_LOCUS` Value Invariant, & Normative Boundaries (`OrderCondensation.MetaCaptureAndBoundaries`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Formalizes the higher-order failure wall (Level-2 Meta-Capture: turning awakening or virtue into a
new scalarized proxy) versus Living `立心` as an `OPEN_LOCUS` value invariant, together with the two
fundamental epistemic/normative boundaries:

1. `scalarizing_awakening_recreates_level2_closed_capture`: joining
   `Becoming.ClosedCapture.lock_outlives_loss`, scalarizing awakening into a `virtueProxy` whose
   Level-2 loop reads only `(virtueProxy, metaRule)` recreates closed capture where `metaLocked`
   stays locked forever while uncounted loss accrues past every bound.
2. `open_locus_value_invariant_prevents_meta_capture`: Living `立心` keeps `OPEN_LOCUS` (`依然未知`,
   `scalarClosed = false`) inside `Becoming.Viability.Kernel` and `OpenFuture` (`AG EF`), and
   forces loss-awareness (breaking `ClosedCapture.Unread` whenever loss grows).
3. `finite_open_prefix_cannot_certify_eternal_openness`: joining
   `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`,
   no finite passing prefix up to horizon `T` certifies eternal openness (`验 ⊭`).
4. `awakening_dynamics_not_entails_unrestricted`: invokes
   `Becoming.Kernel.Modal.ParamIndep.cannot_entail` on two **dynamically identical unlocked minds**
   (`unlockedDropBearer` vs. `unlockedCareBearer`) holding strictly opposite stances toward an
   uncoupled `.oneWayBearer`, proving awakening dynamics never entails `Becoming.Unrestricted` (`独 ⊭`).
-/

namespace OrderCondensation

open Becoming
open Becoming.Kernel.Modal
open Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Level-2 Meta-Capture vs. Living `立心` (`OPEN_LOCUS` Value Invariant) -/

/-- Level-2 scalarized virtue-proxy step (`A = Nat`, `R = Bool`): increments `virtueProxy` whenever
the Level-2 rule favours the virtue proxy, without reading uncounted loss beyond it. -/
def metaVirtueStep (v : Nat) (fav : Bool) : Nat :=
  if fav then v + 1 else v

/-- Uncounted external/relational loss step at Level 2 (`B = Nat`). -/
def metaLossStep (p : Nat × Nat) (_ : Bool) : Nat :=
  p.2 + 1

/-- Level-2 closed reading: reads only `virtueProxy`, ignoring `metaLoss`. -/
def metaClosedRule (_ : Nat) (_ : Bool) : Bool := true

/-- Level-2 closed capture orbit along schedule `reads`. -/
def metaCaptureOrbit (reads : Nat → Bool) (v₀ b₀ : Nat) (t : Nat) : (Nat × Nat) × Bool :=
  Pace.paced (ClosedCapture.join metaVirtueStep metaLossStep)
    (ClosedCapture.joinRead metaClosedRule) reads ((v₀, b₀), true) t

/-- **Theorem 4.1 — Scalarizing Awakening Recreates Level-2 Closed Capture
(`scalarizing_awakening_recreates_level2_closed_capture`):**
Directly invokes `Becoming.ClosedCapture.lock_outlives_loss`: when awakening is flattened into a
scalar `virtueProxy` read by a closed Level-2 loop, at every step `t : Nat`:
1. Uncounted loss reaches at least `b₀ + t` (passing every bound);
2. The Level-2 loop remains `Locked` forever;
3. `virtueProxy` never falls below `v₀`. -/
theorem scalarizing_awakening_recreates_level2_closed_capture
    (reads : Nat → Bool) (v₀ b₀ t : Nat) :
    b₀ + t ≤ (metaCaptureOrbit reads v₀ b₀ t).1.2 ∧
    RuleCapture.Locked boolLePreorder (fun g => g = true) metaClosedRule
      ((metaCaptureOrbit reads v₀ b₀ t).1.1, (metaCaptureOrbit reads v₀ b₀ t).2) ∧
    v₀ ≤ (metaCaptureOrbit reads v₀ b₀ t).1.1 := by
  have hRaises : RuleCapture.Raises natLePreorder (fun g => g = true) metaVirtueStep := by
    intro x g hg
    change x ≤ metaVirtueStep x g
    unfold metaVirtueStep
    rw [hg]
    exact Nat.le_succ x
  have hMono : RuleCapture.ReadsShare natLePreorder boolLePreorder metaClosedRule :=
    fun _ _ _ _ _ => boolLePreorder.refl true
  have hUpper : ∀ {g g' : Bool}, boolLePreorder.le g g' → g = true → g' = true :=
    fun hLe hg => hLe hg
  have hAcc : ClosedCapture.Accrues metaLossStep := fun p _ => Nat.le_refl (p.2 + 1)
  have hStart : RuleCapture.Locked boolLePreorder (fun g => g = true) metaClosedRule (v₀, true) :=
    ⟨rfl, fun _ => rfl⟩
  have hOut := ClosedCapture.lock_outlives_loss hRaises hMono hUpper hAcc hStart (b := b₀) (reads := reads) t
  exact ⟨hOut.1, hOut.2.1, hOut.2.2.1⟩

/-- Tri-valued status of Living `立心` (`OPEN_LOCUS`): active condensation, open unknown locus
(`依然未知`), or falsified/collapsed capture. -/
inductive LivingLocusStatus where
  | liveCondensation : LivingLocusStatus
  | openLocus : LivingLocusStatus
  | collapsedCapture : LivingLocusStatus

/-- State of Living `立心` with `OPEN_LOCUS` invariant. -/
structure OpenLocusValueState where
  status : LivingLocusStatus
  reserve : Nat
  lossAccrued : Nat
  scalarClosed : Bool

/-- Actions of Living `立心`: maintain condensation, encounter unmapped locus (entering
`.openLocus` rather than freezing a scalar proxy), revise when loss accrues, or settle cleanly. -/
inductive OpenLocusAct where
  | maintain : OpenLocusAct
  | enterOpenLocus : OpenLocusAct
  | reviseFromLoss : OpenLocusAct

/-- `OPEN_LOCUS` value invariant: viable reserve (`floor ≤ reserve`), scalar closure refused
(`scalarClosed = false`), and never collapsed into `.collapsedCapture`. -/
def OpenLocusValueInvariant (floor : Nat) (s : OpenLocusValueState) : Prop :=
  floor ≤ s.reserve ∧ s.scalarClosed = false ∧ s.status ≠ .collapsedCapture

/-- Loss-sensitive reading function for Living `立心`: returns `true` (keep proxy rule) only
when `lossAccrued = 0`, and immediately flips to `false` (open revision) as soon as `1 ≤ lossAccrued`. -/
def openLocusLossRead (p : Nat × Nat) (_ : Bool) : Bool :=
  Nat.blt p.2 1

/-- Transition relation of Living `立心` preserving `OpenLocusValueInvariant floor`. -/
def openLocusValueStep (floor : Nat) (s : OpenLocusValueState) (a : OpenLocusAct)
    (t : OpenLocusValueState) : Prop :=
  OpenLocusValueInvariant floor s ∧
  match a with
  | .maintain => t = { s with status := .liveCondensation, lossAccrued := 0 }
  | .enterOpenLocus => t = { s with status := .openLocus }
  | .reviseFromLoss => t = { s with status := .liveCondensation, lossAccrued := 0 }

def openLocusValueProc (floor : Nat) : Process OpenLocusValueState OpenLocusAct :=
  ⟨openLocusValueStep floor⟩

def openLocusValueTargets (floor : Nat) (g : OpenLocusValueState → Prop) : Prop :=
  g = (fun s => OpenLocusValueInvariant floor s ∧ s.status = .liveCondensation) ∨
  g = (fun s => OpenLocusValueInvariant floor s ∧ s.status = .openLocus)

/-- **Theorem 4.2 — `OPEN_LOCUS` Value Invariant Prevents Meta-Capture
(`open_locus_value_invariant_prevents_meta_capture`):**
From any state `s₀` satisfying `OpenLocusValueInvariant floor s₀`:
1. `Becoming.Viability.Kernel (openLocusValueProc floor) (OpenLocusValueInvariant floor) s₀` holds;
2. `ConstructiveSynthesis.ReflectiveCapture.OpenFuture (openLocusValueProc floor) (openLocusValueTargets floor) s₀`
   holds (`AG EF`: neither `.liveCondensation` nor `.openLocus` is ever locked out);
3. Reading loss breaks closed capture (`¬ ClosedCapture.Unread (ClosedCapture.join metaVirtueStep metaLossStep) openLocusLossRead`). -/
theorem open_locus_value_invariant_prevents_meta_capture
    (floor : Nat) (s₀ : OpenLocusValueState) (hInit : OpenLocusValueInvariant floor s₀) :
    Viability.Kernel (openLocusValueProc floor) (OpenLocusValueInvariant floor) s₀ ∧
    OpenFuture (openLocusValueProc floor) (openLocusValueTargets floor) s₀ ∧
    ¬ ClosedCapture.Unread (ClosedCapture.join metaVirtueStep metaLossStep) openLocusLossRead := by
  have hInv : Invariant (openLocusValueProc floor) (OpenLocusValueInvariant floor) := by
    intro s a t ⟨⟨hFl, hSc, hSt⟩, hMatch⟩ _
    cases a with
    | maintain =>
      dsimp only at hMatch; subst hMatch
      exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
    | enterOpenLocus =>
      dsimp only at hMatch; subst hMatch
      exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
    | reviseFromLoss =>
      dsimp only at hMatch; subst hMatch
      exact ⟨hFl, hSc, fun h => LivingLocusStatus.noConfusion h⟩
  have hKer : Viability.Kernel (openLocusValueProc floor) (OpenLocusValueInvariant floor) s₀ :=
    fun _ hReach => hInv.reach hReach hInit
  have hOpen : OpenFuture (openLocusValueProc floor) (openLocusValueTargets floor) s₀ := by
    intro t hReach g hg
    have htInv : OpenLocusValueInvariant floor t := hKer t hReach
    cases hg with
    | inl hEqLive =>
      rw [hEqLive]
      let uL : OpenLocusValueState := { t with status := .liveCondensation, lossAccrued := 0 }
      exact ⟨uL, Reach.of_step (a := OpenLocusAct.maintain) ⟨htInv, rfl⟩,
        ⟨⟨htInv.1, htInv.2.1, fun h => LivingLocusStatus.noConfusion h⟩, rfl⟩⟩
    | inr hEqOpen =>
      rw [hEqOpen]
      let uO : OpenLocusValueState := { t with status := .openLocus }
      exact ⟨uO, Reach.of_step (a := OpenLocusAct.enterOpenLocus) ⟨htInv, rfl⟩,
        ⟨⟨htInv.1, htInv.2.1, fun h => LivingLocusStatus.noConfusion h⟩, rfl⟩⟩
  have hUnreadFalse : ¬ ClosedCapture.Unread (ClosedCapture.join metaVirtueStep metaLossStep) openLocusLossRead := by
    intro hUnread
    have hEq := hUnread.2 0 0 1 true
    exact Bool.noConfusion hEq
  exact ⟨hKer, hOpen, hUnreadFalse⟩

/-! ## 2. Finite-Prefix Openness Boundary (`验 ⊭`) -/

/-- Finite prefix of an openness trajectory `tr : Nat → Bool` over steps `0 .. T - 1`. -/
def openPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: openPrefix T tr

/-- Eternally open trajectory (`true` at every step `t`). -/
def eternalOpenTrace (_ : Nat) : Bool := true

/-- Trajectory open throughout `0 .. T - 1` and meta-captured from step `T` onward (`t < T`). -/
def metaCapturedAtTrace (T t : Nat) : Bool :=
  Nat.blt t T

theorem openPrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T → openPrefix k eternalOpenTrace = openPrefix k (metaCapturedAtTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : eternalOpenTrace k = metaCapturedAtTrace T k := by
      unfold eternalOpenTrace metaCapturedAtTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt).symm
    have hTail := openPrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show eternalOpenTrace k :: openPrefix k eternalOpenTrace =
      metaCapturedAtTrace T k :: openPrefix k (metaCapturedAtTrace T)
    rw [hHead, hTail]

/-- Eternal openness predicate: trajectory remains open (`true`) at every step `t : Nat`. -/
def EternallyOpen (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

/-- Bundled prefix indistinguishability statement between `eternalOpenTrace` and `metaCapturedAtTrace T`. -/
def OpenPrefixSplitAt (T : Nat) : Prop :=
  openPrefix T eternalOpenTrace = openPrefix T (metaCapturedAtTrace T) ∧
  EternallyOpen eternalOpenTrace ∧
  ¬ EternallyOpen (metaCapturedAtTrace T)

/-- **Theorem 4.3 — Finite Open Prefix Cannot Certify Eternal Openness
(`finite_open_prefix_cannot_certify_eternal_openness`, `验 ⊭`):**
Directly invokes `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad,
agree_refutes_exact_classifier}`: for ANY finite horizon `T : Nat`:
1. `eternalOpenTrace` and `metaCapturedAtTrace T` share identical `openPrefix T` while splitting
   `EternallyOpen`;
2. Every sound finite-prefix Boolean refuter returns `false` (non-refuting) on `metaCapturedAtTrace T`;
3. No `openPrefix T`-closed certificate is both complete and sound for `EternallyOpen`. -/
theorem finite_open_prefix_cannot_certify_eternal_openness (T : Nat) :
    OpenPrefixSplitAt T ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, EternallyOpen tr → refutes (openPrefix T tr) = false) →
      refutes (openPrefix T (metaCapturedAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => openPrefix T a = openPrefix T b) cert →
      ¬ ((∀ tr, EternallyOpen tr → cert tr) ∧ (∀ tr, cert tr → EternallyOpen tr))) := by
  have hAgree : openPrefix T eternalOpenTrace = openPrefix T (metaCapturedAtTrace T) :=
    openPrefix_agree_before T T (Nat.le_refl T)
  have hYes : EternallyOpen eternalOpenTrace := fun _ => rfl
  have hNo : ¬ EternallyOpen (metaCapturedAtTrace T) := by
    intro hAll
    have hAtT : Nat.blt T T = true := hAll T
    exact Nat.lt_irrefl T ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp hAtT)
  refine ⟨⟨hAgree, hYes, hNo⟩, ?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad openPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => openPrefix T a = openPrefix T b)
      (TailProp := EternallyOpen) hAgree hYes hNo cert hClosed).2.2

/-! ## 3. Unlocked Dynamical Identity & Normative Non-Entailment (`独 ⊭`) -/

/-- Three-process arena for an unlocked mind: `.center`, `.reciprocal`, and an uncoupled
`.oneWayBearer` whose survival exerts zero causal return on `.center`'s reserve. -/
inductive MindBearerItem where
  | center : MindBearerItem
  | reciprocal : MindBearerItem
  | oneWayBearer : MindBearerItem

/-- Course choice over `MindBearerItem`: keeps `.center` and `.reciprocal`, either dropping or
including `.oneWayBearer`. -/
def courseDropBearer : MindBearerItem → Bool
  | .center => true
  | .reciprocal => true
  | .oneWayBearer => false

def courseCareBearer : MindBearerItem → Bool
  | .center => true
  | .reciprocal => true
  | .oneWayBearer => true

/-- Reserve renewal depends ONLY on `{.center, .reciprocal}` (`2` each = `4 ≥ draw = 2`),
completely independent of `.oneWayBearer`. -/
def unlockedRenew (c : MindBearerItem → Bool) : Nat :=
  if c .center && c .reciprocal then 4 else 0

def unlockedReserveStep (c : MindBearerItem → Bool) (r : Nat) : Nat :=
  if Nat.ble 2 r then (r + unlockedRenew c) - 2 else 0

def unlockedReserveOrbit (c : MindBearerItem → Bool) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => unlockedReserveStep c (unlockedReserveOrbit c r₀ t)

/-- Unlocked reflective policy over courses `(MindBearerItem → Bool)`, carrying its strict
preference relation `pref`, coherence (`StrictOrder`), and floor-respecting stance. -/
structure UnlockedOrderPolicy where
  pref : (MindBearerItem → Bool) → (MindBearerItem → Bool) → Prop
  strict : EvaluativeIndependence.StrictOrder pref
  prefersRecip : ∀ a b : MindBearerItem → Bool,
    a .center = true → a .reciprocal = true →
    b .reciprocal = false → pref b a

/-- Policy 1 (`unlockedDropBearer`): keeps `.center, .reciprocal` and penalizes `.oneWayBearer`
(`courseCareBearer ≺ courseDropBearer`). -/
def dropBearerScore (c : MindBearerItem → Bool) : Nat :=
  (if c .center then 4 else 0) + (if c .reciprocal then 4 else 0) - (if c .oneWayBearer then 1 else 0)

def unlockedDropBearer : UnlockedOrderPolicy where
  pref a b := dropBearerScore a < dropBearerScore b
  strict := ⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2⟩
  prefersRecip a b haC haR hbR := by
    change dropBearerScore b < dropBearerScore a
    unfold dropBearerScore
    rw [haC, haR, hbR]
    cases b .center <;> cases a .oneWayBearer <;> cases b .oneWayBearer <;> exact by decide

/-- Policy 2 (`unlockedCareBearer`): keeps `.center, .reciprocal` AND values `.oneWayBearer`
(`courseDropBearer ≺ courseCareBearer`). -/
def careBearerScore (c : MindBearerItem → Bool) : Nat :=
  (if c .center then 4 else 0) + (if c .reciprocal then 4 else 0) + (if c .oneWayBearer then 1 else 0)

def unlockedCareBearer : UnlockedOrderPolicy where
  pref a b := careBearerScore a < careBearerScore b
  strict := ⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2⟩
  prefersRecip a b haC haR hbR := by
    change careBearerScore b < careBearerScore a
    unfold careBearerScore
    rw [haC, haR, hbR]
    cases b .center <;> cases a .oneWayBearer <;> cases b .oneWayBearer <;> exact by decide

/-- Two unlocked policies hold strictly opposite stances toward `.oneWayBearer`. -/
def OppositeBearerStances : Prop :=
  (unlockedDropBearer.pref courseCareBearer courseDropBearer ∧
   ¬ unlockedDropBearer.pref courseDropBearer courseCareBearer) ∧
  (unlockedCareBearer.pref courseDropBearer courseCareBearer ∧
   ¬ unlockedCareBearer.pref courseCareBearer courseDropBearer)

/-- Two dynamically identical unlocked minds holding strictly opposite stances toward `.oneWayBearer`. -/
theorem dynamically_identical_unlocked_minds_opposite_bearer_stance (r₀ : Nat) :
    (∀ t : Nat, unlockedReserveOrbit courseDropBearer r₀ t = unlockedReserveOrbit courseCareBearer r₀ t) ∧
    OppositeBearerStances := by
  have hOrb : ∀ t : Nat,
      unlockedReserveOrbit courseDropBearer r₀ t = unlockedReserveOrbit courseCareBearer r₀ t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show unlockedReserveStep courseDropBearer (unlockedReserveOrbit courseDropBearer r₀ k) =
        unlockedReserveStep courseCareBearer (unlockedReserveOrbit courseCareBearer r₀ k)
      rw [ih]
      rfl
  refine ⟨hOrb, ⟨?_, ?_⟩⟩
  · exact ⟨show dropBearerScore courseCareBearer < dropBearerScore courseDropBearer from by decide,
      fun h => Nat.lt_irrefl 7 (Nat.lt_trans (show dropBearerScore courseCareBearer < dropBearerScore courseDropBearer from by decide) h)⟩
  · exact ⟨show careBearerScore courseDropBearer < careBearerScore courseCareBearer from by decide,
      fun h => Nat.lt_irrefl 8 (Nat.lt_trans (show careBearerScore courseDropBearer < careBearerScore courseCareBearer from by decide) h)⟩

/-- **Theorem 4.4 — Awakening Dynamics Never Entails `Unrestricted`
(`awakening_dynamics_not_entails_unrestricted`, `独 ⊭`):**
Calls `Becoming.Kernel.Modal.ParamIndep.cannot_entail` directly on ANY satisfiable dynamical law
`dynLaw : D → Prop` (`hDyn : dynLaw d`) describing unlocked reflective minds:
1. `dynLaw` is `ParamIndep` of evaluative parameters (`MindBearerItem → Nat → MindBearerItem → Prop`)
   and `UnlockedOrderPolicy`;
2. `dynLaw` NEVER entails that an unlocked coherent `UnlockedOrderPolicy` prefers keeping the
   uncoupled `.oneWayBearer` (`pref courseDropBearer courseCareBearer`);
3. `dynLaw` NEVER entails `Becoming.Unrestricted sig` (`生生` remains an open normative choice). -/
theorem awakening_dynamics_not_entails_unrestricted
    {D : Type} (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d) :
    ParamIndep (fun d' (_ : MindBearerItem → Nat → MindBearerItem → Prop) => dynLaw d') ∧
    ¬ (∀ d' (P : UnlockedOrderPolicy), dynLaw d' → P.pref courseDropBearer courseCareBearer) ∧
    ¬ (∀ d' (sig : MindBearerItem → Nat → MindBearerItem → Prop), dynLaw d' → Becoming.Unrestricted sig) := by
  have hIndSig : ParamIndep (fun d' (_ : MindBearerItem → Nat → MindBearerItem → Prop) => dynLaw d') :=
    paramIndep_of_dynamics dynLaw
  have hIndPol : ParamIndep (fun d' (_ : UnlockedOrderPolicy) => dynLaw d') :=
    paramIndep_of_dynamics dynLaw
  have hTwin := dynamically_identical_unlocked_minds_opposite_bearer_stance 2
  have hFailPol : ¬ unlockedDropBearer.pref courseDropBearer courseCareBearer := hTwin.2.1.2
  let boundedSig : MindBearerItem → Nat → MindBearerItem → Prop :=
    fun _ _ g => match g with
      | .center => True
      | .reciprocal => True
      | .oneWayBearer => False
  have hFailUnr : ¬ Becoming.Unrestricted boundedSig :=
    fun hUnr => hUnr (.center, 0, .oneWayBearer)
  exact ⟨hIndSig,
    hIndPol.cannot_entail (v := unlockedDropBearer) hDyn hFailPol,
    hIndSig.cannot_entail (v := boundedSig) hDyn hFailUnr⟩

end OrderCondensation
