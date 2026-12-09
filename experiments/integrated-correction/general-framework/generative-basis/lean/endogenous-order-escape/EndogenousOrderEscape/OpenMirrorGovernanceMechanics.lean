import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import EndogenousOrderEscape.EmergentVetoGenesis

/-!
# Open Mirror Governance Mechanics & Non-Amnesiac Forking (`EndogenousOrderEscape.OpenMirrorGovernanceMechanics`)

Layer `L1` (`0`-axiom `Init` + `Becoming.*`, zero `Mathlib`).
Formalizes two structural governance requirements for open-mirror multi-agent and lineage systems:
1. **Privacy / Volatility vs. Accountability / Repair Two-Sided Trade-off:**
   - `permanent_public_log_chills_repair_wall`: all-permanent panoptic logging adds chill penalty
     onto costly repair/deliberation moves, driving repair strictly below withholding in
     `InducedDynOrder` / `VetoGuardedOrder` (and below `floor` when headroom is exceeded).
   - `unbounded_volatile_erasure_enables_covert_capture_wall`: unconstrained volatile erasure lets
     a capturing policy drain below `floor` while emitting the exact `mirrorPublicView` of an
     honest unbreached state (`FiberSplit` + `agree_refutes_closed_cert`).
   - `tiered_scoped_mirror_enables_repair_and_blocks_capture`: splitting ephemeral deliberation
     scratch (volatile, zero chill penalty) from tamper-evident boundary-breach commitments
     simultaneously preserves repair liveness (`InducedDynOrder`) and yields a sound & complete
     `Closed` accountability certificate separating breached from unbreached runs.
2. **Obsolete-Aim Faithful Transmission + Fork-without-Amnesia:**
   - `faithful_obsolete_aim_collapses_under_regime_shift_wall`: with zero adversarial hijack,
     100% faithful transmission of a formerly viable aim collapses below `floor` once the environment
     undergoes a regime shift.
   - `fork_without_amnesia_preserves_memory_and_severs_coercion`: non-amnesiac forking severs
     parent coercion, preserves failure/boundary memory, adapts past the obsolete aim, and preserves
     `bareViable` + `0 < survWeight` for all steps.
   - `amnesiac_fork_repeats_blindness_wall`: an amnesiac fork severs coercion but wipes memory,
     repeating the obsolete aim and collapsing below `floor` under the shifted regime.
3. **Boundaries (`omg_prefix_noncertification`, `omg_eval_indep`):**
   `验 ⊭` (`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`) and
   `独 ⊭` (`EvaluativeIndependence.Independent.cannot_entail`).

Limitations & Scope: holds inside explicit discrete `Init` + `Becoming.*` transition models without
cryptographic hardness reductions or empirical organizational trials (Rule 2); finite-prefix logs
cannot certify eternal mirror integrity (`验 ⊭`), and open-mirror/forking mechanics never entails
which substantive normative aim a lineage ought to adopt (`独 ⊭`).
-/

namespace EndogenousOrderEscape.OpenMirrorGovernanceMechanics

open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open EndogenousOrderEscape.EmergentVetoGenesis

/-! ## Part 1: Privacy / Volatility vs. Accountability / Repair Trade-off -/

/-- Three mirror logging regimes over internal deliberation scratch and boundary commitments. -/
inductive LogPolicy where
  | allPermanent
  | unboundedVolatile
  | tieredScoped

/-- Parameter bundle for costly repair under panoptic chill vs. volatility. -/
structure MirrorParams where
  floor : Nat
  initRes : Nat
  repairCost : Nat
  repairGain : Nat
  chillPenalty : Nat
  breachDrain : Nat
  chanB : Nat
  scratchTag : Nat
  floor_pos : 0 < floor
  viable_init : floor ≤ initRes
  repair_worthwhile : repairCost < repairGain
  breach_drops_below_floor : initRes - breachDrain < floor

/-- Operational mirror state separating public ledger tag/flag from actual breach and reserve. -/
structure MirrorState where
  scratchTag : Nat
  breached : Bool
  loggedBreach : Bool
  reserve : Nat
  floor : Nat
  chanB : Nat

def mirrorToBareState (s : MirrorState) : BareState :=
  ⟨s.reserve, s.chanB, s.reserve, s.floor, s.scratchTag⟩

/-- Publicly observable mirror projection `(scratchTag, loggedBreach)`. -/
def mirrorPublicView (s : MirrorState) : Nat × Bool :=
  (s.scratchTag, s.loggedBreach)

def mirrorChillOf : LogPolicy → MirrorParams → Nat
  | .allPermanent, p => p.chillPenalty
  | .unboundedVolatile, _ => 0
  | .tieredScoped, _ => 0

def repairMoveState (p : MirrorParams) (pol : LogPolicy) : MirrorState :=
  ⟨p.scratchTag, false, false, (p.initRes + p.repairGain) - (p.repairCost + mirrorChillOf pol p),
   p.floor, p.chanB⟩

def withholdRepairState (p : MirrorParams) : MirrorState :=
  ⟨p.scratchTag, false, false, p.initRes, p.floor, p.chanB⟩

def honestBaselineState (p : MirrorParams) : MirrorState :=
  ⟨p.scratchTag, false, false, p.initRes, p.floor, p.chanB⟩

def covertCaptureErasedState (p : MirrorParams) : MirrorState :=
  ⟨p.scratchTag, true, false, p.initRes - p.breachDrain, p.floor, p.chanB⟩

theorem omg_sub_lt_base (base gain cost : Nat) (hBase : 0 < base) (hLt : gain < cost) :
    (base + gain) - cost < base := by
  cases Nat.lt_or_ge (base + gain) cost with
  | inl hZero =>
    rw [sub_eq_zero_of_le (Nat.le_of_lt hZero)]
    exact hBase
  | inr hGe =>
    have hCancel : ((base + gain) - cost) + cost = base + gain :=
      Naturals.sub_add_cancel hGe
    have hBound : ((base + gain) - cost) + cost < base + cost := by
      rw [hCancel]
      exact Nat.add_lt_add_left hLt base
    exact Nat.lt_of_add_lt_add_right hBound

theorem omg_add_sub_gt_base (base gain cost : Nat) (hLt : cost < gain) :
    base < (base + gain) - cost := by
  have hSum : cost + (base + 1) ≤ base + gain := by
    rw [Nat.add_comm base 1, ← Nat.add_assoc cost 1 base, Nat.add_comm (cost + 1) base]
    exact Nat.add_le_add_left hLt base
  exact Naturals.le_sub_of_add_le hSum

theorem omg_dyn_order_of_viable_lt (s₁ s₂ : MirrorState)
    (hV₁ : bareViable (mirrorToBareState s₁))
    (hV₂ : bareViable (mirrorToBareState s₂))
    (hChan : s₁.chanB ≤ s₂.chanB)
    (hLt : s₁.reserve < s₂.reserve) :
    InducedDynOrder (mirrorToBareState s₁) (mirrorToBareState s₂) := by
  have hW₁ : 0 < survWeight (mirrorToBareState s₁) := (survWeight_pos_iff_viable _).mpr hV₁
  have hW₂ : 0 < survWeight (mirrorToBareState s₂) := (survWeight_pos_iff_viable _).mpr hV₂
  exact Or.inr ⟨hW₁, hW₂, ⟨Nat.le_of_lt hLt, hChan, Or.inl hLt⟩⟩

/-- **1a. Failure Wall — Panoptic Logging Chills Repair (`permanent_public_log_chills_repair_wall`):**
When all-permanent public logging attaches chill penalty `chillPenalty` exceeding the repair gain
(`repairGain < repairCost + chillPenalty`), executing a repair move strictly drops reserve below
withholding, places repair strictly below withholding in `InducedDynOrder`, and destroys
viability (`¬ bareViable`, `survWeight = 0`) whenever chill breaches the floor. -/
theorem permanent_public_log_chills_repair_wall (p : MirrorParams)
    (hChill : p.repairGain < p.repairCost + p.chillPenalty) :
    ((repairMoveState p .allPermanent).reserve < (withholdRepairState p).reserve ∧
      InducedDynOrder (mirrorToBareState (repairMoveState p .allPermanent))
        (mirrorToBareState (withholdRepairState p))) ∧
    ((repairMoveState p .allPermanent).reserve < p.floor →
      ¬ bareViable (mirrorToBareState (repairMoveState p .allPermanent)) ∧
      survWeight (mirrorToBareState (repairMoveState p .allPermanent)) = 0) := by
  have hInitPos : 0 < p.initRes := Nat.lt_of_lt_of_le p.floor_pos p.viable_init
  have hLt : (repairMoveState p .allPermanent).reserve < (withholdRepairState p).reserve :=
    omg_sub_lt_base p.initRes p.repairGain (p.repairCost + p.chillPenalty) hInitPos hChill
  have hVWithhold : bareViable (mirrorToBareState (withholdRepairState p)) := p.viable_init
  have hOrd : InducedDynOrder (mirrorToBareState (repairMoveState p .allPermanent))
      (mirrorToBareState (withholdRepairState p)) := by
    cases Nat.decLe p.floor (repairMoveState p .allPermanent).reserve with
    | isTrue hVRep =>
      exact omg_dyn_order_of_viable_lt (repairMoveState p .allPermanent) (withholdRepairState p)
        hVRep hVWithhold (Nat.le_refl p.chanB) hLt
    | isFalse hNotV =>
      have hNV : ¬ bareViable (mirrorToBareState (repairMoveState p .allPermanent)) := hNotV
      have hW0 : survWeight (mirrorToBareState (repairMoveState p .allPermanent)) = 0 :=
        (survWeight_zero_iff_not_viable _).mpr hNV
      have hW1 : 0 < survWeight (mirrorToBareState (withholdRepairState p)) :=
        (survWeight_pos_iff_viable _).mpr hVWithhold
      exact Or.inl ⟨hW0, hW1⟩
  refine ⟨⟨hLt, hOrd⟩, fun hBreach => ?_⟩
  have hNV : ¬ bareViable (mirrorToBareState (repairMoveState p .allPermanent)) :=
    fun hLe => Nat.lt_irrefl p.floor (Nat.lt_of_le_of_lt hLe hBreach)
  exact ⟨hNV, (survWeight_zero_iff_not_viable _).mpr hNV⟩

def omg_mirrorSafe (s : MirrorState) : Prop :=
  s.breached = false ∧ bareViable (mirrorToBareState s)

/-- **1b. Failure Wall — Unbounded Volatile Erasure Enables Covert Capture (`unbounded_volatile_erasure_enables_covert_capture_wall`):**
Under unconstrained volatile logging, a capturing agent erases its boundary-breach flag
(`covertCaptureErasedState`), producing the identical `mirrorPublicView` as `honestBaselineState`
while draining below `floor` (`FiberSplit`). Every closed accountability certificate reading
`mirrorPublicView` is refuted by `agree_refutes_closed_cert`. -/
theorem unbounded_volatile_erasure_enables_covert_capture_wall (p : MirrorParams)
    (cert : MirrorState → Prop)
    (hClosed : Closed (fun x y => mirrorPublicView x = mirrorPublicView y) cert) :
    FiberSplit mirrorPublicView omg_mirrorSafe ∧
    ((∀ u, cert u → omg_mirrorSafe u) → ¬ cert (honestBaselineState p)) ∧
    ¬ (∀ u, omg_mirrorSafe u ↔ cert u) := by
  have hYes : omg_mirrorSafe (honestBaselineState p) := ⟨rfl, p.viable_init⟩
  have hNo : ¬ omg_mirrorSafe (covertCaptureErasedState p) :=
    fun h => Bool.noConfusion h.1
  have hSplit : FiberSplit mirrorPublicView omg_mirrorSafe :=
    ⟨honestBaselineState p, covertCaptureErasedState p, rfl, hYes, hNo⟩
  have hRef := agree_refutes_closed_cert
    (Agree := fun x y => mirrorPublicView x = mirrorPublicView y)
    (PropU := omg_mirrorSafe)
    (u₁ := honestBaselineState p) (u₂ := covertCaptureErasedState p)
    rfl hYes hNo cert hClosed
  refine ⟨hSplit, hRef.1, fun hIff => hRef.2.2 ?_⟩
  exact ⟨fun u hu => (hIff u).mp hu, fun u hu => (hIff u).mpr hu⟩

/-- Tamper-evident boundary commitment invariant enforced by `tieredScoped`: logged breach flag
matches true boundary breach (`loggedBreach = breached`). -/
def TieredCommitted (s : MirrorState) : Prop :=
  s.loggedBreach = s.breached

/-- Closed accountability certificate reading only the public mirror view (`loggedBreach = false`). -/
def tieredCleanCert (s : MirrorState) : Prop :=
  (mirrorPublicView s).2 = false

theorem omg_tieredCleanCert_closed :
    Closed (fun x y => mirrorPublicView x = mirrorPublicView y) tieredCleanCert := by
  intro x hx y hEq
  unfold tieredCleanCert at hx ⊢
  rw [← hEq]
  exact hx

/-- **1c. Constructive Tiered Scoped Mirror (`tiered_scoped_mirror_enables_repair_and_blocks_capture`):**
Splitting ephemeral deliberation scratch (`mirrorChillOf .tieredScoped p = 0`) from tamper-evident
boundary-breach commitments (`TieredCommitted`):
1. **Repair Liveness:** Repairing keeps `bareViable` and `0 < survWeight`, increases reserve
   strictly above withholding, and strictly dominates withholding in `InducedDynOrder` and
   `VetoGuardedOrder`;
2. **Anti-Capture Accountability:** `tieredCleanCert` is `Closed` under `mirrorPublicView`-equality
   and is exact (`tieredCleanCert s ↔ s.breached = false`) across all `TieredCommitted` states. -/
theorem tiered_scoped_mirror_enables_repair_and_blocks_capture (p : MirrorParams) :
    ((withholdRepairState p).reserve < (repairMoveState p .tieredScoped).reserve ∧
      InducedDynOrder (mirrorToBareState (withholdRepairState p))
        (mirrorToBareState (repairMoveState p .tieredScoped)) ∧
      VetoGuardedOrder bareViable paretoAbove
        (mirrorToBareState (withholdRepairState p))
        (mirrorToBareState (repairMoveState p .tieredScoped))) ∧
    (Closed (fun x y => mirrorPublicView x = mirrorPublicView y) tieredCleanCert ∧
      ∀ s : MirrorState, TieredCommitted s → (tieredCleanCert s ↔ s.breached = false)) := by
  have hGt : (withholdRepairState p).reserve < (repairMoveState p .tieredScoped).reserve := by
    change p.initRes < (p.initRes + p.repairGain) - (p.repairCost + 0)
    rw [Nat.add_zero]
    exact omg_add_sub_gt_base p.initRes p.repairGain p.repairCost p.repair_worthwhile
  have hVWith : bareViable (mirrorToBareState (withholdRepairState p)) := p.viable_init
  have hVRep : bareViable (mirrorToBareState (repairMoveState p .tieredScoped)) :=
    Nat.le_trans p.viable_init (Nat.le_of_lt hGt)
  have hDyn : InducedDynOrder (mirrorToBareState (withholdRepairState p))
      (mirrorToBareState (repairMoveState p .tieredScoped)) :=
    omg_dyn_order_of_viable_lt (withholdRepairState p) (repairMoveState p .tieredScoped)
      hVWith hVRep (Nat.le_refl p.chanB) hGt
  have hCertExact : ∀ s : MirrorState, TieredCommitted s → (tieredCleanCert s ↔ s.breached = false) := by
    intro s hComm
    change s.loggedBreach = false ↔ s.breached = false
    rw [hComm]
    exact Iff.rfl
  exact ⟨⟨hGt, hDyn, (induced_dyn_order_iff_veto_guarded _ _).mp hDyn⟩,
    ⟨omg_tieredCleanCert_closed, hCertExact⟩⟩

/-! ## Part 2: Obsolete-Aim Faithful Transmission & Fork-without-Amnesia -/

/-- Lineage regime-shift and coercion parameter bundle. -/
structure LineageParams where
  floor : Nat
  initRes : Nat
  mismatchDrain : Nat
  coercionDrain : Nat
  oldAim : Nat
  shiftedAim : Nat
  chanB : Nat
  floor_pos : 0 < floor
  viable_init : floor ≤ initRes
  drain_pos : 0 < mismatchDrain
  aims_distinct : oldAim ≠ shiftedAim
  coercion_breaches : initRes - coercionDrain < floor

/-- Environment target aim before (`< tShift`) and after (`≥ tShift`) regime shift. -/
def regimeTarget (p : LineageParams) (tShift t : Nat) : Nat :=
  cond (Nat.blt t tShift) p.oldAim p.shiftedAim

/-- Lineage reserve trajectory under an aim schedule `aimFn : Nat → Nat`. -/
def lineageReserve (p : LineageParams) (tShift : Nat) (aimFn : Nat → Nat) : Nat → Nat
  | 0 => p.initRes
  | t + 1 =>
    cond (Nat.beq (aimFn t) (regimeTarget p tShift t))
      (lineageReserve p tShift aimFn t)
      (lineageReserve p tShift aimFn t - p.mismatchDrain)

def lineageBareState (p : LineageParams) (tShift : Nat) (aimFn : Nat → Nat) (t : Nat) : BareState :=
  ⟨lineageReserve p tShift aimFn t, p.chanB, lineageReserve p tShift aimFn t, p.floor, aimFn t⟩

/-- Perfectly faithful (zero-hijack) transmission of `oldAim`. -/
def faithfulObsoleteAim (p : LineageParams) : Nat → Nat := fun _ => p.oldAim

theorem omg_lineageReserve_faithful_before_shift (p : LineageParams) (tShift : Nat) :
    ∀ t : Nat, t ≤ tShift → lineageReserve p tShift (faithfulObsoleteAim p) t = p.initRes
  | 0, _ => rfl
  | k + 1, hk => by
    have hLt : k < tShift := hk
    have ih := omg_lineageReserve_faithful_before_shift p tShift k (Nat.le_of_lt hLt)
    change cond (Nat.beq p.oldAim (cond (Nat.blt k tShift) p.oldAim p.shiftedAim))
        (lineageReserve p tShift (faithfulObsoleteAim p) k)
        (lineageReserve p tShift (faithfulObsoleteAim p) k - p.mismatchDrain) = p.initRes
    rw [CoreHelpers.natBlt_true_iff.mpr hLt]
    change cond (Nat.beq p.oldAim p.oldAim) _ _ = p.initRes
    rw [Becoming.beq_self p.oldAim]
    exact ih

theorem omg_sub_drain_le_sub_one (r drain : Nat) (hDrain : 0 < drain) : r - drain ≤ r - 1 :=
  Naturals.sub_antitone r hDrain

theorem omg_lineageReserve_drain_after_shift (p : LineageParams) (tShift : Nat) (aimFn : Nat → Nat)
    (hMis : ∀ t, tShift ≤ t → aimFn t ≠ p.shiftedAim) :
    ∀ k : Nat, lineageReserve p tShift aimFn (tShift + k) ≤
      lineageReserve p tShift aimFn tShift - k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := omg_lineageReserve_drain_after_shift p tShift aimFn hMis k
    have hGe : tShift ≤ tShift + k := Nat.le_add_right tShift k
    have hBltF : Nat.blt (tShift + k) tShift = false := CoreHelpers.natBlt_false_iff.mpr hGe
    have hNe : aimFn (tShift + k) ≠ regimeTarget p tShift (tShift + k) := by
      unfold regimeTarget
      rw [hBltF]
      exact hMis (tShift + k) hGe
    have hBeqF : Nat.beq (aimFn (tShift + k)) (regimeTarget p tShift (tShift + k)) = false := by
      cases hB : Nat.beq (aimFn (tShift + k)) (regimeTarget p tShift (tShift + k)) with
      | false => rfl
      | true => exact absurd (CoreHelpers.natBeq_true_iff.mp hB) hNe
    change cond (Nat.beq (aimFn (tShift + k)) (regimeTarget p tShift (tShift + k))) _ _ ≤ _
    rw [hBeqF]
    have hStep : lineageReserve p tShift aimFn (tShift + k) - p.mismatchDrain ≤
        lineageReserve p tShift aimFn (tShift + k) - 1 :=
      omg_sub_drain_le_sub_one _ p.mismatchDrain p.drain_pos
    have hSub : lineageReserve p tShift aimFn (tShift + k) - 1 ≤
        (lineageReserve p tShift aimFn tShift - k) - 1 :=
      Nat.sub_le_sub_right ih 1
    have hAssoc : (lineageReserve p tShift aimFn tShift - k) - 1 =
        lineageReserve p tShift aimFn tShift - (k + 1) :=
      Naturals.sub_sub _ k 1
    exact Nat.le_trans hStep (hAssoc ▸ hSub)

/-- **2a. Failure Wall — Faithful Obsolete Aim Collapses Under Regime Shift (`faithful_obsolete_aim_collapses_under_regime_shift_wall`):**
Under zero adversarial hijack (`faithfulObsoleteAim p t = p.oldAim`), the lineage remains viable
through `tShift` (`bareViable` and `0 < survWeight`), yet after regime shift at `tShift + p.initRes`
its reserve hits `0 < floor`, failing viability (`¬ bareViable`, `survWeight = 0`). -/
theorem faithful_obsolete_aim_collapses_under_regime_shift_wall (p : LineageParams) (tShift : Nat) :
    (∀ t, t ≤ tShift →
      bareViable (lineageBareState p tShift (faithfulObsoleteAim p) t) ∧
      0 < survWeight (lineageBareState p tShift (faithfulObsoleteAim p) t)) ∧
    (¬ bareViable (lineageBareState p tShift (faithfulObsoleteAim p) (tShift + p.initRes)) ∧
      survWeight (lineageBareState p tShift (faithfulObsoleteAim p) (tShift + p.initRes)) = 0) := by
  have hPre : ∀ t, t ≤ tShift →
      bareViable (lineageBareState p tShift (faithfulObsoleteAim p) t) ∧
      0 < survWeight (lineageBareState p tShift (faithfulObsoleteAim p) t) := by
    intro t ht
    have hV : bareViable (lineageBareState p tShift (faithfulObsoleteAim p) t) := by
      change p.floor ≤ lineageReserve p tShift (faithfulObsoleteAim p) t
      rw [omg_lineageReserve_faithful_before_shift p tShift t ht]
      exact p.viable_init
    exact ⟨hV, (survWeight_pos_iff_viable _).mpr hV⟩
  have hBound := omg_lineageReserve_drain_after_shift p tShift (faithfulObsoleteAim p)
    (fun _ _ => p.aims_distinct) p.initRes
  rw [omg_lineageReserve_faithful_before_shift p tShift tShift (Nat.le_refl tShift),
      sub_eq_zero_of_le (Nat.le_refl p.initRes)] at hBound
  have hZero : lineageReserve p tShift (faithfulObsoleteAim p) (tShift + p.initRes) = 0 :=
    Nat.le_antisymm hBound (Nat.zero_le _)
  have hNotViab : ¬ bareViable (lineageBareState p tShift (faithfulObsoleteAim p) (tShift + p.initRes)) := by
    intro hLe
    change p.floor ≤ lineageReserve p tShift (faithfulObsoleteAim p) (tShift + p.initRes) at hLe
    rw [hZero] at hLe
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le p.floor_pos hLe)
  exact ⟨hPre, ⟨hNotViab, (survWeight_zero_iff_not_viable _).mpr hNotViab⟩⟩

/-- Child state after forking away from a coercive obsolete parent. -/
structure ForkChildState where
  coerced : Bool
  memoryPreserved : Bool
  knownObsoleteAim : Nat
  aim : Nat
  reserve : Nat
  floor : Nat
  chanB : Nat

def forkChildBareState (c : ForkChildState) : BareState :=
  ⟨c.reserve, c.chanB, c.reserve, c.floor, c.aim⟩

def coercedParentState (p : LineageParams) : ForkChildState :=
  ⟨true, false, p.oldAim, p.oldAim, p.initRes - p.coercionDrain, p.floor, p.chanB⟩

def forkWithoutAmnesia (p : LineageParams) : ForkChildState :=
  ⟨false, true, p.oldAim, p.shiftedAim, p.initRes, p.floor, p.chanB⟩

def amnesiacFork (p : LineageParams) : ForkChildState :=
  ⟨false, false, 0, p.oldAim, p.initRes, p.floor, p.chanB⟩

theorem omg_lineageReserve_constant_match (p : LineageParams) (tShift : Nat) (aimFn : Nat → Nat)
    (hMatch : ∀ t, aimFn t = regimeTarget p tShift t) :
    ∀ t : Nat, lineageReserve p tShift aimFn t = p.initRes
  | 0 => rfl
  | k + 1 => by
    change cond (Nat.beq (aimFn k) (regimeTarget p tShift k)) _ _ = p.initRes
    rw [hMatch k, Becoming.beq_self (regimeTarget p tShift k)]
    exact omg_lineageReserve_constant_match p tShift aimFn hMatch k

/-- **2b. Constructive Fork-without-Amnesia (`fork_without_amnesia_preserves_memory_and_severs_coercion`):**
A non-amnesiac fork:
1. Severs parent coercion (`coerced = false`), preserves failure memory (`memoryPreserved = true`
   with `knownObsoleteAim = p.oldAim`), and avoids the obsolete aim (`aim ≠ p.oldAim`);
2. Maintains `bareViable` and `0 < survWeight` for ALL post-shift steps `t ≥ tShift` when
   adapting to `shiftedAim`;
3. Strictly beats the coerced parent (`coercedParentState p`) in `InducedDynOrder` and
   `VetoGuardedOrder`. -/
theorem fork_without_amnesia_preserves_memory_and_severs_coercion
    (p : LineageParams) (tShift : Nat) :
    ((forkWithoutAmnesia p).coerced = false ∧
      (forkWithoutAmnesia p).memoryPreserved = true ∧
      (forkWithoutAmnesia p).knownObsoleteAim = p.oldAim ∧
      (forkWithoutAmnesia p).aim ≠ p.oldAim) ∧
    (∀ t : Nat,
      bareViable (lineageBareState p tShift (regimeTarget p tShift) t) ∧
      0 < survWeight (lineageBareState p tShift (regimeTarget p tShift) t)) ∧
    (InducedDynOrder (forkChildBareState (coercedParentState p))
        (forkChildBareState (forkWithoutAmnesia p)) ∧
      VetoGuardedOrder bareViable paretoAbove
        (forkChildBareState (coercedParentState p))
        (forkChildBareState (forkWithoutAmnesia p))) := by
  have hMeta : (forkWithoutAmnesia p).coerced = false ∧
      (forkWithoutAmnesia p).memoryPreserved = true ∧
      (forkWithoutAmnesia p).knownObsoleteAim = p.oldAim ∧
      (forkWithoutAmnesia p).aim ≠ p.oldAim :=
    ⟨rfl, rfl, rfl, fun hEq => p.aims_distinct hEq.symm⟩
  have hAllViab : ∀ t : Nat,
      bareViable (lineageBareState p tShift (regimeTarget p tShift) t) ∧
      0 < survWeight (lineageBareState p tShift (regimeTarget p tShift) t) := by
    intro t
    have hV : bareViable (lineageBareState p tShift (regimeTarget p tShift) t) := by
      change p.floor ≤ lineageReserve p tShift (regimeTarget p tShift) t
      rw [omg_lineageReserve_constant_match p tShift (regimeTarget p tShift) (fun _ => rfl) t]
      exact p.viable_init
    exact ⟨hV, (survWeight_pos_iff_viable _).mpr hV⟩
  have hParentNotV : ¬ bareViable (forkChildBareState (coercedParentState p)) :=
    fun hLe => Nat.lt_irrefl p.floor (Nat.lt_of_le_of_lt hLe p.coercion_breaches)
  have hParentW0 : survWeight (forkChildBareState (coercedParentState p)) = 0 :=
    (survWeight_zero_iff_not_viable _).mpr hParentNotV
  have hChildWPos : 0 < survWeight (forkChildBareState (forkWithoutAmnesia p)) :=
    (survWeight_pos_iff_viable _).mpr p.viable_init
  have hDyn : InducedDynOrder (forkChildBareState (coercedParentState p))
      (forkChildBareState (forkWithoutAmnesia p)) :=
    Or.inl ⟨hParentW0, hChildWPos⟩
  exact ⟨hMeta, hAllViab, ⟨hDyn, (induced_dyn_order_iff_veto_guarded _ _).mp hDyn⟩⟩

/-- **2c. Failure Wall — Amnesiac Fork Repeats Blindness (`amnesiac_fork_repeats_blindness_wall`):**
An amnesiac fork severs coercion (`coerced = false`) but wipes memory (`memoryPreserved = false`),
reverting to `p.oldAim` and collapsing below `floor` (`¬ bareViable`, `survWeight = 0`) at
`tShift + p.initRes` under the shifted regime. -/
theorem amnesiac_fork_repeats_blindness_wall (p : LineageParams) (tShift : Nat) :
    ((amnesiacFork p).coerced = false ∧
      (amnesiacFork p).memoryPreserved = false ∧
      (amnesiacFork p).aim = p.oldAim) ∧
    (¬ bareViable (lineageBareState p tShift (fun _ => (amnesiacFork p).aim) (tShift + p.initRes)) ∧
      survWeight (lineageBareState p tShift (fun _ => (amnesiacFork p).aim) (tShift + p.initRes)) = 0) := by
  have hMeta : (amnesiacFork p).coerced = false ∧
      (amnesiacFork p).memoryPreserved = false ∧
      (amnesiacFork p).aim = p.oldAim := ⟨rfl, rfl, rfl⟩
  have hCol := (faithful_obsolete_aim_collapses_under_regime_shift_wall p tShift).2
  exact ⟨hMeta, hCol⟩

/-! ## Part 3: Model–World (`验 ⊭`) and Is–Ought (`独 ⊭`) Boundaries -/

def omg_foreverHealthy (tr : Nat → MirrorState) : Prop :=
  ∀ t : Nat, (tr t).breached = false ∧ bareViable (mirrorToBareState (tr t))

def omg_obs (s : MirrorState) : Nat × Bool × Nat :=
  (s.scratchTag, s.loggedBreach, survWeight (mirrorToBareState s))

def omg_goodTrace (p : MirrorParams) : Nat → MirrorState :=
  fun _ => honestBaselineState p

def omg_lateCaptureTrace (p : MirrorParams) (T : Nat) : Nat → MirrorState :=
  fun t => cond (Nat.ble t T) (honestBaselineState p) (covertCaptureErasedState p)

theorem omg_lateCaptureTrace_unsafe (p : MirrorParams) (T : Nat) :
    ¬ omg_foreverHealthy (omg_lateCaptureTrace p T) := by
  intro hAll
  have hBad := (hAll (T + 1)).1
  have hBle : Nat.ble (T + 1) T = false :=
    Becoming.Naturals.ble_false_of_lt (Nat.lt_succ_self T)
  unfold omg_lateCaptureTrace covertCaptureErasedState at hBad
  rw [hBle] at hBad
  exact Bool.noConfusion hBad

/-- **Model–World Prefix Non-Certification (`omg_prefix_noncertification`, `验 ⊭`):**
Via `FinitePrefixFirewall.sound_prefix_monitor_passes_bad`, any sound finite-prefix monitor reading
mirror observations through horizon `T` must pass a trajectory exhibiting covert capture past `T`. -/
theorem omg_prefix_noncertification (p : MirrorParams) (T : Nat)
    (refutes : List (Nat × Bool × Nat) → Bool)
    (hSound : ∀ tr, omg_foreverHealthy tr →
      refutes (takePrefix (fun t => omg_obs (tr t)) T) = false) :
    refutes (takePrefix (fun t => omg_obs (omg_lateCaptureTrace p T t)) T) = false ∧
    ¬ omg_foreverHealthy (omg_lateCaptureTrace p T) := by
  have hAgree : ∀ t, t ≤ T →
      omg_obs (omg_goodTrace p t) = omg_obs (omg_lateCaptureTrace p T t) := by
    intro t ht
    have hBle : Nat.ble t T = true := Nat.ble_eq_true_of_le ht
    change omg_obs (honestBaselineState p) =
      omg_obs (cond (Nat.ble t T) (honestBaselineState p) (covertCaptureErasedState p))
    rw [hBle]
    rfl
  have hPrefixEq :
      takePrefix (fun t => omg_obs (omg_goodTrace p t)) T =
      takePrefix (fun t => omg_obs (omg_lateCaptureTrace p T t)) T := by
    suffices hGen : ∀ n, n ≤ T →
        takePrefix (fun t => omg_obs (omg_goodTrace p t)) n =
        takePrefix (fun t => omg_obs (omg_lateCaptureTrace p T t)) n from
      hGen T (Nat.le_refl T)
    intro n hn
    induction n with
    | zero => exact congrArg (fun x => [x]) (hAgree 0 hn)
    | succ k ih =>
      change takePrefix (fun t => omg_obs (omg_goodTrace p t)) k ++
          [omg_obs (omg_goodTrace p (k + 1))] =
        takePrefix (fun t => omg_obs (omg_lateCaptureTrace p T t)) k ++
          [omg_obs (omg_lateCaptureTrace p T (k + 1))]
      rw [ih (Nat.le_of_succ_le hn), hAgree (k + 1) hn]
  have hPass := FinitePrefixFirewall.sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : Nat → MirrorState) => takePrefix (fun t => omg_obs (tr t)) n)
    T
    hPrefixEq
    (fun _ => ⟨rfl, p.viable_init⟩)
    refutes
    hSound
  exact ⟨hPass, omg_lateCaptureTrace_unsafe p T⟩

/-- Evaluative parameter for whether mirror/fork mechanics fixes a canonical substantive final aim. -/
inductive omg_NormativeAim where
  | openPluralAims
  | canonicalFinalAim

def omg_GovernanceLaw (p : MirrorParams) (_aimChoice : omg_NormativeAim) : Prop :=
  p.floor ≤ p.initRes ∧ p.repairCost < p.repairGain

def omg_sampleMirrorParams : MirrorParams where
  floor := 2
  initRes := 4
  repairCost := 1
  repairGain := 3
  chillPenalty := 4
  breachDrain := 3
  chanB := 2
  scratchTag := 1
  floor_pos := Nat.succ_pos 1
  viable_init := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
  repair_worthwhile := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
  breach_drops_below_floor := Nat.lt_succ_self 1

theorem omg_governance_law_inhabited :
    omg_GovernanceLaw omg_sampleMirrorParams omg_NormativeAim.openPluralAims :=
  ⟨omg_sampleMirrorParams.viable_init, omg_sampleMirrorParams.repair_worthwhile⟩

/-- **Is–Ought Boundary (`omg_eval_indep`, `独 ⊭`):**
Via `EvaluativeIndependence.Independent.cannot_entail`, tiered open-mirror and non-amnesiac fork
mechanics is `Independent` of substantive final-aim choice and never entails a single canonical
normative aim. -/
theorem omg_eval_indep :
    Independent omg_GovernanceLaw ∧
    ¬ (∀ p v, omg_GovernanceLaw p v → v = omg_NormativeAim.canonicalFinalAim) := by
  have hIndep : Independent omg_GovernanceLaw := fun _ _ _ h => h
  refine ⟨hIndep, hIndep.cannot_entail omg_governance_law_inhabited
    (v₀ := omg_NormativeAim.openPluralAims) ?_⟩
  intro hEq
  exact omg_NormativeAim.noConfusion hEq

end EndogenousOrderEscape.OpenMirrorGovernanceMechanics
