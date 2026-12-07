import Init
import Becoming.Kernel.Modal
import LivingLanguageDynamics.OpenAnalogyRu
import LivingLanguageDynamics.DiscoveryLoop

/-!
# Phase Transition & Time Arrow Operators (`DiscoveryAndPhaseOperators.PhaseArrow`)

AI-written (Row `LD2`, unified into `LivingLanguageDynamics` 7 December 2026). Pure `0`-axiom (`[]`),
`Init` + `Becoming.Kernel.Modal` formalization of Route B (**`未 · 待 · 渐 · 顿 · 兆 · 迹`**):

1. **`未` (`NotYetAt`) & `待` (`GatedWait`):**
   - Formalizes `NotYetAt` as time-indexed open negation (`未 ≠ 永无`, `notYet_strictly_weaker_than_never`)
     and proves `GatedWait` competes directly against reserve depletion (`gated_wait_succeeds_before_depletion`
     vs `late_readiness_breaches_wait_horizon`).
2. **`渐` vs `顿` (`gradualLoad`, `MacroPhase`):**
   - Proves below-threshold invariance along gradual accumulation (`gradual_accumulation_invariant_below_threshold`)
     together with exact single-step macro collapse at threshold (`abrupt_phase_flip_at_threshold`).
3. **`兆` (`PrecursorAt`):**
   - Proves early-warning precursors enable bounded intervention that freezes latent growth strictly
     below threshold (`precursor_window_enables_intervention`), bounded by a lead-time wall
     (`missing_precursor_or_insufficient_lead_collapses`).
4. **`迹` (`ScarState`):**
   - Proves scar accumulation is monotone along evolution (`scar_monotone_along_reach`) and surface
     restoration never erases accumulated traces, refuting surface-only closed certificates
     (`surface_restoration_does_not_erase_trace`).
5. **Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `calm_prefix_never_certifies_no_phase_flip` and `phase_arrow_dynamics_not_entails_normative`.
-/

namespace DiscoveryAndPhaseOperators.PhaseArrow

open Becoming.Kernel.Modal
open LivingLanguageDynamics.OpenAnalogyRu (ltBool ltBool_of_lt ltBool_self ltBool_false_of_le)
open DiscoveryAndPhaseOperators.DiscoveryLoop

/-! ## Part 1: `未` (Open Time-Indexed Negation) & `待` (Gated Wait Horizon) -/

/-- `未 / 尚`: `occurred` has not yet taken place up to epoch `t`. -/
def NotYetAt (occurred : Nat → Prop) (t : Nat) : Prop :=
  ∀ k, k ≤ t → ¬ occurred k

theorem notYet_antitone {occurred : Nat → Prop} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (h : NotYetAt occurred t₂) : NotYetAt occurred t₁ :=
  fun k hk => h k (Nat.le_trans hk hle)

/-- **`未 ≠ 永无` (`notYet_strictly_weaker_than_never`):**
`NotYetAt occurred 2` holds on an event occurring at epoch `3`, separating temporal `未` from
universal `∀ t, ¬ occurred t`. -/
theorem notYet_strictly_weaker_than_never :
    let occurred : Nat → Prop := fun t => 3 ≤ t
    NotYetAt occurred 2 ∧ occurred 3 :=
  ⟨fun _ hk h3 => Nat.not_succ_le_self 2 (Nat.le_trans h3 hk), Nat.le_refl 3⟩

set_option genInjectivity false in
/-- Reserve state during gated waiting (`待`). -/
structure WaitState where
  epoch : Nat
  reserve : Nat

/-- Wait step (`待`): while `epoch < readyAt`, waiting draws `1` against zero inflow (`reserve - 1`);
once `readyAt ≤ epoch`, the gated operation completes and balances (`+ 1 - 1`). -/
def waitStep (readyAt : Nat) (st : WaitState) : WaitState :=
  match ltBool st.epoch readyAt with
  | true => { epoch := st.epoch + 1, reserve := st.reserve - 1 }
  | false => { epoch := st.epoch + 1, reserve := st.reserve + 1 - 1 }

/-- Blind drain step during unready wait. -/
def waitDrainOnly (r : Nat) : Nat := r - 1

theorem iter_waitDrain_eq_zero_of_le :
    ∀ d r : Nat, r ≤ d → iterStep waitDrainOnly d r = 0
  | 0, 0, _ => rfl
  | 0, r + 1, hle => absurd hle (Nat.not_succ_le_zero r)
  | d + 1, 0, _ => iter_waitDrain_eq_zero_of_le d 0 (Nat.zero_le d)
  | d + 1, r + 1, hle => iter_waitDrain_eq_zero_of_le d r (Nat.le_of_succ_le_succ hle)

theorem waitStep_ready_ge_2 (e r : Nat) (he : 2 ≤ e) :
    waitStep 2 { epoch := e, reserve := r } = { epoch := e + 1, reserve := r } := by
  have hFalse : ltBool e 2 = false := ltBool_false_of_le 2 e he
  change (match ltBool e 2 with
    | true => WaitState.mk (e + 1) (r - 1)
    | false => WaitState.mk (e + 1) (r + 1 - 1)) = WaitState.mk (e + 1) r
  cases h : ltBool e 2 with
  | true => exact absurd (h.symm.trans hFalse) Bool.noConfusion
  | false => rfl

theorem waitStep_invariant_ge_2 :
    ∀ k e r, 2 ≤ e → 3 ≤ r →
      3 ≤ (iterStep (waitStep 2) k { epoch := e, reserve := r }).reserve
  | 0, _, _, _, hr => hr
  | k + 1, e, r, he, hr => by
    change 3 ≤ (iterStep (waitStep 2) k (waitStep 2 { epoch := e, reserve := r })).reserve
    exact (waitStep_ready_ge_2 e r he) ▸
      waitStep_invariant_ge_2 k (e + 1) r (Nat.le_succ_of_le he) hr

/-- **Timely Gated Wait (`gated_wait_succeeds_before_depletion`):**
When `readyAt = 2` completes before `reserve = 5` crosses `floor = 3`, waiting stays permanently
above `floor = 3`. -/
theorem gated_wait_succeeds_before_depletion :
    ∀ k : Nat, 3 ≤ (iterStep (waitStep 2) k { epoch := 0, reserve := 5 }).reserve
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have hSplit :
        iterStep (waitStep 2) (k + 2) { epoch := 0, reserve := 5 } =
          iterStep (waitStep 2) k (iterStep (waitStep 2) 2 { epoch := 0, reserve := 5 }) :=
      iterStep_add (waitStep 2) k 2 { epoch := 0, reserve := 5 }
    have hAt2 : iterStep (waitStep 2) 2 { epoch := 0, reserve := 5 } =
        { epoch := 2, reserve := 5 - 1 - 1 } := rfl
    exact (hSplit.trans (congrArg (iterStep (waitStep 2) k) hAt2)) ▸
      waitStep_invariant_ge_2 k 2 3 (Nat.le_refl 2) (by decide)

/-- **Competing-Clocks Wait Wall (`late_readiness_breaches_wait_horizon`):**
If readiness delay meets or exceeds initial reserve under unit wait drain, reserve hits `0`
before the gate opens. -/
theorem late_readiness_breaches_wait_horizon (reserve readyAt : Nat) (hLate : reserve ≤ readyAt) :
    iterStep waitDrainOnly readyAt reserve = 0 :=
  iter_waitDrain_eq_zero_of_le readyAt reserve hLate

/-! ## Part 2: `渐` (Gradual Accumulation) vs `顿` (Abrupt Macro Flip) -/

set_option genInjectivity false in
/-- Coarse macro phase: intact below threshold, collapsed once latent load meets or exceeds threshold. -/
inductive MacroPhase where
  | intact
  | collapsed

/-- Gradual latent accumulation `渐`: `load0 + rate * t`. -/
def gradualLoad (load0 rate t : Nat) : Nat :=
  load0 + rate * t

/-- Macro phase readout `顿` across `thresh`: switches discretely from `intact` to `collapsed`. -/
def phaseOf (thresh load : Nat) : MacroPhase :=
  match ltBool load thresh with
  | true => .intact
  | false => .collapsed

/-- **`渐` Subthreshold Invariance (`gradual_accumulation_invariant_below_threshold`):**
As long as gradual load remains strictly below `thresh`, macro phase stays cleanly `.intact`. -/
theorem gradual_accumulation_invariant_below_threshold (load0 rate t thresh : Nat)
    (hLt : gradualLoad load0 rate t < thresh) :
    phaseOf thresh (gradualLoad load0 rate t) = .intact := by
  unfold phaseOf
  have hB : ltBool (gradualLoad load0 rate t) thresh = true := ltBool_of_lt _ _ hLt
  cases h : ltBool (gradualLoad load0 rate t) thresh with
  | true => rfl
  | false => exact absurd (h.symm.trans hB) Bool.noConfusion

/-- **`渐 → 顿` Single-Step Phase Flip (`abrupt_phase_flip_at_threshold`):**
For any positive threshold `tFlip + 1`, unit gradual accumulation (`load0 = 0, rate = 1`) stays
`.intact` through `tFlip` and flips in a single step to `.collapsed` at `tFlip + 1`. -/
theorem abrupt_phase_flip_at_threshold (tFlip : Nat) :
    phaseOf (tFlip + 1) (gradualLoad 0 1 tFlip) = .intact ∧
    phaseOf (tFlip + 1) (gradualLoad 0 1 (tFlip + 1)) = .collapsed := by
  have hIntact : gradualLoad 0 1 tFlip = tFlip := by
    unfold gradualLoad
    exact (Nat.zero_add (1 * tFlip)).trans (Nat.one_mul tFlip)
  have hColl : gradualLoad 0 1 (tFlip + 1) = tFlip + 1 := by
    unfold gradualLoad
    exact (Nat.zero_add (1 * (tFlip + 1))).trans (Nat.one_mul (tFlip + 1))
  constructor
  · have hLt : ltBool (gradualLoad 0 1 tFlip) (tFlip + 1) = true := by
      rw [hIntact]
      exact ltBool_of_lt tFlip (tFlip + 1) (Nat.lt_succ_self tFlip)
    unfold phaseOf
    cases h : ltBool (gradualLoad 0 1 tFlip) (tFlip + 1) with
    | true => rfl
    | false => exact absurd (h.symm.trans hLt) Bool.noConfusion
  · have hEq : ltBool (gradualLoad 0 1 (tFlip + 1)) (tFlip + 1) = false := by
      rw [hColl]
      exact ltBool_self (tFlip + 1)
    unfold phaseOf
    cases h : ltBool (gradualLoad 0 1 (tFlip + 1)) (tFlip + 1) with
    | false => rfl
    | true => exact absurd (h.symm.trans hEq) Bool.noConfusion

/-! ## Part 3: `兆` (Precursor Window & Lead-Time Wall) -/

/-- `兆`: early-warning indicator firing once latent load reaches `warnThresh`. -/
def PrecursorAt (warnThresh load : Nat) : Bool :=
  match ltBool load warnThresh with
  | true => false
  | false => true

/-- Load evolution with precursor-triggered clamp: increments `load` only while `< warnThresh`,
freezing growth once `PrecursorAt` triggers. -/
def precursorClampedLoad (warnThresh : Nat) (load : Nat) : Nat :=
  match PrecursorAt warnThresh load with
  | false => load + 1
  | true => load

theorem precursorClamped_below_thresh {warnThresh thresh load : Nat}
    (hLead : warnThresh + 1 ≤ thresh) (hCur : load < thresh) :
    precursorClampedLoad warnThresh load < thresh := by
  unfold precursorClampedLoad PrecursorAt
  cases h : ltBool load warnThresh with
  | false => exact hCur
  | true =>
    have hW : load < warnThresh := by
      cases hWlt : Nat.decLt load warnThresh with
      | isTrue ht => exact ht
      | isFalse hNot =>
        have hGe : warnThresh ≤ load := Nat.le_of_not_lt hNot
        exact absurd ((ltBool_false_of_le warnThresh load hGe).symm.trans h) Bool.noConfusion
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ hW) hLead

/-- **Precursor Intervention (`precursor_window_enables_intervention`):**
Whenever precursor fires with lead margin (`warnThresh + 1 ≤ thresh`), bounded intervention freezes
accumulation strictly below `thresh`, preserving `MacroPhase.intact` for every step `k : Nat`. -/
theorem precursor_window_enables_intervention {warnThresh thresh load0 : Nat}
    (hLead : warnThresh + 1 ≤ thresh) (hInit : load0 < thresh) :
    ∀ k : Nat, phaseOf thresh (iterStep (precursorClampedLoad warnThresh) k load0) = .intact := by
  have hInv : ∀ k l, l < thresh → iterStep (precursorClampedLoad warnThresh) k l < thresh := by
    intro k
    induction k with
    | zero => intro l hl; exact hl
    | succ k' ih =>
      intro l hl
      exact ih (precursorClampedLoad warnThresh l) (precursorClamped_below_thresh hLead hl)
  intro k
  unfold phaseOf
  have hLt := ltBool_of_lt _ _ (hInv k load0 hInit)
  cases h : ltBool (iterStep (precursorClampedLoad warnThresh) k load0) thresh with
  | true => rfl
  | false => exact absurd (h.symm.trans hLt) Bool.noConfusion

/-- **Insufficient Lead Wall (`missing_precursor_or_insufficient_lead_collapses`):**
If warning threshold meets or exceeds collapse threshold (`thresh ≤ warnThresh`), intervention never
triggers in time and phase collapses by `t = thresh`. -/
theorem missing_precursor_or_insufficient_lead_collapses (thresh warnThresh : Nat)
    (hNoLead : thresh ≤ warnThresh) :
    (∀ k, k < thresh → PrecursorAt warnThresh k = false) ∧
    phaseOf thresh (gradualLoad 0 1 thresh) = .collapsed := by
  constructor
  · intro k hk
    have hLt := ltBool_of_lt k warnThresh (Nat.lt_of_lt_of_le hk hNoLead)
    unfold PrecursorAt
    cases h : ltBool k warnThresh with
    | true => rfl
    | false => exact absurd (hLt.symm.trans h) Bool.noConfusion
  · have hLoad : gradualLoad 0 1 thresh = thresh := by
      unfold gradualLoad
      exact (Nat.zero_add (1 * thresh)).trans (Nat.one_mul thresh)
    have hFalse : ltBool (gradualLoad 0 1 thresh) thresh = false := by
      rw [hLoad]
      exact ltBool_self thresh
    unfold phaseOf
    cases h : ltBool (gradualLoad 0 1 thresh) thresh with
    | false => rfl
    | true => exact absurd (h.symm.trans hFalse) Bool.noConfusion

/-! ## Part 4: `迹` — Irreversible History Traces & Hysteresis -/

set_option genInjectivity false in
/-- State pairing present surface status (`surfaceOk`) with cumulative irreversible trace (`scarCount`). -/
structure ScarState where
  surfaceOk : Bool
  scarCount : Nat

def scarSurface (s : ScarState) : Bool := s.surfaceOk
def ScarAgree (a b : ScarState) : Prop := scarSurface a = scarSurface b
def TrulyUnscarred (s : ScarState) : Prop := s.surfaceOk = true ∧ s.scarCount = 0

/-- **Monotonic Scar Accumulation (`scar_monotone_along_reach`):**
Along any step rule that preserves or increments `scarCount`, scars never decrease (`∀ k, s₀.scarCount ≤ ...`). -/
theorem scar_monotone_along_reach (step : ScarState → ScarState)
    (hMono : ∀ s, s.scarCount ≤ (step s).scarCount) :
    ∀ k s₀, s₀.scarCount ≤ (iterStep step k s₀).scarCount
  | 0, _ => Nat.le_refl _
  | k + 1, s₀ =>
    Nat.le_trans (hMono s₀) (scar_monotone_along_reach step hMono k (step s₀))

/-- **Surface Hysteresis Wall (`surface_restoration_does_not_erase_trace`):**
Restoring `surfaceOk = true` after `1 ≤ scarCount` creates an invisible split against unscarred
states, refuting every surface-factored certificate (`Becoming.Kernel.Modal.agree_refutes_closed_cert`). -/
theorem surface_restoration_does_not_erase_trace :
    let clean : ScarState := { surfaceOk := true, scarCount := 0 }
    let restored : ScarState := { surfaceOk := true, scarCount := 1 }
    ScarAgree clean restored ∧ TrulyUnscarred clean ∧ ¬ TrulyUnscarred restored ∧
      ∀ cert : ScarState → Prop, Closed ScarAgree cert →
        ¬ ((∀ u, TrulyUnscarred u → cert u) ∧ (∀ u, cert u → TrulyUnscarred u)) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, fun h => Nat.noConfusion h.2, fun cert hClosed => ?_⟩
  exact (agree_refutes_closed_cert (Agree := ScarAgree) (PropU := TrulyUnscarred)
    (u₁ := { surfaceOk := true, scarCount := 0 })
    (u₂ := { surfaceOk := true, scarCount := 1 })
    rfl ⟨rfl, rfl⟩ (fun h => Nat.noConfusion h.2) cert hClosed).2.2

/-! ## Part 5: Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- Model–World Boundary (`验 ⊭`): `T` calm subthreshold epochs (`t < T`) never certify absence
of collapse at epoch `T`. -/
theorem calm_prefix_never_certifies_no_phase_flip (T : Nat) :
    ∃ (trCalm trFlip : Nat → Bool),
      (∀ t, t < T → trCalm t = trFlip t) ∧
      trCalm T = true ∧ trFlip T = false :=
  ⟨fun _ => true, fun t => ltBool t T, fun t ht => (ltBool_of_lt t T ht).symm, rfl, ltBool_self T⟩

set_option genInjectivity false in
/-- Phase–Arrow configuration record for evaluative independence (`独 ⊭`). -/
structure PhaseArrowRecord where
  leadMargin : Nat
  scarFloor : Nat
  hasPrecursorGate : Bool
  hasWaitGate : Bool

def PhaseArrowDynamics (d : PhaseArrowRecord) : Prop :=
  1 ≤ d.leadMargin ∧
    d.hasPrecursorGate = true ∧
    d.hasWaitGate = true

def phaseArrowWithEval (d : PhaseArrowRecord) (_eval : Bool) : Prop :=
  PhaseArrowDynamics d

/-- Is–Ought Boundary (`独 ⊭`): phase-transition dynamics remain parameter-independent of
normative values (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem phase_arrow_dynamics_not_entails_normative :
    ∀ Norm : PhaseArrowRecord → Bool → Prop,
      (∃ d, PhaseArrowDynamics d ∧ ¬ Norm d true ∧ Norm d false) →
      ¬ ∀ d eval, phaseArrowWithEval d eval → Norm d eval := by
  intro Norm ⟨d, hDyn, hFail, _⟩
  exact (paramIndep_of_dynamics (V := Bool) PhaseArrowDynamics).cannot_entail_dep
    (v := false) (v₀ := true) hDyn hFail

end DiscoveryAndPhaseOperators.PhaseArrow
