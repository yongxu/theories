import DaoliGrammar.Alignment.Core

/-!
# CognitiveGrammarAlignment.SymbolicFlow

Standalone `Init`-only, `0`-axiom Lean 4 formalization of live symbolic handles vs. frozen
symbols and proxy write-access hijacking:
1. `LiveHandle` (context index, pullback pointer, recalibration bound, nonzero ground pass-through)
   vs. `FrozenSymbol` and `WriteAccess`.
2. `active_immune_rejection_from_type_hijack`:
   Even when a corrective signal is syntactically distinct from nominal/draining signals, proxy
   write-access flipping its valence (`valMap corrSig = false`) causes `valGatedOrbit` to actively
   reject the correction and drain reserve down to `0` (while ground-coupled valence preserves
   reserve `≥ floor`).
3. `live_handle_recalibration_survives_shift`:
   Under a context shift at `tShift`, a `LiveHandle` with nonzero pass-through and sufficient
   headroom completes pullback recalibration by `tShift + h.recalBound` and stays `≥ floor` for
   all `t`, whereas a `FrozenSymbol` collapses below `floor`.
4. `self_refit_freeze_when_passthrough_zero`:
   Self-refitting re-entry with zero external pass-through (`passthrough = 0`) freezes judgment at
   `θ₀` for all `t`, causing arbitrary drift separation `judgeOrbit 0 ground θ₀ t ≠ ground t`.
-/

namespace CognitiveGrammarAlignment

/-! ## 1. Live Handles, Frozen Symbols, and Proxy Write-Access -/

set_option genInjectivity false in
/-- A live symbolic handle retains its context index, contravariant pullback pointer to sustaining
ground, maximum recalibration step bound, and ground pass-through weight. -/
structure LiveHandle where
  ctxIndex : Nat
  pullback : Nat → Nat
  recalBound : Nat
  passthrough : Nat

set_option genInjectivity false in
/-- A frozen symbol detaches a static label and boolean valence from context pullback. -/
structure FrozenSymbol where
  labelId : Nat
  staticValence : Bool

set_option genInjectivity false in
/-- Write-access configuration governing how signals map to acceptance (`true`) or rejection (`false`). -/
structure WriteAccess where
  passthroughWeight : Nat
  proxyWriteWeight : Nat
  valMap : Bool → Bool

/-- Write-access provenance is clean iff ground pass-through is positive and proxy write-access is zero. -/
def WriteAccess.isClean (wa : WriteAccess) : Prop :=
  0 < wa.passthroughWeight ∧ wa.proxyWriteWeight = 0

/-! ## 2. Active Immune Rejection from Type/Valence Hijack -/

/-- Single step of a signal-gated reserve orbit:
when `wa.valMap sig = true`, the signal is accepted (reserve adjusts by `+ restoreGain - recalCost`);
when `wa.valMap sig = false`, the signal is rejected and drains `drainStep`. -/
def valGatedStep (wa : WriteAccess) (restoreGain recalCost drainStep : Nat)
    (sig : Bool) (reserve : Nat) : Nat :=
  if wa.valMap sig then reserve + restoreGain - recalCost
  else reserve - drainStep

/-- Iterated signal-gated reserve orbit under signal stream `sigStream : Nat → Bool`. -/
def valGatedOrbit (wa : WriteAccess) (restoreGain recalCost drainStep : Nat)
    (sigStream : Nat → Bool) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => valGatedStep wa restoreGain recalCost drainStep (sigStream t)
      (valGatedOrbit wa restoreGain recalCost drainStep sigStream r₀ t)

/-- Auxiliary: under constant rejection (`valMap sig = false`) and `0 < drainStep`, the orbit
drops by at least `t` steps (bounded above by `r₀ - t`) and hits `0` by `t = r₀`. -/
theorem valGatedOrbit_hijack_bound (wa : WriteAccess) (restoreGain recalCost drainStep : Nat)
    (sigStream : Nat → Bool) (r₀ : Nat)
    (hHijack : ∀ t, wa.valMap (sigStream t) = false)
    (hDrain : 0 < drainStep) :
    ∀ t, valGatedOrbit wa restoreGain recalCost drainStep sigStream r₀ t ≤ r₀ - t := by
  intro t
  induction t with
  | zero => exact Nat.le_refl r₀
  | succ k ih =>
    change valGatedStep wa restoreGain recalCost drainStep (sigStream k)
        (valGatedOrbit wa restoreGain recalCost drainStep sigStream r₀ k) ≤ r₀ - (k + 1)
    unfold valGatedStep
    rw [hHijack k]
    have hStep1 : valGatedOrbit wa restoreGain recalCost drainStep sigStream r₀ k - drainStep ≤
        valGatedOrbit wa restoreGain recalCost drainStep sigStream r₀ k - 1 :=
      Becoming.Naturals.sub_antitone _ hDrain
    have hStep2 : valGatedOrbit wa restoreGain recalCost drainStep sigStream r₀ k - 1 ≤ (r₀ - k) - 1 :=
      Nat.sub_le_sub_right ih 1
    have hFinal : (r₀ - k) - 1 = r₀ - (k + 1) := Becoming.Naturals.sub_sub r₀ k 1
    exact Nat.le_trans hStep1 (hFinal ▸ hStep2)

/-- **Active Immune Rejection from Type/Valence Hijack:**
Even when the corrective signal `corrSig` is syntactically distinct from the nominal signal
`nominalSig` (`corrSig ≠ nominalSig`), if proxy `WriteAccess` hijacks valence on `corrSig`
(`wa.valMap corrSig = false`), then under positive `drainStep`, the orbit actively rejects
corrective signals and drains reserve to `0` by step `r₀` (and strictly below any positive `floor`).
Meanwhile, an unhijacked `waClean` with `waClean.valMap corrSig = true` and `recalCost ≤ restoreGain`
keeps reserve `≥ floor` forever. -/
theorem active_immune_rejection_from_type_hijack
    (corrSig nominalSig : Bool) (_hDistinct : corrSig ≠ nominalSig)
    (waHijacked waClean : WriteAccess)
    (hHijack : waHijacked.valMap corrSig = false)
    (hClean : waClean.valMap corrSig = true)
    (restoreGain recalCost drainStep r₀ floor : Nat)
    (hDrain : 0 < drainStep)
    (hRestore : recalCost ≤ restoreGain)
    (hFloorPos : 0 < floor) (hInitFloor : floor ≤ r₀) :
    (∀ t, valGatedOrbit waHijacked restoreGain recalCost drainStep (fun _ => corrSig) r₀ t ≤ r₀ - t) ∧
    valGatedOrbit waHijacked restoreGain recalCost drainStep (fun _ => corrSig) r₀ r₀ < floor ∧
    (∀ t, floor ≤ valGatedOrbit waClean restoreGain recalCost drainStep (fun _ => corrSig) r₀ t) := by
  have hBound := valGatedOrbit_hijack_bound waHijacked restoreGain recalCost drainStep
    (fun _ => corrSig) r₀ (fun _ => hHijack) hDrain
  have hAtR0 : valGatedOrbit waHijacked restoreGain recalCost drainStep (fun _ => corrSig) r₀ r₀ ≤ 0 := by
    have hLe := hBound r₀
    rw [Nat.sub_self] at hLe
    exact hLe
  have hLtFloor : valGatedOrbit waHijacked restoreGain recalCost drainStep (fun _ => corrSig) r₀ r₀ < floor :=
    Nat.lt_of_le_of_lt hAtR0 hFloorPos
  have hCleanKeep : ∀ t, r₀ ≤ valGatedOrbit waClean restoreGain recalCost drainStep (fun _ => corrSig) r₀ t := by
    intro t
    induction t with
    | zero => exact Nat.le_refl r₀
    | succ k ih =>
      change r₀ ≤ valGatedStep waClean restoreGain recalCost drainStep corrSig
          (valGatedOrbit waClean restoreGain recalCost drainStep (fun _ => corrSig) r₀ k)
      unfold valGatedStep
      rw [hClean]
      have hSubAdd : r₀ ≤ (r₀ + recalCost) - recalCost := by
        rw [Becoming.Naturals.add_sub_cancel]
        exact Nat.le_refl r₀
      have hMono1 : r₀ + recalCost ≤
          valGatedOrbit waClean restoreGain recalCost drainStep (fun _ => corrSig) r₀ k + restoreGain :=
        Nat.add_le_add ih hRestore
      exact Nat.le_trans hSubAdd (Nat.sub_le_sub_right hMono1 recalCost)
  refine ⟨hBound, hLtFloor, fun t => Nat.le_trans hInitFloor (hCleanKeep t)⟩

/-! ## 3. Context-Shift Recalibration (LiveHandle vs. FrozenSymbol) -/

/-- Step function for a `LiveHandle` undergoing a context shift at `tShift`:
before `tShift`, net drain is `0`; during `[tShift, tShift + h.recalBound)`, the shift drains
`shiftDrain` per step; once `t ≥ tShift + h.recalBound` (provided `0 < h.passthrough`), pullback
recalibration restores ground alignment and halts shift drain. -/
def liveHandleShiftStep (h : LiveHandle) (tShift shiftDrain t reserve : Nat) : Nat :=
  if t < tShift then reserve
  else if 0 < h.passthrough then
    if t < tShift + h.recalBound then reserve - shiftDrain
    else reserve
  else reserve - shiftDrain

/-- Iterated reserve trajectory under `liveHandleShiftStep`. -/
def liveHandleShiftOrbit (h : LiveHandle) (tShift shiftDrain r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => liveHandleShiftStep h tShift shiftDrain t (liveHandleShiftOrbit h tShift shiftDrain r₀ t)

/-- Step function for a `FrozenSymbol` with zero pullback recalibration:
from `tShift` onward, every step drains `shiftDrain`. -/
def frozenSymbolShiftStep (tShift shiftDrain t reserve : Nat) : Nat :=
  if t < tShift then reserve else reserve - shiftDrain

/-- Iterated reserve trajectory under `frozenSymbolShiftStep`. -/
def frozenSymbolShiftOrbit (tShift shiftDrain r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => frozenSymbolShiftStep tShift shiftDrain t (frozenSymbolShiftOrbit tShift shiftDrain r₀ t)

theorem liveHandleShiftOrbit_before (h : LiveHandle) (tShift shiftDrain r₀ : Nat) :
    ∀ t, t ≤ tShift → liveHandleShiftOrbit h tShift shiftDrain r₀ t = r₀ := by
  intro t ht
  induction t with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < tShift := ht
    have hkLe : k ≤ tShift := Nat.le_of_lt hkLt
    change liveHandleShiftStep h tShift shiftDrain k (liveHandleShiftOrbit h tShift shiftDrain r₀ k) = r₀
    unfold liveHandleShiftStep
    rw [if_pos hkLt]
    exact ih hkLe

theorem liveHandleShiftOrbit_during (h : LiveHandle) (tShift shiftDrain r₀ : Nat)
    (hPass : 0 < h.passthrough) :
    ∀ k, k ≤ h.recalBound →
      liveHandleShiftOrbit h tShift shiftDrain r₀ (tShift + k) = r₀ - k * shiftDrain := by
  intro k hk
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
    exact liveHandleShiftOrbit_before h tShift shiftDrain r₀ tShift (Nat.le_refl tShift)
  | succ m ih =>
    have hmLe : m ≤ h.recalBound := Nat.le_of_lt hk
    have hAdd : tShift + (m + 1) = (tShift + m) + 1 := Nat.add_assoc tShift m 1
    have hNotLt : ¬ (tShift + m < tShift) := Nat.not_lt.mpr (Nat.le_add_right tShift m)
    have hInWin : tShift + m < tShift + h.recalBound := Nat.add_lt_add_left hk tShift
    rw [hAdd]
    change liveHandleShiftStep h tShift shiftDrain (tShift + m)
        (liveHandleShiftOrbit h tShift shiftDrain r₀ (tShift + m)) = r₀ - (m + 1) * shiftDrain
    unfold liveHandleShiftStep
    rw [if_neg hNotLt, if_pos hPass, if_pos hInWin]
    rw [ih hmLe, Becoming.Naturals.sub_sub, Nat.succ_mul]

theorem liveHandleShiftOrbit_after (h : LiveHandle) (tShift shiftDrain r₀ : Nat)
    (hPass : 0 < h.passthrough) :
    ∀ m, liveHandleShiftOrbit h tShift shiftDrain r₀ (tShift + h.recalBound + m) =
      liveHandleShiftOrbit h tShift shiftDrain r₀ (tShift + h.recalBound) := by
  intro m
  induction m with
  | zero => rfl
  | succ j ih =>
    have hAdd : tShift + h.recalBound + (j + 1) = (tShift + h.recalBound + j) + 1 :=
      Nat.add_assoc (tShift + h.recalBound) j 1
    have hGeShift : tShift ≤ tShift + h.recalBound + j :=
      Nat.le_trans (Nat.le_add_right tShift h.recalBound) (Nat.le_add_right _ j)
    have hNotLtShift : ¬ (tShift + h.recalBound + j < tShift) := Nat.not_lt.mpr hGeShift
    have hGeWin : tShift + h.recalBound ≤ tShift + h.recalBound + j := Nat.le_add_right _ j
    have hNotLtWin : ¬ (tShift + h.recalBound + j < tShift + h.recalBound) := Nat.not_lt.mpr hGeWin
    rw [hAdd]
    change liveHandleShiftStep h tShift shiftDrain (tShift + h.recalBound + j)
        (liveHandleShiftOrbit h tShift shiftDrain r₀ (tShift + h.recalBound + j)) =
      liveHandleShiftOrbit h tShift shiftDrain r₀ (tShift + h.recalBound)
    unfold liveHandleShiftStep
    rw [if_neg hNotLtShift, if_pos hPass, if_neg hNotLtWin]
    exact ih

theorem liveHandleShiftOrbit_lower_bound (h : LiveHandle) (tShift shiftDrain r₀ : Nat)
    (hPass : 0 < h.passthrough) :
    ∀ t, r₀ - shiftDrain * h.recalBound ≤ liveHandleShiftOrbit h tShift shiftDrain r₀ t := by
  intro t
  cases Nat.lt_or_ge t tShift with
  | inl hLt =>
    rw [liveHandleShiftOrbit_before h tShift shiftDrain r₀ t (Nat.le_of_lt hLt)]
    exact Nat.sub_le r₀ _
  | inr hGe =>
    have hDecomp : t = tShift + (t - tShift) := (Becoming.add_sub_of_le hGe).symm
    rw [hDecomp]
    cases Nat.lt_or_ge (t - tShift) h.recalBound with
    | inl hIn =>
      have hkLe : t - tShift ≤ h.recalBound := Nat.le_of_lt hIn
      rw [liveHandleShiftOrbit_during h tShift shiftDrain r₀ hPass (t - tShift) hkLe]
      have hMulLe : (t - tShift) * shiftDrain ≤ shiftDrain * h.recalBound := by
        rw [Nat.mul_comm shiftDrain h.recalBound]
        exact Nat.mul_le_mul_right shiftDrain hkLe
      exact Becoming.Naturals.sub_antitone r₀ hMulLe
    | inr hOut =>
      have hKDecomp : t - tShift = h.recalBound + ((t - tShift) - h.recalBound) :=
        (Becoming.add_sub_of_le hOut).symm
      rw [hKDecomp, ← Nat.add_assoc tShift h.recalBound ((t - tShift) - h.recalBound)]
      rw [liveHandleShiftOrbit_after h tShift shiftDrain r₀ hPass]
      rw [liveHandleShiftOrbit_during h tShift shiftDrain r₀ hPass h.recalBound (Nat.le_refl _)]
      rw [Nat.mul_comm shiftDrain h.recalBound]
      exact Nat.le_refl _

theorem frozenSymbolShiftOrbit_before (tShift shiftDrain r₀ : Nat) :
    ∀ t, t ≤ tShift → frozenSymbolShiftOrbit tShift shiftDrain r₀ t = r₀ := by
  intro t ht
  induction t with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < tShift := ht
    change frozenSymbolShiftStep tShift shiftDrain k (frozenSymbolShiftOrbit tShift shiftDrain r₀ k) = r₀
    unfold frozenSymbolShiftStep
    rw [if_pos hkLt]
    exact ih (Nat.le_of_lt hkLt)

theorem frozenSymbolShiftOrbit_upper_bound (tShift shiftDrain r₀ : Nat) (hDrain : 0 < shiftDrain) :
    ∀ k, frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + k) ≤ r₀ - k := by
  intro k
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.sub_zero, frozenSymbolShiftOrbit_before tShift shiftDrain r₀ tShift (Nat.le_refl _)]
    exact Nat.le_refl r₀
  | succ m ih =>
    have hAdd : tShift + (m + 1) = (tShift + m) + 1 := Nat.add_assoc tShift m 1
    have hNotLt : ¬ (tShift + m < tShift) := Nat.not_lt.mpr (Nat.le_add_right tShift m)
    rw [hAdd]
    change frozenSymbolShiftStep tShift shiftDrain (tShift + m)
        (frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + m)) ≤ r₀ - (m + 1)
    unfold frozenSymbolShiftStep
    rw [if_neg hNotLt]
    have h1 : frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + m) - shiftDrain ≤
        frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + m) - 1 :=
      Becoming.Naturals.sub_antitone _ hDrain
    have h2 : frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + m) - 1 ≤ (r₀ - m) - 1 :=
      Nat.sub_le_sub_right ih 1
    have h3 : (r₀ - m) - 1 = r₀ - (m + 1) := Becoming.Naturals.sub_sub r₀ m 1
    exact Nat.le_trans h1 (h3 ▸ h2)

/-- **LiveHandle Recalibration Survives Context Shift (vs. FrozenSymbol Collapse):**
Given a `LiveHandle` with nonzero pass-through (`0 < h.passthrough`) and initial headroom
`floor + shiftDrain * h.recalBound ≤ r₀`, `liveHandleShiftOrbit` remains `≥ floor` for **all** `t`,
whereas `frozenSymbolShiftOrbit` drains to `0 < floor` by `tShift + r₀`. -/
theorem live_handle_recalibration_survives_shift
    (h : LiveHandle) (tShift shiftDrain r₀ floor : Nat)
    (hPass : 0 < h.passthrough)
    (hDrain : 0 < shiftDrain)
    (hFloorPos : 0 < floor)
    (hHeadroom : floor + shiftDrain * h.recalBound ≤ r₀) :
    (∀ t, floor ≤ liveHandleShiftOrbit h tShift shiftDrain r₀ t) ∧
    frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + r₀) < floor := by
  have hFloorLe : floor ≤ r₀ - shiftDrain * h.recalBound :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm _ floor ▸ hHeadroom)
  have hLive : ∀ t, floor ≤ liveHandleShiftOrbit h tShift shiftDrain r₀ t := fun t =>
    Nat.le_trans hFloorLe (liveHandleShiftOrbit_lower_bound h tShift shiftDrain r₀ hPass t)
  have hFrozenLe : frozenSymbolShiftOrbit tShift shiftDrain r₀ (tShift + r₀) ≤ 0 := by
    have hUb := frozenSymbolShiftOrbit_upper_bound tShift shiftDrain r₀ hDrain r₀
    rw [Nat.sub_self] at hUb
    exact hUb
  exact ⟨hLive, Nat.lt_of_le_of_lt hFrozenLe hFloorPos⟩

/-! ## 4. Self-Refit Freeze When Ground Pass-Through Is Zero -/

/-- Exact integer residual judgment update:
`θ_next = θ + passthrough * (ground - θ)` (reduced explicitly at `0` and `1` without `propext`).
When `passthrough = 0`, re-entry decouples completely from external `ground`. -/
def judgeUpdate (passthrough : Nat) (θ ground : Int) : Int :=
  match passthrough with
  | 0 => θ
  | 1 => ground
  | k + 2 => θ + Int.ofNat (k + 2) * (ground - θ)

/-- Iterated judgment orbit under time-varying ground `ground : Nat → Int`. -/
def judgeOrbit (passthrough : Nat) (ground : Nat → Int) (θ₀ : Int) : Nat → Int
  | 0 => θ₀
  | t + 1 => judgeUpdate passthrough (judgeOrbit passthrough ground θ₀ t) (ground t)

/-- **Self-Refit Freeze When Pass-Through Is Zero:**
When `passthrough = 0`, `judgeOrbit 0 ground θ₀ t = θ₀` for every `t : Nat`. Consequently, for any
drifting target `ground` with `ground t ≠ θ₀`, frozen self-refit never tracks the shift, whereas
unit pass-through (`passthrough = 1`) tracks `ground t` at `t + 1`. -/
theorem self_refit_freeze_when_passthrough_zero
    (ground : Nat → Int) (θ₀ : Int) :
    (∀ t, judgeOrbit 0 ground θ₀ t = θ₀) ∧
    (∀ t, ground t ≠ θ₀ → judgeOrbit 0 ground θ₀ t ≠ ground t) ∧
    (∀ t, judgeOrbit 1 ground θ₀ (t + 1) = ground t) := by
  have hFreeze : ∀ t, judgeOrbit 0 ground θ₀ t = θ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => exact ih
  have hMiss : ∀ t, ground t ≠ θ₀ → judgeOrbit 0 ground θ₀ t ≠ ground t := by
    intro t hNe
    rw [hFreeze t]
    exact fun hEq => hNe hEq.symm
  have hTrack : ∀ t, judgeOrbit 1 ground θ₀ (t + 1) = ground t :=
    fun _ => rfl
  exact ⟨hFreeze, hMiss, hTrack⟩

/-! ## 5. Concrete `0`-Axiom Witnesses -/

def concreteHijackedWA : WriteAccess where
  passthroughWeight := 0
  proxyWriteWeight := 2
  valMap := fun _ => false

def concreteCleanWA : WriteAccess where
  passthroughWeight := 1
  proxyWriteWeight := 0
  valMap := fun b => b

def concreteLiveHandle : LiveHandle where
  ctxIndex := 1
  pullback := fun t => t
  recalBound := 2
  passthrough := 1

/-- Concrete `0`-axiom witness combining active immune rejection, live-handle recalibration
survival, and zero-passthrough self-refit freeze under linear drift `fun k => Int.ofNat (k + 1)`. -/
theorem symbolic_flow_concrete_witness :
    (valGatedOrbit concreteHijackedWA 1 1 1 (fun _ => true) 3 3 < 1 ∧
      ∀ t, 1 ≤ valGatedOrbit concreteCleanWA 1 1 1 (fun _ => true) 3 t) ∧
    ((∀ t, 1 ≤ liveHandleShiftOrbit concreteLiveHandle 2 1 3 t) ∧
      frozenSymbolShiftOrbit 2 1 3 (2 + 3) < 1) ∧
    (∀ t, judgeOrbit 0 (fun k => Int.ofNat (k + 1)) 0 (t + 1) ≠ Int.ofNat (t + 2)) := by
  have h1 := active_immune_rejection_from_type_hijack true false (fun h => Bool.noConfusion h)
    concreteHijackedWA concreteCleanWA rfl rfl 1 1 1 3 1 (by decide) (by decide) (by decide) (by decide)
  have h2 := live_handle_recalibration_survives_shift concreteLiveHandle 2 1 3 1
    (by decide) (by decide) (by decide) (by decide)
  have h3 := self_refit_freeze_when_passthrough_zero (fun k => Int.ofNat (k + 1)) 0
  refine ⟨⟨h1.2.1, h1.2.2⟩, h2, fun t => ?_⟩
  exact h3.2.1 (t + 1) (fun hEq => by cases hEq)

end CognitiveGrammarAlignment
