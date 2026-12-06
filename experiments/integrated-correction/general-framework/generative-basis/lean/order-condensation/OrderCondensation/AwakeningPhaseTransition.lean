import Becoming.Kernel.Modal
import Becoming.ClosedCapture
import Becoming.Viability
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Awakening Phase Transition: Sealed Introspection, `NoReturnAt`, & Three Channels (`OrderCondensation.AwakeningPhaseTransition`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Formalizes the phase transition of awakening from closed capture:

- `CapturedMindState`: `(reserve, proxy, lossAccrued, locked, selfIdentifiesWithProxy, residualDrive)`.
- `NoReturnAt floor T_nr s₀`: deadline `T_nr` at or after which cumulative drain under capture
  breaches the irreversible `floor`.
- `SealedIntrospection`: internal reflection gated by `AffectiveJudge`-style valence screening
  that reads only `proxy` and rejects loss/corrective signals (`Becoming.ClosedCapture`).
- **Channel A (`painShockStep`)**: pain-shock crisis unlocks `locked := false` once `lossAccrued`
  reaches `shockThreshold`, yet past `NoReturnAt` fails viability (`reserve < floor`).
- **Channel B (`deidentify`)** + **Channel C (`mirrorStep` vs. `coerciveStep`)**: coercive override
  triggers active immune locking (`coercive_intervention_triggers_immune_lock`); non-coercive
  mirroring without both nonzero `residualDrive` and Level-2 counterfactual de-identification
  stays locked (`mirror_without_residual_and_deidentification_stays_locked`); early awakening
  before `NoReturnAt` restores both `Becoming.Viability.Kernel` and
  `ConstructiveSynthesis.ReflectiveCapture.OpenFuture`
  (`early_awakening_before_no_return_restores_viability_and_open_future`).
-/

namespace OrderCondensation

open Becoming
open Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Captured Mind State, `NoReturnAt` Deadline, & `SealedIntrospection` -/

/-- Embedded `AffectiveJudge`-style valence evaluator mapping states `X` to symbols `Sym`,
assigning binary acceptance `valence : Sym → Bool`, and carrying a corrective predicate. -/
structure AffectiveJudge (X Sym : Type) where
  emit : X → Sym
  valence : Sym → Bool
  corrective : X → Prop

/-- Whether a valence-screened receiver accepts symbol `s`. -/
def acceptsSignal {Sym : Type} (val : Sym → Bool) (s : Sym) : Bool :=
  val s

/-- State of a mind under potential capture. -/
structure CapturedMindState where
  reserve : Nat
  proxy : Nat
  lossAccrued : Nat
  locked : Bool
  selfIdentifiesWithProxy : Bool
  residualDrive : Nat

/-- Deterministic `t`-step iteration of a state transition map. -/
def iterState {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | t + 1, s => step (iterState step t s)

/-- Deadline `T_nr`: by step `T_nr` of unawakened drain, reserve drops strictly below `floor`. -/
def NoReturnAt (floor T_nr : Nat) (s : CapturedMindState) : Prop :=
  s.reserve - T_nr < floor

/-- Sealed introspection loop: a `SymbolicFlow.AffectiveJudge` whose emission factors through
`proxy` alone (`proxyOnly`) and whose valence screen rejects every corrective signal while
`locked = true`. -/
structure SealedIntrospection (Sym : Type) where
  judge : AffectiveJudge CapturedMindState Sym
  proxyOnly : ∀ s₁ s₂, s₁.proxy = s₂.proxy → judge.emit s₁ = judge.emit s₂
  rejectsLocked : ∀ s, s.locked = true → acceptsSignal judge.valence (judge.emit s) = false

/-- Introspection step gated by `S.judge`: if `acceptsSignal` accepts, unlocks; otherwise stays
locked, increments `proxy` and `lossAccrued`, and drains `reserve` by `1`. -/
def sealedIntrospectionStep {Sym : Type} (S : SealedIntrospection Sym)
    (s : CapturedMindState) : CapturedMindState :=
  if acceptsSignal S.judge.valence (S.judge.emit s) then
    { s with locked := false }
  else
    { s with
      reserve := s.reserve - 1
      proxy := s.proxy + 1
      lossAccrued := s.lossAccrued + 1 }

/-- Proxy-only share step (`A = Nat`, `R = Bool`) for joining `Becoming.ClosedCapture`. -/
def proxyShareStep (p : Nat) (fav : Bool) : Nat :=
  if fav then p + 1 else p

/-- Loss-accrual step beyond the share (`B = Nat`). -/
def beyondLossStep (p : Nat × Nat) (_ : Bool) : Nat :=
  p.2 + 1

/-- Closed rule reading: reads only the proxy share, returning `true` (favouring proxy)
regardless of `lossAccrued`. -/
def sealedRuleRead (_ : Nat) (_ : Bool) : Bool := true

def boolLePreorder : Ideals.Preorder Bool where
  le a b := a = true → b = true
  refl _ h := h
  trans h1 h2 ha := h2 (h1 ha)

def natLePreorder : Ideals.Preorder Nat where
  le a b := a ≤ b
  refl := Nat.le_refl
  trans := Nat.le_trans

/-- Sealed `Becoming.ClosedCapture` properties bundled cleanly for Gate 3b. -/
def SealedClosedCaptureLaw (reads : Nat → Bool) (p₀ b₀ t : Nat) : Prop :=
  b₀ + t ≤ (Pace.paced (ClosedCapture.join proxyShareStep beyondLossStep)
      (ClosedCapture.joinRead sealedRuleRead) reads ((p₀, b₀), true) t).1.2 ∧
  RuleCapture.Locked boolLePreorder (fun g => g = true) sealedRuleRead
    ((Pace.paced (ClosedCapture.join proxyShareStep beyondLossStep)
        (ClosedCapture.joinRead sealedRuleRead) reads ((p₀, b₀), true) t).1.1,
     (Pace.paced (ClosedCapture.join proxyShareStep beyondLossStep)
        (ClosedCapture.joinRead sealedRuleRead) reads ((p₀, b₀), true) t).2) ∧
  p₀ ≤ (Pace.paced (ClosedCapture.join proxyShareStep beyondLossStep)
      (ClosedCapture.joinRead sealedRuleRead) reads ((p₀, b₀), true) t).1.1

theorem sealedIntrospectionStep_of_rej {Sym : Type} (S : SealedIntrospection Sym)
    (s : CapturedMindState) (hRej : acceptsSignal S.judge.valence (S.judge.emit s) = false) :
    sealedIntrospectionStep S s =
      { s with reserve := s.reserve - 1, proxy := s.proxy + 1, lossAccrued := s.lossAccrued + 1 } := by
  unfold sealedIntrospectionStep
  rw [hRej]
  rfl

/-- `sealedIntrospectionStep S` is blind to `lossAccrued` (and `reserve`/`residualDrive`): any two
states agreeing on `proxy` and `locked` transition to identical `proxy` and `locked`. -/
def SealedStepBlindToLoss {Sym : Type} (S : SealedIntrospection Sym) : Prop :=
  ∀ s₁ s₂ : CapturedMindState, s₁.proxy = s₂.proxy → s₁.locked = s₂.locked →
    (sealedIntrospectionStep S s₁).proxy = (sealedIntrospectionStep S s₂).proxy ∧
    (sealedIntrospectionStep S s₁).locked = (sealedIntrospectionStep S s₂).locked

/-- Starting from `s₀.locked = true`, `sealedIntrospectionStep S` stays locked and accrues
unbounded loss at every step `t : Nat`. -/
def SealedStaysLockedAccruingLoss {Sym : Type} (S : SealedIntrospection Sym)
    (s₀ : CapturedMindState) : Prop :=
  ∀ t : Nat,
    (iterState (sealedIntrospectionStep S) t s₀).locked = true ∧
    (iterState (sealedIntrospectionStep S) t s₀).lossAccrued = s₀.lossAccrued + t

/-- **Theorem 3.1 — Sealed Introspection Cannot Break Lock (`sealed_introspection_cannot_break_lock`):**
Joins `Becoming.ClosedCapture.lock_outlives_loss`:
1. The proxy-only loop stays `Locked` forever while `lossAccrued` grows past every bound `b₀ + t`;
2. By `S.proxyOnly`, `sealedIntrospectionStep S` is completely blind to `lossAccrued` (same
   `proxy` and `locked` yield identical next `proxy` and `locked`);
3. Under `SealedIntrospection S`, whenever `s₀.locked = true`, `sealedIntrospectionStep S`
   keeps `locked = true` at every step `t` and accrues unbounded loss `s₀.lossAccrued + t`. -/
theorem sealed_introspection_cannot_break_lock {Sym : Type} (S : SealedIntrospection Sym)
    (reads : Nat → Bool) (p₀ b₀ : Nat) (s₀ : CapturedMindState) (hLock : s₀.locked = true) :
    (∀ t : Nat, SealedClosedCaptureLaw reads p₀ b₀ t) ∧
    SealedStepBlindToLoss S ∧
    SealedStaysLockedAccruingLoss S s₀ := by
  have hRaises : RuleCapture.Raises natLePreorder (fun g => g = true) proxyShareStep := by
    intro x g hg
    change x ≤ proxyShareStep x g
    unfold proxyShareStep
    rw [hg]
    exact Nat.le_succ x
  have hMono : RuleCapture.ReadsShare natLePreorder boolLePreorder sealedRuleRead :=
    fun _ _ _ _ _ => boolLePreorder.refl true
  have hUpper : ∀ {g g' : Bool}, boolLePreorder.le g g' → g = true → g' = true :=
    fun hLe hg => hLe hg
  have hAcc : ClosedCapture.Accrues beyondLossStep := fun p _ => Nat.le_refl (p.2 + 1)
  have hStartLock : RuleCapture.Locked boolLePreorder (fun g => g = true) sealedRuleRead (p₀, true) :=
    ⟨rfl, fun _ => rfl⟩
  have hLoop : ∀ t : Nat, SealedClosedCaptureLaw reads p₀ b₀ t := by
    intro t
    have hOut := ClosedCapture.lock_outlives_loss hRaises hMono hUpper hAcc hStartLock (b := b₀) (reads := reads) t
    exact ⟨hOut.1, hOut.2.1, hOut.2.2.1⟩
  have hBlind : SealedStepBlindToLoss S := by
    intro s₁ s₂ hProxy hLk
    have hEmit : S.judge.emit s₁ = S.judge.emit s₂ := S.proxyOnly s₁ s₂ hProxy
    unfold sealedIntrospectionStep acceptsSignal
    rw [hEmit]
    cases S.judge.valence (S.judge.emit s₂)
    · exact ⟨congrArg (· + 1) hProxy, hLk⟩
    · exact ⟨hProxy, rfl⟩
  have hIter : SealedStaysLockedAccruingLoss S s₀ := by
    intro t
    induction t with
    | zero => exact ⟨hLock, rfl⟩
    | succ k ih =>
      have hRej : acceptsSignal S.judge.valence (S.judge.emit (iterState (sealedIntrospectionStep S) k s₀)) = false :=
        S.rejectsLocked _ ih.1
      change (sealedIntrospectionStep S (iterState (sealedIntrospectionStep S) k s₀)).locked = true ∧
        (sealedIntrospectionStep S (iterState (sealedIntrospectionStep S) k s₀)).lossAccrued = s₀.lossAccrued + (k + 1)
      rw [sealedIntrospectionStep_of_rej S _ hRej]
      exact ⟨ih.1, congrArg (· + 1) ih.2⟩
  exact ⟨hLoop, hBlind, hIter⟩

/-! ## 2. Channel A (`painShockStep`), Channel B (De-Identification), & Channel C (Mirror vs. Coercion) -/

/-- Channel A — Pain-shock transition: while locked and below `shockThreshold`, drains `reserve`
by `1` and accrues `1` loss; once `shockThreshold ≤ lossAccrued`, breaks the lock (`locked := false`,
`selfIdentifiesWithProxy := false`), without restoring any already-lost irreversible reserve. -/
def painShockStep (shockThreshold : Nat) (s : CapturedMindState) : CapturedMindState :=
  if s.locked then
    if Nat.ble shockThreshold s.lossAccrued then
      { s with locked := false, selfIdentifiesWithProxy := false }
    else
      { s with
        reserve := s.reserve - 1
        proxy := s.proxy + 1
        lossAccrued := s.lossAccrued + 1 }
  else
    s

theorem painShockStep_of_pre (shockThreshold : Nat) (s : CapturedMindState)
    (hL : s.locked = true) (hB : Nat.ble shockThreshold s.lossAccrued = false) :
    painShockStep shockThreshold s =
      { s with reserve := s.reserve - 1, proxy := s.proxy + 1, lossAccrued := s.lossAccrued + 1 } := by
  unfold painShockStep
  rw [hL, hB]
  rfl

theorem painShockStep_of_shock (shockThreshold : Nat) (s : CapturedMindState)
    (hL : s.locked = true) (hB : Nat.ble shockThreshold s.lossAccrued = true) :
    painShockStep shockThreshold s =
      { s with locked := false, selfIdentifiesWithProxy := false } := by
  unfold painShockStep
  rw [hL, hB]
  rfl

def painShockProc (shockThreshold : Nat) : Process CapturedMindState Unit :=
  ⟨fun s _ s' => s' = painShockStep shockThreshold s⟩

theorem painShock_reach (shockThreshold : Nat) (s₀ : CapturedMindState) :
    ∀ t : Nat, Reach (painShockProc shockThreshold) s₀ (iterState (painShockStep shockThreshold) t s₀)
  | 0 => Reach.refl _ _
  | t + 1 => (painShock_reach shockThreshold s₀ t).trans (Reach.of_step (a := ()) rfl)

theorem painShock_pre_shock (shockThreshold : Nat) (s₀ : CapturedMindState)
    (hLock : s₀.locked = true) (hStart0 : s₀.lossAccrued = 0) :
    ∀ t : Nat, t ≤ shockThreshold →
      (iterState (painShockStep shockThreshold) t s₀).locked = true ∧
      (iterState (painShockStep shockThreshold) t s₀).lossAccrued = t ∧
      (iterState (painShockStep shockThreshold) t s₀).reserve = s₀.reserve - t := by
  intro t ht
  induction t with
  | zero => exact ⟨hLock, hStart0, rfl⟩
  | succ k ih =>
    have hkLe : k ≤ shockThreshold := Nat.le_trans (Nat.le_succ k) ht
    have ih' := ih hkLe
    have hLt : k < shockThreshold := ht
    have hBle : Nat.ble shockThreshold (iterState (painShockStep shockThreshold) k s₀).lossAccrued = false := by
      rw [ih'.2.1]
      exact (CoreHelpers.natBle_false_iff shockThreshold k).mpr hLt
    change (painShockStep shockThreshold (iterState (painShockStep shockThreshold) k s₀)).locked = true ∧
      (painShockStep shockThreshold (iterState (painShockStep shockThreshold) k s₀)).lossAccrued = k + 1 ∧
      (painShockStep shockThreshold (iterState (painShockStep shockThreshold) k s₀)).reserve = s₀.reserve - (k + 1)
    rw [painShockStep_of_pre shockThreshold _ ih'.1 hBle]
    exact ⟨ih'.1, congrArg (· + 1) ih'.2.1,
      (congrArg (· - 1) ih'.2.2).trans (Becoming.Naturals.sub_sub s₀.reserve k 1)⟩

/-- **Theorem 3.2 — Pain-Shock Awakening Past `NoReturnAt` Fails Viability
(`pain_shock_awakening_past_no_return_fails_viability`):**
If `s₀` starts locked with `lossAccrued = 0`, `NoReturnAt floor T_nr s₀` holds, and the pain-shock
threshold arrives at or past `T_nr` (`T_nr ≤ shockThreshold`):
1. At `shockThreshold + 1`, `painShockStep` DOES break the lock (`locked = false`);
2. Yet `(iterState ... (shockThreshold + 1)).reserve < floor` (irreversible collapse already occurred);
3. Hence `Becoming.Viability.Kernel` for `floor ≤ reserve` FAILS. -/
theorem pain_shock_awakening_past_no_return_fails_viability
    (floor T_nr shockThreshold : Nat) (s₀ : CapturedMindState)
    (hLock : s₀.locked = true) (hLoss0 : s₀.lossAccrued = 0)
    (hNoRet : NoReturnAt floor T_nr s₀) (hPast : T_nr ≤ shockThreshold) :
    (iterState (painShockStep shockThreshold) (shockThreshold + 1) s₀).locked = false ∧
    (iterState (painShockStep shockThreshold) (shockThreshold + 1) s₀).reserve < floor ∧
    ¬ Viability.Kernel (painShockProc shockThreshold) (fun s => floor ≤ s.reserve) s₀ := by
  have hAt := painShock_pre_shock shockThreshold s₀ hLock hLoss0 shockThreshold (Nat.le_refl _)
  have hBle : Nat.ble shockThreshold (iterState (painShockStep shockThreshold) shockThreshold s₀).lossAccrued = true := by
    rw [hAt.2.1]
    exact (CoreHelpers.natBle_true_iff shockThreshold shockThreshold).mpr (Nat.le_refl _)
  have hStepEq :
      iterState (painShockStep shockThreshold) (shockThreshold + 1) s₀ =
        { iterState (painShockStep shockThreshold) shockThreshold s₀ with
          locked := false, selfIdentifiesWithProxy := false } :=
    painShockStep_of_shock shockThreshold _ hAt.1 hBle
  have hResLt : (iterState (painShockStep shockThreshold) (shockThreshold + 1) s₀).reserve < floor := by
    rw [hStepEq]
    change (iterState (painShockStep shockThreshold) shockThreshold s₀).reserve < floor
    rw [hAt.2.2]
    exact Nat.lt_of_le_of_lt (Becoming.Naturals.sub_antitone s₀.reserve hPast) hNoRet
  refine ⟨by rw [hStepEq], hResLt, fun hKer => ?_⟩
  have hGe := hKer _ (painShock_reach shockThreshold s₀ (shockThreshold + 1))
  exact Nat.not_lt_of_le hGe hResLt

/-- Channel C (coercive intervention): when `selfIdentifiesWithProxy = true`, external coercion
triggers active immune rejection (`locked := true`, `proxy` defended, `reserve` drained by `1`,
`lossAccrued` incremented by `1`). -/
def coerciveStep (s : CapturedMindState) : CapturedMindState :=
  if s.selfIdentifiesWithProxy then
    { s with
      locked := true
      reserve := s.reserve - 1
      proxy := s.proxy + 1
      lossAccrued := s.lossAccrued + 1 }
  else
    { s with locked := false }

theorem coerciveStep_of_id (s : CapturedMindState) (hId : s.selfIdentifiesWithProxy = true) :
    coerciveStep s =
      { s with locked := true, reserve := s.reserve - 1, proxy := s.proxy + 1, lossAccrued := s.lossAccrued + 1 } := by
  unfold coerciveStep
  rw [hId]
  rfl

def coerciveProc : Process CapturedMindState Unit :=
  ⟨fun s _ s' => s' = coerciveStep s⟩

theorem coercive_reach (s₀ : CapturedMindState) :
    ∀ t : Nat, Reach coerciveProc s₀ (iterState coerciveStep t s₀)
  | 0 => Reach.refl _ _
  | t + 1 => (coercive_reach s₀ t).trans (Reach.of_step (a := ()) rfl)

theorem coercive_orbit_props (s₀ : CapturedMindState) (hId : s₀.selfIdentifiesWithProxy = true) :
    ∀ t : Nat,
      (iterState coerciveStep t s₀).selfIdentifiesWithProxy = true ∧
      (iterState coerciveStep t s₀).reserve = s₀.reserve - t := by
  intro t
  induction t with
  | zero => exact ⟨hId, rfl⟩
  | succ k ih =>
    change (coerciveStep (iterState coerciveStep k s₀)).selfIdentifiesWithProxy = true ∧
      (coerciveStep (iterState coerciveStep k s₀)).reserve = s₀.reserve - (k + 1)
    rw [coerciveStep_of_id _ ih.1]
    exact ⟨ih.1, (congrArg (· - 1) ih.2).trans (Becoming.Naturals.sub_sub s₀.reserve k 1)⟩

/-- **Theorem 3.3 — Coercive Intervention Triggers Immune Lock
(`coercive_intervention_triggers_immune_lock`):**
Whenever `s₀.selfIdentifiesWithProxy = true` and `0 < floor`:
1. Every coercive step `t + 1` locks `locked = true`;
2. Reserve drains below `floor` by step `s₀.reserve` (`reserve = 0 < floor`);
3. `Becoming.Viability.Kernel coerciveProc (fun s => floor ≤ s.reserve) s₀` fails. -/
theorem coercive_intervention_triggers_immune_lock (floor : Nat) (hFloor : 0 < floor)
    (s₀ : CapturedMindState) (hId : s₀.selfIdentifiesWithProxy = true) :
    (∀ t : Nat, (iterState coerciveStep (t + 1) s₀).locked = true) ∧
    (iterState coerciveStep s₀.reserve s₀).reserve < floor ∧
    ¬ Viability.Kernel coerciveProc (fun s => floor ≤ s.reserve) s₀ := by
  have hLock : ∀ t : Nat, (iterState coerciveStep (t + 1) s₀).locked = true := by
    intro t
    have hP := (coercive_orbit_props s₀ hId t).1
    change (coerciveStep (iterState coerciveStep t s₀)).locked = true
    rw [coerciveStep_of_id _ hP]
  have hCrash : (iterState coerciveStep s₀.reserve s₀).reserve < floor := by
    rw [(coercive_orbit_props s₀ hId s₀.reserve).2, Becoming.sub_eq_zero_of_le (Nat.le_refl _)]
    exact hFloor
  refine ⟨hLock, hCrash, fun hKer => ?_⟩
  have hGe := hKer _ (coercive_reach s₀ s₀.reserve)
  exact Nat.not_lt_of_le hGe hCrash

/-- Channel B — Level-2 counterfactual de-identification (`selfIdentifiesWithProxy : true → false`). -/
def deidentify (s : CapturedMindState) : CapturedMindState :=
  { s with selfIdentifiesWithProxy := false }

/-- Channel C — Non-coercive mirror step: unlocks (`locked := false`) ONLY when BOTH
`0 < s.residualDrive` and `s.selfIdentifiesWithProxy = false`; otherwise leaves `locked` unchanged
and continues capture accrual. -/
def mirrorStep (s : CapturedMindState) : CapturedMindState :=
  if Nat.blt 0 s.residualDrive && !s.selfIdentifiesWithProxy then
    { s with locked := false }
  else
    { s with
      reserve := s.reserve - 1
      proxy := s.proxy + 1
      lossAccrued := s.lossAccrued + 1 }

theorem mirrorStep_of_blocked (s : CapturedMindState)
    (hB : (Nat.blt 0 s.residualDrive && !s.selfIdentifiesWithProxy) = false) :
    mirrorStep s =
      { s with reserve := s.reserve - 1, proxy := s.proxy + 1, lossAccrued := s.lossAccrued + 1 } := by
  unfold mirrorStep
  rw [hB]
  rfl

theorem mirrorStep_of_awake (s : CapturedMindState)
    (hB : (Nat.blt 0 s.residualDrive && !s.selfIdentifiesWithProxy) = true) :
    mirrorStep s = { s with locked := false } := by
  unfold mirrorStep
  rw [hB]
  rfl

/-- **Theorem 3.4 — Mirror Without Residual Drive AND De-Identification Stays Locked
(`mirror_without_residual_and_deidentification_stays_locked`):**
If `s₀.locked = true` and EITHER `s₀.residualDrive = 0` OR `s₀.selfIdentifiesWithProxy = true`,
then `mirrorStep` keeps `locked = true` at every step `t : Nat` while draining `reserve` and
accruing loss. -/
theorem mirror_without_residual_and_deidentification_stays_locked
    (s₀ : CapturedMindState) (hLock : s₀.locked = true)
    (hBlocked : s₀.residualDrive = 0 ∨ s₀.selfIdentifiesWithProxy = true) :
    ∀ t : Nat,
      (iterState mirrorStep t s₀).locked = true ∧
      (iterState mirrorStep t s₀).residualDrive = s₀.residualDrive ∧
      (iterState mirrorStep t s₀).selfIdentifiesWithProxy = s₀.selfIdentifiesWithProxy := by
  have hCondFalse : ∀ r : CapturedMindState,
      r.residualDrive = s₀.residualDrive →
      r.selfIdentifiesWithProxy = s₀.selfIdentifiesWithProxy →
      (Nat.blt 0 r.residualDrive && !r.selfIdentifiesWithProxy) = false := by
    intro r hr hi
    cases hBlocked with
    | inl hZero =>
      have hZ : r.residualDrive = 0 := hr.trans hZero
      rw [hZ]
      rfl
    | inr hId =>
      have hI : r.selfIdentifiesWithProxy = true := hi.trans hId
      rw [hI]
      cases Nat.blt 0 r.residualDrive <;> rfl
  intro t
  induction t with
  | zero => exact ⟨hLock, rfl, rfl⟩
  | succ k ih =>
    change (mirrorStep (iterState mirrorStep k s₀)).locked = true ∧
      (mirrorStep (iterState mirrorStep k s₀)).residualDrive = s₀.residualDrive ∧
      (mirrorStep (iterState mirrorStep k s₀)).selfIdentifiesWithProxy = s₀.selfIdentifiesWithProxy
    rw [mirrorStep_of_blocked _ (hCondFalse _ ih.2.1 ih.2.2)]
    exact ih

/-! ## 3. Early Awakening Before `NoReturnAt` Restores Viability & `OpenFuture` -/

/-- Regenerative actions available once awakened (`locked = false`, `selfIdentifiesWithProxy = false`). -/
inductive AwakeAct where
  | sustain : AwakeAct
  | openProbe : AwakeAct
  | returnCore : AwakeAct

/-- Guarded live regenerative process above `floor`:
- `.sustain` keeps `floor ≤ reserve`, `locked = false`, `selfIdentifiesWithProxy = false`;
- `.openProbe` explores (`proxy` updated, `residualDrive + 1`) while keeping `floor ≤ reserve`;
- `.returnCore` consolidates back with `proxy = 0` and `residualDrive ≥ 1`. -/
def liveAwakeStep (floor : Nat) (s : CapturedMindState) (a : AwakeAct) (t : CapturedMindState) : Prop :=
  floor ≤ s.reserve ∧ s.locked = false ∧ s.selfIdentifiesWithProxy = false ∧
  match a with
  | .sustain => t = s
  | .openProbe => t = { s with proxy := s.proxy + 1, residualDrive := s.residualDrive + 1 }
  | .returnCore => t = { s with proxy := 0, residualDrive := 1 }

def liveAwakeProc (floor : Nat) : Process CapturedMindState AwakeAct :=
  ⟨liveAwakeStep floor⟩

def awakeViableGuard (floor : Nat) (s : CapturedMindState) : Prop :=
  floor ≤ s.reserve ∧ s.locked = false ∧ s.selfIdentifiesWithProxy = false

def awakeTargets (floor : Nat) (g : CapturedMindState → Prop) : Prop :=
  g = (fun s => awakeViableGuard floor s ∧ s.proxy = 0) ∨
  g = (fun s => awakeViableGuard floor s ∧ 0 < s.proxy)

/-- **Theorem 3.5 — Early Awakening Before `NoReturnAt` Restores Viability & `OpenFuture`
(`early_awakening_before_no_return_restores_viability_and_open_future`):**
Given `NoReturnAt floor T_nr s₀` (`s₀.reserve - T_nr < floor`), if awakening occurs at `t_wake`
with remaining reserve `floor ≤ s₀.reserve - t_wake` and `0 < s₀.residualDrive`:
1. `t_wake < T_nr` is **derived** from `NoReturnAt floor T_nr s₀` and `floor ≤ s₀.reserve - t_wake`,
   and applying Channel B (`deidentify`) followed by Channel C (`mirrorStep`) produces `sAwake`
   satisfying `awakeViableGuard floor sAwake`;
2. Eternal `Becoming.Viability.Kernel (liveAwakeProc floor) (awakeViableGuard floor) sAwake`;
3. Eternal `ConstructiveSynthesis.ReflectiveCapture.OpenFuture (liveAwakeProc floor) (awakeTargets floor) sAwake`. -/
theorem early_awakening_before_no_return_restores_viability_and_open_future
    (floor T_nr t_wake : Nat) (s₀ : CapturedMindState)
    (hNoRet : NoReturnAt floor T_nr s₀)
    (hFloorPre : floor ≤ s₀.reserve - t_wake)
    (hResPos : 0 < s₀.residualDrive) :
    let sPre : CapturedMindState := { s₀ with reserve := s₀.reserve - t_wake }
    let sAwake : CapturedMindState := mirrorStep (deidentify sPre)
    (t_wake < T_nr ∧ awakeViableGuard floor sAwake) ∧
    Viability.Kernel (liveAwakeProc floor) (awakeViableGuard floor) sAwake ∧
    OpenFuture (liveAwakeProc floor) (awakeTargets floor) sAwake := by
  intro sPre sAwake
  have hBefore : t_wake < T_nr := by
    cases Nat.lt_or_ge t_wake T_nr with
    | inl hLt => exact hLt
    | inr hGe =>
      have hSub : s₀.reserve - t_wake ≤ s₀.reserve - T_nr :=
        Becoming.Naturals.sub_antitone s₀.reserve hGe
      exact False.elim (Nat.lt_irrefl floor (Nat.lt_of_le_of_lt (Nat.le_trans hFloorPre hSub) hNoRet))
  have hBlt : Nat.blt 0 (deidentify sPre).residualDrive = true :=
    CoreHelpers.natBlt_true_iff.mpr hResPos
  have hCond : (Nat.blt 0 (deidentify sPre).residualDrive && !(deidentify sPre).selfIdentifiesWithProxy) = true := by
    rw [hBlt]
    rfl
  have hAwakeEq : sAwake = { deidentify sPre with locked := false } :=
    mirrorStep_of_awake (deidentify sPre) hCond
  have hGuard : awakeViableGuard floor sAwake := by
    rw [hAwakeEq]
    exact ⟨hFloorPre, rfl, rfl⟩
  have hInv : Invariant (liveAwakeProc floor) (awakeViableGuard floor) := by
    intro s a t ⟨hFl, hLk, hId, hMatch⟩ _
    cases a with
    | sustain =>
      dsimp only at hMatch; subst hMatch
      exact ⟨hFl, hLk, hId⟩
    | openProbe =>
      dsimp only at hMatch; subst hMatch
      exact ⟨hFl, hLk, hId⟩
    | returnCore =>
      dsimp only at hMatch; subst hMatch
      exact ⟨hFl, hLk, hId⟩
  have hKer : Viability.Kernel (liveAwakeProc floor) (awakeViableGuard floor) sAwake :=
    fun _ hReach => hInv.reach hReach hGuard
  have hOpen : OpenFuture (liveAwakeProc floor) (awakeTargets floor) sAwake := by
    intro t hReach g hg
    have htGuard : awakeViableGuard floor t := hKer t hReach
    cases hg with
    | inl hEq0 =>
      rw [hEq0]
      let u0 : CapturedMindState := { t with proxy := 0, residualDrive := 1 }
      have hStep0 : (liveAwakeProc floor).step t .returnCore u0 :=
        ⟨htGuard.1, htGuard.2.1, htGuard.2.2, rfl⟩
      exact ⟨u0, Reach.of_step hStep0, ⟨⟨htGuard.1, htGuard.2.1, htGuard.2.2⟩, rfl⟩⟩
    | inr hEqPos =>
      rw [hEqPos]
      let u1 : CapturedMindState := { t with proxy := t.proxy + 1, residualDrive := t.residualDrive + 1 }
      have hStep1 : (liveAwakeProc floor).step t .openProbe u1 :=
        ⟨htGuard.1, htGuard.2.1, htGuard.2.2, rfl⟩
      exact ⟨u1, Reach.of_step hStep1, ⟨⟨htGuard.1, htGuard.2.1, htGuard.2.2⟩, Nat.zero_lt_succ t.proxy⟩⟩
  exact ⟨⟨hBefore, hGuard⟩, hKer, hOpen⟩

end OrderCondensation
