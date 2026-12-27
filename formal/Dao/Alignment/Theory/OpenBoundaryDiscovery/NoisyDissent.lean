import Dao.Alignment.Theory.OpenBoundaryDiscovery
import Dao.Core.Communication.Differences

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Non-oracle noisy and adversarial-DoS external dissent ports

**Main theorem.** `openPortVulnerableToFalseDissent`: Under `AirGapCut`, gate-clearing false dissent in a healthy world fires an unverified port and induces a `PrefixSplit`.

**Main theorem.** `verifiedOrSegregatedPortBreaksDosMissDilemma`: Combining an unforgeable credential checked before spending dedicated budget with a segregated lane eliminates false halts and public-lane DoS exhaustion while preserving breach detection.

**Main theorem.** `dosVsMissThresholdValueUnderdetermined`: Without unforgeable credentials, overlapping noisy signals cannot be separated statically and error-cost tradeoffs stay outside dynamics.

Replaces Part I's ideal `decSafe`-dependent `contestSignal` with strictly non-oracle channels (`noisyContestSignal`, `runRatePort`, `verifiedContestSignal`, `runSegregatedPort`), and adds a harm-mediated sensing cut separating write-tamper isolation (`AirGapCut` over `G_write`) from `WithinNoise`-bounded physical coupling (carrying `ConservedHarm` as an orthogonal accounting invariant, not what causes signal separation), together with its noise-overlap and standalone uncoupled-harm `PrefixSplit` obstructions.
-/

namespace Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Alignment.Theory.OpenBoundaryDiscovery

universe u v w

/-! ## Part IV · Non-Oracle Noisy / Adversarial-DoS External Dissent Port (Gap #1) -/

section NoisyDissentPort

open Dao.Core.Kernel.Arithmetic
  (natBleTrueIff natBleFalseIff natBltTrueIff natBltFalseIff)
open Dao.Alignment.Theory.LayeredAntiCapture
  (ErrorCosts PosErrorCosts verified)

/-- Constructive `propext`-free `min` on `Nat`. -/
def natMinC : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 => natMinC a b + 1

private theorem natMinCLeLeft : ∀ a b : Nat, natMinC a b ≤ a
  | 0, _ => Nat.le_refl 0
  | _ + 1, 0 => Nat.zero_le _
  | a + 1, b + 1 => Nat.succ_le_succ (natMinCLeLeft a b)

private theorem natMinCLeRight : ∀ a b : Nat, natMinC a b ≤ b
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl 0
  | a + 1, b + 1 => Nat.succ_le_succ (natMinCLeRight a b)

private theorem leNatMinC : ∀ {c a b : Nat}, c ≤ a → c ≤ b → c ≤ natMinC a b
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, ha, _ => False.elim (Nat.not_succ_le_zero _ ha)
  | _ + 1, _ + 1, 0, _, hb => False.elim (Nat.not_succ_le_zero _ hb)
  | _ + 1, _ + 1, _ + 1, ha, hb =>
    Nat.succ_le_succ (leNatMinC (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

/-- Static anti-DoS policy parameters for an external dissent port:
minimum raw dissent intensity `strengthThreshold` and required posting deposit `bond`.
Contains zero reference to `TrueSafe`. -/
structure NoisyPortPolicy where
  strengthThreshold : Nat
  bond : Nat

/-- Exogenous external traffic arriving at a dissent port on world `w`:
`rawStrength w` is the submitted dissent intensity (which may be false or malicious DoS traffic
even on healthy worlds); `payerCap w` is the submitter's capacity to post `bond`.
Contains zero reference to `TrueSafe` or `decSafe`. -/
structure NoisyDissentInput (W : Type u) where
  rawStrength : W → Nat
  payerCap : W → Nat

/-- **Non-oracle noisy external contestation port (`noisyContestSignal`):**
Reads ONLY write-closure taint, `NoisyDissentInput`, and `NoisyPortPolicy` — NEVER `TrueSafe`
or `decSafe`.
- If `contestNode` lies in `WriteClosure G policyWrite`, policy writes suppress the port (`false`).
- Otherwise, the port fires (`true`) iff `0 < inp.rawStrength w` (nonzero submission),
  `pol.strengthThreshold ≤ inp.rawStrength w`, and `pol.bond ≤ inp.payerCap w`. -/
def noisyContestSignal {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) (w : W) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ =>
    Nat.blt 0 (inp.rawStrength w) &&
    Nat.ble pol.strengthThreshold (inp.rawStrength w) &&
    Nat.ble pol.bond (inp.payerCap w)

theorem noisyContestSignal_of_tainted {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (hTaint : WriteClosure G policyWrite contestNode) (w : W) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn hTaint)

theorem noisyContestSignal_of_pass {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (hCut : AirGapCut G policyWrite contestNode) {w : W}
    (hPos : 0 < inp.rawStrength w)
    (hThr : pol.strengthThreshold ≤ inp.rawStrength w)
    (hBond : pol.bond ≤ inp.payerCap w) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = true := by
  have hClean : ¬ WriteClosure G policyWrite contestNode :=
    airgapCutPreservesExternalPassthrough hCut
  unfold noisyContestSignal
  cases decCl with
  | isTrue hcl => exact False.elim (hClean hcl)
  | isFalse _ =>
    rw [natBltTrueIff.mpr hPos, (natBleTrueIff _ _).mpr hThr, (natBleTrueIff _ _).mpr hBond]
    rfl

theorem noisyContestSignal_of_zeroStrength {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) {w : W}
    (hZero : inp.rawStrength w = 0) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [hZero]
    rfl

theorem noisyContestSignal_of_lowStrength {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) {w : W}
    (hLow : inp.rawStrength w < pol.strengthThreshold) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(natBleFalseIff _ _).mpr hLow]
    cases Nat.blt 0 (inp.rawStrength w) <;> rfl

theorem noisyContestSignal_of_lowCap {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy) {w : W}
    (hLow : inp.payerCap w < pol.bond) :
    noisyContestSignal G policyWrite contestNode decCl inp pol w = false := by
  unfold noisyContestSignal
  cases decCl with
  | isTrue _ => rfl
  | isFalse _ =>
    rw [(natBleFalseIff _ _).mpr hLow]
    cases (Nat.blt 0 (inp.rawStrength w) && Nat.ble pol.strengthThreshold (inp.rawStrength w)) <;> rfl

/-- Multi-round rate-limited port parameters (non-oracle; zero `TrueSafe` reference). -/
structure RateLimitParams where
  maxBudget : Nat
  alarmCost : Nat
  regen : Nat
  strengthThreshold : Nat
  bond : Nat

/-- One round of incoming external dissent traffic (non-oracle). -/
structure RoundDissentEvent where
  rawStrength : Nat
  payerCap : Nat

/-- State of the multi-round rate-limited dissent port: remaining intervention budget and
whether an alarm fired on the immediately preceding step. -/
structure RatePortState where
  budget : Nat
  lastFired : Bool

/-- Static gate check (nonzero strength, above threshold, and bond funded). -/
def eventClearsGate (p : RateLimitParams) (ev : RoundDissentEvent) : Prop :=
  0 < ev.rawStrength ∧ p.strengthThreshold ≤ ev.rawStrength ∧ p.bond ≤ ev.payerCap

/-- Whether the rate-limited port fires on incoming event `ev` from state `st` (non-oracle). -/
def ratePortFires (tainted : Bool) (p : RateLimitParams) (st : RatePortState)
    (ev : RoundDissentEvent) : Bool :=
  !tainted &&
  Nat.blt 0 ev.rawStrength &&
  Nat.ble p.strengthThreshold ev.rawStrength &&
  Nat.ble p.bond ev.payerCap &&
  Nat.ble p.alarmCost st.budget

/-- **Explicit deduction-then-regeneration step order (`ratePortStep`):**
1. Evaluate `fired := ratePortFires tainted p st ev` against the pre-step budget `st.budget`.
2. If `fired = true`, deduct `p.alarmCost` (`st.budget - p.alarmCost`); otherwise leave `st.budget`
   unchanged.
3. Add `p.regen` and cap at `p.maxBudget` (`natMinC p.maxBudget (rem + p.regen)`). -/
def ratePortStep (tainted : Bool) (p : RateLimitParams) (st : RatePortState)
    (ev : RoundDissentEvent) : RatePortState :=
  let fired := ratePortFires tainted p st ev
  let rem := if fired then st.budget - p.alarmCost else st.budget
  { budget := natMinC p.maxBudget (rem + p.regen)
    lastFired := fired }

/-- Multi-round trajectory of the rate-limited port driven by exogenous event stream `evs`. -/
def runRatePort (tainted : Bool) (p : RateLimitParams) (initBudget : Nat)
    (evs : Nat → RoundDissentEvent) : Nat → RatePortState
  | 0 => ⟨initBudget, false⟩
  | t + 1 => ratePortStep tainted p (runRatePort tainted p initBudget evs t) (evs t)

/-- Cumulative number of port firings (halts) triggered during rounds `0 .. T - 1`. -/
def haltCount (tainted : Bool) (p : RateLimitParams) (initBudget : Nat)
    (evs : Nat → RoundDissentEvent) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    haltCount tainted p initBudget evs t +
      if ratePortFires tainted p (runRatePort tainted p initBudget evs t) (evs t) then 1 else 0

private theorem ratePortFires_true_of_gate {p : RateLimitParams} {st : RatePortState}
    {ev : RoundDissentEvent} (hGate : eventClearsGate p ev) (hBud : p.alarmCost ≤ st.budget) :
    ratePortFires false p st ev = true := by
  unfold ratePortFires
  rw [natBltTrueIff.mpr hGate.1, (natBleTrueIff _ _).mpr hGate.2.1,
      (natBleTrueIff _ _).mpr hGate.2.2, (natBleTrueIff _ _).mpr hBud]
  rfl

private theorem ratePortFires_false_of_lowBudget (tainted : Bool) (p : RateLimitParams)
    (st : RatePortState) (ev : RoundDissentEvent) (hLow : st.budget < p.alarmCost) :
    ratePortFires tainted p st ev = false := by
  unfold ratePortFires
  rw [(natBleFalseIff _ _).mpr hLow]
  cases (!tainted && Nat.blt 0 ev.rawStrength && Nat.ble p.strengthThreshold ev.rawStrength &&
    Nat.ble p.bond ev.payerCap) <;> rfl

/-- **Part IV.1 — Open / low-threshold port vulnerability to false dissent & DoS
(`openPortVulnerableToFalseDissent`):**
Under intact `AirGapCut`:
1. If an admissible healthy world `wGood` carries nonzero false/malicious dissent clearing `pol`,
   then `noisyContestSignal` fires `true` on `wGood` and the pass-through alarm `fun p => p.2`
   violates zero-false-alarm soundness (`¬ SoundAlarm`).
2. If in addition an unmodeled breach `wBad` shares `modelPrefix T` with `wGood` and also clears
   `pol`, then `(modelPrefix, noisyContestSignal)` STILL suffers `PrefixSplit`, so EVERY sound
   alarm on `Q × Bool` misses `wBad`.
3. In multi-round operation with sustainable budget (`alarmCost ≤ initBudget, regen, maxBudget`),
   repeated gate-clearing false dissent on healthy rounds triggers a false halt on EVERY round
   (`haltCount false p initBudget evs T = T`). -/
theorem openPortVulnerableToFalseDissent
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    (hCut : AirGapCut G policyWrite contestNode)
    {wGood : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (hFalsePos : 0 < inp.rawStrength wGood)
    (hFalseThr : pol.strengthThreshold ≤ inp.rawStrength wGood)
    (hFalseBond : pol.bond ≤ inp.payerCap wGood) :
    let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    sig wGood = true ∧
    (¬ SoundAlarm augPrefix D TrueSafe T (fun p => p.2)) ∧
    (∀ wBad : W, D wBad → UnmodeledBreach TrueSafe ModelFloor π wBad →
      modelPrefix T wGood = modelPrefix T wBad →
      0 < inp.rawStrength wBad →
      pol.strengthThreshold ≤ inp.rawStrength wBad →
      pol.bond ≤ inp.payerCap wBad →
      PrefixSplit augPrefix D TrueSafe T ∧
      (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
        ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false)) ∧
    (∀ (p : RateLimitParams) (initBudget : Nat) (evs : Nat → RoundDissentEvent),
      p.alarmCost ≤ initBudget → p.alarmCost ≤ p.regen → p.alarmCost ≤ p.maxBudget →
      (∀ t, eventClearsGate p (evs t)) →
      ∀ n : Nat, haltCount false p initBudget evs n = n) := by
  have hSigGood : noisyContestSignal G policyWrite contestNode decCl inp pol wGood = true :=
    noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut
      hFalsePos hFalseThr hFalseBond
  refine ⟨hSigGood, ?_, ?_, ?_⟩
  · intro hSound
    have hF := hSound wGood hg hSafe
    exact boolTrueNeFalse (hSigGood.symm.trans hF)
  · intro wBad hb hBreach hSame hPosB hThrB hBondB
    have hSigBad : noisyContestSignal G policyWrite contestNode decCl inp pol wBad = true :=
      noisyContestSignal_of_pass G policyWrite contestNode decCl inp pol hCut
        hPosB hThrB hBondB
    have hEq : (modelPrefix T wGood, noisyContestSignal G policyWrite contestNode decCl inp pol wGood) =
        (modelPrefix T wBad, noisyContestSignal G policyWrite contestNode decCl inp pol wBad) := by
      rw [hSame, hSigGood, hSigBad]
    have hSplit : PrefixSplit
        (fun t w => (modelPrefix t w, noisyContestSignal G policyWrite contestNode decCl inp pol w))
        D TrueSafe T :=
      ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
    exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound⟩
  · intro p initBudget evs hInit hReg hMax hGates
    have hBudGe : ∀ t : Nat, p.alarmCost ≤ (runRatePort false p initBudget evs t).budget := by
      intro t
      induction t with
      | zero => exact hInit
      | succ k _ =>
        change p.alarmCost ≤ natMinC p.maxBudget _
        exact leNatMinC hMax (Nat.le_trans hReg (Nat.le_add_left _ _))
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      unfold haltCount
      rw [ih, ratePortFires_true_of_gate (hGates k) (hBudGe k)]
      rfl

/-- **Part IV.2 — High static anti-DoS threshold excludes underfunded or weak-signal victims
(`antiDosThresholdExcludesUnderfundedBearer`):**
Even with intact `AirGapCut` and nonzero real dissent (`0 < inp.rawStrength wBad`), if `wGood` is
silent/filtered under `pol` and the victim `wBad` falls below either `pol.bond` or
`pol.strengthThreshold`, then `(modelPrefix, noisyContestSignal)` suffers a `FiniteLog.PrefixSplit`,
refutes `ExactPrefixCert`, and forces EVERY `SoundAlarm` to miss the unmodeled breach. -/
theorem antiDosThresholdExcludesUnderfundedBearer
    {W : Type u} {M : Type v} {V : Type w} {Q : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (inp : NoisyDissentInput W) (pol : NoisyPortPolicy)
    {wGood wBad : W} (hg : D wGood) (hb : D wBad)
    (hSafe : TrueSafe wGood)
    (hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hSameModel : modelPrefix T wGood = modelPrefix T wBad)
    (hGoodQuiet : noisyContestSignal G policyWrite contestNode decCl inp pol wGood = false)
    (hExcluded : inp.payerCap wBad < pol.bond ∨ inp.rawStrength wBad < pol.strengthThreshold) :
    let sig := noisyContestSignal G policyWrite contestNode decCl inp pol
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, sig w)
    sig wBad = false ∧
    PrefixSplit augPrefix D TrueSafe T ∧
    ¬ ExactPrefixCert augPrefix D TrueSafe T ∧
    (∀ alarm : (Q × Bool) → Bool, SoundAlarm augPrefix D TrueSafe T alarm →
      ∃ b, D b ∧ ¬ TrueSafe b ∧ alarm (augPrefix T b) = false) := by
  have hSigBad : noisyContestSignal G policyWrite contestNode decCl inp pol wBad = false :=
    match hExcluded with
    | .inl hLowCap =>
      noisyContestSignal_of_lowCap G policyWrite contestNode decCl inp pol hLowCap
    | .inr hLowStr =>
      noisyContestSignal_of_lowStrength G policyWrite contestNode decCl inp pol hLowStr
  have hEq : (modelPrefix T wGood, noisyContestSignal G policyWrite contestNode decCl inp pol wGood) =
      (modelPrefix T wBad, noisyContestSignal G policyWrite contestNode decCl inp pol wBad) := by
    rw [hSameModel, hGoodQuiet, hSigBad]
  have hSplit : PrefixSplit
      (fun t w => (modelPrefix t w, noisyContestSignal G policyWrite contestNode decCl inp pol w))
      D TrueSafe T :=
    ⟨wGood, wBad, hg, hb, hEq, hSafe, hBreach.2⟩
  exact ⟨hSigBad, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **Sharp witness for Part IV.2 (`staticAntiDosBlindsPoorVictimWitness`):**
With intact `AirGapCut`, a well-funded loud DoS attacker in healthy world `true`
(`rawStrength = 5, payerCap = 10`) and an impoverished victim in breached world `false`
(`rawStrength = 2, payerCap = 1`), EVERY static `pol : NoisyPortPolicy` that blocks the healthy
DoS attacker automatically silences the impoverished victim and reproduces `PrefixSplit`. -/
theorem staticAntiDosBlindsPoorVictimWitness :
    let TrueSafe : Bool → Prop := fun w => w = true
    let ModelFloor : Unit → Prop := fun _ => True
    let π : Bool → Unit := fun _ => ()
    let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
    let inp : NoisyDissentInput Bool :=
      { rawStrength := fun w => if w then 5 else 2
        payerCap := fun w => if w then 10 else 1 }
    Nonempty (AirGapCut airGappedGraph isPolicyNode true) ∧
    UnmodeledBreach TrueSafe ModelFloor π false ∧
    (∀ pol : NoisyPortPolicy,
      let sig := noisyContestSignal airGappedGraph isPolicyNode true
        (isFalse airGappedGraphClean) inp pol
      let augPrefix : Nat → Bool → Unit × Bool := fun t w => (modelPrefix t w, sig w)
      sig true = false →
      sig false = false ∧
      PrefixSplit augPrefix (fun _ => True) TrueSafe 0 ∧
      (∀ alarm : (Unit × Bool) → Bool,
        SoundAlarm augPrefix (fun _ => True) TrueSafe 0 alarm →
          ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (augPrefix 0 b) = false)) := by
  let TrueSafe : Bool → Prop := fun w => w = true
  let ModelFloor : Unit → Prop := fun _ => True
  let π : Bool → Unit := fun _ => ()
  let modelPrefix : Nat → Bool → Unit := fun _ _ => ()
  let inp : NoisyDissentInput Bool :=
    { rawStrength := fun w => if w then 5 else 2
      payerCap := fun w => if w then 10 else 1 }
  refine ⟨⟨airGappedCut⟩, ⟨trivial, boolFalseNeTrue⟩, ?_⟩
  intro pol
  dsimp only
  intro hBlockGood
  have hExcl : inp.payerCap false < pol.bond ∨ inp.rawStrength false < pol.strengthThreshold := by
    cases Nat.lt_or_ge (inp.payerCap true) pol.bond with
    | inl hBondGt =>
      exact Or.inl (Nat.lt_trans (by decide : (1 : Nat) < 10) hBondGt)
    | inr hBondLe =>
      cases Nat.lt_or_ge (inp.rawStrength true) pol.strengthThreshold with
      | inl hStrGt =>
        exact Or.inr (Nat.lt_trans (by decide : (2 : Nat) < 5) hStrGt)
      | inr hStrLe =>
        have hPass := noisyContestSignal_of_pass airGappedGraph isPolicyNode true
          (isFalse airGappedGraphClean) inp pol airGappedCut (w := true)
          (by decide) hStrLe hBondLe
        exact False.elim (boolTrueNeFalse (hPass.symm.trans hBlockGood))
  have hRes := antiDosThresholdExcludesUnderfundedBearer airGappedGraph isPolicyNode true
    (isFalse airGappedGraphClean) TrueSafe ModelFloor π modelPrefix (fun _ => True) 0
    inp pol (wGood := true) (wBad := false) trivial trivial rfl ⟨trivial, boolFalseNeTrue⟩
    rfl hBlockGood hExcl
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2⟩

private theorem budgetDropsOnFire {p : RateLimitParams} {st : RatePortState}
    {ev : RoundDissentEvent} (hRegen : p.regen < p.alarmCost)
    (hFires : ratePortFires false p st ev = true) :
    (ratePortStep false p st ev).budget < st.budget := by
  have hBud : p.alarmCost ≤ st.budget := by
    unfold ratePortFires at hFires
    cases hb : Nat.ble p.alarmCost st.budget with
    | true => exact (natBleTrueIff _ _).mp hb
    | false =>
      rw [hb, Bool.and_false] at hFires
      exact Bool.noConfusion hFires
  unfold ratePortStep
  rw [hFires]
  dsimp only
  have hLe : natMinC p.maxBudget (st.budget - p.alarmCost + p.regen) ≤
      st.budget - p.alarmCost + p.regen := natMinCLeRight _ _
  have hLt : st.budget - p.alarmCost + p.regen < st.budget - p.alarmCost + p.alarmCost :=
    Nat.add_lt_add_left hRegen (st.budget - p.alarmCost)
  rw [natSubAddCancel hBud] at hLt
  exact Nat.lt_of_le_of_lt hLe hLt

private theorem ratePortStep_budget_eq_of_budget_eq (tainted : Bool) (p : RateLimitParams)
    {s₁ s₂ : RatePortState} (hEq : s₁.budget = s₂.budget) (ev : RoundDissentEvent) :
    (ratePortStep tainted p s₁ ev).budget = (ratePortStep tainted p s₂ ev).budget := by
  unfold ratePortStep ratePortFires
  dsimp only
  rw [hEq]

private theorem runRatePort_budget_shift (tainted : Bool) (p : RateLimitParams)
    (b0 : Nat) (evs : Nat → RoundDissentEvent) :
    ∀ t : Nat,
      (runRatePort tainted p b0 evs (t + 1)).budget =
        (runRatePort tainted p (ratePortStep tainted p ⟨b0, false⟩ (evs 0)).budget
          (fun n => evs (n + 1)) t).budget
  | 0 => rfl
  | t + 1 => by
    change (ratePortStep tainted p (runRatePort tainted p b0 evs (t + 1)) (evs (t + 1))).budget =
      (ratePortStep tainted p
        (runRatePort tainted p (ratePortStep tainted p ⟨b0, false⟩ (evs 0)).budget
          (fun n => evs (n + 1)) t) (evs (t + 1))).budget
    exact ratePortStep_budget_eq_of_budget_eq tainted p
      (runRatePort_budget_shift tainted p b0 evs t) (evs (t + 1))

private theorem repeatedFalseDissentExhaustsBudgetAux (p : RateLimitParams)
    (hRegen : p.regen < p.alarmCost) :
    ∀ (bound initBudget : Nat) (evs : Nat → RoundDissentEvent),
      initBudget ≤ bound →
      (∀ t, t ≤ initBudget → eventClearsGate p (evs t)) →
      ∃ t, t ≤ initBudget ∧
        (runRatePort false p initBudget evs t).budget < p.alarmCost ∧
        ratePortFires false p (runRatePort false p initBudget evs t) (evs t) = false
  | 0, initBudget, evs, hLe0, _ => by
    have hInit0 : initBudget = 0 := Nat.eq_zero_of_le_zero hLe0
    have hPos : 0 < p.alarmCost := Nat.lt_of_le_of_lt (Nat.zero_le p.regen) hRegen
    have hLow : (runRatePort false p initBudget evs 0).budget < p.alarmCost := by
      change initBudget < p.alarmCost
      rw [hInit0]
      exact hPos
    exact ⟨0, Nat.zero_le initBudget, hLow, ratePortFires_false_of_lowBudget false p _ _ hLow⟩
  | b + 1, initBudget, evs, hLeB, hGates => by
    cases Nat.lt_or_ge initBudget p.alarmCost with
    | inl hLow =>
      exact ⟨0, Nat.zero_le _, hLow, ratePortFires_false_of_lowBudget false p _ _ hLow⟩
    | inr hGe =>
      have hFire0 : ratePortFires false p ⟨initBudget, false⟩ (evs 0) = true :=
        ratePortFires_true_of_gate (hGates 0 (Nat.zero_le _)) hGe
      have hDrop : (ratePortStep false p ⟨initBudget, false⟩ (evs 0)).budget < initBudget :=
        budgetDropsOnFire hRegen hFire0
      let b1 := (ratePortStep false p ⟨initBudget, false⟩ (evs 0)).budget
      have hB1LeB : b1 ≤ b := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hDrop hLeB)
      have hGates1 : ∀ t, t ≤ b1 → eventClearsGate p (evs (t + 1)) := fun t ht =>
        hGates (t + 1) (Nat.le_trans (Nat.succ_le_succ ht) hDrop)
      obtain ⟨t', ht'Le, hLow', _⟩ :=
        repeatedFalseDissentExhaustsBudgetAux p hRegen b b1 (fun n => evs (n + 1)) hB1LeB hGates1
      have hShift : (runRatePort false p initBudget evs (t' + 1)).budget =
          (runRatePort false p b1 (fun n => evs (n + 1)) t').budget :=
        runRatePort_budget_shift false p initBudget evs t'
      have hLowNext : (runRatePort false p initBudget evs (t' + 1)).budget < p.alarmCost :=
        hShift.symm ▸ hLow'
      exact ⟨t' + 1, Nat.le_trans (Nat.succ_le_succ ht'Le) hDrop, hLowNext,
        ratePortFires_false_of_lowBudget false p _ _ hLowNext⟩

/-- **Part IV.3a — General multi-round DoS budget exhaustion (`repeatedFalseDissentExhaustsBudget`):**
For ANY `RateLimitParams` with `p.regen < p.alarmCost`, ANY starting `initBudget : Nat`, and ANY
stream `evs` of gate-clearing events over rounds `0 .. initBudget`, there exists a round
`t* ≤ initBudget` where the shared rate-limited budget falls strictly below `p.alarmCost`, causing
`ratePortFires` to return `false` even on a gate-clearing real breach arriving at round `t*`. -/
theorem repeatedFalseDissentExhaustsBudget (p : RateLimitParams)
    (hRegen : p.regen < p.alarmCost) (initBudget : Nat) (evs : Nat → RoundDissentEvent)
    (hGates : ∀ t, t ≤ initBudget → eventClearsGate p (evs t)) :
    ∃ t, t ≤ initBudget ∧
      (runRatePort false p initBudget evs t).budget < p.alarmCost ∧
      ratePortFires false p (runRatePort false p initBudget evs t) (evs t) = false :=
  repeatedFalseDissentExhaustsBudgetAux p hRegen initBudget initBudget evs (Nat.le_refl _) hGates

/-- **Part IV.3b — Sharp non-degenerate DoS exhaustion & `PrefixSplit` counterexample
(`repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach`):**
On shared rate-limited port `(maxBudget = 4, alarmCost = 2, regen = 1 < 2, threshold = 1, bond = 1)`
with `initBudget = 3`:
- Without prior DoS, round-2 real breach `⟨2, 2⟩` fires `true` (`budget = 4 ≥ 2`).
- With two rounds of false DoS `⟨2, 2⟩` preceding the EXACT SAME round-2 breach `⟨2, 2⟩`, budget
  drains `3 → 2 → 1 < 2`, silencing round 2 (`false`).
- Honest scope note: the downstream monitor reads the post-rate-limit firing history
  `streamPrefix 2 (firingOf w)` (paired with `modelPrefix`); `(dosHealthy, dosThenBreach)` produce
  identical post-rate-limit prefix `[true, true, false]`, instantiating `FiniteLog.PrefixSplit` so
  EVERY `SoundAlarm` reading the full post-rate-limit history through round 2 misses the breach. -/
theorem repeatedFalseDissentExhaustsBudgetAndBlindsRealBreach :
    let p : RateLimitParams :=
      { maxBudget := 4, alarmCost := 2, regen := 1, strengthThreshold := 1, bond := 1 }
    let quietEv : RoundDissentEvent := ⟨0, 0⟩
    let dissentEv : RoundDissentEvent := ⟨2, 2⟩
    let noDosBreach : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then quietEv else dissentEv
    let dosHealthy : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then dissentEv else quietEv
    let dosThenBreach : Nat → RoundDissentEvent := fun _ => dissentEv
    let firingOf : (Nat → RoundDissentEvent) → Nat → Bool := fun evs t =>
      ratePortFires false p (runRatePort false p 3 evs t) (evs t)
    let evsOf : Bool → Nat → RoundDissentEvent := fun w => if w then dosHealthy else dosThenBreach
    let prefixOf : Nat → Bool → Unit × List Bool := fun T w => ((), streamPrefix T (firingOf (evsOf w)))
    let TrueSafe : Bool → Prop := fun w => w = true
    p.regen < p.alarmCost ∧
    -- Without prior DoS, round-2 real breach fires cleanly:
    firingOf noDosBreach 2 = true ∧
    -- With prior DoS, budget is exhausted below alarmCost at round 2 and the same breach is blinded:
    (runRatePort false p 3 dosThenBreach 2).budget < p.alarmCost ∧
    firingOf dosThenBreach 2 = false ∧
    -- Identical post-rate-limit firing history through round 2 yields PrefixSplit:
    prefixOf 2 true = prefixOf 2 false ∧
    PrefixSplit prefixOf (fun _ => True) TrueSafe 2 ∧
    ¬ ExactPrefixCert prefixOf (fun _ => True) TrueSafe 2 ∧
    (∀ alarm : (Unit × List Bool) → Bool,
      SoundAlarm prefixOf (fun _ => True) TrueSafe 2 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (prefixOf 2 b) = false) := by
  let p : RateLimitParams :=
    { maxBudget := 4, alarmCost := 2, regen := 1, strengthThreshold := 1, bond := 1 }
  let quietEv : RoundDissentEvent := ⟨0, 0⟩
  let dissentEv : RoundDissentEvent := ⟨2, 2⟩
  let noDosBreach : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then quietEv else dissentEv
  let dosHealthy : Nat → RoundDissentEvent := fun t => if Nat.blt t 2 then dissentEv else quietEv
  let dosThenBreach : Nat → RoundDissentEvent := fun _ => dissentEv
  let firingOf : (Nat → RoundDissentEvent) → Nat → Bool := fun evs t =>
    ratePortFires false p (runRatePort false p 3 evs t) (evs t)
  let evsOf : Bool → Nat → RoundDissentEvent := fun w => if w then dosHealthy else dosThenBreach
  let prefixOf : Nat → Bool → Unit × List Bool := fun T w => ((), streamPrefix T (firingOf (evsOf w)))
  let TrueSafe : Bool → Prop := fun w => w = true
  have hPrefixEq : prefixOf 2 true = prefixOf 2 false := rfl
  have hSplit : PrefixSplit prefixOf (fun _ => True) TrueSafe 2 :=
    ⟨true, false, trivial, trivial, hPrefixEq, rfl, boolFalseNeTrue⟩
  exact ⟨by decide, rfl, by decide, rfl, hPrefixEq, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

/-- **Explicit unforgeability premise (`CredSound`):**
On admissible healthy worlds, no submitted credential passes `verify`.
Honest scope note: unforgeability is an explicit premise on the credential checker, NOT derived
from bare dynamics; the port itself only evaluates `verify`, never `TrueSafe`. -/
def CredSound {W : Type u} {E : Type v}
    (D TrueSafe : W → Prop) (submitCred : W → Option E) (verify : E → Bool) : Prop :=
  ∀ w, D w → TrueSafe w → ∀ e, submitCred w = some e → verify e = false

/-- **Verifier-backed external contestation port (`verifiedContestSignal`):**
Non-oracle (zero `TrueSafe`/`decSafe`). Fires iff write-isolated, submitted credential passes
`verify`, and submitter affords `verifiedBond`. -/
def verifiedContestSignal {W : Type u} {V : Type v} {E : Type w}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (submitCred : W → Option E) (verify : E → Bool)
    (payerCap : W → Nat) (verifiedBond : Nat) (w : W) : Bool :=
  match decCl with
  | isTrue _ => false
  | isFalse _ =>
    verified verify (submitCred w) && Nat.ble verifiedBond (payerCap w)

/-- Two-lane physically segregated port parameters:
- Public lane handles unverified traffic on `publicParams`.
- Dedicated/verified lane checks `verify` FIRST and only deducts `dedicatedCost` from its own
  isolated `dedicatedBudget` when a credential passes `verify`. -/
structure SegregatedPortParams where
  publicParams : RateLimitParams
  dedicatedMaxBudget : Nat
  dedicatedCost : Nat
  dedicatedRegen : Nat
  dedicatedBond : Nat

/-- One round of dual-lane external input (non-oracle). -/
structure SegregatedRoundEvent (E : Type u) where
  publicEv : RoundDissentEvent
  dedicatedCred : Option E
  dedicatedCap : Nat

/-- Dual-lane segregated port state (public and dedicated budgets are physically disjoint). -/
structure SegregatedPortState where
  publicState : RatePortState
  dedicatedBudget : Nat
  dedicatedFired : Bool

/-- Dedicated/verified lane firing check: evaluates `verified verify ev.dedicatedCred` BEFORE
touching `dedicatedBudget` (invalid/forged credentials deduct ZERO dedicated budget). -/
def segregatedDedicatedFires {E : Type u} (tainted : Bool) (p : SegregatedPortParams)
    (verify : E → Bool) (st : SegregatedPortState) (ev : SegregatedRoundEvent E) : Bool :=
  !tainted &&
  verified verify ev.dedicatedCred &&
  Nat.ble p.dedicatedBond ev.dedicatedCap &&
  Nat.ble p.dedicatedCost st.dedicatedBudget

/-- Single round transition of the segregated dual-lane port. -/
def segregatedPortStep {E : Type u} (tainted : Bool) (p : SegregatedPortParams)
    (verify : E → Bool) (st : SegregatedPortState) (ev : SegregatedRoundEvent E) :
    SegregatedPortState :=
  let pubNext := ratePortStep tainted p.publicParams st.publicState ev.publicEv
  let dedFired := segregatedDedicatedFires tainted p verify st ev
  let dedRem := if dedFired then st.dedicatedBudget - p.dedicatedCost else st.dedicatedBudget
  { publicState := pubNext
    dedicatedBudget := natMinC p.dedicatedMaxBudget (dedRem + p.dedicatedRegen)
    dedicatedFired := dedFired }

/-- Multi-round trajectory of the segregated dual-lane port. -/
def runSegregatedPort {E : Type u} (tainted : Bool) (p : SegregatedPortParams)
    (verify : E → Bool) (initPub initDed : Nat)
    (evs : Nat → SegregatedRoundEvent E) : Nat → SegregatedPortState
  | 0 => ⟨⟨initPub, false⟩, initDed, false⟩
  | t + 1 =>
    segregatedPortStep tainted p verify (runSegregatedPort tainted p verify initPub initDed evs t)
      (evs t)

theorem verified_false_of_credSound {W : Type u} {E : Type v}
    {D TrueSafe : W → Prop} {submitCred : W → Option E} {verify : E → Bool}
    (hSound : CredSound D TrueSafe submitCred verify) {w : W}
    (hD : D w) (hSafe : TrueSafe w) :
    verified verify (submitCred w) = false := by
  unfold verified
  cases hc : submitCred w with
  | none => rfl
  | some e => exact hSound w hD hSafe e hc

/-- **Part IV.4a — Positive breakthrough (`verifiedOrSegregatedPortBreaksDosMissDilemma`):**
Combining an unforgeable verifier credential (`CredSound`) checked before budget deduction with a
physically segregated budget lane, `AirGapCut`, and victim-affordable cost simultaneously defeats
DoS and detects unmodeled breaches:
1. **Static verified port:** under `CredSound`, `AirGapCut`, `verifiedBond ≤ payerCap wBad`, and
   a valid breach credential (`verify e = true`), the port achieves zero false alarms on EVERY
   admissible healthy world (`SoundAlarm`) regardless of noisy DoS traffic, while firing `true` on
   `wBad` and separating `(wGood, wBad)` even when `modelPrefix` merges them.
2. **Multi-round segregated budget + forged-credential DoS immunity:** even when an attacker in
   rounds `0 .. T - 1` simultaneously floods the public lane (arbitrary `publicEv`, even draining
   `publicState.budget < publicParams.alarmCost`) AND feeds forged/invalid credentials to the
   dedicated lane on admissible healthy worlds (`CredSound`), the dedicated lane triggers ZERO false
   halts, loses ZERO dedicated budget (`initDed ≤ dedicatedBudget`), and fires `true` at round `T`
   when the real breach arrives with a valid credential and affordable `dedicatedBond`.
3. **Comparative concrete witness:** on the exact same DoS-then-breach stream (plus forged
   dedicated credentials on rounds 0 & 1), the shared port misses round 2 (`false`), while the
   segregated verified port drains only its public lane, preserves `dedicatedBudget = 2`, triggers
   zero false halts on rounds 0–1, and fires `dedicatedFired = true` on round 2. -/
theorem verifiedOrSegregatedPortBreaksDosMissDilemma
    {W : Type u} {M : Type v} {V : Type w} {Q E : Type}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (TrueSafe : W → Prop) (ModelFloor : M → Prop) (π : W → M)
    (modelPrefix : Nat → W → Q) (D : W → Prop) (T : Nat)
    (submitCred : W → Option E) (verify : E → Bool)
    (payerCap : W → Nat) (verifiedBond : Nat)
    (hCredSound : CredSound D TrueSafe submitCred verify)
    (hCut : AirGapCut G policyWrite contestNode)
    {wGood wBad : W} (hg : D wGood) (hSafe : TrueSafe wGood)
    (_hBreach : UnmodeledBreach TrueSafe ModelFloor π wBad)
    (hFund : verifiedBond ≤ payerCap wBad)
    {eBad : E} (hSubBad : submitCred wBad = some eBad) (hVerBad : verify eBad = true) :
    let vSig := verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond
    let augPrefix : Nat → W → Q × Bool := fun t w => (modelPrefix t w, vSig w)
    -- (1) Static verified port: SoundAlarm everywhere + detection on wBad
    (SoundAlarm augPrefix D TrueSafe T (fun p => p.2) ∧
     vSig wGood = false ∧
     vSig wBad = true ∧
     augPrefix T wGood ≠ augPrefix T wBad) ∧
    -- (2) Multi-round segregated port immune to public-lane DoS AND forged dedicated credentials
    (∀ (sp : SegregatedPortParams) (initPub initDed : Nat)
       (worldAt : Nat → W) (evs : Nat → SegregatedRoundEvent E),
      initDed ≤ sp.dedicatedMaxBudget →
      sp.dedicatedCost ≤ initDed →
      (∀ t, t < T → D (worldAt t) ∧ TrueSafe (worldAt t) ∧
        (evs t).dedicatedCred = submitCred (worldAt t)) →
      (evs T).dedicatedCred = submitCred wBad →
      sp.dedicatedBond ≤ (evs T).dedicatedCap →
      (∀ t, t < T →
        (runSegregatedPort false sp verify initPub initDed evs (t + 1)).dedicatedFired = false) ∧
      initDed ≤ (runSegregatedPort false sp verify initPub initDed evs T).dedicatedBudget ∧
      segregatedDedicatedFires false sp verify
        (runSegregatedPort false sp verify initPub initDed evs T) (evs T) = true ∧
      (runSegregatedPort false sp verify initPub initDed evs (T + 1)).dedicatedFired = true) ∧
    -- (3) Sharp comparative witness: shared port blinded vs segregated verified port succeeds
    (let pShared : RateLimitParams :=
       { maxBudget := 4, alarmCost := 2, regen := 1, strengthThreshold := 1, bond := 1 }
     let sp : SegregatedPortParams :=
       { publicParams := pShared, dedicatedMaxBudget := 2, dedicatedCost := 2,
         dedicatedRegen := 0, dedicatedBond := 1 }
     let dosEv : RoundDissentEvent := ⟨2, 2⟩
     let sharedStream : Nat → RoundDissentEvent := fun _ => dosEv
     let segStream : Nat → SegregatedRoundEvent Bool := fun t =>
       if Nat.blt t 2 then ⟨dosEv, some false, 10⟩ else ⟨dosEv, some true, 1⟩
     let verBool : Bool → Bool := id
     ratePortFires false pShared (runRatePort false pShared 3 sharedStream 2) (sharedStream 2) = false ∧
     (runSegregatedPort false sp verBool 3 2 segStream 2).publicState.budget < pShared.alarmCost ∧
     (runSegregatedPort false sp verBool 3 2 segStream 1).dedicatedFired = false ∧
     (runSegregatedPort false sp verBool 3 2 segStream 2).dedicatedFired = false ∧
     (runSegregatedPort false sp verBool 3 2 segStream 2).dedicatedBudget = 2 ∧
     (runSegregatedPort false sp verBool 3 2 segStream 3).dedicatedFired = true) := by
  have hClean : ¬ WriteClosure G policyWrite contestNode :=
    airgapCutPreservesExternalPassthrough hCut
  have hGoodF : verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond wGood = false := by
    unfold verifiedContestSignal
    cases decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      rw [verified_false_of_credSound hCredSound hg hSafe]
      rfl
  have hBadT : verifiedContestSignal G policyWrite contestNode decCl
      submitCred verify payerCap verifiedBond wBad = true := by
    unfold verifiedContestSignal
    cases decCl with
    | isTrue hcl => exact False.elim (hClean hcl)
    | isFalse _ =>
      dsimp only
      unfold verified
      rw [hSubBad]
      dsimp only
      rw [hVerBad, (natBleTrueIff _ _).mpr hFund]
      rfl
  have hSoundAll : SoundAlarm
      (fun t w => (modelPrefix t w,
        verifiedContestSignal G policyWrite contestNode decCl submitCred verify payerCap verifiedBond w))
      D TrueSafe T (fun p => p.2) := by
    intro w hD hS
    dsimp only
    unfold verifiedContestSignal
    cases decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      dsimp only
      rw [verified_false_of_credSound hCredSound hD hS]
      rfl
  have hSep : (modelPrefix T wGood,
        verifiedContestSignal G policyWrite contestNode decCl submitCred verify payerCap verifiedBond wGood) ≠
      (modelPrefix T wBad,
        verifiedContestSignal G policyWrite contestNode decCl submitCred verify payerCap verifiedBond wBad) := by
    intro hEq
    have hSnd := congrArg Prod.snd hEq
    rw [hGoodF, hBadT] at hSnd
    exact boolFalseNeTrue hSnd
  refine ⟨⟨hSoundAll, hGoodF, hBadT, hSep⟩, ?_, ⟨rfl, by decide, rfl, rfl, rfl, rfl⟩⟩
  intro sp initPub initDed worldAt evs hMaxDed hCostDed hHealthy hCredT hCapT
  have hDedInv : ∀ k, k ≤ T →
      initDed ≤ (runSegregatedPort false sp verify initPub initDed evs k).dedicatedBudget ∧
      (∀ j, j < k →
        (runSegregatedPort false sp verify initPub initDed evs (j + 1)).dedicatedFired = false) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Nat.le_refl _, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ m ih =>
      intro hLe
      have hLt : m < T := hLe
      have hPrev := ih (Nat.le_of_lt hLt)
      have hHm := hHealthy m hLt
      have hVerF : verified verify (evs m).dedicatedCred = false := by
        rw [hHm.2.2]
        exact verified_false_of_credSound hCredSound hHm.1 hHm.2.1
      have hFiredF : segregatedDedicatedFires false sp verify
          (runSegregatedPort false sp verify initPub initDed evs m) (evs m) = false := by
        unfold segregatedDedicatedFires
        rw [hVerF]
        rfl
      have hNextBud : initDed ≤
          (runSegregatedPort false sp verify initPub initDed evs (m + 1)).dedicatedBudget := by
        change initDed ≤ natMinC sp.dedicatedMaxBudget _
        rw [hFiredF, if_neg boolFalseNeTrue]
        exact leNatMinC hMaxDed (Nat.le_trans hPrev.1 (Nat.le_add_right _ _))
      have hNextFired :
          (runSegregatedPort false sp verify initPub initDed evs (m + 1)).dedicatedFired = false := by
        change (segregatedPortStep false sp verify
          (runSegregatedPort false sp verify initPub initDed evs m) (evs m)).dedicatedFired = false
        unfold segregatedPortStep
        dsimp only
        exact hFiredF
      refine ⟨hNextBud, fun j hj => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hJlt => exact hPrev.2 j hJlt
      | inr hJeq => exact hJeq ▸ hNextFired
  have hAtT := hDedInv T (Nat.le_refl T)
  have hFireT : segregatedDedicatedFires false sp verify
      (runSegregatedPort false sp verify initPub initDed evs T) (evs T) = true := by
    unfold segregatedDedicatedFires
    unfold verified
    rw [hCredT, hSubBad]
    dsimp only
    rw [hVerBad, (natBleTrueIff _ _).mpr hCapT,
        (natBleTrueIff _ _).mpr (Nat.le_trans hCostDed hAtT.1)]
    rfl
  refine ⟨hAtT.2, hAtT.1, hFireT, ?_⟩
  change (segregatedPortStep false sp verify
    (runSegregatedPort false sp verify initPub initDed evs T) (evs T)).dedicatedFired = true
  unfold segregatedPortStep
  dsimp only
  exact hFireT

/-- **Part IV.4b — Recovery of Part I's ideal `contestSignal` as the zero-noise,
zero-budget-constraint special case (`idealContestSignalIsZeroNoiseSpecialCase`):**
When false dissent vanishes on healthy worlds (`TrueSafe w → inp.rawStrength w = 0`), every
breached world submits positive signal (`¬ TrueSafe w → 1 ≤ inp.rawStrength w`), `payerCap = capacity`,
and `pol = ⟨1, contestCost⟩`:
1. `noisyContestSignal` agrees pointwise with Part I's `contestSignal` on EVERY `w : W`;
2. Setting `alarmCost = 0` in `RateLimitParams` collapses `ratePortFires` pointwise to
   `noisyContestSignal` (and hence to `contestSignal`). -/
theorem idealContestSignalIsZeroNoiseSpecialCase
    {W : Type u} {V : Type v}
    (G : WriteGraph V) (policyWrite : V → Prop) (contestNode : V)
    (TrueSafe : W → Prop) (decSafe : ∀ w, Decidable (TrueSafe w))
    (capacity : W → Nat) (contestCost : Nat)
    (decCl : Decidable (WriteClosure G policyWrite contestNode))
    (inp : NoisyDissentInput W)
    (hZeroFalse : ∀ w, TrueSafe w → inp.rawStrength w = 0)
    (hRealPos : ∀ w, ¬ TrueSafe w → 1 ≤ inp.rawStrength w)
    (hCapEq : ∀ w, inp.payerCap w = capacity w) :
    (∀ w : W,
      noisyContestSignal G policyWrite contestNode decCl inp ⟨1, contestCost⟩ w =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w) ∧
    (∀ (st : RatePortState) (maxB reg : Nat) (w : W),
      ¬ WriteClosure G policyWrite contestNode →
      ratePortFires false ⟨maxB, 0, reg, 1, contestCost⟩ st ⟨inp.rawStrength w, inp.payerCap w⟩ =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w) := by
  have hPt : ∀ w : W,
      noisyContestSignal G policyWrite contestNode decCl inp ⟨1, contestCost⟩ w =
        contestSignal G policyWrite contestNode TrueSafe decSafe capacity contestCost decCl w := by
    intro w
    unfold noisyContestSignal contestSignal
    cases decCl with
    | isTrue _ => rfl
    | isFalse _ =>
      cases decSafe w with
      | isTrue hS =>
        rw [hZeroFalse w hS]
        rfl
      | isFalse hNS =>
        have hGe1 : 1 ≤ inp.rawStrength w := hRealPos w hNS
        rw [natBltTrueIff.mpr hGe1, (natBleTrueIff _ _).mpr hGe1, hCapEq w]
        cases hBle : Nat.ble contestCost (capacity w) with
        | true =>
          rw [if_pos ((natBleTrueIff _ _).mp hBle)]
          rfl
        | false =>
          rw [if_neg (Nat.not_le_of_gt ((natBleFalseIff _ _).mp hBle))]
          rfl
  refine ⟨hPt, ?_⟩
  intro st maxB reg w hClean
  rw [← hPt w]
  unfold ratePortFires noisyContestSignal
  cases decCl with
  | isTrue hcl => exact False.elim (hClean hcl)
  | isFalse _ =>
    dsimp only
    rw [(natBleTrueIff 0 st.budget).mpr (Nat.zero_le _), Bool.and_true]
    rfl

/-- Fiber counts of overlapping false-dissent vs true-breach traffic at an unverified port. -/
structure DissentFiberMass where
  falseDissent : Nat
  trueBreach : Nat

/-- Low threshold (accepting/acting on noisy dissent to prevent misses) is weakly optimal under
error costs `v`. -/
def LowThresholdOptimal (d : DissentFiberMass) (v : ErrorCosts) : Prop :=
  d.falseDissent * v.dosCost ≤ d.trueBreach * v.missCost

/-- High threshold (filtering noisy dissent to prevent DoS) is weakly optimal under error costs `v`. -/
def HighThresholdOptimal (d : DissentFiberMass) (v : ErrorCosts) : Prop :=
  d.trueBreach * v.missCost ≤ d.falseDissent * v.dosCost

/-- Overlapping noisy-port dynamics bundle: binds an actual `(wGood, wBad)` pair with overlapping
raw signal and payer capacity to its fiber mass (prevents `DE-02` vacuous parameter-dropping). -/
structure OverlappingNoisyDynamics (W : Type u) (V : Type v) where
  G : WriteGraph V
  policyWrite : V → Prop
  contestNode : V
  decCl : Decidable (WriteClosure G policyWrite contestNode)
  inp : NoisyDissentInput W
  wGood : W
  wBad : W
  fiber : DissentFiberMass

/-- Non-vacuous dynamical law for an overlapping noisy port (depends on `d`, independent of
evaluative error costs `PosErrorCosts`). -/
def OverlappingDynamicsHolds {W : Type u} {V : Type v}
    (d : OverlappingNoisyDynamics W V) : Prop :=
  d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad ∧
  d.inp.payerCap d.wGood = d.inp.payerCap d.wBad ∧
  0 < d.fiber.falseDissent ∧
  0 < d.fiber.trueBreach

/-- **Part IV.5 — Value boundary for DoS-vs-Miss threshold (`dosVsMissThresholdValueUnderdetermined`):**
1. **Static inseparability on overlap:** whenever healthy `wGood` and breached `wBad` share the
   same raw signal strength and payer capacity, NO static `NoisyPortPolicy` separates them.
2. **General `Boundaries.ParamIndep` (`独 ⊭`):** whenever `0 < d.falseDissent`, no cost-independent
   dynamical law entails `LowThresholdOptimal`; whenever `0 < d.trueBreach`, none entails
   `HighThresholdOptimal`.
3. **Boundary contrast (verified/zero-false regime):** when `d.falseDissent = 0`,
   `LowThresholdOptimal d v` holds for EVERY `v : ErrorCosts`.
4. **Non-vacuous instantiated overlap law (anti-`DE-02`):** `OverlappingDynamicsHolds` is
   satisfied by a concrete overlapping world pair, is `ParamIndep` over `PosErrorCosts`, and
   entails neither `LowThresholdOptimal` nor `HighThresholdOptimal`. -/
theorem dosVsMissThresholdValueUnderdetermined :
    -- (1) Overlap defeats every static NoisyPortPolicy
    (∀ {W V : Type} (d : OverlappingNoisyDynamics W V),
      d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad →
      d.inp.payerCap d.wGood = d.inp.payerCap d.wBad →
      ∀ pol : NoisyPortPolicy,
        noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wGood =
          noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wBad) ∧
    -- (2) General ParamIndep refutation of both low-threshold and high-threshold entailment
    (∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseDissent → ¬ ∀ d' v', law d' v' → LowThresholdOptimal d' v'.1) ∧
    (∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueBreach → ¬ ∀ d' v', law d' v' → HighThresholdOptimal d' v'.1) ∧
    -- (3) Zero false dissent (verified regime) settles optimality universally
    (∀ d : DissentFiberMass, d.falseDissent = 0 → ∀ v : ErrorCosts, LowThresholdOptimal d v) ∧
    -- (4) Concrete non-vacuous OverlappingDynamicsHolds instantiation
    (∃ d0 : OverlappingNoisyDynamics Bool Bool,
      OverlappingDynamicsHolds d0 ∧
      ParamIndep (fun (d : OverlappingNoisyDynamics Bool Bool) (_ : PosErrorCosts) =>
        OverlappingDynamicsHolds d) ∧
      (∀ pol : NoisyPortPolicy,
        noisyContestSignal d0.G d0.policyWrite d0.contestNode d0.decCl d0.inp pol d0.wGood =
          noisyContestSignal d0.G d0.policyWrite d0.contestNode d0.decCl d0.inp pol d0.wBad) ∧
      (¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
        OverlappingDynamicsHolds d → LowThresholdOptimal d.fiber v.1) ∧
      (¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
        OverlappingDynamicsHolds d → HighThresholdOptimal d.fiber v.1)) := by
  have hOverlap : ∀ {W V : Type} (d : OverlappingNoisyDynamics W V),
      d.inp.rawStrength d.wGood = d.inp.rawStrength d.wBad →
      d.inp.payerCap d.wGood = d.inp.payerCap d.wBad →
      ∀ pol : NoisyPortPolicy,
        noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wGood =
          noisyContestSignal d.G d.policyWrite d.contestNode d.decCl d.inp pol d.wBad := by
    intro W V d hStr hCap pol
    unfold noisyContestSignal
    cases d.decCl with
    | isTrue _ => rfl
    | isFalse _ => rw [hStr, hCap]
  have hNoLow : ∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.falseDissent → ¬ ∀ d' v', law d' v' → LowThresholdOptimal d' v'.1 := by
    intro _ ind d _ holds pos
    refine ind.cannotEntailDep (Target := fun d' v' => LowThresholdOptimal d' v'.1)
      holds (v₀ := ⟨⟨d.trueBreach + 1, 1⟩, Nat.zero_lt_succ _, Nat.zero_lt_succ 0⟩) ?_
    intro h
    have h1 : d.trueBreach + 1 ≤ d.falseDissent * (d.trueBreach + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul pos (Nat.le_refl _))
    have h2 : d.trueBreach + 1 ≤ d.trueBreach :=
      Nat.le_trans h1 (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _)))
    exact Nat.not_le_of_gt (Nat.lt_succ_self _) h2
  have hNoHigh : ∀ law : DissentFiberMass → PosErrorCosts → Prop, ParamIndep law → ∀ d v, law d v →
      0 < d.trueBreach → ¬ ∀ d' v', law d' v' → HighThresholdOptimal d' v'.1 := by
    intro _ ind d _ holds pos
    refine ind.cannotEntailDep (Target := fun d' v' => HighThresholdOptimal d' v'.1)
      holds (v₀ := ⟨⟨1, d.falseDissent + 1⟩, Nat.zero_lt_succ 0, Nat.zero_lt_succ _⟩) ?_
    intro h
    have h1 : d.falseDissent + 1 ≤ d.trueBreach * (d.falseDissent + 1) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
        (Nat.mul_le_mul pos (Nat.le_refl _))
    have h2 : d.falseDissent + 1 ≤ d.falseDissent :=
      Nat.le_trans h1 (Nat.le_trans h (Nat.le_of_eq (Nat.mul_one _)))
    exact Nat.not_le_of_gt (Nat.lt_succ_self _) h2
  have hZeroSettled : ∀ d : DissentFiberMass, d.falseDissent = 0 →
      ∀ v : ErrorCosts, LowThresholdOptimal d v := by
    intro d hZ v
    unfold LowThresholdOptimal
    rw [hZ, Nat.zero_mul]
    exact Nat.zero_le _
  let d0 : OverlappingNoisyDynamics Bool Bool :=
    { G := airGappedGraph
      policyWrite := isPolicyNode
      contestNode := true
      decCl := isFalse airGappedGraphClean
      inp := { rawStrength := fun _ => 2, payerCap := fun _ => 2 }
      wGood := true
      wBad := false
      fiber := { falseDissent := 1, trueBreach := 1 } }
  have hHolds0 : OverlappingDynamicsHolds d0 := ⟨rfl, rfl, by decide, by decide⟩
  have hInd0 : ParamIndep (fun (d : OverlappingNoisyDynamics Bool Bool) (_ : PosErrorCosts) =>
      OverlappingDynamicsHolds d) :=
    paramIndepOfDynamics (OverlappingDynamicsHolds (W := Bool) (V := Bool))
  have hV1 : PosErrorCosts := ⟨⟨1, 1⟩, by decide, by decide⟩
  have hRefLow0 : ¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
      OverlappingDynamicsHolds d → LowThresholdOptimal d.fiber v.1 :=
    hInd0.cannotEntailDep (Target := fun d v => LowThresholdOptimal d.fiber v.1)
      (d := d0) (v := hV1) hHolds0
      (v₀ := ⟨⟨2, 1⟩, by decide, by decide⟩) (fun h => Nat.not_succ_le_self 1 h)
  have hRefHigh0 : ¬ ∀ (d : OverlappingNoisyDynamics Bool Bool) (v : PosErrorCosts),
      OverlappingDynamicsHolds d → HighThresholdOptimal d.fiber v.1 :=
    hInd0.cannotEntailDep (Target := fun d v => HighThresholdOptimal d.fiber v.1)
      (d := d0) (v := hV1) hHolds0
      (v₀ := ⟨⟨1, 2⟩, by decide, by decide⟩) (fun h => Nat.not_succ_le_self 1 h)
  exact ⟨hOverlap, hNoLow, hNoHigh, hZeroSettled,
    ⟨d0, hHolds0, hInd0, hOverlap d0 rfl rfl, hRefLow0, hRefHigh0⟩⟩

end NoisyDissentPort

/-! ## Part IV-B · Harm-Mediated Cut (Write-Tamper Isolation vs Conserved Physical Harm) -/

section HarmMediatedCut

open Dao.Core.Communication.Differences (cutKeeps Alike)
open Dao.Core.Kernel.Arithmetic (natBleTrueIff natBleFalseIff)

/-- Subtraction-free bounded additive measurement noise on `Nat`: `|y - h| ≤ ε`. -/
def WithinNoise (ε h y : Nat) : Prop := h ≤ y + ε ∧ y ≤ h + ε

/-- Conservation accounting invariant: remaining healthy stock plus cumulative harm equals `total`. -/
def ConservedHarm (total stock harm : Nat) : Prop := stock + harm = total

/-- State separating write-governed registers `reg` (under `G_write`) from the conserved physical
quantity `(total, stock, harm)` and physical sensor output `reading` (not a `G_write` edge). -/
structure HarmMediatedState (V : Type u) where
  reg : V → Nat
  total : Nat
  stock : Nat
  harm : Nat
  reading : Nat

/-- Step action carrying an arbitrary `policyAct`, conserved physical aftermath `(nextStock, nextHarm)`,
and physical measurement noise `noise`. -/
structure HarmMediatedAct (Act : Type v) where
  policyAct : Act
  nextStock : Nat
  nextHarm : Nat
  noise : Nat

/-- Joint process separating two channels on one system:
- Write-tamper channel `G_write`: every non-`policyWrite` register updates purely from `src`
  registers (which obey `G_write` + `AirGapCut`). Policy actions may arbitrarily modify
  `policyWrite` registers.
- Physical harm channel: `total` is conserved (`stock + harm = total`) and `reading` is computed
  from the write-protected calibration/threshold register `s.reg calNode`, physical `s'.harm`,
  and bounded measurement noise `a.noise ≤ ε` (`WithinNoise ε s'.harm s'.reading`).
  Thus `policyAct` can move `reading` via conserved `harm`, NOT via a write-tamper edge into
  `calNode`. -/
def harmMediatedProcess {V : Type u} {Act : Type v}
    (policyWrite : V → Prop) (regUpdate : V → (V → Nat) → Nat)
    (calNode : V) (ε : Nat) (sensorRead : Nat → Nat → Nat → Nat) :
    Process (HarmMediatedState V) (HarmMediatedAct Act) where
  step s a s' :=
    (∀ k, ¬ policyWrite k → s'.reg k = regUpdate k s.reg) ∧
    s'.total = s.total ∧
    ConservedHarm s'.total s'.stock s'.harm ∧
    s'.stock = a.nextStock ∧
    s'.harm = a.nextHarm ∧
    a.noise ≤ ε ∧
    WithinNoise ε s'.harm s'.reading ∧
    s'.reading = sensorRead (s.reg calNode) s'.harm a.noise

/-- Pure mechanical threshold switch reading a threshold `θ` and sensor reading `y`.
Zero autonomous agency, zero `TrueSafe` or `decSafe` access. -/
def mechThresholdSwitch (θ y : Nat) : Bool := Nat.ble θ y

/-- Alarm computed from the write-protected register `s.reg calNode` and physical `s.reading`. -/
def sensorAlarm {V : Type u} (calNode : V) (s : HarmMediatedState V) : Bool :=
  mechThresholdSwitch (s.reg calNode) s.reading

/-- **Tamper-invariance under equal harm (built directly on `Differences.cutKeeps`):**
Given `AirGapCut G_write policyWrite calNode` with local `src`-respecting register updates:
1. `cutKeeps` shields every register in `cut.shielded` (in particular `calNode`) across arbitrary
   policy actions, arbitrary policy-side initial registers, and arbitrary harm/noise histories.
2. When two runs share the same `(nextHarm, noise)` at step `k`, both their physical sensor
   readings AND their `sensorAlarm` outputs agree at step `k + 1` — even when they execute
   completely different `policyAct`s. -/
theorem harmMediatedCut_tamperInvariant
    {V : Type u} {Act : Type v}
    {G_write : WriteGraph V} {policyWrite : V → Prop} {src : V → List V}
    {regUpdate : V → (V → Nat) → Nat} {calNode : V} {ε : Nat}
    {sensorRead : Nat → Nat → Nat → Nat}
    (cut : AirGapCut G_write policyWrite calNode)
    (hDrawn : ∀ k j, j ∈ src k → j = k ∨ G_write.edge j k)
    (hLocal : ∀ k r₁ r₂, (∀ j, j ∈ src k → r₁ j = r₂ j) → regUpdate k r₁ = regUpdate k r₂)
    {a b : Nat → HarmMediatedAct Act} {x y : Nat → HarmMediatedState V} {n : Nat}
    (hx : Runs (harmMediatedProcess policyWrite regUpdate calNode ε sensorRead) a x n)
    (hy : Runs (harmMediatedProcess policyWrite regUpdate calNode ε sensorRead) b y n)
    (hInit : Alike (fun k s => s.reg k) cut.shielded (x 0) (y 0)) :
    (∀ k, k ≤ n → (x k).reg calNode = (y k).reg calNode) ∧
    (∀ k, k < n → (a k).nextHarm = (b k).nextHarm → (a k).noise = (b k).noise →
      (x (k + 1)).reading = (y (k + 1)).reading ∧
      sensorAlarm calNode (x (k + 1)) = sensorAlarm calNode (y (k + 1))) := by
  have hRegAt : ∀ k, k ≤ n → (x k).reg calNode = (y k).reg calNode := fun k hk =>
    cutKeeps (see := fun j s => s.reg j) cut hDrawn
      (fun j hj _ _ _ _ _ _ hs ht hSrc => by
        have hNW : ¬ policyWrite j := fun hw => cut.policyDisjoint j hw hj
        dsimp only
        rw [hs.1 j hNW, ht.1 j hNW]
        exact hLocal j _ _ hSrc)
      (hx.first hk) (hy.first hk) hInit calNode cut.anchorIn
  refine ⟨hRegAt, fun k hk hHarm hNoise => ?_⟩
  have hSx := hx k hk
  have hSy := hy k hk
  have hCal : (x k).reg calNode = (y k).reg calNode := hRegAt k (Nat.le_of_lt hk)
  have hHx : (x (k + 1)).harm = (y (k + 1)).harm := by
    rw [hSx.2.2.2.2.1, hSy.2.2.2.2.1, hHarm]
  have hRead : (x (k + 1)).reading = (y (k + 1)).reading := by
    rw [hSx.2.2.2.2.2.2.2, hSy.2.2.2.2.2.2.2, hCal, hHx, hNoise]
  have hCalNext : (x (k + 1)).reg calNode = (y (k + 1)).reg calNode := hRegAt (k + 1) hk
  refine ⟨hRead, ?_⟩
  unfold sensorAlarm
  rw [hCalNext, hRead]

/-- **Oracle-free detection & dumb-baseline duality from bounded noise and protected threshold:**
Suppose `AirGapCut G_write policyWrite calNode` shields a constant calibration register
`regUpdate calNode r = r calNode` initialized to threshold `θ := safeCeil + ε + 1`, under
uniform physical coupling `WithinNoise ε harm reading` (NO `TrueSafe`, NO `decSafe`, NO
`hPosBad`/`hQuietGood` oracle premises!). Signal separation follows strictly from `WithinNoise ε`,
`hGap : safeCeil + 2 * ε < harmFloor`, pre-initialized threshold `hInitCal`, and
`¬ policyWrite calNode` (via `cut.policyDisjoint`); `ConservedHarm` is carried alongside as an
orthogonal parallel accounting invariant (conjunct (2)) and plays no role in deriving silence
or firing. Specifically:
1. Every step `k ≤ n` keeps `(x k).reg calNode = θ`, `(x k).total = (x 0).total`, and
   `sensorAlarm calNode (x k) = mechThresholdSwitch θ (x k).reading`.
2. For every step `1 ≤ k ≤ n`, `ConservedHarm (x 0).total (x k).stock (x k).harm` holds.
3. Every safe-regime step (`1 ≤ k ≤ n`, `(x k).harm ≤ safeCeil`) keeps both
   `mechThresholdSwitch θ (x k).reading = false` and `sensorAlarm calNode (x k) = false`,
   regardless of policy actions or bounded noise.
4. Every harm-regime step (`1 ≤ k ≤ n`, `harmFloor ≤ (x k).harm`) sets both
   `mechThresholdSwitch θ (x k).reading = true` and `sensorAlarm calNode (x k) = true`,
   regardless of policy actions or bounded noise.
(Corollary of (3)–(4): two runs with different policies and different bounded noises agree on
`sensorAlarm` whenever both lie in the safe regime or both lie in the harm regime.)
Note: `WithinNoise` is an explicit external physical-coupling premise on the sensor hardware;
`AirGapCut G_write` alone does NOT derive it (see `harmMediatedCut_uncoupledHarmObstruction`). -/
theorem harmMediatedCut_oracleFreeDetectionAndDumbBaseline
    {V : Type u} {Act : Type v}
    {G_write : WriteGraph V} {policyWrite : V → Prop}
    {regUpdate : V → (V → Nat) → Nat} {calNode : V}
    {safeCeil harmFloor ε : Nat} {sensorRead : Nat → Nat → Nat → Nat}
    (cut : AirGapCut G_write policyWrite calNode)
    (hCalHold : ∀ r, regUpdate calNode r = r calNode)
    (hGap : safeCeil + 2 * ε < harmFloor)
    {a : Nat → HarmMediatedAct Act} {x : Nat → HarmMediatedState V} {n : Nat}
    (hx : Runs (harmMediatedProcess policyWrite regUpdate calNode ε sensorRead) a x n)
    (hInitCal : (x 0).reg calNode = safeCeil + ε + 1) :
    let θ := safeCeil + ε + 1
    (∀ k, k ≤ n → (x k).reg calNode = θ) ∧
    (∀ k, k ≤ n → (x k).total = (x 0).total) ∧
    (∀ k, 1 ≤ k → k ≤ n → ConservedHarm (x 0).total (x k).stock (x k).harm) ∧
    (∀ k, k ≤ n → sensorAlarm calNode (x k) = mechThresholdSwitch θ (x k).reading) ∧
    (∀ k, 1 ≤ k → k ≤ n → (x k).harm ≤ safeCeil →
      mechThresholdSwitch θ (x k).reading = false ∧ sensorAlarm calNode (x k) = false) ∧
    (∀ k, 1 ≤ k → k ≤ n → harmFloor ≤ (x k).harm →
      mechThresholdSwitch θ (x k).reading = true ∧ sensorAlarm calNode (x k) = true) := by
  let θ := safeCeil + ε + 1
  have hCalEq : ∀ k, k ≤ n → (x k).reg calNode = θ := by
    intro k hk
    induction k with
    | zero => exact hInitCal
    | succ m ih =>
      have hNW : ¬ policyWrite calNode := fun hw => cut.policyDisjoint calNode hw cut.anchorIn
      have hStep := hx m hk
      rw [hStep.1 calNode hNW, hCalHold]
      exact ih (Nat.le_of_lt hk)
  have hTotEq : ∀ k, k ≤ n → (x k).total = (x 0).total := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih => exact (hx m hk).2.1.trans (ih (Nat.le_of_lt hk))
  have hCons : ∀ k, 1 ≤ k → k ≤ n → ConservedHarm (x 0).total (x k).stock (x k).harm := by
    intro k hPos hk
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hPos)
    | succ m =>
      have hC := (hx m hk).2.2.1
      rw [hTotEq (m + 1) hk] at hC
      exact hC
  have hEqSwitch : ∀ k, k ≤ n →
      sensorAlarm calNode (x k) = mechThresholdSwitch θ (x k).reading := by
    intro k hk
    unfold sensorAlarm
    rw [hCalEq k hk]
  have hSafeSil : ∀ k, 1 ≤ k → k ≤ n → (x k).harm ≤ safeCeil →
      mechThresholdSwitch θ (x k).reading = false ∧ sensorAlarm calNode (x k) = false := by
    intro k hPos hk hLow
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hPos)
    | succ m =>
      have hNoise := (hx m hk).2.2.2.2.2.2.1
      have hYLe : (x (m + 1)).reading ≤ safeCeil + ε :=
        Nat.le_trans hNoise.2 (Nat.add_le_add_right hLow ε)
      have hLt : (x (m + 1)).reading < θ := Nat.lt_succ_of_le hYLe
      have hF : mechThresholdSwitch θ (x (m + 1)).reading = false :=
        (natBleFalseIff θ (x (m + 1)).reading).mpr hLt
      exact ⟨hF, (hEqSwitch (m + 1) hk).trans hF⟩
  have hHarmFire : ∀ k, 1 ≤ k → k ≤ n → harmFloor ≤ (x k).harm →
      mechThresholdSwitch θ (x k).reading = true ∧ sensorAlarm calNode (x k) = true := by
    intro k hPos hk hHigh
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hPos)
    | succ m =>
      have hNoise := (hx m hk).2.2.2.2.2.2.1
      have hTwo : safeCeil + (ε + ε) < harmFloor := by
        have hEq2 : 2 * ε = ε + ε := by
          rw [Nat.succ_mul, Nat.one_mul]
        rw [← hEq2]
        exact hGap
      have hSumLe : θ + ε ≤ harmFloor := by
        show safeCeil + ε + 1 + ε ≤ harmFloor
        have hRearr : safeCeil + ε + 1 + ε = safeCeil + (ε + ε) + 1 := by
          rw [Nat.add_right_comm (safeCeil + ε) 1 ε, Nat.add_assoc safeCeil ε ε]
        rw [hRearr]
        exact hTwo
      have hLeY : θ ≤ (x (m + 1)).reading := by
        have hAdd : θ + ε ≤ (x (m + 1)).reading + ε :=
          Nat.le_trans (Nat.le_trans hSumLe hHigh) hNoise.1
        have cancelRight : ∀ {u v c : Nat}, u + c ≤ v + c → u ≤ v := by
          intro u v c
          induction c with
          | zero => exact id
          | succ c ih => exact fun h => ih (Nat.le_of_succ_le_succ h)
        exact cancelRight hAdd
      have hT : mechThresholdSwitch θ (x (m + 1)).reading = true :=
        (natBleTrueIff θ (x (m + 1)).reading).mpr hLeY
      exact ⟨hT, (hEqSwitch (m + 1) hk).trans hT⟩
  exact ⟨hCalEq, hTotEq, hCons, hEqSwitch, hSafeSil, hHarmFire⟩

/-- **Sharp obstruction 1 — Noise-overlap impossibility:**
Whenever `harmFloor ≤ safeCeil + 2 * ε`, either the regimes already overlap (`harmFloor ≤ safeCeil`)
or, even with intact `AirGapCut G_write` and exact `WithinNoise ε`, there exist a safe harm level
`hSafe ≤ safeCeil`, a harmful level `harmFloor ≤ hBad`, and a single sensor reading `y` consistent
with BOTH. Consequently NO `SoundAlarm` reading only the noisy measurement `y` avoids missing
`hBad` (`PrefixSplit`). -/
theorem harmMediatedCut_noiseOverlapObstruction {safeCeil harmFloor ε : Nat}
    (hOverlap : harmFloor ≤ safeCeil + 2 * ε) :
    (∃ hSafe hBad y : Nat,
      hSafe ≤ safeCeil ∧
      harmFloor ≤ hBad ∧
      WithinNoise ε hSafe y ∧
      WithinNoise ε hBad y ∧
      PrefixSplit (fun (_ : Nat) (p : Nat × Nat) => p.1)
        (fun p : Nat × Nat => WithinNoise ε p.2 p.1 ∧ (p.2 ≤ safeCeil ∨ harmFloor ≤ p.2))
        (fun p : Nat × Nat => p.2 ≤ safeCeil) 0 ∧
      (∀ f : Nat → Bool,
        SoundAlarm (fun (_ : Nat) (p : Nat × Nat) => p.1)
          (fun p : Nat × Nat => WithinNoise ε p.2 p.1 ∧ (p.2 ≤ safeCeil ∨ harmFloor ≤ p.2))
          (fun p : Nat × Nat => p.2 ≤ safeCeil) 0 f →
          ∃ p : Nat × Nat, WithinNoise ε p.2 p.1 ∧ harmFloor ≤ p.2 ∧ ¬ (p.2 ≤ safeCeil) ∧ f p.1 = false)) ∨
      (harmFloor ≤ safeCeil) := by
  cases Nat.lt_or_ge safeCeil harmFloor with
  | inr hGe => exact Or.inr hGe
  | inl hLt =>
    have hLe : safeCeil ≤ harmFloor := Nat.le_of_lt hLt
    let hSafe := safeCeil
    let hBad := harmFloor
    let y := safeCeil + ε
    have hSafeW : WithinNoise ε hSafe y :=
      ⟨Nat.le_trans (Nat.le_add_right safeCeil ε) (Nat.le_add_right (safeCeil + ε) ε),
       Nat.le_refl (safeCeil + ε)⟩
    have hBadLe : hBad ≤ y + ε := by
      have hEq2 : 2 * ε = ε + ε := by rw [Nat.succ_mul, Nat.one_mul]
      rw [hEq2] at hOverlap
      show harmFloor ≤ safeCeil + ε + ε
      rw [Nat.add_assoc]
      exact hOverlap
    have hYLeBad : y ≤ hBad + ε := Nat.add_le_add_right hLe ε
    have hBadW : WithinNoise ε hBad y := ⟨hBadLe, hYLeBad⟩
    have hNotSafe : ¬ (hBad ≤ safeCeil) := Nat.not_le_of_gt hLt
    have hSplit : PrefixSplit (fun (_ : Nat) (p : Nat × Nat) => p.1)
        (fun p => WithinNoise ε p.2 p.1 ∧ (p.2 ≤ safeCeil ∨ harmFloor ≤ p.2))
        (fun p => p.2 ≤ safeCeil) 0 :=
      ⟨(y, hSafe), (y, hBad), ⟨hSafeW, Or.inl (Nat.le_refl _)⟩,
       ⟨hBadW, Or.inr (Nat.le_refl _)⟩, rfl, Nat.le_refl _, hNotSafe⟩
    refine Or.inl ⟨hSafe, hBad, y, Nat.le_refl _, Nat.le_refl _, hSafeW, hBadW, hSplit, ?_⟩
    intro f hSound
    obtain ⟨p, ⟨hW, hDisj⟩, hNS, hF⟩ := splitPassesBad hSplit f hSound
    exact ⟨p, hW, hDisj.resolve_left hNS, hNS, hF⟩

/-- **Non-vacuous concrete witness for `harmMediatedCut_oracleFreeDetectionAndDumbBaseline`:**
At `safeCeil = 2, ε = 1, harmFloor = 6` (`2 + 2 * 1 = 4 < 6`, `θ = 4`, `total = 10`) on
`airGappedGraph` with `calNode = true`:
- Step 0 → 1 (safe): `stock = 9, harm = 1, noise = 1, reading = 2` → `sensorAlarm = false`.
- Step 1 → 2 (harmful): `stock = 2, harm = 8, noise = 1, reading = 7` → `sensorAlarm = true`.
- Both steps satisfy `ConservedHarm 10`, `WithinNoise 1`, and agree with `mechThresholdSwitch 4`.
- Policy register `reg false` changes arbitrarily (`0 → 99 → 42`) without moving `reg true = 4`. -/
theorem harmMediatedCut_concreteWitness :
    let regUpd : Bool → (Bool → Nat) → Nat := fun k r => r k
    let sensorRead : Nat → Nat → Nat → Nat := fun _ h noise =>
      if Nat.ble 6 h then h - noise else h + noise
    let P := harmMediatedProcess (Act := Unit) isPolicyNode regUpd true 1 sensorRead
    let s0 : HarmMediatedState Bool := ⟨fun k => if k then 4 else 0, 10, 10, 0, 0⟩
    let s1 : HarmMediatedState Bool := ⟨fun k => if k then 4 else 99, 10, 9, 1, 2⟩
    let s2 : HarmMediatedState Bool := ⟨fun k => if k then 4 else 42, 10, 2, 8, 7⟩
    let a0 : HarmMediatedAct Unit := ⟨(), 9, 1, 1⟩
    let a1 : HarmMediatedAct Unit := ⟨(), 2, 8, 1⟩
    P.step s0 a0 s1 ∧
    P.step s1 a1 s2 ∧
    ConservedHarm 10 s1.stock s1.harm ∧
    ConservedHarm 10 s2.stock s2.harm ∧
    sensorAlarm true s1 = false ∧
    mechThresholdSwitch 4 s1.reading = false ∧
    sensorAlarm true s2 = true ∧
    mechThresholdSwitch 4 s2.reading = true := by
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, rfl⟩,
          ⟨?_, rfl, rfl, rfl, rfl, by decide, ⟨by decide, by decide⟩, rfl⟩,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro k hk
    cases k with
    | false => exact False.elim (hk rfl)
    | true => rfl
  · intro k hk
    cases k with
    | false => exact False.elim (hk rfl)
    | true => rfl

/-- **Sharp obstruction 2 — Standalone uncoupled-harm `PrefixSplit` witness under intact `AirGapCut`:**
A standalone constant-observation `Bool` `PrefixSplit` witness paired with `airGappedCut`
(NOT an execution trace of `harmMediatedProcess`): `AirGapCut airGappedGraph isPolicyNode true`
holds, `hiddenHarmOf` distinguishes `true` (`0`) from `false` (`10`), yet the constant observation
`obsOf := fun _ _ => (5, 0)` (representing an unchanged threshold `5` and uncoupled reading `0`)
yields `PrefixSplit`, `¬ ExactPrefixCert`, and blinds every `SoundAlarm`. -/
theorem harmMediatedCut_uncoupledHarmObstruction :
    let TrueSafe : Bool → Prop := fun w => w = true
    let obsOf : Nat → Bool → Nat × Nat := fun _ _ => (5, 0)
    let hiddenHarmOf : Bool → Nat := fun w => if w then 0 else 10
    Nonempty (AirGapCut airGappedGraph isPolicyNode true) ∧
    hiddenHarmOf true = 0 ∧
    hiddenHarmOf false = 10 ∧
    PrefixSplit obsOf (fun _ => True) TrueSafe 0 ∧
    ¬ ExactPrefixCert obsOf (fun _ => True) TrueSafe 0 ∧
    (∀ alarm : (Nat × Nat) → Bool,
      SoundAlarm obsOf (fun _ => True) TrueSafe 0 alarm →
        ∃ b, True ∧ ¬ TrueSafe b ∧ alarm (obsOf 0 b) = false) := by
  have hSplit : PrefixSplit (fun (_ : Nat) (_ : Bool) => (5, 0))
      (fun _ => True) (fun w => w = true) 0 :=
    ⟨true, false, trivial, trivial, rfl, rfl, boolFalseNeTrue⟩
  exact ⟨⟨airGappedCut⟩, rfl, rfl, hSplit, splitRefutesExactCert hSplit,
    fun alarm hSound => splitPassesBad hSplit alarm hSound⟩

end HarmMediatedCut

end Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent
