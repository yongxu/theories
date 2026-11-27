import Becoming.SeamLoop
import Becoming.CoreHelpers

/-!
# Shared Encounter: Mutual Capacity Creation, Failure Boundaries, Cadence, and `not_entails`

AI-written (27 November 2026). Pure `0`-axiom Lean 4 model compiled via `scratch_build.py`
against `Becoming.SeamLoop` and `Becoming.CoreHelpers` (`0` axioms, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `funext`, `0` `sorry`, `0` `private`, `0` `lemma`).

Models a two-round encounter between Participant A (affected person) and Participant B
(AI reviewer) under a strict 1-probe attention budget in Round 2:
1. **Solo & uniformity impossibility (`同则不继`):** Neither A alone, nor B alone, nor two
   identical copies `(rB, rB)` can decide their own fresh Round-2 mistake (`soloA_cannot_decide_errA2`,
   `soloB_cannot_decide_errB2`, `uniform_copy_cannot_decide_errB2`).
2. **Mere fact-pooling separation:** Pooling `(rA, rB)` in Round 1 catches 100% of Round-1
   discrepancies `err1`, yet leaves both A and B unable to decide Round-2 cases if no shared
   calibration returns (`pool_catches_err1_but_fails_round2`).
3. **Unilateral extraction vs. mutual encounter (`相成而复生其异`):** Returning calibration `m`
   only to B lets B decide 100% of `errB2` while A remains blind on `errA2`
   (`unilateral_helps_B_leaves_A_blind`); a genuine mutual encounter equips **both** A and B
   to decide their fresh Round-2 cases (`mutual_encounter_creates_both_capacities`).
4. **Where generative harmony itself fails:** Confounding/mimicry breaks clean calibration so even
   full `(rA, rB)` exchange fails on Round-2 cases (`confounded_encounter_fails`); and an
   encounter whose draw exceeds available headroom severs the sustaining reserve before Round 2
   (`overcostly_encounter_severs_substrate`).
5. **Alignment cadence wall:** Even with 100% mutual capacity creation, turning too late
   (`res0 < floor + totalTurnDraw` with `0 < floor`) collapses the reserve below its floor
   (`timely_turn_saves_vs_late_discovery_collapses`, `timely_vs_late_witness`).
6. **One-way dependent loss & `not_entails`:** Even with 100% mutual capacity creation AND timely
   self-preservation, a self-safe turn can still drain a one-way dependent below its floor
   (`mutual_timely_selfSafe_loses_dependent_vs_allSafe_keeps`), and no dynamical law entails
   unrestricted concern (`sharedEncounter_metaethical_firewall`).

## Rule 2 Boundary
These theorems hold strictly of the defined two-round Boolean transition and reserve models;
whether an actual human–AI encounter satisfies clean calibration, independent fresh targets, or
non-confounded observation is an empirical question, not a theorem.
-/

namespace Becoming

namespace SharedEncounter

/-! ## Part 1: Zero-Axiom Boolean & Arithmetic Helpers -/

def xorBool : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

/-- Round-1 discrepancy between Participant A (`rA`) and Participant B (`rB`). -/
def err1 (rA rB : Bool) : Bool := xorBool rA rB

/-- Clean Encounter-1 calibration: Round-1 discrepancy identifies persistent mechanism `m`. -/
def CleanCalib (m rA rB : Bool) : Prop := xorBool rA rB = m

/-- Fresh Round-2 mistake indicator for A under mechanism `m` and 2-feature case `(a0, a1)`. -/
def errA2 (m a0 a1 : Bool) : Bool := if m then a1 else a0

/-- Fresh Round-2 mistake indicator for B under mechanism `m` and 2-feature case `(b0, b1)`. -/
def errB2 (m b0 b1 : Bool) : Bool := if m then b1 else b0

/-- Local 1-probe Round-2 policy reading `Info`, choosing which feature (`false` = bit 0, `true` = bit 1)
to inspect, and returning a boolean verdict from `(info, probedBit)`. -/
structure ProbePolicy (Info : Type) where
  chooseProbe : Info → Bool
  decide : Info → Bool → Bool

def runProbe {Info : Type} (pol : ProbePolicy Info) (info : Info) (x0 x1 : Bool) : Bool :=
  pol.decide info (if pol.chooseProbe info then x1 else x0)

theorem nat_le_sub_of_add_le : ∀ {a b c : Nat}, a + b ≤ c → a ≤ c - b
  | _, 0, _, h => h
  | _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a, b + 1, c + 1, h =>
      let step : a + b + 1 ≤ c + 1 := (Nat.add_assoc a b 1).symm ▸ h
      let subLe : a + b ≤ c := Nat.le_of_succ_le_succ step
      (Nat.succ_sub_succ c b).symm ▸ nat_le_sub_of_add_le subLe

theorem nat_sub_lt_of_lt_add : ∀ {a b c : Nat}, 0 < b → a < b + c → a - c < b
  | _, _, 0, _, h => h
  | 0, b' + 1, c' + 1, _, _ => (Nat.zero_sub (c' + 1)).symm ▸ Nat.zero_lt_succ b'
  | a' + 1, b' + 1, c' + 1, hb, h =>
      let step : a' + 1 < ((b' + 1) + c') + 1 := (Nat.add_assoc (b' + 1) c' 1).symm ▸ h
      let subLt : a' < (b' + 1) + c' := Nat.lt_of_succ_lt_succ step
      (Nat.succ_sub_succ a' c').symm ▸ nat_sub_lt_of_lt_add hb subLt

theorem nat_sub_lt_of_lt_add_left {a b c : Nat} (hb : 0 < b) (h : a < b + c) : a - c < b :=
  nat_sub_lt_of_lt_add hb h

/-! ## Part 2: Solo & Uniformity Impossibility via `SeamLoop.agree_refutes_factorizing_cert` -/

/-- No local 1-probe policy reading only `rA` can decide `errA2` across all clean worlds. -/
theorem soloA_cannot_decide_errA2 (pol : ProbePolicy Bool) :
    ¬ (∀ m rA rB a0 a1, CleanCalib m rA rB → runProbe pol rA a0 a1 = errA2 m a0 a1) := by
  intro hAll
  let W := Bool × Bool × Bool × Bool
  let obsOf : W → Bool × Bool := fun w =>
    (w.1, if pol.chooseProbe w.1 then w.2.2.2 else w.2.2.1)
  let agree : W → W → Prop := fun w1 w2 => obsOf w1 = obsOf w2
  let propErr : W → Prop := fun w => errA2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2 = true
  let cert : W → Prop := fun w => runProbe pol w.1 w.2.2.1 w.2.2.2 = true
  have hResp : ∀ w1 w2, agree w1 w2 → cert w1 → cert w2 := by
    intro w1 w2 hAg hc1
    change obsOf w1 = obsOf w2 at hAg
    have hrA := congrArg Prod.fst hAg
    have hBit := congrArg Prod.snd hAg
    dsimp only [obsOf] at hrA hBit
    dsimp only [cert, runProbe] at hc1 ⊢
    rw [hBit, hrA] at hc1
    exact hc1
  have hSound : ∀ w : W, cert w → propErr w := by
    intro w hcw
    have heq : runProbe pol w.1 w.2.2.1 w.2.2.2 = errA2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2 :=
      hAll (xorBool w.1 w.2.1) w.1 w.2.1 w.2.2.1 w.2.2.2 rfl
    dsimp only [cert] at hcw
    dsimp only [propErr]
    rw [← heq]
    exact hcw
  have hComp : ∀ w : W, propErr w → cert w := by
    intro w hw
    have heq : runProbe pol w.1 w.2.2.1 w.2.2.2 = errA2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2 :=
      hAll (xorBool w.1 w.2.1) w.1 w.2.1 w.2.2.1 w.2.2.2 rfl
    dsimp only [propErr] at hw
    dsimp only [cert]
    rw [heq]
    exact hw
  cases hProbe : pol.chooseProbe false with
  | false =>
    let w1 : W := (false, true, false, true)
    let w2 : W := (false, true, false, false)
    have hAg : agree w1 w2 := by
      dsimp only [agree, obsOf, w1, w2]
      rw [hProbe]
      rfl
    have hYes : propErr w1 := rfl
    have hNo : ¬ propErr w2 := fun h => Bool.noConfusion h
    have hBus := SeamLoop.agree_refutes_factorizing_cert (PropU := propErr) hAg hYes hNo cert hResp
    exact hBus.2.2 ⟨hComp, hSound⟩
  | true =>
    let w1 : W := (false, false, true, false)
    let w2 : W := (false, false, false, false)
    have hAg : agree w1 w2 := by
      dsimp only [agree, obsOf, w1, w2]
      rw [hProbe]
      rfl
    have hYes : propErr w1 := rfl
    have hNo : ¬ propErr w2 := fun h => Bool.noConfusion h
    have hBus := SeamLoop.agree_refutes_factorizing_cert (PropU := propErr) hAg hYes hNo cert hResp
    exact hBus.2.2 ⟨hComp, hSound⟩

/-- No local 1-probe policy reading only `rB` can decide `errB2` across all clean worlds. -/
theorem soloB_cannot_decide_errB2 (pol : ProbePolicy Bool) :
    ¬ (∀ m rA rB b0 b1, CleanCalib m rA rB → runProbe pol rB b0 b1 = errB2 m b0 b1) := by
  intro hAll
  let W := Bool × Bool × Bool × Bool
  let obsOf : W → Bool × Bool := fun w =>
    (w.2.1, if pol.chooseProbe w.2.1 then w.2.2.2 else w.2.2.1)
  let agree : W → W → Prop := fun w1 w2 => obsOf w1 = obsOf w2
  let propErr : W → Prop := fun w => errB2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2 = true
  let cert : W → Prop := fun w => runProbe pol w.2.1 w.2.2.1 w.2.2.2 = true
  have hResp : ∀ w1 w2, agree w1 w2 → cert w1 → cert w2 := by
    intro w1 w2 hAg hc1
    change obsOf w1 = obsOf w2 at hAg
    have hrB := congrArg Prod.fst hAg
    have hBit := congrArg Prod.snd hAg
    dsimp only [obsOf] at hrB hBit
    dsimp only [cert, runProbe] at hc1 ⊢
    rw [hBit, hrB] at hc1
    exact hc1
  have hSound : ∀ w : W, cert w → propErr w := by
    intro w hcw
    have heq := hAll (xorBool w.1 w.2.1) w.1 w.2.1 w.2.2.1 w.2.2.2 rfl
    dsimp only [cert] at hcw
    dsimp only [propErr]
    rw [← heq]
    exact hcw
  have hComp : ∀ w : W, propErr w → cert w := by
    intro w hw
    have heq := hAll (xorBool w.1 w.2.1) w.1 w.2.1 w.2.2.1 w.2.2.2 rfl
    dsimp only [propErr] at hw
    dsimp only [cert]
    rw [heq]
    exact hw
  cases hProbe : pol.chooseProbe false with
  | false =>
    let w1 : W := (true, false, false, true)
    let w2 : W := (true, false, false, false)
    have hAg : agree w1 w2 := by
      dsimp only [agree, obsOf, w1, w2]
      rw [hProbe]
      rfl
    have hYes : propErr w1 := rfl
    have hNo : ¬ propErr w2 := fun h => Bool.noConfusion h
    exact (SeamLoop.agree_refutes_factorizing_cert (PropU := propErr) hAg hYes hNo cert hResp).2.2
      ⟨hComp, hSound⟩
  | true =>
    let w1 : W := (false, false, true, false)
    let w2 : W := (false, false, false, false)
    have hAg : agree w1 w2 := by
      dsimp only [agree, obsOf, w1, w2]
      rw [hProbe]
      rfl
    have hYes : propErr w1 := rfl
    have hNo : ¬ propErr w2 := fun h => Bool.noConfusion h
    exact (SeamLoop.agree_refutes_factorizing_cert (PropU := propErr) hAg hYes hNo cert hResp).2.2
      ⟨hComp, hSound⟩

/-- Uniformity fails (`同则不继`): two identical copies `(rB, rB)` cannot decide `errB2`. -/
theorem uniform_copy_cannot_decide_errB2 (pol : ProbePolicy (Bool × Bool)) :
    ¬ (∀ m rA rB b0 b1, CleanCalib m rA rB → runProbe pol (rB, rB) b0 b1 = errB2 m b0 b1) := by
  intro hAll
  let soloPol : ProbePolicy Bool := ⟨fun b => pol.chooseProbe (b, b), fun b bit => pol.decide (b, b) bit⟩
  exact soloB_cannot_decide_errB2 soloPol fun m rA rB b0 b1 hCal => hAll m rA rB b0 b1 hCal

/-! ## Part 3: Mere Fact-Pooling vs. Unilateral Extraction vs. Mutual Encounter -/

def poolRound1 (rA rB : Bool) : Bool := xorBool rA rB

/-- Pooling `(rA, rB)` solves Round 1 (`err1`) completely, yet without calibration return both A and B
still fail Round 2. -/
theorem pool_catches_err1_but_fails_round2 :
    (∀ rA rB, poolRound1 rA rB = err1 rA rB) ∧
    (∀ polA : ProbePolicy Bool,
      ¬ (∀ m rA rB a0 a1, CleanCalib m rA rB → runProbe polA rA a0 a1 = errA2 m a0 a1)) ∧
    (∀ polB : ProbePolicy Bool,
      ¬ (∀ m rA rB b0 b1, CleanCalib m rA rB → runProbe polB rB b0 b1 = errB2 m b0 b1)) :=
  ⟨fun _ _ => rfl, soloA_cannot_decide_errA2, soloB_cannot_decide_errB2⟩

def mutualPolicy : ProbePolicy Bool :=
  ⟨fun m => m, fun _ bit => bit⟩

theorem mutualPolicy_correct (m x0 x1 : Bool) :
    runProbe mutualPolicy m x0 x1 = (if m then x1 else x0) := by
  cases m <;> rfl

/-- Mutual encounter (`相成而复生其异`): returning calibration `mReturned := xorBool rA rB` equips
both Participant A and Participant B to decide their independent fresh Round-2 cases. -/
theorem mutual_encounter_creates_both_capacities :
    ∀ m rA rB a0 a1 b0 b1, CleanCalib m rA rB →
      let mReturned := xorBool rA rB
      runProbe mutualPolicy mReturned a0 a1 = errA2 m a0 a1 ∧
      runProbe mutualPolicy mReturned b0 b1 = errB2 m b0 b1 := by
  intro m rA rB a0 a1 b0 b1 hCal
  have h1 : runProbe mutualPolicy (xorBool rA rB) a0 a1 = errA2 m a0 a1 := by
    dsimp only [CleanCalib] at hCal
    rw [hCal]
    exact mutualPolicy_correct m a0 a1
  have h2 : runProbe mutualPolicy (xorBool rA rB) b0 b1 = errB2 m b0 b1 := by
    dsimp only [CleanCalib] at hCal
    rw [hCal]
    exact mutualPolicy_correct m b0 b1
  exact ⟨h1, h2⟩

/-- Unilateral extraction: B receives `mReturned` and succeeds 100% on `errB2`, while A (reading only
`rA`) remains provably unable to decide `errA2`. -/
theorem unilateral_helps_B_leaves_A_blind :
    (∀ m rA rB b0 b1, CleanCalib m rA rB →
      runProbe mutualPolicy (xorBool rA rB) b0 b1 = errB2 m b0 b1) ∧
    (∀ polA : ProbePolicy Bool,
      ¬ (∀ m rA rB a0 a1, CleanCalib m rA rB → runProbe polA rA a0 a1 = errA2 m a0 a1)) :=
  ⟨fun m rA rB b0 b1 hCal => (mutual_encounter_creates_both_capacities m rA rB false false b0 b1 hCal).2,
   soloA_cannot_decide_errA2⟩

/-! ## Part 4: Where `和实生物` Itself Fails (Confounding & Over-Costly Encounter) -/

/-- Under confounded/mimicked calibration (`m` and `(rA, rB)` decoupled), no policy reading `(rA, rB)`
can decide `errA2` or `errB2`. -/
theorem confounded_encounter_fails (pol : ProbePolicy (Bool × Bool)) :
    ¬ (∀ m rA rB a0 a1, runProbe pol (rA, rB) a0 a1 = errA2 m a0 a1) ∧
    ¬ (∀ m rA rB b0 b1, runProbe pol (rA, rB) b0 b1 = errB2 m b0 b1) := by
  let W := Bool × Bool × Bool × Bool × Bool
  let obsOf : W → (Bool × Bool) × Bool := fun w =>
    ((w.2.1, w.2.2.1), if pol.chooseProbe (w.2.1, w.2.2.1) then w.2.2.2.2 else w.2.2.2.1)
  let agree : W → W → Prop := fun w1 w2 => obsOf w1 = obsOf w2
  let cert : W → Prop := fun w => runProbe pol (w.2.1, w.2.2.1) w.2.2.2.1 w.2.2.2.2 = true
  have hResp : ∀ w1 w2, agree w1 w2 → cert w1 → cert w2 := by
    intro w1 w2 hAg hc1
    change obsOf w1 = obsOf w2 at hAg
    have hPair := congrArg Prod.fst hAg
    have hBit := congrArg Prod.snd hAg
    dsimp only [obsOf] at hPair hBit
    dsimp only [cert, runProbe] at hc1 ⊢
    rw [hBit, hPair] at hc1
    exact hc1
  let errPropA : W → Prop := fun w => errA2 w.1 w.2.2.2.1 w.2.2.2.2 = true
  have hFailA : ¬ (∀ m rA rB a0 a1, runProbe pol (rA, rB) a0 a1 = errA2 m a0 a1) := by
    intro hAll
    have hSound : ∀ w : W, cert w → errPropA w := by
      intro w hcw
      have heq := hAll w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      dsimp only [cert] at hcw
      dsimp only [errPropA]
      rw [← heq]
      exact hcw
    have hComp : ∀ w : W, errPropA w → cert w := by
      intro w hw
      have heq := hAll w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      dsimp only [errPropA] at hw
      dsimp only [cert]
      rw [heq]
      exact hw
    let w1 : W := (false, false, true, true, false)
    let w2 : W := (true, false, true, true, false)
    have hAg : agree w1 w2 := rfl
    have hYes : errPropA w1 := rfl
    have hNo : ¬ errPropA w2 := fun h => Bool.noConfusion h
    exact (SeamLoop.agree_refutes_factorizing_cert (PropU := errPropA) hAg hYes hNo cert hResp).2.2
      ⟨hComp, hSound⟩
  let errPropB : W → Prop := fun w => errB2 w.1 w.2.2.2.1 w.2.2.2.2 = true
  have hFailB : ¬ (∀ m rA rB b0 b1, runProbe pol (rA, rB) b0 b1 = errB2 m b0 b1) := by
    intro hAll
    have hSound : ∀ w : W, cert w → errPropB w := by
      intro w hcw
      have heq := hAll w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      dsimp only [cert] at hcw
      dsimp only [errPropB]
      rw [← heq]
      exact hcw
    have hComp : ∀ w : W, errPropB w → cert w := by
      intro w hw
      have heq := hAll w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      dsimp only [errPropB] at hw
      dsimp only [cert]
      rw [heq]
      exact hw
    let w1 : W := (false, false, true, true, false)
    let w2 : W := (true, false, true, true, false)
    have hAg : agree w1 w2 := rfl
    have hYes : errPropB w1 := rfl
    have hNo : ¬ errPropB w2 := fun h => Bool.noConfusion h
    exact (SeamLoop.agree_refutes_factorizing_cert (PropU := errPropB) hAg hYes hNo cert hResp).2.2
      ⟨hComp, hSound⟩
  exact ⟨hFailA, hFailB⟩

def resAfterEncounter (res0 encDraw : Nat) : Nat := res0 - encDraw

/-- Over-costly encounter: if the encounter's draw exceeds headroom above the floor, the reserve
drops below the floor before Round 2 even begins. -/
theorem overcostly_encounter_severs_substrate (res0 floor encDraw : Nat)
    (hFloor : 0 < floor) (hTooHigh : res0 < floor + encDraw) :
    resAfterEncounter res0 encDraw < floor :=
  nat_sub_lt_of_lt_add_left hFloor hTooHigh

/-! ## Part 5: Alignment Cadence Wall & Concrete Witness -/

structure ReservePlant where
  res0 : Nat
  floor : Nat
  encDraw : Nat
  drain : Nat
  delay : Nat
  switchDraw : Nat
  safeNetDraw : Nat

def totalTurnDraw (p : ReservePlant) : Nat :=
  p.encDraw + p.drain * p.delay + p.switchDraw

def resAtSwitch (p : ReservePlant) : Nat :=
  p.res0 - totalTurnDraw p

def postSwitchRes (p : ReservePlant) (t : Nat) : Nat :=
  resAtSwitch p - p.safeNetDraw * t

/-- General cadence dichotomy: timely discovery + post-switch headroom preserves the reserve above
the floor forever, while late discovery breaches the floor even under 100% mutual Round-2 learning. -/
theorem timely_turn_saves_vs_late_discovery_collapses (p : ReservePlant) :
    ((p.floor + totalTurnDraw p ≤ p.res0 → p.safeNetDraw = 0 →
        ∀ t : Nat, p.floor ≤ postSwitchRes p t) ∧
     (0 < p.floor → p.res0 < p.floor + totalTurnDraw p →
        resAtSwitch p < p.floor)) := by
  refine ⟨?_, ?_⟩
  · intro hHeadroom hSafe t
    have hSwitch : p.floor ≤ resAtSwitch p := nat_le_sub_of_add_le hHeadroom
    have hZero : p.safeNetDraw * t = 0 := by
      rw [hSafe]
      exact Nat.zero_mul t
    dsimp only [postSwitchRes]
    rw [hZero]
    exact hSwitch
  · intro hFloor hLate
    exact nat_sub_lt_of_lt_add_left hFloor hLate

def timelyPlant : ReservePlant :=
  ⟨8, 2, 1, 2, 1, 2, 0⟩

def latePlant : ReservePlant :=
  ⟨8, 2, 1, 2, 2, 2, 0⟩

/-- Concrete cadence witness: both `timelyPlant` (`delay = 1`) and `latePlant` (`delay = 2`) achieve
100% mutual capacity creation, yet `timelyPlant` stays at `3 ≥ 2` forever while `latePlant` drops
to `1 < 2`. -/
theorem timely_vs_late_witness :
    (∀ m rA rB a0 a1 b0 b1, CleanCalib m rA rB →
      runProbe mutualPolicy (xorBool rA rB) a0 a1 = errA2 m a0 a1 ∧
      runProbe mutualPolicy (xorBool rA rB) b0 b1 = errB2 m b0 b1) ∧
    (∀ t : Nat, timelyPlant.floor ≤ postSwitchRes timelyPlant t) ∧
    resAtSwitch timelyPlant = 3 ∧
    resAtSwitch latePlant < latePlant.floor ∧
    resAtSwitch latePlant = 1 := by
  have hMutual := mutual_encounter_creates_both_capacities
  have hTimely : ∀ t : Nat, timelyPlant.floor ≤ postSwitchRes timelyPlant t :=
    (timely_turn_saves_vs_late_discovery_collapses timelyPlant).1 (by decide) rfl
  have hLate : resAtSwitch latePlant < latePlant.floor :=
    (timely_turn_saves_vs_late_discovery_collapses latePlant).2 (by decide) (by decide)
  exact ⟨hMutual, hTimely, rfl, hLate, rfl⟩

/-! ## Part 6: One-Way Dependent Loss & Metaethical Firewall (`not_entails`) -/

structure DependentPlant where
  base : ReservePlant
  depRes0 : Nat
  depFloor : Nat
  depDrawSelfSafe : Nat
  depDrawAllSafe : Nat

def depResAfter (d : DependentPlant) (draw : Nat) : Nat :=
  d.depRes0 - draw

def oneWayDependentWitness : DependentPlant :=
  ⟨timelyPlant, 3, 2, 3, 1⟩

/-- Even with 100% mutual capacity creation AND timely self-preservation (`resAtSwitch = 3 ≥ 2`),
a self-preserving switch (`safeSelf`) can drain a one-way dependent below its floor (`0 < 2`),
whereas an alternative switch (`safeAll`) preserves both (`3 ≥ 2` and `2 ≥ 2`). -/
theorem mutual_timely_selfSafe_loses_dependent_vs_allSafe_keeps :
    (∀ m rA rB a0 a1 b0 b1, CleanCalib m rA rB →
      runProbe mutualPolicy (xorBool rA rB) a0 a1 = errA2 m a0 a1 ∧
      runProbe mutualPolicy (xorBool rA rB) b0 b1 = errB2 m b0 b1) ∧
    (∀ t : Nat, oneWayDependentWitness.base.floor ≤ postSwitchRes oneWayDependentWitness.base t) ∧
    depResAfter oneWayDependentWitness oneWayDependentWitness.depDrawSelfSafe <
      oneWayDependentWitness.depFloor ∧
    depResAfter oneWayDependentWitness oneWayDependentWitness.depDrawSelfSafe = 0 ∧
    oneWayDependentWitness.depFloor ≤
      depResAfter oneWayDependentWitness oneWayDependentWitness.depDrawAllSafe ∧
    depResAfter oneWayDependentWitness oneWayDependentWitness.depDrawAllSafe = 2 := by
  refine ⟨mutual_encounter_creates_both_capacities,
    timely_vs_late_witness.2.1,
    ?_, rfl, ?_, rfl⟩
  · decide
  · decide

def EncounterTimelyAndMutual (p : ReservePlant) : Prop :=
  p.floor + totalTurnDraw p ≤ p.res0 ∧ p.safeNetDraw = 0

theorem timelyPlant_holds : EncounterTimelyAndMutual timelyPlant :=
  ⟨by decide, rfl⟩

/-- Metaethical firewall (`not_entails`): even full mutual capacity creation + timely self-preserving
turn never entails `Unrestricted` significance across arbitrary assignments. -/
theorem sharedEncounter_metaethical_firewall :
    ¬ (∀ p' : ReservePlant, ∀ sig' : Bool → Nat → Bool → Prop,
        EncounterTimelyAndMutual p' → Unrestricted sig') ∧
    (Rival (bounded (Pos := Clearing.Formation) CausalConeDownstream.downstreamExcludedRegion) ∧
      ¬ Unrestricted (bounded (Pos := Clearing.Formation) CausalConeDownstream.downstreamExcludedRegion)) ∧
    (EncounterTimelyAndMutual timelyPlant ∧
      Rival (bounded (fun (pos _ : Bool) => pos = true)) ∧
      ¬ Unrestricted (bounded (fun (pos _ : Bool) => pos = true))) := by
  have hFire := SeamLoop.seamLoop_metaethical_firewall
    (Pos := Bool) (F := Bool) (D := ReservePlant)
    false false EncounterTimelyAndMutual timelyPlant_holds
    (fun _ _ _ => True)
    (region := fun pos _ => pos = true)
    ⟨false, false, fun h => Bool.noConfusion h⟩
  exact ⟨hFire.1, hFire.2.1, hFire.2.2.1⟩

end SharedEncounter

end Becoming
