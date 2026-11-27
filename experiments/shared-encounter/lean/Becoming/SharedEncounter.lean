import Becoming.Viability
import Becoming.SeamLoop
import Becoming.CoreHelpers

/-!
# Shared Encounter: Mutual Capacity Creation, Closed-Loop Same-Run Turning, Failure Boundaries, and `not_entails`

AI-written (27 November 2026, upgraded in ECW1). Pure `0`-axiom Lean 4 model compiled via
`scratch_build.py` against `Becoming.Frame`, `Becoming.Viability`, `Becoming.SeamLoop`, and
`Becoming.CoreHelpers` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `funext`, `0` `sorry`, `0` `private`, `0` `lemma`).

Models a two-round encounter between Participant A (affected person) and Participant B
(AI reviewer) under a strict 1-probe attention budget in Round 2:
1. **Solo & uniformity impossibility (`同则不继`):** Factored through a single reusable quotient-split
   lemma `probe_obs_split_refutes` calling Tier 0a `Becoming.agree_refutes_factorizing_cert`. Neither
   A alone, nor B alone, nor two identical copies `(rB, rB)` can decide their fresh Round-2 mistake
   (`soloA_cannot_decide_errA2`, `soloB_cannot_decide_errB2`, `uniform_copy_cannot_decide_errB2`).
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
7. **Constructive Same-Run Closed-Loop Encounter (`same_run_mutual_encounter_turns_and_saves`):**
   Couples Round-1 calibration return, Round-2 1-probe policy execution, and dynamical reserve
   turning onto a **single closed-loop `Generative.Process` (`detProcess`)**: when Round 1 returns
   `mReturned := xorBool rA rB`, the trajectory dynamically calibrates at step 1, decides both
   fresh Round-2 cases, executes the timely turn at step 2, and remains above `floor` forever;
   under `returnCalib = false` (mere Round-1 fact-pooling), every fallback policy pair misses
   some clean world and breaches `floor` when unturned/late drain exceeds headroom.

## Rule 2 Boundary
These theorems hold strictly of the defined two-round Boolean transition and reserve models;
whether an actual human–AI encounter satisfies clean calibration, independent fresh targets, or
non-confounded observation is an empirical question, not a theorem.
-/

namespace Becoming

namespace SharedEncounter

/-! ## Part 1: Boolean Encounter Model & Reusable Tier 0a Probe-Split Helper -/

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
def errA2 (m a0 a1 : Bool) : Bool := cond m a1 a0

/-- Fresh Round-2 mistake indicator for B under mechanism `m` and 2-feature case `(b0, b1)`. -/
def errB2 (m b0 b1 : Bool) : Bool := cond m b1 b0

/-- Local 1-probe Round-2 policy reading `Info`, choosing which feature (`false` = bit 0, `true` = bit 1)
to inspect, and returning a boolean verdict from `(info, probedBit)`. -/
structure ProbePolicy (Info : Type) where
  chooseProbe : Info → Bool
  decide : Info → Bool → Bool

def runProbe {Info : Type} (pol : ProbePolicy Info) (info : Info) (x0 x1 : Bool) : Bool :=
  pol.decide info (cond (pol.chooseProbe info) x1 x0)

/-- Reusable Tier 0a probe-indistinguishability refutation: whenever `w1, w2 : W` produce identical
`(infoOf w, probedFeature w)` pairs while splitting `target w = true`, Tier 0a
`Becoming.agree_refutes_factorizing_cert` refutes universal agreement `∀ w, runProbe ... = target w`. -/
theorem probe_obs_split_refutes {W Info : Type} (pol : ProbePolicy Info)
    (infoOf : W → Info) (bit0 bit1 target : W → Bool)
    {w1 w2 : W}
    (hObs : (infoOf w1, cond (pol.chooseProbe (infoOf w1)) (bit1 w1) (bit0 w1)) =
            (infoOf w2, cond (pol.chooseProbe (infoOf w2)) (bit1 w2) (bit0 w2)))
    (hYes : target w1 = true) (hNo : target w2 = false) :
    ¬ (∀ w : W, runProbe pol (infoOf w) (bit0 w) (bit1 w) = target w) := by
  intro hAll
  let obsOf : W → Info × Bool := fun w =>
    (infoOf w, cond (pol.chooseProbe (infoOf w)) (bit1 w) (bit0 w))
  let agree : W → W → Prop := fun x y => obsOf x = obsOf y
  let propT : W → Prop := fun w => target w = true
  let cert : W → Prop := fun w => runProbe pol (infoOf w) (bit0 w) (bit1 w) = true
  have hResp : ∀ x y, agree x y → cert x → cert y := by
    intro x y hAg hcx
    have hI := congrArg Prod.fst hAg
    have hB := congrArg Prod.snd hAg
    dsimp only [obsOf] at hI hB
    dsimp only [cert, runProbe] at hcx ⊢
    rw [hB, hI] at hcx
    exact hcx
  have hNot2 : ¬ propT w2 := fun h => Bool.noConfusion (hNo.symm.trans h)
  exact (_root_.Becoming.agree_refutes_factorizing_cert (Agree := agree) (PropU := propT)
      hObs hYes hNot2 cert hResp).2.2
    ⟨fun w hw => (hAll w).trans hw, fun w hcw => (hAll w).symm.trans hcw⟩

/-! ## Part 2: Solo & Uniformity Impossibility via `Becoming.agree_refutes_factorizing_cert` -/

/-- No local 1-probe policy reading only `rA` can decide `errA2` across all clean worlds. -/
theorem soloA_cannot_decide_errA2 (pol : ProbePolicy Bool) :
    ¬ (∀ m rA rB a0 a1, CleanCalib m rA rB → runProbe pol rA a0 a1 = errA2 m a0 a1) := by
  intro hAll
  let W := Bool × Bool × Bool × Bool
  have hW : ∀ w : W, runProbe pol w.1 w.2.2.1 w.2.2.2 = errA2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2 :=
    fun w => hAll (xorBool w.1 w.2.1) w.1 w.2.1 w.2.2.1 w.2.2.2 rfl
  cases hProbe : pol.chooseProbe false with
  | false =>
    exact probe_obs_split_refutes pol (fun w : W => w.1) (fun w => w.2.2.1) (fun w => w.2.2.2)
      (fun w => errA2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2)
      (w1 := (false, true, false, true)) (w2 := (false, true, false, false))
      (by dsimp only; rw [hProbe]; rfl) rfl rfl hW
  | true =>
    exact probe_obs_split_refutes pol (fun w : W => w.1) (fun w => w.2.2.1) (fun w => w.2.2.2)
      (fun w => errA2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2)
      (w1 := (false, false, true, false)) (w2 := (false, false, false, false))
      (by dsimp only; rw [hProbe]; rfl) rfl rfl hW

/-- No local 1-probe policy reading only `rB` can decide `errB2` across all clean worlds. -/
theorem soloB_cannot_decide_errB2 (pol : ProbePolicy Bool) :
    ¬ (∀ m rA rB b0 b1, CleanCalib m rA rB → runProbe pol rB b0 b1 = errB2 m b0 b1) := by
  intro hAll
  let W := Bool × Bool × Bool × Bool
  have hW : ∀ w : W, runProbe pol w.2.1 w.2.2.1 w.2.2.2 = errB2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2 :=
    fun w => hAll (xorBool w.1 w.2.1) w.1 w.2.1 w.2.2.1 w.2.2.2 rfl
  cases hProbe : pol.chooseProbe false with
  | false =>
    exact probe_obs_split_refutes pol (fun w : W => w.2.1) (fun w => w.2.2.1) (fun w => w.2.2.2)
      (fun w => errB2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2)
      (w1 := (true, false, false, true)) (w2 := (true, false, false, false))
      (by dsimp only; rw [hProbe]; rfl) rfl rfl hW
  | true =>
    exact probe_obs_split_refutes pol (fun w : W => w.2.1) (fun w => w.2.2.1) (fun w => w.2.2.2)
      (fun w => errB2 (xorBool w.1 w.2.1) w.2.2.1 w.2.2.2)
      (w1 := (false, false, true, false)) (w2 := (false, false, false, false))
      (by dsimp only; rw [hProbe]; rfl) rfl rfl hW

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
    runProbe mutualPolicy m x0 x1 = cond m x1 x0 := by
  cases m <;> rfl

/-- Mutual encounter (`相成而复生其异`): returning calibration `mReturned := xorBool rA rB` equips
both Participant A and Participant B to decide their independent fresh Round-2 cases. -/
theorem mutual_encounter_creates_both_capacities :
    ∀ m rA rB a0 a1 b0 b1, CleanCalib m rA rB →
      let mReturned := xorBool rA rB
      runProbe mutualPolicy mReturned a0 a1 = errA2 m a0 a1 ∧
      runProbe mutualPolicy mReturned b0 b1 = errB2 m b0 b1 := by
  intro m rA rB a0 a1 b0 b1 hCal
  dsimp only [CleanCalib] at hCal
  refine ⟨?_, ?_⟩ <;> (rw [hCal]; exact mutualPolicy_correct m _ _)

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
  refine ⟨fun hAll =>
      probe_obs_split_refutes pol (fun w : W => (w.2.1, w.2.2.1))
        (fun w => w.2.2.2.1) (fun w => w.2.2.2.2) (fun w => errA2 w.1 w.2.2.2.1 w.2.2.2.2)
        (w1 := (false, false, true, true, false)) (w2 := (true, false, true, true, false))
        rfl rfl rfl (fun w => hAll w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2),
    fun hAll =>
      probe_obs_split_refutes pol (fun w : W => (w.2.1, w.2.2.1))
        (fun w => w.2.2.2.1) (fun w => w.2.2.2.2) (fun w => errB2 w.1 w.2.2.2.1 w.2.2.2.2)
        (w1 := (false, false, true, true, false)) (w2 := (true, false, true, true, false))
        rfl rfl rfl (fun w => hAll w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)⟩

def resAfterEncounter (res0 encDraw : Nat) : Nat := res0 - encDraw

theorem sub_lt_floor_of_lt_add {res0 floor draw : Nat} (hFloor : 0 < floor) (hLt : res0 < floor + draw) :
    res0 - draw < floor := by
  cases Nat.lt_or_ge res0 draw with
  | inl hSub =>
    rw [sub_eq_zero_of_le (Nat.le_of_lt hSub)]
    exact hFloor
  | inr hGe =>
    exact CoreHelpers.sub_lt_of_lt_add (Nat.le_refl draw) hGe (Nat.add_comm floor draw ▸ hLt)

/-- Over-costly encounter: if the encounter's draw exceeds headroom above the floor, the reserve
drops below the floor before Round 2 even begins. -/
theorem overcostly_encounter_severs_substrate (res0 floor encDraw : Nat)
    (hFloor : 0 < floor) (hTooHigh : res0 < floor + encDraw) :
    resAfterEncounter res0 encDraw < floor :=
  sub_lt_floor_of_lt_add hFloor hTooHigh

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
    have hSwitch : p.floor ≤ resAtSwitch p :=
      Naturals.le_sub_of_add_le (Nat.add_comm p.floor (totalTurnDraw p) ▸ hHeadroom)
    have hZero : p.safeNetDraw * t = 0 := by
      rw [hSafe]
      exact Nat.zero_mul t
    dsimp only [postSwitchRes]
    rw [hZero]
    exact hSwitch
  · intro hFloor hLate
    exact sub_lt_floor_of_lt_add hFloor hLate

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

/-! ## Part 7: Constructive Same-Run Closed-Loop Encounter (`same_run_mutual_encounter_turns_and_saves`) -/

/-- Closed-loop environment world `(m, rA, rB, a0, a1, b0, b1)`. -/
structure EncounterWorld where
  m : Bool
  rA : Bool
  rB : Bool
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool

/-- Single closed-loop state evolving from Round-0 encounter (`phase = 0`), through Round-1 fresh
1-probe execution & turn decision (`phase = 1`), into eternal post-turn operation (`phase ≥ 2`). -/
structure ClosedEncounterState where
  phase : Nat
  reserve : Nat
  calib : Option Bool
  turnedSafe : Bool

def initEncounterState (p : ReservePlant) : ClosedEncounterState :=
  ⟨0, p.res0, none, false⟩

/-- Closed-loop step:
- `phase = 0`: executes Round-1 encounter, draws `encDraw`, and stores `some (xorBool rA rB)` iff
  `returnCalib = true` (else `none` under mere fact-pooling without calibration return).
- `phase = 1`: runs `mutualPolicy` when calibrated (`some mCal`), else fallback local policies
  `polA`/`polB` on `rA`/`rB`. If BOTH A and B accurately decide their fresh Round-2 cases
  `(errA2, errB2)`, the loop turns on time (`drain + switchDraw`, `turnedSafe = true`); otherwise
  it suffers an extra uncalibrated delay round before switching (`drain * 2 + switchDraw`).
- `phase ≥ 2`: draws `safeNetDraw` if `turnedSafe` (and `safeNetDraw` thereafter). -/
def boolEq : Bool → Bool → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def closedEncounterStep (p : ReservePlant) (w : EncounterWorld) (returnCalib : Bool)
    (polA polB : ProbePolicy Bool) (s : ClosedEncounterState) : ClosedEncounterState :=
  match s.phase with
  | 0 =>
      ⟨1, s.reserve - p.encDraw,
       cond returnCalib (some (xorBool w.rA w.rB)) none,
       false⟩
  | 1 =>
      let verdictA := match s.calib with
        | some mCal => runProbe mutualPolicy mCal w.a0 w.a1
        | none => runProbe polA w.rA w.a0 w.a1
      let verdictB := match s.calib with
        | some mCal => runProbe mutualPolicy mCal w.b0 w.b1
        | none => runProbe polB w.rB w.b0 w.b1
      let bothRight := Bool.and (boolEq verdictA (errA2 w.m w.a0 w.a1))
                                (boolEq verdictB (errB2 w.m w.b0 w.b1))
      cond bothRight
        ⟨2, s.reserve - (p.drain * 1 + p.switchDraw), s.calib, true⟩
        ⟨2, s.reserve - (p.drain * 2 + p.switchDraw), s.calib, false⟩
  | k + 2 =>
      ⟨k + 3, s.reserve - p.safeNetDraw, s.calib, s.turnedSafe⟩

/-- `t`-step trajectory of the closed-loop encounter state machine (`Viability.iterMap`). -/
def closedEncounterOrbit (p : ReservePlant) (w : EncounterWorld) (returnCalib : Bool)
    (polA polB : ProbePolicy Bool) (t : Nat) : ClosedEncounterState :=
  Viability.iterMap (closedEncounterStep p w returnCalib polA polB) t (initEncounterState p)

theorem boolEq_self : ∀ b : Bool, boolEq b b = true
  | false => rfl
  | true => rfl

/-- **Constructive Same-Run Closed-Loop Encounter (`same_run_mutual_encounter_turns_and_saves`):**
On ONE closed-loop `detProcess` state machine:
1. **Mutual encounter (`returnCalib = true`):** For EVERY clean world `w` (`CleanCalib w.m w.rA w.rB`)
   and timely plant (`p.delay = 1`, `p.floor + totalTurnDraw p ≤ p.res0`, `p.safeNetDraw = 0`), the
   closed-loop orbit dynamically acquires `some w.m` at `t = 1`, decides both fresh Round-2 cases
   at `t = 2` (`turnedSafe = true`), and keeps `p.floor ≤ reserve` across ALL `t : Nat` (hence
   belongs to `Viability.Kernel (detProcess ...)`).
2. **Fact-pooling without return (`returnCalib = false`):** For EVERY fallback policy pair `(polA, polB)`
   and plant where a 1-step uncalibrated miss breaches the floor (`0 < p.floor` and
   `p.res0 < p.floor + (p.encDraw + p.drain * 2 + p.switchDraw)`), there exists a clean world `w`
   where the SAME closed-loop orbit fails Round 2 (`turnedSafe = false`) and drops strictly below `p.floor` at `t = 2`. -/
theorem same_run_mutual_encounter_turns_and_saves
    (p : ReservePlant) (polA polB : ProbePolicy Bool) :
    ((p.delay = 1 → p.floor + totalTurnDraw p ≤ p.res0 → p.safeNetDraw = 0 →
        ∀ w : EncounterWorld, CleanCalib w.m w.rA w.rB →
          (closedEncounterOrbit p w true polA polB 1).calib = some w.m ∧
          (closedEncounterOrbit p w true polA polB 2).turnedSafe = true ∧
          (∀ t : Nat, p.floor ≤ (closedEncounterOrbit p w true polA polB t).reserve) ∧
          Viability.Kernel (detProcess (closedEncounterStep p w true polA polB))
            (fun s => p.floor ≤ s.reserve) (initEncounterState p)) ∧
     (0 < p.floor → p.res0 < p.floor + (p.encDraw + p.drain * 2 + p.switchDraw) →
        ∃ w : EncounterWorld, CleanCalib w.m w.rA w.rB ∧
          (closedEncounterOrbit p w false polA polB 2).turnedSafe = false ∧
          (closedEncounterOrbit p w false polA polB 2).reserve < p.floor)) := by
  refine ⟨?_, ?_⟩
  · intro hDelay hHeadroom hSafe w hCal
    have hCalEq : xorBool w.rA w.rB = w.m := hCal
    have hStep1 : closedEncounterOrbit p w true polA polB 1 =
        ⟨1, p.res0 - p.encDraw, some w.m, false⟩ := by
      dsimp only [closedEncounterOrbit, Viability.iterMap, closedEncounterStep, initEncounterState]
      rw [hCalEq]
      rfl
    have hA : runProbe mutualPolicy w.m w.a0 w.a1 = errA2 w.m w.a0 w.a1 :=
      mutualPolicy_correct w.m w.a0 w.a1
    have hB : runProbe mutualPolicy w.m w.b0 w.b1 = errB2 w.m w.b0 w.b1 :=
      mutualPolicy_correct w.m w.b0 w.b1
    have hStep2 : closedEncounterOrbit p w true polA polB 2 =
        ⟨2, p.res0 - p.encDraw - (p.drain * 1 + p.switchDraw), some w.m, true⟩ := by
      change closedEncounterStep p w true polA polB (closedEncounterOrbit p w true polA polB 1) = _
      rw [hStep1]
      dsimp only [closedEncounterStep]
      rw [hA, hB, boolEq_self, boolEq_self]
      rfl
    have hSubEq : p.res0 - p.encDraw - (p.drain * 1 + p.switchDraw) = resAtSwitch p := by
      rw [Naturals.sub_sub]
      dsimp only [resAtSwitch, totalTurnDraw]
      rw [hDelay, Nat.add_assoc]
    have hFloor0 : p.floor ≤ p.res0 :=
      Nat.le_trans (Nat.le_add_right p.floor (totalTurnDraw p)) hHeadroom
    have hFloor2 : p.floor ≤ p.res0 - p.encDraw - (p.drain * 1 + p.switchDraw) := by
      rw [hSubEq]
      exact Naturals.le_sub_of_add_le (Nat.add_comm p.floor (totalTurnDraw p) ▸ hHeadroom)
    have hFloor1 : p.floor ≤ p.res0 - p.encDraw :=
      Nat.le_trans hFloor2 (Nat.sub_le _ _)
    have hIterSucc : ∀ (g : ClosedEncounterState → ClosedEncounterState) (n : Nat) (x : ClosedEncounterState),
        Viability.iterMap g (n + 1) x = g (Viability.iterMap g n x) := by
      intro g n
      induction n with
      | zero => intro x; rfl
      | succ n ihn => intro x; exact ihn (g x)
    have hPost : ∀ k : Nat, closedEncounterOrbit p w true polA polB (k + 2) =
        ⟨k + 2, p.res0 - p.encDraw - (p.drain * 1 + p.switchDraw), some w.m, true⟩ := by
      intro k
      induction k with
      | zero => exact hStep2
      | succ k ih =>
        have hNext : closedEncounterOrbit p w true polA polB (k + 1 + 2) =
            closedEncounterStep p w true polA polB (closedEncounterOrbit p w true polA polB (k + 2)) :=
          hIterSucc _ (k + 2) _
        rw [hNext, ih]
        dsimp only [closedEncounterStep]
        rw [hSafe, Nat.sub_zero]
    have hAllT : ∀ t : Nat, p.floor ≤ (closedEncounterOrbit p w true polA polB t).reserve := by
      intro t
      cases t with
      | zero => exact hFloor0
      | succ t1 =>
        cases t1 with
        | zero =>
          rw [hStep1]
          exact hFloor1
        | succ k =>
          rw [hPost k]
          exact hFloor2
    have hCert : Viability.Certificate
        (detProcess (closedEncounterStep p w true polA polB))
        (fun s => p.floor ≤ s.reserve)
        (fun s => ∃ t, s = closedEncounterOrbit p w true polA polB t) := by
      refine ⟨?_, ?_⟩
      · rintro s ⟨t, rfl⟩
        exact hAllT t
      · rintro s _ u hStep ⟨t, rfl⟩
        subst hStep
        exact ⟨t + 1, (hIterSucc _ t _).symm⟩
    exact ⟨by rw [hStep1], by rw [hStep2], hAllT, hCert.kernel ⟨0, rfl⟩⟩
  · intro hFloor hBreach
    have hMiss : ∃ wMiss : EncounterWorld,
        CleanCalib wMiss.m wMiss.rA wMiss.rB ∧
        boolEq (runProbe polA wMiss.rA wMiss.a0 wMiss.a1)
               (errA2 wMiss.m wMiss.a0 wMiss.a1) = false := by
      cases hP : polA.chooseProbe false with
      | false =>
        cases hD : polA.decide false false with
        | true =>
          refine ⟨⟨true, false, true, false, false, false, false⟩, rfl, ?_⟩
          dsimp only [runProbe, errA2]
          rw [hP]
          dsimp only [cond]
          rw [hD]
          rfl
        | false =>
          refine ⟨⟨true, false, true, false, true, false, false⟩, rfl, ?_⟩
          dsimp only [runProbe, errA2]
          rw [hP]
          dsimp only [cond]
          rw [hD]
          rfl
      | true =>
        cases hD : polA.decide false false with
        | true =>
          refine ⟨⟨false, false, false, false, false, false, false⟩, rfl, ?_⟩
          dsimp only [runProbe, errA2]
          rw [hP]
          dsimp only [cond]
          rw [hD]
          rfl
        | false =>
          refine ⟨⟨false, false, false, true, false, false, false⟩, rfl, ?_⟩
          dsimp only [runProbe, errA2]
          rw [hP]
          dsimp only [cond]
          rw [hD]
          rfl
    obtain ⟨wMiss, hCalM, hEqFalse⟩ := hMiss
    have hStep2Miss : closedEncounterOrbit p wMiss false polA polB 2 =
        ⟨2, p.res0 - p.encDraw - (p.drain * 2 + p.switchDraw), none, false⟩ := by
      change closedEncounterStep p wMiss false polA polB
        (closedEncounterStep p wMiss false polA polB (initEncounterState p)) = _
      dsimp only [closedEncounterStep, initEncounterState, cond]
      rw [hEqFalse]
      rfl
    refine ⟨wMiss, hCalM, by rw [hStep2Miss], ?_⟩
    rw [hStep2Miss]
    dsimp only
    rw [Naturals.sub_sub, ← Nat.add_assoc]
    exact sub_lt_floor_of_lt_add hFloor hBreach

end SharedEncounter

end Becoming
