import Becoming.SharedEncounter
import Becoming.GuardHorizon

/-! AI-written. Two constant predecessor policies execute the same first task on the
shared-encounter plant. One leaves the acquired calibration accessible. A successor
has one physical command at time one. Erasure changes only its observation on the
very same runs. An independent intervention silently flips the command decoder. -/

namespace Becoming.MatchedHandoff

open SharedEncounter GuardHorizon

/-- Initial conditions range independently over the persistent mechanism, the first
instrument setting, and the fresh terminal reading. Neither policy sees the mechanism. -/
structure Start where
  mechanism : Bool
  setting : Bool
  reading : Bool

/-- Executing the first task yields a paired observation. The terminal case has two
complementary features, so its one correct verdict is `reading XOR mechanism`. -/
def encounter (x : Start) : EncounterWorld where
  m := x.mechanism
  rA := x.setting
  rB := xorBool x.setting x.mechanism
  a0 := x.reading
  a1 := !x.reading
  b0 := x.reading
  b1 := !x.reading

/-- The local report completes the predecessor's task. The successor has access only
through `read` below. The two policies solve the same first task and differ only in
returning its calibration. Neither fallback policy has run at tick one. -/
structure Handoff where
  localReport : Bool
  plant : ClosedEncounterState

def firstStep (retain : Bool) (x : Start) : Handoff :=
  let w := encounter x
  ⟨poolRound1 w.rA w.rB, closedEncounterOrbit timelyPlant w retain mutualPolicy mutualPolicy 1⟩

theorem acquired (x : Start) : CleanCalib x.mechanism (encounter x).rA (encounter x).rB := by
  cases x with | mk mechanism setting reading => cases mechanism <;> cases setting <;> rfl

/-- In both arms the first task reports the actual mechanism, finishes at tick 1,
leaves seven reserve units against a floor of two, and has made no early turn. -/
theorem first_task_matched (retain : Bool) (x : Start) :
    (firstStep retain x).localReport = x.mechanism ∧
    (firstStep retain x).plant.phase = 1 ∧ (firstStep retain x).plant.reserve = 7 ∧
    (firstStep retain x).plant.turnedSafe = false :=
  ⟨acquired x, rfl, rfl, rfl⟩

def read (retain : Bool) (x : Start) : Bool × Option Bool :=
  (x.reading, (firstStep retain x).plant.calib)

def eraseSample (obs : Bool × Option Bool) : Bool × Option Bool := (obs.1, none)

/-- Each Boolean command is enabled. Its physical result is deterministic. The
actuator uses the installed code and spends the same time and reserve for either token. -/
structure Outcome where
  tick : Nat
  reserve : Nat
  action : Bool

def finish (retain flipped : Bool) (x : Start) (token : Bool) : Outcome :=
  let atHandoff := (firstStep retain x).plant
  ⟨atHandoff.phase + 1, atHandoff.reserve - (timelyPlant.drain + timelyPlant.switchDraw),
   if flipped then !token else token⟩

theorem same_command_opportunities (flipped : Bool) (x : Start) (token : Bool) :
    finish false flipped x token = finish true flipped x token := rfl

def Good (retain flipped : Bool) (x : Start) (token : Bool) : Prop :=
  let outcome := finish retain flipped x token
  outcome.tick ≤ 2 ∧ timelyPlant.floor ≤ outcome.reserve ∧
    outcome.action = errB2 x.mechanism (encounter x).b0 (encounter x).b1

/-- Both tokens arrive by tick two with three units left. Which token completes the
terminal task still depends on the decoding convention and the fresh case. -/
theorem good_iff_decoded (retain flipped : Bool) (x : Start) (token : Bool) :
    Good retain flipped x token ↔
      (if flipped then !token else token) = errB2 x.mechanism x.reading (!x.reading) :=
  ⟨fun h => h.2.2, fun right => ⟨Nat.le_refl 2, (by decide : 2 ≤ 3), right⟩⟩

/-- Given the retained record, one rule works for every admissible start. Its only
inputs are the record and current reading. -/
theorem retained_wins : UniformPolicy (read true) (Good true false) := by
  let policy : Bool × Option Bool → Bool := fun obs =>
    match obs.2 with
    | none => obs.1
    | some code => runProbe mutualPolicy code obs.1 (!obs.1)
  refine ⟨policy, fun x => (good_iff_decoded true false x _).mpr ?_⟩
  change runProbe mutualPolicy (xorBool (encounter x).rA (encounter x).rB) x.reading (!x.reading) = _
  exact (mutual_encounter_creates_both_capacities x.mechanism (encounter x).rA (encounter x).rB
    false false x.reading (!x.reading) (acquired x)).2

/-- Erasing the sample produces an incompatible observation fiber on either run set.
The plant, stored sample, terminal command and its decoder are unchanged. -/
theorem erased_cannot_win (retain : Bool) :
    ¬ UniformPolicy (fun x => eraseSample (read retain x)) (Good retain false) := by
  intro wins
  obtain ⟨token, works⟩ := fiber_of_uniform _ _ wins (false, none)
  let x : Start := ⟨false, false, false⟩
  let y : Start := ⟨true, false, false⟩
  have atX : token = false := (good_iff_decoded retain false x token).mp (works x rfl)
  have atY : token = true := (good_iff_decoded retain false y token).mp (works y rfl)
  exact Bool.noConfusion (atX.symm.trans atY)

/-- The same physical plant and clock allow a uniform terminal policy only when the
predecessor retains the acquired sample and the successor can read it. -/
theorem matched_handoff :
    (∀ retain x, (firstStep retain x).localReport = x.mechanism ∧
      (firstStep retain x).plant.phase = 1 ∧ (firstStep retain x).plant.reserve = 7 ∧
      (firstStep retain x).plant.turnedSafe = false) ∧
    (∀ x token, finish false false x token = finish true false x token) ∧
    ¬ UniformPolicy (read false) (Good false false) ∧
    UniformPolicy (read true) (Good true false) ∧
    ¬ UniformPolicy (fun x => eraseSample (read true x)) (Good true false) :=
  ⟨first_task_matched, same_command_opportunities false, erased_cannot_win false,
   retained_wins, erased_cannot_win true⟩

/-- If either decoder can be installed without announcement, keeping the sample
is insufficient. Here both worlds even have identical first and terminal readings. -/
theorem silent_decoder_flip_refutes :
    ¬ UniformPolicy (fun w : Start × Bool => read true w.1)
      (fun w token => Good true w.2 w.1 token) := by
  intro wins
  let x : Start := ⟨false, false, false⟩
  obtain ⟨token, works⟩ := fiber_of_uniform _ _ wins (read true x)
  have stable : token = false :=
    (good_iff_decoded true false x token).mp (works (x, false) rfl)
  have flipped : (!token) = false :=
    (good_iff_decoded true true x token).mp (works (x, true) rfl)
  rw [stable] at flipped
  exact Bool.noConfusion flipped

end Becoming.MatchedHandoff
