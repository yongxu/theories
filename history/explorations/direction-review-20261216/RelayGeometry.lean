import PairRelay

/-!
# The complete set of placements that carry the ordering forward

Both translations and the observation site are arbitrary integers.
The necessity argument uses the real two-step update on the whole
deposited line. No lower bound on offsets or test window is imposed.
-/

namespace RelayGeometry

open Dao.Core.LocalRegeneration EncounterTrace TwoDrops WornPaths
open TwoPassages TrialTimes Restart PairRelay

def Fits (a d z : Int) :=
  (a - d = 2 ∨ d - a = 2) ∧ (z = 2+a ∨ z = 1+d)

private theorem off (p : Bool) : p = false ↔ ¬ p = true := by cases p <;> decide

theorem exact (a d z : Int) : Works a d z ↔ Fits a d z := by
  apply (both a d z).trans
  unfold Crosses Good load
  change ((evolve (TwoDrops.pair (2+a) (1+d)) 2 z = true ∧
      evolve (TwoDrops.pair (2+a) (1+d)) 3 z = false) ∧
    (evolve (TwoDrops.pair (1+a) (2+d)) 2 z = false ∧
      evolve (TwoDrops.pair (1+a) (2+d)) 3 z = true)) ↔ _
  rw [off (evolve _ 3 _),off (evolve _ 2 _),evenRead,oddRead,evenRead,oddRead]
  unfold Fits lives close
  omega

theorem oneEachWay : Works (-1) 1 1 := (exact _ _ _).mpr (by unfold Fits; decide)

theorem sameOffset (a z : Int) : ¬ Works a a z := by
  intro h
  have e := (exact a a z).mp h
  unfold Fits at e
  omega

/-- For the displayed placement the *entire* new line alternates.
The original source and this new one have opposite site-1 readings
of the phase at their respective starts. -/
def relayPhase (p : Bool) := if p then TwoDrops.pair 0 3 else TwoDrops.pair 1 2

theorem orbit (p : Bool) (n : Nat) :
    Same (cache (-1) 1 p (n+2)).out (relayPhase (advance p n)) := by
  apply (born _ _ _ _).2.trans
  induction n with
  | zero => cases p <;> exact fun _ => rfl
  | succ n ih =>
    apply ih.step.trans
    rw [advance]
    cases advance p n
    · exact adjacent 1
    · exact separate 1

theorem sameCues (p : Bool) (t : Nat) :
    signal (-1) 1 1 p t = SpentSignal.cue Bool.not p t := by
  have original := SpentSignal.ordinary Bool.not p
  have r := only (-1) 1 1 p
  match t with
  | 0 => exact r.1.trans original.1.symm
  | 1 => exact r.2.1.trans original.2.1.symm
  | n+2 =>
    rw [original.2.2]
    change (fromLine p (n+2) || (cache (-1) 1 p (n+2)).out 1) = _
    rw [(fades p).2.2 n,orbit p n 1]
    cases advance p n <;> rfl

/-- Equality for the full routed device, including every path line.
The two cue carriers themselves are materially different. -/
theorem sameWork (u : Device) (p : Bool) (t : Nat) :
    Restart.run u (signal (-1) 1 1 p) t = Restart.run u (SpentSignal.cue Bool.not p) t := by
  induction t with
  | zero => rfl
  | succ n ih => rw [Restart.run,Restart.run,ih,sameCues]

#print axioms exact
#print axioms oneEachWay
#print axioms sameOffset
#print axioms orbit
#print axioms sameCues
#print axioms sameWork

end RelayGeometry
