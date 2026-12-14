import Collision

set_option autoImplicit false

/-!
Keep three operations separate. Change the consequence obtainable by a
means. Transform the old consequence wherever it is evaluated. Exchange
the positions of the means. Old-channel and bypass activity are separate
physical inputs here. Their production is studied in ReturnPath.
-/
namespace Concern.Reaction.OldUse

inductive Gate where
  | live
  | off
  | invert
  deriving DecidableEq, Repr

def zero : Pulses := ⟨0,0⟩

def pass : Gate → Pulses → Pulses
  | .live, p => p
  | .off, _ => zero
  | .invert, p => swap p

def route (straight : Bool) (p : Pulses) := if straight then p else swap p

/-- The background can depend on polarity but is held fixed when routing
    changes. cached activity and live use share the old transducer. -/
def assay (background : Gate → Pulses) (bypass cached use : Pulses)
    (g : Gate) (straight : Bool) :=
  mix (background g) (route straight (mix bypass (pass g (mix cached use))))

/-- Same means survives in both placements. A tie is never counted. -/
def Tracks (run : Gate → Bool → Pulses) (g : Gate) :=
  Left (run g true) ∧ Right (run g false)

def Other (run : Gate → Bool → Pulses) (g : Gate) :=
  Right (run g true) ∧ Left (run g false)

def effect (run : Gate → Bool → Pulses) (g : Gate) :=
  diff (run g true) - diff (run g false)

variable (z : Gate → Pulses) (a m p : Pulses)

theorem tracks_iff (g : Gate) :
    Tracks (assay z a m p) g ↔
      (diff (z g)).natAbs < diff a + diff (pass g (mix m p)) := by
  simp [Tracks,left_iff,right_iff,assay,route,diff,mix,swap]
  omega

theorem other_iff (g : Gate) :
    Other (assay z a m p) g ↔
      diff a + diff (pass g (mix m p)) < -((diff (z g)).natAbs : Int) := by
  simp [Other,left_iff,right_iff,assay,route,diff,mix,swap]
  omega

/-- Altering the current opportunity in *any* way, even reversing it,
    cannot separate a bypass from a prediction while the gate stays live.
    The full pair of pre-collision counts is identical. -/
theorem use_alone (straight : Bool) :
    assay z a zero p .live straight = assay z zero a p .live straight := by
  simp [assay,pass,zero,mix]

theorem off_iff :
    Tracks (assay z a m p) .off ↔ (diff (z .off)).natAbs < diff a := by
  refine (tracks_iff ..).trans ?_
  simp [pass,zero,diff]

/-- This test concerns
    reversed evaluation of a fixed route, not rerouting the return. -/
theorem invert_iff :
    Tracks (assay z a m p) .invert ↔
      (diff (z .invert)).natAbs + diff m + diff p < diff a := by
  refine (tracks_iff ..).trans ?_
  simp only [pass,diff,swap,mix]
  omega

/-- If the background is not known, exchanging positions first eliminates
    it. The second contrast eliminates all common-gate activity, including
    an arbitrary stale prediction. -/
theorem recover :
    effect (assay z a m p) .live + effect (assay z a m p) .invert = 4 * diff a ∧
    effect (assay z a m p) .live - effect (assay z a m p) .invert =
      4 * (diff m + diff p) := by
  simp [effect,assay,pass,route,diff,mix,swap]
  omega

theorem check_off :
    effect (assay z a m p) .live + effect (assay z a m p) .invert =
      2 * effect (assay z a m p) .off := by
  rw [(recover ..).1]
  simp [effect,assay,pass,route,diff,mix,swap,zero]
  omega

/-- Without a magnitude readout, two opposed polarities can still prove
    a strictly directed bypass. This conclusion does not need a known bias. -/
theorem sign_only (pos : Tracks (assay z a m p) .live)
    (neg : Tracks (assay z a m p) .invert) : 0 < diff a := by
  have u := (tracks_iff ..).1 pos
  have v := (invert_iff ..).1 neg
  simp only [pass,diff_mix] at u
  omega

end Concern.Reaction.OldUse
