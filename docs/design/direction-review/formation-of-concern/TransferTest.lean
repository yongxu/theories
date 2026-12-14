import Attainment
import Control

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life : Nat} {h h' : Memory S} {r : Round edge x y}
  {rs : List (Round edge x y)}

def flipRound (r : Round edge x y) : Round edge y x := ⟨r.second,r.first⟩

theorem flip_read (x y : S) (h : Memory S) : diff (read y x h) = - diff (read x y h) := by
  unfold read
  rw [reroute () x y]
  simp [diff,swap]
  omega

theorem flip_act {side : Option Bool} (step : Act o life r h side h') :
    Act o life (flipRound r) h (side.map Bool.not) h' := by
  have rev : diff (training o (flipRound r) h true) = - diff (training o r h true) := by
    rw [training_diff,training_diff,flip_read x y h]
    by_cases l : r.first.stop = o <;> by_cases k : r.second.stop = o <;>
      simp [delivered,flipRound,l,k,diff] <;> omega
  cases step with
  | first won w =>
    have pos := (left_iff ..).1 won
    exact .second ((right_iff ..).2 (by omega)) w
  | second won w =>
    have neg := (right_iff ..).1 won
    exact .first ((left_iff ..).2 (by omega)) w
  | silent none =>
    have eq := (silent_iff ..).1 none
    exact .silent ((silent_iff ..).2 (by omega))

theorem flip_history (done : History o life rs h h') :
    History o life (rs.map flipRound) h h' := by
  induction done with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (flip_act step) ih

/-- From the trajectories alone. Neither the eventual output nor the
    intervening choices are used to calculate this quantity. -/
def net (o : S) (life : Nat) (rs : List (Round edge x y)) : Int :=
  (earned o life rs : Int) - earned o life (rs.map flipRound)

theorem from_flights (ne : x ≠ y) (done : History o life rs [] h') :
    diff (read x y h') = net o life rs := by
  have a := earned_eq ne rfl done
  have b := earned_eq (Ne.symm ne) rfl (flip_history done)
  rw [flip_read] at b
  unfold net
  omega

/-- Physical cut after a realized history. The live use may have
    already changed. A common polarity gate affects it and all predictions
    using that gate, but need not affect all activity. -/
theorem forecast (ne : x ≠ y) (done : History o life rs [] h')
    (z : Gate → Pulses) (p : Pulses) (g : Gate) :
    Tracks (assay z (read x y h') zero p) g ↔
      (diff (z g)).natAbs < net o life rs + diff (pass g p) := by
  refine (tracks_iff ..).trans ?_
  rw [from_flights ne done]
  simp [mix,zero]

/-- The old use, by itself, makes the first choice and reverses it
    under reversal. With no differential use, nothing survives. -/
theorem initial (x y : S) (p : Pulses) (g : Gate) :
    Tracks (assay quiet (read x y []) zero p) g ↔ 0 < diff (pass g p) := by
  refine (tracks_iff ..).trans ?_
  simp [quiet,read,evoke,pool,zero,mix,diff]

/-- Two wiring hypotheses specified independently of the record:
    the same marks either have their own route or pass through the old
    transducer as an expectation of its outcome. -/
def directRun (x y : S) (h : Memory S) (p : Pulses) := assay quiet (read x y h) zero p
def expectedRun (x y : S) (h : Memory S) (p : Pulses) := assay quiet zero (read x y h) p

theorem identical_live (x y : S) (h : Memory S) (p : Pulses) (route : Bool) :
    directRun x y h p .live route = expectedRun x y h p .live route :=
  use_alone ..

/-- Cut the old use first, hold the marks still, then invert valuation.
    Both routings, not a single port response, must agree on the means. -/
theorem separation (ne : x ≠ y) (done : History o life rs [] h') :
    (Tracks (directRun x y h' zero) .invert ∧
      Other (expectedRun x y h' zero) .invert) ↔ 0 < net o life rs := by
  have eq := from_flights ne done
  unfold directRun expectedRun
  constructor
  · intro hs
    have f := (forecast ne done quiet zero .invert).1 hs.1
    simp [quiet,pass,diff,zero,swap] at f
    omega
  · intro pos
    constructor
    · apply (forecast ne done ..).2
      simp [quiet,pass,zero,swap,diff]
      omega
    · apply (other_iff ..).2
      simp [quiet,pass,zero,mix,swap,diff] at *
      omega

theorem no_full_cut (x y : S) (h : Memory S) (p : Pulses) (s : Bool) :
    Settles (expectedRun x y h p .off s) zero := by
  apply (silent_iff ..).2
  cases s <;> simp [expectedRun,assay,quiet,route,pass,zero,mix,swap,diff]

end Concern.Reaction.OldUse
