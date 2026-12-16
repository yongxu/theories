import Echo

/-!
A half turn can change the old calibration without changing the relative
settings of the two sources today. Contact counts below refer to today only.
The quantum bounds for arbitrary instruments are separate paper proofs.
-/

namespace Drift

open Echo Echo.Port

/-- k is yesterday's setting. z is a common half-turn drift. b says whether
the new encounter hits the other source. -/
def held (k : Port) (z : Bool) := later k z
def incoming (k : Port) (b z : Bool) := later (held k z) b

/-- Grant even the full old setting and both current local settings, in
the order "hit port, its mate". Their physical names are unavailable. -/
def exposed (k : Port) (b z : Bool) :=
  (k, incoming k b z, later (incoming k b z) true)

theorem twins (k : Port) (b z : Bool) :
    exposed k b z = exposed k (!b) (!z) := by
  cases k <;> cases b <;> cases z <;> rfl

theorem noCorrection (k : Port) (decideB : Port × Port × Port → Bool) :
    ¬ ∀ b z, decideB (exposed k b z) = b := by
  intro ok
  exact Bool.noConfusion ((ok false false).symm.trans
    ((congrArg decideB (twins k false false)).trans (ok true true)))

/-- A line can be kept to the first physical source, or silently switched.
If silent switches are allowed, even all four settings are ambiguous. -/
def withLine (k : Port) (b z slip : Bool) :=
  (exposed k b z, later (held k z) slip)

theorem switched (k : Port) (b z slip : Bool) :
    withLine k b z slip = withLine k (!b) (!z) (!slip) := by
  cases k <;> cases b <;> cases z <;> cases slip <;> rfl

/-- Only the final sign is read. The two settings act on the same probe. -/
def compareAt (a c : Port) := turn c (mirror (turn a east))

theorem stale (k : Port) (b z : Bool) :
    compareAt k (incoming k b z) = branch east (b ^^ z) := by
  have h : incoming k b z = later k (b ^^ z) := by
    cases k <;> cases b <;> cases z <;> rfl
  rw [h]
  exact Echo.echo k (b ^^ z)

/-- Two fresh contacts answer the routing question. If a separate intact
old probe survives, a second call to the held line diagnoses drift. -/
theorem fresh (k : Port) (b z : Bool) :
    compareAt (held k z) (incoming k b z) = branch east b ∧
    compareAt k (held k z) = branch east z :=
  ⟨Echo.echo _ _, Echo.echo _ _⟩

/-- Two applications to the same east probe first determine the axis.
Read the third application and the incoming one on that axis. -/
def axis (vertical : Bool) := if vertical then north else east

def weight (m l : Port) (vertical left right : Bool) : Nat :=
  (dial (turn m (turn m east)) (.read east vertical)).1 *
  (dial (turn m east) (.read (axis vertical) left)).1 *
  (dial (turn l east) (.read (axis vertical) right)).1

private theorem fourReads (m : Port) (b vertical left right : Bool) :
    weight m (later m b) vertical left right =
      if branch (axis vertical) left = m ∧ (left ^^ right) = b then 8 else 0 := by
  cases m <;> cases b <;> cases vertical <;> cases left <;> cases right <;> rfl

/-- Branch weights are in eighths. The axis and the first sign give m,
and the XOR of the signs gives b. No information about k is used. -/
theorem fourContacts (k : Port) (b z vertical left right : Bool) :
    weight (held k z) (incoming k b z) vertical left right =
      if branch (axis vertical) left = held k z ∧ (left ^^ right) = b then 8 else 0 :=
  fourReads _ _ _ _ _

#print axioms twins
#print axioms noCorrection
#print axioms switched
#print axioms stale
#print axioms fresh
#print axioms fourContacts

end Drift
