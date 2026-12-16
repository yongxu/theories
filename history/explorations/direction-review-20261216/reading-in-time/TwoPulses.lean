import AtTheReceiver

/-! Two distinct public attempts feed their two feedback bits to U and D
in order. The first bit drives `pulse`, the second bit drives `secondPulse`,
and the resulting final state at D is derived from `received` and `clears`. -/
set_option autoImplicit false
namespace InTime.AtTheReceiver
open JointDecision JointDecision.Hidden JointDecision.Attempts Composite Finset
open JointDecision.Raw.Four JointDecision.Field.Four
noncomputable section

variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

/-- Read only the second bit of the heard trace. -/
def secondPulse (d : Two G) (p q h : Past) : ℤ :=
  if (heard (scene d powers h) 2 (tryBoth d p q)).tail.head? = some true then 1 else 0

/-- Under hidden case `p`, the first attempt hits and the second misses. -/
theorem logFirst (fr : d.Free) (ne : p ≠ q) :
    heard (scene d powers p) 2 (tryBoth d p q) = [true, false] := by
  have step1 : step (scene d powers p) (d.mark p) (partner d p) =
      (scene d powers p).erase d.a := (Hidden.solves fr p.property).2
  have off : ¬ enabled ((scene d powers p).erase d.a) (d.mark q) (partner d q) := by
    intro hit
    have mem : partner d q ∈ scene d powers p := (Finset.mem_erase.mp hit.2.1).2
    have same := (mem_insert.mp mem).resolve_right (outside fr _ _)
    exact ne (Subtype.ext (distinct fr same.symm))
  simp [tryBoth, Attempts.trials, Hidden.pair, fixed, heard, present fr p.property, step1, off]

/-- Under hidden case `q`, the first attempt misses and the second hits. -/
theorem logSecond (fr : d.Free) (ne : p ≠ q) :
    heard (scene d powers q) 2 (tryBoth d p q) = [false, true] := by
  have off : ¬ enabled (scene d powers q) (d.mark p) (partner d p) := by
    intro hit
    have same := (mem_insert.mp hit.2.1).resolve_right (outside fr _ _)
    exact ne (Subtype.ext (distinct fr same))
  have stay : step (scene d powers q) (d.mark p) (partner d p) = scene d powers q := by
    rw [step, if_neg off]
  simp [tryBoth, Attempts.trials, Hidden.pair, fixed, heard, off, stay, present fr q.property]

/-- The second pulse is off when the first call hits. -/
theorem secondPulseOff (fr : d.Free) (ne : p ≠ q) : secondPulse d p q p = 0 := by
  simp [secondPulse, logFirst fr ne]

/-- The second pulse is on when the second call hits. -/
theorem secondPulseOn (fr : d.Free) (ne : p ≠ q) : secondPulse d p q q = 1 := by
  simp [secondPulse, logSecond fr ne]

/-- Final field values after coupling the two feedback bits into U and D. -/
def lastValues (d : Two G) (p q h : Past) (f : Bool) (w : H → ℤ) : Division.Values J :=
  if f then
    Division.send after (Division.adjust (now (pulse d p q h) w) middle (secondPulse d p q h)) fromA middle
  else
    Division.send other (Division.adjust (otherNow (pulse d p q h) w) middle (secondPulse d p q h)) last middle

/-- Remaining stock after the final contact into D in either orientation. -/
def lastStock (f : Bool) : Division.Stock J H :=
  if f then Division.retain after fromA middle else Division.retain other last middle

/-- The final contact leaves D with zero remaining stock in both routes. -/
theorem goneAtD (f : Bool) : lastStock f middle = 0 := by
  cases f
  · exact (Field.clears (Field.Four.smallPlan (pre ++ otherPlan)) Field.Four.again).1
  · exact (Field.clears (Field.Four.smallPlan (pre ++ postPlan)) Field.Four.on).1

/-- Total reading at D when the first attempt hits. -/
theorem firstTotal (fr : d.Free) (ne : p ≠ q) (f : Bool) (w : H → ℤ) :
    lastValues d p q p f w middle = (if f then -1 else 0) := by
  have eq : lastValues d p q p f w middle =
      reading f (pulse d p q p) (secondPulse d p q p) w := by
    cases f <;> rfl
  rw [eq, received, pulseOn fr p q, secondPulseOff fr ne]
  cases f <;> simp

/-- Total reading at D when the second attempt hits. -/
theorem secondTotal (fr : d.Free) (ne : p ≠ q) (f : Bool) (w : H → ℤ) :
    lastValues d p q q f w middle = 1 := by
  have eq : lastValues d p q q f w middle =
      reading f (pulse d p q q) (secondPulse d p q q) w := by
    cases f <;> rfl
  rw [eq, received, pulseOff fr ne, secondPulseOn fr ne]
  cases f <;> simp

end
end InTime.AtTheReceiver
