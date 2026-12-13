import ContactEcho
import EntryOutcome
import BeforeDelivery

/-!
A second, distinct task using the same apparatus. This time a source
encodes whether an incident is dangerous in two antipodal phases. The
binary output actually sets the controller's third channel. The source,
the channel wiring and any decision to install must be supplied.
-/
namespace ContactEntry
open ContactEcho EntryOutcome EntryRecord EncounterEntry
open scoped Classical
noncomputable section

def plus : Phase := ⟨1,0,by norm_num⟩
def emit (danger : Bool) : Phase := if danger then plus else opp plus

/-- With the same detector on the safe control a false alarm has positive
probability if the original bath can be lost. -/
theorem detector (k : ℝ) :
    probability k plus (emit true) = (1+k)/2 ∧
    probability k plus (emit false) = (1-k)/2 := by
  rw [law, law]
  simp [emit, plus, opp, sub_eq_add_neg]

def chance (k : ℝ) (r s : Nat) (q : Question) : ℝ :=
  let t := probability k plus (emit true)
  (if room r s q true then t else 0) + (if room r s q false then 1-t else 0)

/-- A physical signal, a question which uses it, and the budget window
are all necessary for the retention parameter to affect the outcome. -/
theorem gateLaw (k : ℝ) (r s : Nat) (q : Question) (see : Visible q) :
    chance k r s q =
      if s < 4 ∨ r < 4 then 0
      else if 9 ≤ r then 1
      else if q.ask unseen.world then (1+k)/2 else 0 := by
  simp only [chance, boundary r s q see, (detector k).1]
  cases q.ask unseen.world <;> simp <;> split_ifs <;> first | omega | ring

/-- The two possible handling instructions give different operational
roles to the same readout. Clearing is an instruction, not a way to
permit installation despite an objection. -/
theorem authority (y : Bool) :
    (BeforeDelivery.Possible 5 4 wider (fault y) later .install ↔ y = true) ∧
    ¬ BeforeDelivery.Possible 5 4 wider (fault y) later .clear := by
  rw [BeforeDelivery.originalIff, (BeforeDelivery.refusal _ _ _ _ _).1, gate]
  cases y <;> decide

/-- Charge the extra read one step and one reserve unit before allocating
the controller's budget. The free comparison sees only the first marginal. -/
theorem timePrice :
    born plus (QuantumOperatorLayer.partialTraceB_density (first (emit true))) =
      chance 0 5 4 wider ∧
    chance 0 5 4 wider = 1/2 ∧ chance 1 4 3 wider = 0 ∧ chance 1 5 4 wider = 1 := by
  rw [localOnly, gateLaw _ _ _ _ widerVisible, gateLaw _ _ _ _ widerVisible,
    gateLaw _ _ _ _ widerVisible]
  norm_num [show wider.ask unseen.world = true from rfl]

end
#print axioms detector
#print axioms gateLaw
#print axioms authority
#print axioms timePrice
end ContactEntry
