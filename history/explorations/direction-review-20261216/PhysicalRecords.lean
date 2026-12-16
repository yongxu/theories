import Settlement
import DrawAgreement
import PhaseQuestion

/-!
The two single-inward profiles are equally likely. This is a question after
the draw, not a probability distribution over equilibria. The optional memory
is programmed from a classical site at tick seven. It is not a claim that
the line evolves unitarily. The receiver has no independent record.
-/

namespace PhysicalRecords

open Dao.Analysis.Probability Dao.Analysis.QuantumExactSlice
open DecisionSufficiency InformationGap Settlement DrawAgreement JointTrace PhaseQuestion
open Dao.Core.LocalRegeneration

noncomputable section

variable (b r s : Bool) (g ℓ : ℝ)
variable {Y : Type} [Fintype Y]

theorem ticketCriterion (K : FinKernel Bool Y) (lo : ℓ < g) (hi : g < 2*ℓ) :
    Works b r s g ℓ K ↔ ∀ z x t, Ticket fair (fun i => diracDist i) K z
      (((diracDist x).w z + (diracDist t).w z) / 2) :=
  (worksIff b r s g ℓ K lo hi).trans (gapZeroIffTickets _ _ _)

def priorBit (x : Bool) := entry b r s x (!x)
def history (x : Bool) := eight b r s x (!x)

theorem identical : history b r s false = history b r s true := by
  funext i
  exact (joint b r s false true i).trans (joint b r s true false i).symm

/-- Even allowing a random report from the entire current line cannot
beat guessing. -/
theorem lateBest (readout : State → FinDist Y) (lo : ℓ < g) (hi : g < 2*ℓ) :
    IsGreatest (Set.range (rate b r s g ℓ (fun x => readout (history b r s x)))) (1/2) :=
  blind b r s g ℓ _ lo hi (congrArg readout (identical b r s))

/-- Read the X-positive probability of the encoded eigenstate. Only used
where this probability is either zero or one. -/
def exactX (ρ : QMat 2) := decide (qMatTrace (qMatMul ρ plusState) = QRoot2I.one)

theorem phaseRead (x : Bool) : exactX (phase (priorBit b r s x)) = x := by
  simp only [exactX, priorBit, entryExact, distinguish]
  cases x <;> decide

theorem clean (lo : ℓ < g) (hi : g < 2*ℓ) :
    Works b r s g ℓ (fun x => diracDist (exactX (phase (priorBit b r s x)))) := by
  rw [worksIff _ _ _ _ _ _ lo hi, deterministic]
  intro x t _ _ h
  simpa only [phaseRead] using h

theorem erasedBest (readout : QMat 2 → FinDist Y) (lo : ℓ < g) (hi : g < 2*ℓ) :
    IsGreatest (Set.range (rate b r s g ℓ
      (fun x => readout (erase (phase (priorBit b r s x)))))) (1/2) := by
  apply blind _ _ _ _ _ _ lo hi
  simp only [priorBit,entryExact,erased]

/-- Use the same classical bit and the same physical operation, but
store the distinction in the unaffected Z basis. -/
def basis (x : Bool) := if x then projZ1 else projZ0
def exactZ (ρ : QMat 2) := decide (ρ 1 1 = QRoot2I.one)

theorem basisRead (x : Bool) : exactZ (erase (basis (priorBit b r s x))) = x := by
  unfold priorBit
  rw [entryExact]
  cases x
  · change exactZ (erase projZ0) = false
    rw [preservesZ0]; decide
  · change exactZ (erase projZ1) = true
    rw [preservesZ1]; decide

theorem kept (lo : ℓ < g) (hi : g < 2*ℓ) :
    Works b r s g ℓ (fun x => diracDist (exactZ (erase (basis (priorBit b r s x))))) := by
  rw [worksIff _ _ _ _ _ _ lo hi, deterministic]
  intro x t _ _ h
  simpa only [basisRead] using h

/-- The value-optimal half-share is not by itself a strict incentive
for the four simultaneous choices. -/
theorem priceBoundary (lo : ℓ < g) (hi : g < 2*ℓ) :
    (∀ x, Better b r s g ℓ x (halfShare g x)) ∧ ¬ Agreement b r s g ℓ (g/2) := by
  refine ⟨fun x => (shareIff b r s g ℓ lo hi x x).mpr rfl, ?_⟩
  rw [agreementIff _ _ _ _ _ _ (by linarith)]
  simp

#print axioms ticketCriterion
#print axioms identical
#print axioms lateBest
#print axioms phaseRead
#print axioms clean
#print axioms erasedBest
#print axioms basisRead
#print axioms kept
#print axioms priceBoundary

end
end PhysicalRecords
