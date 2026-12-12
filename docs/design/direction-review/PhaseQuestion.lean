import Dao.Analysis.QuantumExactSlice

/-!
# Two questions for the same encoded qubit

Forgetting the outcome of a Z measurement erases the distinction between
the two X eigenstates while preserving the two Z eigenstates.
-/

namespace PhaseQuestion

open Dao.Analysis.QuantumExactSlice

/-- The density matrix of the negative X eigenstate. -/
def minusState : QMat 2 :=
  fun i j => if i = j then QRoot2I.half else QRoot2I.neg QRoot2I.half

def phase : Bool → QMat 2
  | false => minusState
  | true => plusState

/-- The Z measurement with its outcome discarded. -/
def erase (ρ : QMat 2) := ludersStep2 projZ0 projZ1 ρ

theorem erasedToMixed (b : Bool) :
    erase (phase b) = diagStateQ (1 / 2) (1 / 2) := by
  funext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    (simp only [erase, phase, ludersStep2, qMatAdd, qMatMul, qMatSum, Fin.sum_univ_two,
      minusState, plusState, projZ0, projZ1, diagStateQ, QRoot2I.haddEqAdd,
      QRoot2I.ofRat, QRoot2I.one, QRoot2I.zero, QRoot2I.half, QRoot2I.neg,
      QRoot2I.add, QRoot2I.mul]
     ext <;> norm_num)

theorem erased : erase (phase false) = erase (phase true) :=
  (erasedToMixed false).trans (erasedToMixed true).symm

/-- Before erasure, the positive X outcome distinguishes the two states. -/
theorem distinguish (b : Bool) :
    qMatTrace (qMatMul (phase b) plusState) = if b then QRoot2I.one else QRoot2I.zero := by
  cases b <;>
    (simp only [phase, qMatTrace, qMatMul, qMatSum, Fin.sum_univ_two,
      plusState, minusState, QRoot2I.haddEqAdd, QRoot2I.zero, QRoot2I.one,
      QRoot2I.half, QRoot2I.neg, QRoot2I.add, QRoot2I.mul]
     ext <;> norm_num)

theorem afterErase (b : Bool) :
    qMatTrace (qMatMul (erase (phase b)) plusState) = QRoot2I.half := by
  rw [erasedToMixed]
  simp only [qMatTrace, qMatMul, qMatSum, Fin.sum_univ_two, diagStateQ, plusState,
    QRoot2I.haddEqAdd, QRoot2I.ofRat, QRoot2I.zero, QRoot2I.half, QRoot2I.add, QRoot2I.mul]
  ext <;> norm_num

theorem preservesZ0 : erase projZ0 = projZ0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [erase, ludersStep2, qMatAdd, qMatMul, qMatSum, Fin.sum_univ_two,
      projZ0, projZ1, QRoot2I.haddEqAdd, QRoot2I.one, QRoot2I.zero, QRoot2I.add, QRoot2I.mul]
     ext <;> norm_num)

theorem preservesZ1 : erase projZ1 = projZ1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [erase, ludersStep2, qMatAdd, qMatMul, qMatSum, Fin.sum_univ_two,
      projZ0, projZ1, QRoot2I.haddEqAdd, QRoot2I.one, QRoot2I.zero, QRoot2I.add, QRoot2I.mul]
     ext <;> norm_num)

#print axioms erased
#print axioms distinguish
#print axioms afterErase
#print axioms preservesZ0
#print axioms preservesZ1

end PhaseQuestion
