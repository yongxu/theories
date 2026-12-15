import AcrossAllOrders

/-! No schedule coordinates in the reader. On these fixed lists a
synchronized anonymous tape suffices. Its total misses can answer
the immediate question but not the urgent handoff. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

open InTime.AtTheReceiver

def fromTape (xs : List Bool) : History :=
  (xs[2]?.getD false && xs[3]?.getD false,xs[4]?.getD false && xs[5]?.getD false)

theorem recognizable (ij : Timing) : fromTape (audio ij) = bits ij := by
  rw [(allOrders ij).2.1,(allOrders ij).2.2]
  exact (by decide : ∀ i j : Fin 7, i ≤ j → fromTape (tape i j) = intervals i j)
    _ _ ij.property

noncomputable section

def sumInstead (k : History) := reading true (-pulseAt k.1) (pulseAt k.2) 0

theorem equalCount :
    Several.informed stock goal (own stock goal) ∅ sumInstead ∧
    ¬follow stock goal sumInstead := by
  rw [parityIff paired,consecutive paired]
  simp only [tells,sumInstead,received,if_true]
  decide

def absentOne (n : Bool) := if n then b else a

/-- Both choose from the question, a shared convention and local
feedback. Only the first has the magnitude of the received value. -/
theorem useMagnitude (i : Bool) :
    ∃ D : ℕ → Plan M, ∃ q : Plan M, ∀ ij : Timing, ∀ bg : Background,
      let k := fromTape (audio ij)
      let value := reading true (pulseAt k.1) (pulseAt k.2) bg
      let t := actual ij
      let p := D value.natAbs
      let mid := finish t 2 p
      fulfills (own stock goal i) t (goal i) 2 p ∧
      keptDuring (stock.erase (absentOne i)) t (path t 2 p) ∧
      finish mid 1 q = insert (goal i) t ∧
      finish mid 2 q = insert (goal (!i)) (insert (goal i) t) := by
  have license : absentOne i ∈ own stock goal (!i) ∧ absentOne i ∉ own stock goal i := by
    cases i <;> decide
  obtain ⟨D,q,ok⟩ := (onlyThis paired i _).mpr license
  refine ⟨fun x => D (decide (x ≠ 0)),q,fun ij bg => ?_⟩
  have sign : ∀ k : History, decide ((pulseAt k.2 - pulseAt k.1).natAbs ≠ 0) = parity k := by
    decide
  simp only [recognizable,liveHistories,received,if_true,sign]
  exact ok (bits ij)

end

end JointDecision.Attempts.Futures.Handoff.Four
