import CarryTheNewAnswer
import AllTheQuestionsAtOnce
import HeardCalls

/-! Four actual deliveries from one pair. No question has been asked
at the time these two answers become available. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

def goal (i : Bool) : M := if i then v else u

theorem paired : Two stock goal := by
  have both : Alternatives stock (options goal) := by
    apply ofInquiries (by decide)
    intro x m
    rcases mem_insert.mp m with eq|eq
    · exact ⟨left,each.1,eq.symm⟩
    exact ⟨right,each.2,(mem_singleton.mp eq).symm⟩
  refine ⟨both,by decide,?_⟩
  intro i
  cases i
  · exact ⟨a,by decide⟩
  exact ⟨b,by decide⟩

def tool : M := g*f
def rounds : Script M := [(g,f),(tool,f),(g,tool),(tool,f),(g,tool),(g,f)]

/-- Interleave two fixed lists. Count how many of the six
contacts have happened before each of the other two attempts. -/
abbrev Timing := {ij : Fin 7 × Fin 7 // ij.1 ≤ ij.2}

def shuffle (i j : Fin 7) : Script M :=
  rounds.take i.val ++ [(b,g)] ++ (rounds.drop i.val).take (j.val-i.val) ++
    [(a,h)] ++ rounds.drop j.val

def timing (ij : Timing) := fixed (shuffle ij.val.1 ij.val.2)
def actual (ij : Timing) := finish (run source making) 8 (timing ij)
def audio (ij : Timing) := heard (run source making) 8 (timing ij)
def bits (ij : Timing) : History :=
  ((audio ij)[ij.val.1.val]?.getD false,(audio ij)[ij.val.2.val+1]?.getD false)

def intervals (i j : Fin 7) : History :=
  (decide (i.val < 2 ∨ 4 ≤ i.val),decide (j.val < 3 ∨ 5 ≤ j.val))

def tape (i j : Fin 7) : List Bool :=
  List.replicate i.val true ++ [(intervals i j).1] ++
    List.replicate (j.val-i.val) true ++ [(intervals i j).2] ++ List.replicate (6-j.val) true

set_option maxHeartbeats 1200000 in
theorem allOrders (ij : Timing) :
    actual ij = delivered stock goal (intervals ij.val.1 ij.val.2) ∧
    audio ij = tape ij.val.1 ij.val.2 ∧
    bits ij = intervals ij.val.1 ij.val.2 := by
  have checked : ∀ i j : Fin 7, i ≤ j →
      finish stock 8 (fixed (shuffle i j)) = delivered stock goal (intervals i j) ∧
      heard stock 8 (fixed (shuffle i j)) = tape i j := by decide
  have read : ∀ i j : Fin 7, i ≤ j →
      ((tape i j)[i.val]?.getD false,(tape i j)[j.val+1]?.getD false) = intervals i j := by decide
  obtain ⟨⟨i,j⟩,le⟩ := ij
  simp only [actual,bits,audio,timing,encountered.2.1,(checked i j le).1,(checked i j le).2,
    read i j le,and_self]

theorem liveHistories (ij : Timing) : actual ij = delivered stock goal (bits ij) := by
  rw [(allOrders ij).1,(allOrders ij).2.2]

theorem everyResult : Function.Surjective bits := by
  rintro ⟨l,r⟩
  cases l <;> cases r
  · exact ⟨⟨(2,3),by decide⟩,(allOrders _).2.2⟩
  · exact ⟨⟨(2,2),by decide⟩,(allOrders _).2.2⟩
  · exact ⟨⟨(0,3),by decide⟩,(allOrders _).2.2⟩
  exact ⟨⟨(0,0),by decide⟩,(allOrders _).2.2⟩

theorem heardFirst {G : Type*} [Group G] [DecidableEq G] (s : State G) (p : Plan G) :
    firstRead s p = (heard s 2 p).headD false := by
  cases p <;> rfl

end JointDecision.Attempts.Futures.Handoff.Four
