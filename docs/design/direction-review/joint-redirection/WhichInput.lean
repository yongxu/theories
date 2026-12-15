import SameAnswers
import TheActualHandoff

/-! The first two attempts specify which partner was left. The
choice of the order in the following three attempts is independent.
Compare the three delivery replies with one input of the first
delivery attempt, whether or not that pair was enabled. -/
set_option autoImplicit false
namespace InTime.Arrivals.Later
open Composite Finset JointDecision.Hidden JointDecision.Attempts
open JointDecision.Hidden.Delivery LastCrossing
noncomputable section
universe u
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G} {p q : Past}

structure Route where
  earlier : Bool
  first : Bool
  deriving DecidableEq

def carries (w : Route) := decide (w.earlier = w.first)
def result (keepOld : Bool) (w : Route) := if keepOld then w.earlier else !w.earlier

def program (d : Two G) (p q : Past) (b : Bool) :=
  shortList d (which p q b) (which p q (!b))

def before (d : Two G) (p q : Past) (w : Route) := afterTrials d p q (which p q w.earlier)

def delivered (d : Two G) (p q : Past) (w : Route) :=
  finish (before d p q w) 3 (fixed (program d p q w.first))

def answers (d : Two G) (p q : Past) (w : Route) :=
  heard (before d p q w) 3 (fixed (program d p q w.first))

def firstCall (d : Two G) (p q : Past) (w : Route) :=
  (program d p q w.first).headD (d.a,d.a)

def input (d : Two G) (p q : Past) (w : Route) := record d (firstCall d p q w)

def replies (b : Bool) := [b,!b,b]

omit [DecidableEq G] in
theorem sameProduct (d : Two G) (p q : Past) (w : Route) :
    let c := firstCall d p q w
    c.1*c.2 = extra d p q := by
  obtain ⟨a,_|_⟩ := w
  · rw [symmetric];exact plusMark ..
  exact plusMark ..

theorem readCall (fr : d.Free) (p q : Past) (w : Route) :
    history (input d p q w) = which p q (!w.first) := by
  let m := which p q (!w.first)
  have h : input d p q w = note d powers (record d) m := rfl
  rw [h]
  change history (note d powers (record d) m) = m
  obtain ⟨k,e⟩ := history.surjective m
  rw [← e,recorded fr]

variable (fr : d.Free) (ne : p ≠ q)
include fr ne

theorem outcome (w : Route) :
    delivered d p q w = givenStock d powers p q (carries w) ∧
    answers d p q w = replies (carries w) ∧
    retains (before d p q w) d.a (before d p q w) (program d p q w.first) := by
  have diff : p.val ≠ q.val := fun e => ne (Subtype.ext e)
  have one := withGap fr p.property q.property diff (spacedPair ne)
  have two := withGap fr q.property p.property diff.symm (spacedPair ne.symm)
  have r := receipts fr p.property q.property diff (spacedPair ne)
  have s := receipts fr q.property p.property diff.symm (spacedPair ne.symm)
  unfold delivered answers before finish
  rw [realStart fr ne,fixedPath _ _ _ (by simp [program,shortList])]
  obtain ⟨a,b⟩ := w
  cases a <;> cases b
  · refine ⟨?_,s.1,two.2.2.1⟩
    exact two.1.trans (by rw [symmetric d q.val p.val,eitherOrder d powers q.val p.val];rfl)
  · exact ⟨one.2.1,r.2,one.2.2.2⟩
  · exact ⟨two.2.1.trans (eitherOrder ..),s.2,two.2.2.2⟩
  exact ⟨one.1,r.1,one.2.2.1⟩

theorem inputIff (w v : Route) : input d p q w = input d p q v ↔ w.first = v.first := by
  rw [← history.injective.eq_iff,readCall fr,readCall fr]
  cases w.first <;> cases v.first <;> simp [LastCrossing.which,ne,ne.symm]

end
end InTime.Arrivals.Later
