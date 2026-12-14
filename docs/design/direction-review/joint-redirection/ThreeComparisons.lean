import HowFarTogether

/-!
A connected five-node witness. Three comparisons can require a
difference greater than one. Two comparisons without constants cannot
separate the tiny supply from the product of its marginals.
-/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation

def tiny (x : ℤ) := -1 ≤ x ∧ x ≤ 1

theorem twoEnoughToImitate (f : Bool → ℤ) (p : Bool × Bool) (q : Option Bool × Option Bool) :
    ∃ g, supply tiny g ∧ sameResult (compareAt f p) (compareAt g p) ∧
      sameResult (compareAt (next f p) q) (compareAt (next g p) q) := by
  have choose : ∃ d, tiny d ∧ sameResult (net f) d := by
    rcases lt_trichotomy 0 (net f) with e|e|e
    · exact ⟨1,by unfold tiny sameResult;omega⟩
    · exact ⟨0,by unfold tiny sameResult;omega⟩
    · exact ⟨-1,by unfold tiny sameResult;omega⟩
  obtain ⟨d,small,sign⟩ := choose
  obtain ⟨g,eq,both⟩ := twice f d sign p q
  exact ⟨g,(source ..).mpr (by rwa [eq]),both⟩

namespace Witness
inductive Node | a | d | r | s | last
open Node

def op : Node → Sum Bool Result
  | a => .inl true
  | d => .inl false
  | _ => .inr .left

def src : (n : Node) → NamedPorts Port Bool (op n) → Node
  | a,i => nomatch i
  | d,i => nomatch i
  | r,i => if (show Bool from i) then a else d
  | s,i => if (show Bool from i) then r else d
  | last,i => if (show Bool from i) then r else s

def test : Diagram (NamedPorts Port Bool) Node := ⟨last,op,src⟩

def rank : Node → ℕ
  | a | d => 0
  | r => 1
  | s => 2
  | last => 3

theorem earlier : WellFounded test.Earlier := by
  refine Subrelation.wf ?_ (measure rank).wf
  rintro _ n ⟨i,rfl⟩
  change rank (src n i) < rank n
  cases n with
  | a => nomatch i
  | d => nomatch i
  | r | s | last =>
    change Bool at i
    cases i <;> decide

def values : Node → ℤ
  | a => 3
  | d => 1
  | r => 2
  | s | last => 1

theorem falsePositive :
    MayFeed rule (recombine (supply tiny)) test ∧ ¬ MayFeed rule (supply tiny) test := by
  constructor
  · refine ⟨inputs 3 1,apart ⟨0,by unfold tiny;decide⟩ _,values,?_⟩
    intro n
    cases n <;> simp [test,pins,op,inputs,rule,values,net,src,shows]
  · rintro ⟨f,actual,v,run⟩
    have one : v a = f true := run a
    have two : v d = f false := run d
    have base : v r = v a - v d ∧ 0 < v r := run r
    have less : v s = v r - v d ∧ 0 < v s := run s
    have pos : v last = v r - v s ∧ 0 < v last := run last
    have bound := (source ..).mp actual
    unfold tiny net at bound
    omega

end Witness
end JointDecision.Field.Currents
