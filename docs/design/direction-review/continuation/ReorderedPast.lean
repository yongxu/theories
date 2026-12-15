import NecessaryReadings

/-! The same seventeen successful contacts as a multiset. A change
of order can leave all eleven items present while breaking the link
between the transmitted signal and the material effect. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite
open JointDecision.Attempts.Futures.Handoff
open Four Four.Local
set_option maxRecDepth 4096

def reordered := making ++ [(e,d),(h,g),(key 3,g),(key 3,g),(h,key 3),(a,h),(h,key 3)]

theorem permuted : Shared.prior.Perm reordered := by
  have eq : Shared.prior =
      making ++ [(a,h),(e,d),(h,g),(key 3,g),(key 3,g),(h,key 3),(h,key 3)] := by decide
  rw [eq,reordered]
  apply List.Perm.append_left
  have move := List.perm_middle (a := (a,h))
    (l₁ := [(e,d),(h,g),(key 3,g),(key 3,g),(h,key 3)]) (l₂ := [(h,key 3)])
  exact move.symm

def past (other : Bool) := if other then reordered else Shared.prior

def before (other : Bool) :=
  past other ++ [if other then (e,d) else (a,h)] ++ copies 0

def now (other : Bool) := (before other).foldl act origin

set_option maxHeartbeats 5000000 in
/-- Both preparations end in the same stock before the extra hidden
event. Both then lose one item, and send identical bits. -/
theorem sameInputs :
    run source reordered = run source Shared.prior ∧
    (∀ b, Live source (before b) ∧ quiet origin (before b) = true ∧
      enabled (now b).scene.stock c f ∧
      (now b).scene.stock.card = 10 ∧
      tape origin (before b) = [(true,false),(false,false)] ∧
      (read (now b) c).out = true) ∧
    v ∉ (now false).scene.stock ∧ v ∈ (now true).scene.stock := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro b
  constructor
  · cases b <;> simp only [before,past,Bool.false_eq_true,if_false,if_true,live_append,
      copies,Live,formation.1,reordered,encountered.1] <;> decide
  cases b <;> decide

theorem cannotCalibrate :
    ¬ ∃ π : Tape → Bool → Bool, ∀ b,
      both 1 (now b).scene.stock c f (π (tape origin (before b)) (read (now b) c).out) := by
  rintro ⟨π,works⟩
  have h (b : Bool) : π [(true,false),(false,false)] true = true ↔ v ∈ (now b).scene.stock := by
    obtain ⟨_,_,on,_,input,last⟩ := sameInputs.2.1 b
    have req := (criterion on _).mp (works b)
    rw [input,last,products.2.1] at req
    exact req
  exact sameInputs.2.2.1 ((h false).mp ((h true).mpr sameInputs.2.2.2))

end ContinuationChoice.Encounter.Field.Renew
