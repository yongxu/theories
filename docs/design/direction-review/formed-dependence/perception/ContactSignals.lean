import InCompany

/-! All readings below are obtained through attempts under Composite.step.
The chart is for the proof. Neither the training data nor the learner
receives an inventory, a transition table or a hidden state label. -/
namespace Composite.Possibility.Four.Echo
open Finset

abbrev Scene := State G
abbrev Bits := Bool × Bool

def offer (s : Scene) (p : Call G) := step s p.1 p.2
def reply (s : Scene) (p : Call G) := decide (enabled s p.1 p.2)

/-- A positive reply is equivalent to an actual change. -/
theorem heard (s : Scene) (p : Call G) : reply s p = true ↔ offer s p ≠ s := by
  simp only [reply,offer,decide_eq_true_eq]
  by_cases e : enabled s p.1 p.2
  · exact iff_of_true e ((forced e).mp rfl).1
  simp [step,e]

def pulse (s : Scene) (p : Call G) : Bool × Scene :=
  (reply s p,offer (offer s p) p)

@[simp] theorem returned (s : Scene) (p : Call G) : (pulse s p).2 = s :=
  undo s p.1 p.2

/-- The second query is made on what the first query left. -/
def sense (s : Scene) : Bits × Scene :=
  let l := pulse s (V,K)
  let r := pulse l.2 (K,J)
  ((l.1,r.1),r.2)

@[simp] theorem restored (s : Scene) : (sense s).2 = s := by simp [sense]

/-- Two commands. Both have the same left operand. -/
def act (a : Bool) : Call G := if a then (T,V) else (T,U)
def doAct (s : Scene) (a : Bool) := offer s (act a)
def echo (s : Scene) (a : Bool) := reply s (act a)

def place (s : Scene) (x : G) (on : Bool) : Scene := if on then insert x s else s
def scene (k : Bool) (b : Bits) : Scene :=
  place (place (place {T,U} K k) V b.1) J b.2
def full : Bits := (true,true)

/-- Record both sides of the actual birth, including the old histories. -/
theorem start :
    Live old firstW ∧ run old firstW = scene false full ∧
    step (run old firstW) U T = scene true full ∧ enabled (run old firstW) U T := by
  rw [paths.2.1,alternatives.1]
  exact ⟨paths.1,by decide,by decide,by decide⟩

theorem birth (b : Bits) :
    enabled (scene false b) U T ∧ step (scene false b) U T = scene true b := by
  obtain ⟨v,j⟩ := b
  cases v <;> cases j <;> decide

/-- A chart of what the actual commands do, verified on all eight scenes. -/
def delta (b : Bits) (a : Bool) : Bits :=
  if a then (b.1,xor b.2 b.1) else (!b.1,b.2)

theorem transition (k : Bool) (b : Bits) (a : Bool) :
    doAct (scene k b) a = scene k (delta b a) ∧
    echo (scene k b) a = (!a || b.1) := by
  obtain ⟨v,j⟩ := b
  cases k <;> cases v <;> cases j <;> cases a <;> decide

theorem response (k : Bool) (b : Bits) :
    (sense (scene k b)).1 = if k then b else (false,false) := by
  obtain ⟨v,j⟩ := b
  cases k <;> cases v <;> cases j <;> decide

/-- Check all alternative encounters, not only the two chosen as sensors. -/
def removable (s : Scene) (z : G) :=
  ∃ x ∈ s, ∃ y ∈ s, enabled s x y ∧ x*y = z

private theorem all_pairs {s : Scene} {z : G} (m : z ∈ s) :
    CanLeave s z ↔ removable s z := by
  rw [leave_by_product m]
  exact ⟨fun ⟨x,y,h,p⟩ => ⟨x,h.1,y,h.2.1,h,p⟩,
    fun ⟨x,_,y,_,h,p⟩ => ⟨x,y,h,p⟩⟩

set_option maxRecDepth 4096 in
/-- In this family the signal answers an operational question about
the whole repertoire. It does not just indicate a particular match. -/
theorem meaning (k : Bool) (b : Bits) :
    ((sense (scene k b)).1.1 = true ↔ Repairs (scene k b) U) ∧
    ((sense (scene k b)).1.2 = true ↔ Repairs (scene k b) T) := by
  have u : U ∈ scene k b := by
    obtain ⟨v,j⟩ := b; cases k <;> cases v <;> cases j <;> decide
  have t : T ∈ scene k b := by
    obtain ⟨v,j⟩ := b; cases k <;> cases v <;> cases j <;> decide
  rw [← leave_iff,← leave_iff,all_pairs u,all_pairs t,response]
  unfold removable
  obtain ⟨v,j⟩ := b
  cases k <;> cases v <;> cases j <;> decide

/-- If access to a different pair is supplied, J could be sensed
before the birth. The cost and object affected differ. -/
theorem other_access (b : Bits) :
    reply (scene false b) (T,J) = b.2 ∧
    (b.2 = true → X ∈ offer (scene false b) (T,J)) := by
  obtain ⟨v,j⟩ := b; cases v <;> cases j <;> decide

theorem interrupted :
    U ∉ offer (scene true full) (V,K) ∧ T ∉ offer (scene true full) (K,J) ∧
    ¬enabled (offer (scene true full) (V,K)) T U ∧
    ¬enabled (offer (scene true full) (K,J)) T V := by decide

end Composite.Possibility.Four.Echo
