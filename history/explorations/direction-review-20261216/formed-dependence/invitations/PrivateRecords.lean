import WithAnOutside

/-! This observer keeps all direct contacts since birth, in order,
including which way they went and whether they made or withdrew their
product. No one sees the other's private history or counts outside time. -/
namespace Composite.Invitation
variable {H : Type*} [Group H] [DecidableEq H]

abbrev Book (H : Type*) := List (Call H × Bool)

def events (s : State H) : Script H → Book H
  | [] => []
  | (x,y)::l =>
    if enabled s x y then
      ((x,y),decide (x*y ∉ s))::events (step s x y) l
    else events s l

def enter (i x y : H) (b : Bool) (r : Book H) : Book H :=
  if i = x*y then
    if b then [((x,y),true)] else []
  else if i = x ∨ i = y then ((x,y),b)::r else r

def readAt (i : H) (r : Book H) : Book H → Book H
  | [] => r
  | ((x,y),b)::l => readAt i (enter i x y b r) l

theorem events_append (s : State H) (l z : Script H) :
    events s (l ++ z) = events s l ++ events (run s l) z := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    simp only [List.cons_append,events,run]
    split
    next m => rw [ih,List.cons_append]
    next m => rw [step,if_neg m,ih]

theorem event_hits (s : State H) (l : Script H) :
    events s l = events s (hits s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [events,hits]
    split
    next m => rw [events,if_pos m,← ih]
    next m => exact ih _

theorem read_append (i : H) (r l z : Book H) :
    readAt i r (l ++ z) = readAt i (readAt i r l) z := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => rcases a with ⟨⟨_,_⟩,_⟩; exact ih _

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def notebook (early d : Bool) (i : G) : Book G :=
  readAt i [] (events old (past ++ (if early then recordAt d :: withdrawal else reversedOrder d)))

def beforeX (i : G) := readAt i [] (events old past)

def entries (early d : Bool) : Book G :=
  if early then [(recordAt d,true),((X,K),true),(useAt d,false),((U,K),false)]
  else [(recordAt d,true),(useAt d,false),((X,K),true),((U,K),false)]

theorem record_prefix (early d : Bool) (i : G) :
    notebook early d i = readAt i (beforeX i) (entries early d) := by
  rw [notebook,events_append,read_append]
  have e : run old past = near.here := by
    rw [← recovered_past,point,same_matter]; rfl
  rw [e]
  have k : events near.here (if early then recordAt d :: withdrawal else reversedOrder d) =
      entries early d := by
    rw [event_hits]
    have a : hits near.here (if early then recordAt d :: withdrawal else reversedOrder d) =
        if early then withTrace d else reversedOrder d := by
      cases early <;> cases d <;> decide
    rw [a]
    cases early <;> cases d <;> decide
  rw [k]
  rfl

def lifeZ (d : Bool) : Book G := [(useAt d,false),(recordAt d,true)]

/-- The child J and the other child each know both their own parents.
No old entry before their birth is available. -/
theorem full_records (early d : Bool) :
    notebook early d J = [((X,K),true)] ∧
    notebook early d (traceItem d) = lifeZ d ∧
    notebook early d T = beforeX T ∧
    notebook early d K = ((U,K),false)::((X,K),true)::beforeX K := by
  simp only [record_prefix]
  suffices ∀ m : G → Book G,
      readAt J (m J) (entries early d) = [((X,K),true)] ∧
      readAt (traceItem d) (m (traceItem d)) (entries early d) = lifeZ d ∧
      readAt T (m T) (entries early d) = m T ∧
      readAt K (m K) (entries early d) = ((U,K),false)::((X,K),true)::m K from this beforeX
  intro m
  cases early <;> cases d <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Even all the surviving books taken together cannot tell these
histories apart. In contrast, the message received from X can. -/
theorem same_diaries (d : Bool) :
    (∀ i ∈ (startAt d true).here, notebook true d i = notebook false d i) ∧
    (arrived d).note (traceItem d) ≠ (late d).note (traceItem d) := by
  constructor
  · obtain ⟨j,z,t,k⟩ := full_records true d
    obtain ⟨j',z',t',k'⟩ := full_records false d
    rw [exactly]
    intro i p
    change i ∈ (insert (traceItem d) {T,U,K,J} : Scene).erase U at p
    simp only [mem_erase,mem_insert,mem_singleton] at p
    rcases p with ⟨n,h|h|h|h|h⟩ <;> subst i
    · exact z.trans z'.symm
    · exact t.trans t'.symm
    · exact (n rfl).elim
    · exact k.trans k'.symm
    · exact j.trans j'.symm
  · rw [from_X,lost_link]
    cases d <;> decide

end Composite.Possibility.Four.Echo
