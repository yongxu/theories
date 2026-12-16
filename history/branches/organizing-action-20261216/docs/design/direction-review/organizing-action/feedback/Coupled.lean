import FourStates

/-! Run the visit and the receiving trace together. The latter uses
only its own present state and the listener's exposed port. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

variable {S : Type} (f : S → Option Bool → S)

/-- The schedule selects the kind of activity. Both make the same
local report to the new partner before modifying the listener. -/
def correct (s : Desk × S) : Nat → Desk × S
  | 0 => s
  | j+1 => correct ({s.1 with ear := spend s.1.ear},f s.2 (port s.1.ear)) j

def visitBeat (d : H) (s : Desk × S) : Desk × S :=
  (episode 0 (wire d) unitWork s.1, f s.2 (port s.1.ear))

def liveRun (s : Desk) (j : Nat) (d : H) (x : S) :=
  let p := correct f (s,x) j
  let q := visitBeat f d (visitBeat f d p)
  correct f q (size q.1.ear)

theorem correct_eq (s : Desk) (x : S) (j : Nat) :
    correct f (s,x) j =
      ({s with ear := drain s.ear j},(repairs s.ear j).foldl f x) := by
  induction j generalizing s x with
  | zero => rfl
  | succ j ih =>
    rw [correct,ih,repairs,List.foldl_cons,drain_succ]

theorem visitBeat_eq (d : H) (s : Desk) (x : S) :
    visitBeat f d (visitBeat f d (s,x)) =
      (visit d s,f (f x (port s.ear)) (port (hit s.ear (!wire d)))) := by
  simp only [visitBeat,episode,visit_once,visit]

theorem runs_online {w : Work} (q : Window w) (i : Nat) (d : H) (x : S) :
    liveRun f q.desk (q.early i) d x =
      (q.resume i d, (q.heard i d).foldl f x) := by
  dsimp only [liveRun]
  rw [correct_eq f q.desk x (q.early i),visitBeat_eq]
  change correct f (visit d (q.begin i),_) (size (visit d (q.begin i)).ear) = _
  rw [correct_eq,Window.resume,restDesk]
  congr 1
  rw [visit_ear,Window.heard,whole,List.foldl_append]
  rfl

theorem same_repairs {h g : H} (eq : outside h = outside g) (j : Nat) :
    outside (drain h j) = outside (drain g j) ∧ repairs h j = repairs g j := by
  induction j generalizing h g with
  | zero => exact ⟨eq,rfl⟩
  | succ j ih =>
    have e : outside (spend h) = outside (spend g) := by
      simp only [spend,inject_outside,read_outside,eq]
    rw [drain_succ,drain_succ,repairs,repairs,read_outside,read_outside,eq,(ih e).2]
    exact ⟨(ih e).1,rfl⟩

theorem same_signals {h g d e : H} (eq : outside h = outside g) (same : wire d = wire e)
    (j : Nat) : whole h j d = whole g j e := by
  have t := same_repairs eq j
  have last : outside (twice (drain h j) (some (!wire e))) =
      outside (twice (drain g j) (some (!wire e))) := by rw [twice_outside,twice_outside,t.1]
  simp only [whole,reports,t.2,same,read_outside,t.1,hit_outside,size,twice_outside,
    (same_repairs last _).2]

end Organizing.Ports.Drafts.Feedback
