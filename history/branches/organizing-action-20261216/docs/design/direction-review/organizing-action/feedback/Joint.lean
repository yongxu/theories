import Inscribe

/-! Let the growing second trace take the last job. Its own activity
uses it up. Retain the physical histories for the next encounter. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

variable {w : Work}

def path (q : Window w) (i : Nat) (d : H) :=
  q.heard i d ++ evidence w (wire d) (q.resume i d)

def prepare (q : Window w) (i : Nat) (d : H) (m : Marks) :=
  start readPulse w (wire d) (liveRun readPulse q.desk (q.early i) d m)

theorem together_eq (q : Window w) (i : Nat) (d : H) (m : Marks) :
    prepare q i d m =
      (first 0 (wire d) w.u w.v (q.resume i d),(path q i d).foldl readPulse m) := by
  rw [prepare,runs_online,start_eq,path,List.foldl_append]

theorem available (q : Window w) (i : Nat) (d : H) :
    (path q i d).filterMap id =
      live q.desk.ear (q.early i) d ++ List.replicate (count w) (wire d) := by
  rw [path,List.filterMap_append,echoes _ _ (q.resumed i d).1]
  rfl

/-- At use the first trace is left in place. The second actually
does the work and is retained after its last active beat. -/
def doLast (w : Work) (t : Desk × Marks) : Desk × Marks :=
  let m := growLast w t.2
  (episode 0 false m t.1, t.2.1, (atBeat t.1.pages m (size m)).work)

def useNow (q : Window w) (i : Nat) (d : H) (p : Marks) :=
  doLast w (prepare q i d p)

def Finished (w : Work) (charge : Nat) (t : Desk × Marks) :=
  Ready t.1 (size w.u) ∧ t.1.extra = charge ∧ port t.2.2 = none

theorem use_mark (q : Window w) (i : Nat) (d : H) (p : Marks)
    (off : port p.2 = none)
    (seen : listen (port p.1) ((path q i d).filterMap id) = some (wire d)) :
    Finished w q.desk.extra (useNow q i d p) := by
  let t := ((path q i d).filterMap id).foldl catchPulse p
  have job := work_from_mark w t (wire d) (triggered _ _ _ off seen)
  let m := growLast w t
  have ready := q.resumed i d
  have r := before ready.1 w.short 0 (wire d)
  have z : outside (together w (q.resume i d) d m).ear = 0 := by
    have v := first_use w _ ready.1 d m job.2.1
    rw [if_pos job.1,size] at v
    omega
  rw [useNow,together_eq,no_clock]
  change Ready (together w (q.resume i d) d m) (size w.u) ∧
    (together w (q.resume i d) d m).extra = q.desk.extra ∧ port (atBeat _ m _).work = none
  have sz : size m = size w.u := job.2.1
  refine ⟨⟨?_,?_,z⟩,?_,(first_silence ..).mpr (Nat.le_refl _)⟩ <;>
    simp only [together,episode,(fields ..).1,(fields ..).2,payment,r.1,r.2.1,r.2.2,ready.2,sz,
      Nat.zero_min,Nat.sub_zero,Nat.sub_self,Nat.zero_add,Nat.add_zero]

theorem determined (enough : 2 ≤ count w) (q : Window w) (i : Nat) (d : H) :
    listen none ((path q i d).filterMap id) = some (wire d) := by
  rw [available,show count w = 2+(count w-2) by omega,
    ← List.replicate_append_replicate,← List.append_assoc]
  exact latch none _ _ _ (reopen _ _ (Nat.min_le_right ..) d)

/-- This also works if the original visit was completely masked. -/
theorem joint (q : Window w) (i : Nat) (d : H) (enough : 2 ≤ count w) :
    Finished w q.desk.extra (useNow q i d empty) := by
  exact use_mark _ _ _ _ rfl (determined enough q i d)

/-- Immediate reuse with a new visitor. The first mark may be stale.
No cleaning of that mark and no additional visit pair is necessary. -/
theorem next_visit (q : Window w) (i : Nat) (d : H) (p : Marks)
    (off : port p.2 = none) (ready : outside q.desk.ear = 0) :
    Finished w q.desk.extra (useNow q i d p) := by
  have pos : size w.v ≠ 0 := mt (silent _).mpr (by rw [w.inner]; simp)
  have k : 1 ≤ count w := by unfold count; omega
  have zero : size q.desk.ear = 0 := by rw [size,ready]; rfl
  have heard : live q.desk.ear (q.early i) d = [wire d] := by
    rw [Window.early,zero,Nat.min_zero]
    exact released q.desk.ear d zero
  apply use_mark _ _ _ _ off
  rw [available,heard,show count w = (count w-1)+1 by omega,List.replicate_succ]
  exact doubled _ _ _

end Organizing.Ports.Drafts.Feedback.Arrival
