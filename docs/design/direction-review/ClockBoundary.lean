import TrialTimes
import RouteLog

/-!
# How much did the clock tell us?

When cues are logged, the time-1 record already includes the second
cue. An activity-only record requires time 2. With automatic repair,
a *given* clock can solve both initial phases with no sensors. The
right word may also recur without ever arriving at a trial time.
-/

namespace ClockBoundary

open WornPaths TwoPassages Restart TrialTimes RouteLog Dao.Core.FiniteLog

def lights (u : Device) : Nat → History → List Bool
  | 0,w => [running (device u w 0)]
  | n+1,w => running (device u w (n+1)) :: lights u n w

variable {u : Device} {b : Bool}

private theorem agree (h : Ready u b) {w : History} (e : intact w) :
    (Continual u w ↔ FitsFirst b w.cue) ∧
    (Continual u w ↔ running (device u w 2) = true) := by
  have states (n : Nat) : device u w n = runWith true u w.cue n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [device,e _,ih,runWith]
  have k : Continual u w ↔ Continues true u w.cue := by
    constructor
    · intro c n
      unfold active
      rw [← states]
      exact c n
    · intro c n
      rw [states]
      exact c n
  rw [states]
  exact ⟨k.trans (criterion h _),(k.trans (criterion h _)).trans (two h _).symm⟩

def starts (b second : Bool) : History :=
  ⟨fun n => if n = 0 then !b else second,fun _ => true⟩

theorem full (h : Ready u b) :
    PrefixSplit (past u) intact (Continual u) 0 ∧
    ExactPrefixCert (past u) intact (Continual u) 1 := by
  have off : ¬ Continual u (starts b (!b)) := by
    intro e
    have d : (!b) = b := ((agree h (w := starts b (!b)) (fun _ => rfl)).1.mp e).2
    cases b <;> exact Bool.noConfusion d
  refine ⟨⟨starts b b,starts b (!b),fun _ => rfl,fun _ => rfl,rfl,
    (agree h (fun _ => rfl)).1.mpr ⟨rfl,rfl⟩,off⟩,?_⟩
  let read : List Page → Prop
    | new :: old :: _ => old.2.1 = !b ∧ new.2.1 = b
    | _ => False
  exact ⟨read,fun w e => (agree h e).1⟩

theorem sparse (h : Ready u b) :
    PrefixSplit (lights u) intact (Continual u) 1 ∧
    ExactPrefixCert (lights u) intact (Continual u) 2 := by
  obtain ⟨a,d,e,f,g,x,y⟩ := (full h).1
  have eq : a.cue 0 = d.cue 0 := congrArg (fun p : Page => p.2.1) (List.cons.inj g).1
  have same : device u a 1 = device u d 1 := by
    change advanceWith (a.connected 0) u (a.cue 0) = advanceWith (d.connected 0) u (d.cue 0)
    rw [e _,f _,eq]
  refine ⟨⟨a,d,e,f,?_,x,y⟩,?_⟩
  · rw [lights,lights,same]
    rfl
  · let read : List Bool → Prop
      | [] => False
      | a :: _ => a = true
    exact ⟨read,fun w k => (agree h k).2⟩

def calendar : Cue := fun n => decide (n = 0 ∨ n = 5)

theorem clockOnly (h : Ready u b) : Settles u calendar := by
  apply (TrialTimes.exact h _).mpr
  cases b
  · exact ⟨0,rfl,rfl⟩
  · exact ⟨1,rfl,rfl⟩

def lateCue (b : Bool) : Cue := fun n => if n % 4 = 1 then !b else b

theorem alwaysLate (h : Ready u b) :
    (∀ n, Matches b (lateCue b) (4*n+1)) ∧ ¬ Settles u (lateCue b) := by
  have right (n : Nat) : Matches b (lateCue b) (4*n+1) := by
    unfold Matches Good lateCue
    rw [if_pos (show (4*n+1)%4=1 by omega),if_neg (show (4*n+1+1)%4≠1 by omega)]
    exact ⟨rfl,rfl⟩
  have same (n : Nat) : lateCue b (4*n) = b := if_neg (by omega)
  have trials (n : Nat) : trial b (lateCue b) n = 4*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [trial,jump,ih,same,if_pos (beq_iff_eq.mpr rfl),Nat.mul_succ]
  refine ⟨right,fun yes => ?_⟩
  obtain ⟨i,w⟩ := (TrialTimes.exact h _).mp yes
  have no := w.1
  rw [trials,same] at no
  cases b <;> exact Bool.noConfusion no

#print axioms full
#print axioms sparse
#print axioms clockOnly
#print axioms alwaysLate

end ClockBoundary
