import Joint

/-! If jobs can follow each other before receiver recovery, any
number of pairs can be pending even with a single fixed job size.
This assumption differs from changing the earlier clearing cap. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

variable {w : Work}

def unserved (q : Window w) (a b : Bool) : Window w where
  desk := round 0 a b w.u w.v q.desk
  prev := (again (s := {q.desk with ear := []}) ⟨q.prev,q.next,rfl⟩ w.short 0 a b).1
  next := (again (s := {q.desk with ear := []}) ⟨q.prev,q.next,rfl⟩ w.short 0 a b).2.1

theorem pending (q : Window w) (a b : Bool) :
    outside (unserved q a b).desk.ear =
      outside q.desk.ear + orient a 1 - orient b 1 := by
  have le := w.short
  simp only [unserved,round,first,episode,sent _ _ w.positive,sent _ _ w.inner,
    (fields ..).1,(fields ..).2,q.prev,q.next,Nat.zero_add,Nat.add_zero]
  rw [held_when (by omega),held_when (by omega),held_when (by omega),held_when (by omega)]
  cases a <;> cases b <;> simp [held,w.odd,via,orient] <;> split <;> omega

def queue (w : Work) (b : Bool) : Nat → Window w
  | 0 => ⟨openDesk w.u,(opening w.positive).1.1,(opening w.positive).1.2.1⟩
  | n+1 => unserved (queue w b n) (!b) b

theorem accumulated (w : Work) (b : Bool) (n : Nat) :
    outside (queue w b n).desk.ear = if b then 2*(n:Int) else -(2*(n:Int)) := by
  induction n with
  | zero => simp only [queue,(opening w.positive).1.2.2]; simp
  | succ n ih => rw [queue,pending,ih]; cases b <;> simp [orient] <;> omega

abbrev backlog (w : Work) (n : Nat) := queue w false n

theorem owed (w : Work) (n : Nat) :
    outside (backlog w n).desk.ear = -(2*(n:Int)) := accumulated w false n

theorem before_use (w : Work) (n j : Nat) (d : H) (h : H)
    (amount : outside h = -(2*(n:Int))) (le : j ≤ 2*n) :
    (path (backlog w n) j d).filterMap id =
      live h j d ++ List.replicate (count w) (wire d) := by
  have eq := (owed w n).trans amount.symm
  have e : (backlog w n).early j = j := by
    rw [Window.early,size,owed,Nat.min_eq_left (by omega)]
  rw [available,e,live,live,same_signals (d := d) (e := d) eq rfl]

/-- For every backlog of the same work family, early or late service.
The reader never sees a task boundary. -/
def Timely (w : Work) :=
  ∃ f : Reader, Irrevocable f ∧ ∀ (n i : Nat) (d : H),
    f ((path (backlog w n) i d).filterMap id) = some (wire d)

theorem by_handoff (w : Work) : Timely w ↔ 2 ≤ count w := by
  constructor
  · rintro ⟨f,fixed,ok⟩
    have positive : size w.v ≠ 0 := mt (silent _).mpr (by rw [w.inner]; simp)
    by_cases large : 2 ≤ count w
    · exact large
    have k : count w = 1 := by unfold count at *; omega
    have a := ok 1 1 []
    have b := ok 2 4 [quiet]
    have c := ok 3 6 [quiet]
    rw [before_use _ _ _ _ (List.replicate 2 (single false)) (by decide) (by decide),k] at a
    rw [before_use _ _ _ _ (List.replicate 4 (single false)) (by decide) (by decide),k] at b
    rw [before_use _ _ _ _ (List.replicate 6 (single false)) (by decide) (by decide),k] at c
    exact (ambiguous f fixed [false] (by decide) a [true] [true] b c).elim
  · intro enough
    refine ⟨listen none,latch _,?_⟩
    intro n i d
    exact determined enough _ _ _

theorem width (w : Work) : Timely w ↔ 3 ≤ size w.u := by
  rw [by_handoff,count]
  have positive : size w.v ≠ 0 := mt (silent _).mpr (by rw [w.inner]; simp)
  have := w.short
  have := w.odd
  omega

end Organizing.Ports.Drafts.Feedback.Arrival
