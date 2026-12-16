import Decisions

/-! Put the next participant on the very surfaces which have just
been used. The proof allows all eight interventions in Choice. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse.Choice

variable {w : Work}

def complete (p : Choice) (x : Encounter w) (fault : Bool) (s : Wires) : Desk :=
  let t := p.apply (startWith x s) fault
  episode 0 (via (wire t.wires.2) fault) t.scene.work
    ⟨t.scene.pages,t.ear,(makeDraft x s).1.extra⟩

theorem completed (p : Choice) (x : Encounter w) (fault : Bool) (s : Wires)
    (wide : 2 ≤ count w) :
    let t := startWith x s
    (p.complete x fault s).ear = p.after t fault (size t.scene.work-2) ∧
    size (p.complete x fault s).pages.previous = size w.u ∧
    size (p.complete x fault s).pages.next = 0 ∧
    (p.complete x fault s).extra = x.q.desk.extra := by
  let t := startWith x s
  obtain ⟨_,live,len,prev,empty⟩ := initial_ports x s
  have time : 3 ≤ size t.scene.work := len.symm ▸ enough_time wide
  obtain ⟨amount,pr,nx,_,_⟩ := choose t.scene _ p.skipMark live time prev
  have ex : (makeDraft x s).1.extra = x.q.desk.extra := by
    rw [writing]
    have h := (before (x.q.resumed x.i x.d).1 w.short 0 (wire x.e)).2.2
    simp only [Nat.zero_min,Nat.add_zero,(x.q.resumed x.i x.d).2] at h
    exact h
  unfold t at pr amount nx time
  simp only [complete,after,apply,episode,send,(fields ..).1,(fields ..).2,pr,amount,nx,
    empty,payment,ex,Nat.zero_min,Nat.add_zero]
  exact ⟨trivial,by omega,by omega,trivial⟩

theorem works_iff (p : Choice) (x : Encounter w) (fault : Bool) (s : Wires)
    (wide : 2 ≤ count w) :
    size (p.complete x fault s).ear = 0 ↔ p.matching (exposed x s) (via (wire s.2) fault) := by
  obtain ⟨ear,live,len,prev,_⟩ := initial_ports x s
  rw [(completed p x fault s wide).1,
    now_iff p _ _ _ fault ear live (by rw [len]; exact enough_time wide)
      (by rw [len,w.odd]) prev,wrong x s wide]
  rfl

def successor (p : Choice) (x : Encounter w) (fault : Bool) (s : Wires)
    (wide : 2 ≤ count w) (done : size (p.complete x fault s).ear = 0) : Field w where
  desk := p.complete x fault s
  ready := by
    obtain ⟨_,a,b,_⟩ := completed p x fault s wide
    exact ⟨a,b,by rw [← sign_none,← read_outside,silent,done]⟩
  wires := (p.apply (startWith x s) fault).wires

theorem exact_changes (p : Choice) (s : Wires) (phase fault : Bool) (b : Bool) :
    let changed := (turnAt p.rule b s.1,turnAt p.outlet b s.2)
    mismatch changed phase fault = clear ↔
      p.rule = via (wire s.1) phase ∧ p.outlet = via (wire s.2) fault := by
  have single (u v z : Bool) : via (via u v) z = false ↔ u = via v z := by
    cases u <;> cases v <;> cases z <;> decide
  simp only [mismatch,clear,Prod.mk.injEq,(turning ..).1,single]

theorem unique (p : Choice) (a c : Bool) (now : p.matching a c) :
    p.rule = a ∧ p.outlet = c ↔ p = splitAt a c := by
  obtain ⟨r,o,g⟩ := p
  rw [four] at now
  subst o
  simp only [splitAt,Choice.mk.injEq]
  cases a <;> cases c <;> cases r <;> cases g <;> decide

/-- Success with independent later writers, using the old fixed
mechanism on both kinds of encounter, singles out exactly one of
the four choices that give a perfect present delivery. -/
theorem later_iff (p : Choice) (x : Encounter w) (fault : Bool) (s : Wires)
    (wide : 2 ≤ count w) (test : x.probes = true)
    (done : size (p.complete x fault s).ear = 0) :
    (∀ b, (p.successor x fault s wide done).due x.initial fault b = 0) ↔
    p = splitAt (exposed x s) (via (wire s.2) fault) := by
  rw [Field.later_iff _ _ _ wide]
  have now := (works_iff p x fault s wide).mp done
  rw [← unique _ _ _ now,exposed,test,Bool.true_and]
  exact exact_changes p s x.initial fault ((port (startWith x s).scene.work).getD false)

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse.Choice
