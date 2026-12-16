import Starting

/-! Receive a return during the last job. Corrections now cost
events on the wires even when the receiver would have been free. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

variable {w : Work}

def useDraft (x : Encounter w) (fault : Bool) (s : Wires) :=
  let start := startWith x s
  run (heldSign x s) fault start (size start.scene.work)

def handBack (x : Encounter w) (fault : Bool) (s : Wires) : Desk :=
  let t := useDraft x fault s
  ⟨⟨t.scene.pages.next,t.scene.pages.previous⟩,t.ear,(makeDraft x s).1.extra⟩

/-- Every event left on each shared page agrees with the earlier
process. No compensating payment in the page schedule. -/
theorem pages (x : Encounter w) (fault : Bool) (s : Wires) :
    (handBack x fault s).pages = (deliver x fault s).pages ∧
    (handBack x fault s).extra = (deliver x fault s).extra := by
  simp only [handBack,useDraft,same_pages,startWith,writing,deliver,Encounter.finish,
    episode,release,paid,Nat.zero_min,Nat.add_zero]
  exact ⟨rfl,trivial⟩

def exposed (x : Encounter w) (s : Wires) := x.probes && via (wire s.1) x.initial

theorem wrong (x : Encounter w) (s : Wires) (wide : 2 ≤ count w) :
    decide ((!(x.writes s.1)) = wire x.e) = exposed x s := by
  rw [exposed,← x.local_error s.1 wide]
  cases x.writes s.1 <;> cases wire x.e <;> rfl

theorem outcome (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    let t := useDraft x fault s
    let a := exposed x s
    let b := !(x.writes s.1)
    outside t.ear = 0 ∧
    t.wires = (turnAt a b s.1,turnAt (via (wire s.2) fault) b s.2) ∧
    t.scene.work.length + a.toNat = (x.draft s.1).length + 2*size w.u := by
  obtain ⟨ear,live,len,prev,_⟩ := initial_ports x s
  have ok := finish _ _ _ fault ear live (by rw [len]; exact enough_time wide)
    (by rw [len,w.odd]) prev
  dsimp only at ok ⊢
  rw [wrong x s wide] at ok
  rw [useDraft,available _ _ wide]
  have first : (startWith x s).scene.work = x.draft s.1 := by rw [startWith,writing]; rfl
  exact ⟨ok.1,ok.2.1,ok.2.2.2.2.2.trans (by rw [len,first])⟩

theorem ready (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    Ready (handBack x fault s) (size w.u) ∧
    (handBack x fault s).extra = x.q.desk.extra := by
  have p := x.pages s.1 (via (wire s.2) fault)
  rw [Ready,(pages x fault s).1,(pages x fault s).2]
  exact ⟨⟨p.1,p.2.1,(outcome x fault s wide).1⟩,p.2.2⟩

/-- The outlet becomes right in every case. The starting rule becomes
right after any encounter which tests it, even if both errors cancel. -/
theorem corrected (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    let t := (useDraft x fault s).wires
    wire t.1 = (if x.probes then x.initial else wire s.1) ∧
    wire t.2 = fault ∧
    charge t = charge s + (exposed x s).toNat + (via (wire s.2) fault).toNat := by
  simp only [(outcome x fault s wide).2.1,charge,(turning ..).1,(turning ..).2]
  refine ⟨?_,?_,by omega⟩
  · rw [exposed]
    cases x.probes <;> cases x.initial <;> cases wire s.1 <;> rfl
  · cases fault <;> cases wire s.2 <;> rfl

theorem joint_cost (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    let t := useDraft x fault s
    t.scene.work.length + charge t.wires =
      (x.draft s.1).length + 2*size w.u + charge s + (via (wire s.2) fault).toNat := by
  have saved := (outcome x fault s wide).2.2
  have paid := (corrected x fault s wide).2.2
  dsimp only
  omega

/-- Remove the within-job controller and try another job using the
older fixed delivery. Success transfers under the indicated stability. -/
theorem later (x y : Encounter w) (fault : Bool) (s : Wires)
    (wide : 2 ≤ count w) (test : x.probes = true)
    (same : y.initial = x.initial) :
    size (deliver y fault (useDraft x fault s).wires).ear = 0 := by
  obtain ⟨rule,outlet,_⟩ := corrected x fault s wide
  rw [bill _ _ _ wide,mismatch,rule,outlet,same,test]
  cases x.initial <;> cases fault <;> cases y.probes <;> rfl

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
