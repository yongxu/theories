import WornPaths

/-!
# A silent gate starts a repair with one real light per tick

While either gate is lit, the original device runs. When both go out,
the two possible left pickups feed a single shared channel. The first
worn path in a fixed order gets a deposit before all lines advance.
Only if all four paths are blank does that light arm a gate instead.
The original phase, desired route and date are not inputs to the rule.
-/

namespace GateRepair

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal FixedContact WornPaths

def pending (p : Paths) := worn p.1 || worn p.2
def deposit (s : State) (a : Bool) := step (if a then renew s else s)
def pay (p : Paths) (a : Bool) : Paths :=
  (deposit p.1 (a && worn p.1),deposit p.2 (a && !worn p.1 && worn p.2))

def pickup (s : State) := sendL s (true,true)
def service (u : Device) : Device :=
  let out := pickup u.work
  let lit := any out
  let l := pending u.l
  let r := pending u.r
  ⟨step (leave u.work out (false,false)),
    if l || r then (false,false) else (out.2,out.1),
    pay u.l lit,pay u.r (lit && !l)⟩

def tick (u : Device) (c : Bool) :=
  if any u.gates then advanceWith true u c else service u

def Supply (u : Device) (b : Bool) := ∃ wide, Same u.work (source wide b true)
def Empty (u : Device) (b : Bool) :=
  Supply u b ∧ u.gates = (false,false) ∧ Memory u.l none ∧ Memory u.r none

def Mark (s : State) := ∃ p, Same s (once p)
def One (p : Paths) :=
  (Mark p.1 ∧ Known p.2 false) ∨ (Known p.1 false ∧ Mark p.2)
def Damaged (u : Device) (b : Bool) :=
  Supply u b ∧ u.gates = (false,false) ∧
    ((One u.l ∧ Memory u.r none) ∨ (Memory u.l none ∧ One u.r))

variable {s : State} {p : Paths} {u : Device} {b : Bool}

private theorem newLine (h : Known s false) : ∃ x, Same s (fresh x) := by
  obtain ⟨k,x,e,v⟩ := h
  cases k
  · exact ⟨x,e⟩
  · exact False.elim (Bool.noConfusion v)
  · exact False.elim (Bool.noConfusion v)

private theorem blankStep (h : Known s false) : Known (step s) false := by
  obtain ⟨x,e⟩ := newLine h
  exact ⟨.new,!x,e.step.trans (cycles x).1,rfl⟩

private theorem damagedStep (h : Mark s) : Mark (step s) := by
  obtain ⟨x,e⟩ := h
  exact ⟨_,e.step.trans (cycles x).2.1⟩

private theorem damagedHit (h : Known s false) : Mark (hit s) := by
  obtain ⟨x,e⟩ := newLine h
  exact ⟨_,(e.remove _).step.trans (strikes x).1⟩

theorem wound (h : Memory p none) (d : Bool) : One (travel p true d) := by
  cases d
  · exact Or.inl ⟨damagedHit h.1,blankStep h.2⟩
  · exact Or.inr ⟨blankStep h.1,damagedHit h.2⟩

theorem lasts (h : One p) (d : Bool) : One (travel p false d) := by
  rcases h with ⟨a,e⟩ | ⟨a,e⟩
  · exact Or.inl ⟨damagedStep a,blankStep e⟩
  · exact Or.inr ⟨blankStep a,damagedStep e⟩

private theorem patch (h : Mark s) : worn s = true ∧ Known (deposit s true) false := by
  obtain ⟨x,e⟩ := h
  have m := ((oneWrite (m := false) (p := x) e).2.2 _).mpr rfl
  exact ⟨flag ⟨.marked,x,e,rfl⟩,blankStep ⟨.new,x,m,rfl⟩⟩

theorem paid (h : One p) : pending p = true ∧ Memory (pay p true) none := by
  unfold pending pay
  rcases h with ⟨a,e⟩ | ⟨a,e⟩
  · rw [(patch a).1,flag e]
    exact ⟨rfl,(patch a).2,blankStep e⟩
  · rw [flag a,(patch e).1]
    exact ⟨rfl,blankStep a,(patch e).2⟩

theorem free (h : Memory p none) (lit : Bool) :
    pending p = false ∧ Memory (pay p lit) none := by
  unfold pending pay
  rw [flag h.1,flag h.2]
  cases lit <;> exact ⟨rfl,blankStep h.1,blankStep h.2⟩

/-- The output consists of exactly one real light. Extraction and
subsequent local evolution restore the whole work line. -/
theorem funded (h : Supply u b) :
    pickup u.work = (!b,b) ∧ any (pickup u.work) = true ∧ Supply (service u) (!b) := by
  obtain ⟨wide,e⟩ := h
  have a : pickup u.work = (!b,b) := by
    unfold pickup
    rw [(signals e _ (false,false)).1]
    cases b <;> rfl
  refine ⟨a,by rw [a]; cases b <;> rfl,wide,?_⟩
  change Same (step (leave u.work (pickup u.work) _)) _
  rw [a]
  cases b <;> exact supply e true false

theorem cleaned (h : Damaged u b) : Empty (service u) (!b) := by
  obtain ⟨_,lit,next⟩ := funded h.1
  refine ⟨next,?_⟩
  unfold service
  dsimp only
  rw [lit]
  rcases h.2.2 with ⟨l,r⟩ | ⟨l,r⟩
  · rw [(paid l).1]
    exact ⟨rfl,(paid l).2,(free r _).2⟩
  · rw [(free l true).1,(paid r).1]
    exact ⟨rfl,(free l _).2,(paid r).2⟩

theorem firstOfTwo (h : Supply u b) (l : One u.l) (r : One u.r) :
    Damaged (service u) (!b) := by
  obtain ⟨_,lit,next⟩ := funded h
  have rest : One (pay u.r false) := by
    unfold pay
    exact lasts r false
  refine ⟨next,?_⟩
  unfold service
  dsimp only
  rw [lit,(paid l).1]
  exact ⟨rfl,Or.inr ⟨(paid l).2,rest⟩⟩

theorem primed (h : Empty u b) : Form (service u) (!b) true none none := by
  obtain ⟨out,_,next⟩ := funded h.1
  have l := free h.2.2.1 true
  have r := free h.2.2.2 true
  refine ⟨⟨next,?_⟩,?_⟩
  · unfold gatesAt service
    dsimp only
    rw [out,l.1,r.1]
    cases b <;> rfl
  · unfold pathsAt service
    dsimp only
    rw [out,l.1]
    cases b
    · exact ⟨r.2,l.2⟩
    · exact ⟨l.2,r.2⟩

#print axioms wound
#print axioms lasts
#print axioms paid
#print axioms free
#print axioms funded
#print axioms cleaned
#print axioms firstOfTwo
#print axioms primed

end GateRepair
