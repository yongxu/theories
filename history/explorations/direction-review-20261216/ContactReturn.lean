import FixedContact

/-!
# When does repeated activity on either side depend on the other?

The input to a wire is a coincident pair of lights. For each side its
destination can be local, the other side, or absent. This exhausts the
nine fixed wirings of that kind. Both sides must actually fire again
arbitrarily late. The criterion makes no reference to a value function.
-/

namespace ContactReturn

open Dao.Core.LocalRegeneration FixedContact EncounterTrace EncounterRenewal

def repeatAt (f : Wires) (w : Body) : Nat → Body
  | 0 => w
  | n+1 => tick f (repeatAt f w n)

def emit (f : Wires) (w : Body) (n : Nat) := activity (repeatAt f w n)

def Returns (f : Wires) (w : Body) :=
  ∀ n, (∃ k, (emit f w (n+k)).1 = true) ∧ (∃ j, (emit f w (n+j)).2 = true)

theorem follows (f : Wires) {w : Body} (h : Fits w) (n : Nat) :
    emit f w (n+1) = FixedContact.next f (emit f w n) := by
  have e : Fits (repeatAt f w n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact (reduced f ih).1
  exact (reduced f e).2

private theorem alternatives (f : Wires) (z : Port) :
    let y := FixedContact.next f z
    let k := FixedContact.next f y
    (f = crossed ∧ z.1 ≠ z.2) ∨
    (FixedContact.next f k = k ∧ (k.1 = false ∨ k.2 = false)) := by
  obtain ⟨u,v⟩ := f
  obtain ⟨x,y⟩ := z
  cases u <;> cases v <;> cases x <;> cases y <;> first
    | exact Or.inr ⟨rfl,Or.inl rfl⟩
    | exact Or.inr ⟨rfl,Or.inr rfl⟩
    | exact Or.inl ⟨rfl,fun e => Bool.noConfusion e⟩

theorem alternating {w : Body} (h : Fits w)
    (start : (activity w).1 ≠ (activity w).2) (n : Nat) :
    (emit crossed w n).1 ≠ (emit crossed w n).2 ∧
    emit crossed w (n+1) = ((emit crossed w n).2,(emit crossed w n).1) := by
  have single (k : Nat) : (emit crossed w k).1 ≠ (emit crossed w k).2 := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [follows crossed h]
      revert ih
      cases emit crossed w k with
      | mk l r => cases l <;> cases r <;> decide
  refine ⟨single n,?_⟩
  rw [follows crossed h]
  have e := single n
  revert e
  cases emit crossed w n with
  | mk l r => cases l <;> cases r <;> decide

theorem criterion (f : Wires) {w : Body} (h : Fits w) :
    Returns f w ↔ f = crossed ∧ (activity w).1 ≠ (activity w).2 := by
  constructor
  · intro ok
    rcases alternatives f (activity w) with good | ⟨stops,missing⟩
    · exact good
    have two : emit f w 2 = FixedContact.next f (FixedContact.next f (activity w)) :=
      (follows f h 1).trans (congrArg (FixedContact.next f) (follows f h 0))
    have steady (n : Nat) : emit f w (2+n) = emit f w 2 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.add_succ,follows f h,ih,two]
        exact stops
    obtain ⟨⟨i,l⟩,⟨j,r⟩⟩ := ok 2
    rw [steady,two] at l r
    rcases missing with u | v
    · exact False.elim (Bool.noConfusion (u.symm.trans l))
    · exact False.elim (Bool.noConfusion (v.symm.trans r))
  · rintro ⟨rfl,single⟩ n
    obtain ⟨e,k⟩ := alternating h single n
    cases z : emit crossed w n with
    | mk l r =>
      rw [z] at e k
      cases l <;> cases r
      · exact False.elim (e rfl)
      · exact ⟨⟨1,congrArg Prod.fst k⟩,⟨0,congrArg Prod.snd z⟩⟩
      · exact ⟨⟨0,congrArg Prod.fst z⟩,⟨1,congrArg Prod.snd k⟩⟩
      · exact False.elim (e rfl)

/-- Each side has undergone exactly one hit, irrespective of phase. -/
def prior (p : Bool) := hit (fresh (!p))

theorem opened (p : Bool) : Same (prior p) (once p) := by
  cases p <;> exact (strikes _).1

theorem hidden (p q : Bool) (word : List Bool) :
    register (word.foldl move (prior p)) = register (word.foldl move (prior q)) :=
  (count (k := .marked) (p := p) (opened p) word).trans
    (count (k := .marked) (p := q) (opened q) word).symm

def join (wide b p q : Bool) : Body :=
  ⟨source wide b true,prior p,prior q⟩

theorem formed (wide b p q : Bool) : Fits (join wide b p q) := by
  have h (j : Bool) : Clean (prior j) :=
    Or.inl ⟨!j,((opened j).remove _).step.trans (strikes j).2.1⟩
  exact ⟨⟨wide,b,true,fun _ => rfl⟩,h p,h q⟩

theorem alignment (wide b p q : Bool) :
    activity (join wide b p q) = (p == b,q == b) := by
  unfold join activity mouth
  dsimp only
  rw [opened p 1,opened p 2,opened q 1,opened q 2]
  cases wide <;> cases b <;> cases p <;> cases q <;> rfl

theorem fromContact (f : Wires) (wide b p q : Bool) :
    Returns f (join wide b p q) ↔ f = crossed ∧ p ≠ q := by
  refine (criterion f (formed wide b p q)).trans ?_
  rw [alignment]
  have diff : (p == b) ≠ (q == b) ↔ p ≠ q := by
    cases b <;> cases p <;> cases q <;> first
      | exact ⟨fun _ e => Bool.noConfusion e,fun _ e => Bool.noConfusion e⟩
      | exact ⟨fun bad _ => bad rfl,fun bad _ => bad rfl⟩
  exact ⟨fun e => ⟨e.1,diff.mp e.2⟩,fun e => ⟨e.1,diff.mpr e.2⟩⟩

/-- A change to the return wire, before the partner fires, leaves the
first result exactly the same. Its effect on the first sender is delayed. -/
def oneWay : Wires := ⟨.right,.lost⟩

theorem delay {w : Body} (h : Fits w) (on : activity w = (true,false)) :
    tick crossed w = tick oneWay w ∧
    emit crossed w 2 = (true,false) ∧ emit oneWay w 2 = (false,false) := by
  have late (f : Wires) : emit f w 2 =
      FixedContact.next f (FixedContact.next f (true,false)) := by
    rw [follows f h 1, follows f h 0,show emit f w 0 = (true,false) from on]
  refine ⟨?_,late crossed,late oneWay⟩
  have dark : any (sendR w.work (mouth w.b)) = false := congrArg Prod.snd on
  have off : sendR w.work (mouth w.b) = (false,false) := by
    revert dark
    cases sendR w.work (mouth w.b) with
    | mk x y => cases x <;> cases y <;> decide
  unfold FixedContact.tick
  rw [off]
  rfl

#print axioms follows
#print axioms alternating
#print axioms criterion
#print axioms hidden
#print axioms formed
#print axioms alignment
#print axioms fromContact
#print axioms delay

end ContactReturn
