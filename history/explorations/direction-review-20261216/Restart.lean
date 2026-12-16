import GateRepair
import TwoPassages

/-!
# Three possible lengths of a trial

Two crossings form a lasting route. A failed first transfer leaves one
scar, a failed second transfer leaves two. After one silent tick all
gates are dark. Paying to remove exactly those scars and to arm one
gate resets the trial in four or six ticks, at the original phase.
-/

namespace Restart

open Dao.Core.LocalRegeneration EncounterTrace FixedContact WornPaths GateRepair TwoPassages

def run (u : Device) (c : Cue) : Nat → Device
  | 0 => u
  | n+1 => GateRepair.tick (run u c n) (c n)

def onAt (u : Device) (c : Cue) (n : Nat) := running (run u c n)
def Ready (u : Device) (b : Bool) := Form u b true none none

variable {u : Device} {b : Bool} {m : Option Bool}

theorem passing (h : Frame u b true) (d : Bool) :
    GateRepair.tick u d = advanceWith true u d := by
  have e : any u.gates = true := by
    have g := h.2
    unfold any
    cases b
    · change u.gates.1 = true at g
      rw [g]
      rfl
    · change u.gates.2 = true at g
      rw [g]
      cases u.gates.1 <;> rfl
  exact if_pos e

theorem first (h : Form u b true none m) (d : Bool) :
    let v := GateRepair.tick u d
    Form v (!b) (d != b) m (some d) ∧ any v.gates = true ∧
      One (pathsAt v b) ∧ pathsAt v (!b) = travel (pathsAt u (!b)) false false := by
  rw [passing h.1]
  obtain ⟨l,r⟩ := outlets h.1
  refine ⟨nextForm h d,?_⟩
  unfold advanceWith operate
  rw [l,r]
  cases b
  · refine ⟨?_,wound h.2.1 _,rfl⟩
    cases choose u.l d <;> rfl
  · refine ⟨?_,wound h.2.1 _,rfl⟩
    cases choose u.r d <;> rfl

theorem missed (h : Frame u b false) (g : any u.gates = true) (d : Bool) :
    let v := GateRepair.tick u d
    Supply v (!b) ∧ v.gates = (false,false) ∧
    ∀ k, pathsAt v k = travel (pathsAt u k) false false := by
  unfold GateRepair.tick
  rw [if_pos g]
  obtain ⟨l,r⟩ := outlets h
  refine ⟨(shift h (choose u.l d) (choose u.r d)).1,?_⟩
  unfold advanceWith operate
  rw [l,r]
  refine ⟨rfl,fun k => ?_⟩
  cases k <;> rfl

private theorem silence {v : Device} (g : v.gates = (false,false)) :
    running v = false ∧ ∀ d, GateRepair.tick v d = service v := by
  unfold running leftOn rightOn GateRepair.tick
  rw [g]
  exact ⟨rfl,fun _ => rfl⟩

private theorem twoPays (h : Damaged u b) (x y : Bool) :
    running u = false ∧ running (GateRepair.tick u x) = false ∧
    Ready (GateRepair.tick (GateRepair.tick u x) y) b := by
  have e := cleaned h
  rw [(silence h.2.1).2,(silence e.2.1).2]
  refine ⟨(silence h.2.1).1,(silence e.2.1).1,?_⟩
  have z := primed e
  cases b <;> exact z

theorem short (c : Cue) (t : Nat) (h : Ready (run u c t) b) (bad : c t = b) :
    onAt u c t = true ∧ onAt u c (t+1) = false ∧ onAt u c (t+2) = false ∧
    onAt u c (t+3) = false ∧ Ready (run u c (t+4)) b := by
  obtain ⟨a,g,one,_⟩ := first h (c t)
  rw [show (c t != b) = false by rw [bad]; cases b <;> rfl] at a
  obtain ⟨s,d,q⟩ := missed a.1 g (c (t+1))
  have lost : Damaged (run u c (t+2)) b := by
    have k := lasts one false
    have e := change a.2.1 false false
    rw [← q b] at k
    have blank : Memory (pathsAt (run u c (t+2)) (!b)) none := by
      rw [show run u c (t+2) = GateRepair.tick (GateRepair.tick (run u c t) (c t)) (c (t+1))
            from rfl, q]
      exact e
    cases b
    · exact ⟨s,d,Or.inl ⟨k,blank⟩⟩
    · exact ⟨s,d,Or.inr ⟨blank,k⟩⟩
  exact ⟨reads h.1,reads a.1,twoPays lost _ _⟩

theorem long (c : Cue) (t : Nat) (h : Ready (run u c t) b)
    (good : c t = !b) (bad : c (t+1) = !b) :
    onAt u c t = true ∧ onAt u c (t+1) = true ∧ onAt u c (t+2) = false ∧
    onAt u c (t+3) = false ∧ onAt u c (t+4) = false ∧ onAt u c (t+5) = false ∧
    Ready (run u c (t+6)) b := by
  obtain ⟨a,_,one,_⟩ := first h (c t)
  rw [show (c t != b) = true by rw [good]; cases b <;> rfl] at a
  obtain ⟨k,g,two,q⟩ := first a (c (t+1))
  rw [show (c (t+1) != !b) = false by rw [bad]; cases b <;> rfl] at k
  obtain ⟨s,d,z⟩ := missed k.1 g (c (t+2))
  have old := lasts one false
  rw [show (!(!b)) = b by cases b <;> rfl] at q
  rw [← q] at old
  have x := lasts old false
  have y := lasts two false
  rw [← z] at x y
  have twoOff : Damaged (run u c (t+4)) b := by
    change (run u c (t+3)).gates = (false,false) at d
    rw [run,(silence d).2]
    cases b
    · exact firstOfTwo s x y
    · exact firstOfTwo s y x
  exact ⟨reads h.1,reads a.1,reads k.1,(silence d).1,twoPays twoOff _ _⟩

theorem lasting (c : Cue) (t : Nat) (h : Ready (run u c t) b)
    (l : c t = !b) (r : c (t+1) = b) (n : Nat) :
    onAt u c (t+n) = true := by
  let tail : Cue := fun j => c (t+j)
  have go := (criterion h tail).mpr ⟨l,r⟩
  have same : run u c (t+n) = runWith true (run u c t) tail n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have valid (i : Nat) : ∃ p a m k, Form (runWith true (run u c t) tail i) p a m k := by
        induction i with
        | zero => exact ⟨_,_,_,_,h⟩
        | succ i start =>
          obtain ⟨_,_,_,_,z⟩ := start
          exact ⟨_,_,_,_,nextForm z _⟩
      obtain ⟨_,a,_,_,f⟩ := valid n
      have e : a = true := (reads f.1).symm.trans (go n)
      subst a
      rw [Nat.add_succ,run,ih,passing f.1]
      rfl
  unfold onAt
  rw [same]
  exact go n

#print axioms passing
#print axioms first
#print axioms missed
#print axioms short
#print axioms long
#print axioms lasting

end Restart
