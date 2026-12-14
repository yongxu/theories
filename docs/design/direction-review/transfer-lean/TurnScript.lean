import ShortScript

/-!
# Switch physical sides without giving the reader either version of the book
-/
set_option autoImplicit false
namespace TurnScript

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply MarkReply ShortScript FlipRecord

variable {p : Menu R}

def reverseLeg (i : Leg R) : Leg (rev R) := ⟨flipRound i.val,i.property⟩

def reverseMenu (p : Menu R) : Menu (rev R) :=
  ⟨reverseLeg p.l,reverseLeg p.i,reverseLeg p.c,p.extra.map reverseLeg⟩

omit [DecidableEq S] in
theorem valid (m : Valid o life p) : Valid o life (reverseMenu p) := by
  refine ⟨m.lo,m.hi,⟨m.both.2,m.both.1⟩,?_⟩
  have ok := m.more
  simp only [reverseMenu]
  cases e : p.extra with
  | none =>
    rw [e] at ok
    exact fun yes => ok (TrialBudget.mirrorSpare.mp yes)
  | some a =>
    rw [e] at ok
    exact fun yes => ok (Or.symm yes)

def back (a : Action (rev R)) : Action R :=
  (⟨flipRound a.1.val,a.1.property⟩,a.2)

def turn : {j b : Nat} → Trial (rev R) j b → Trial R j b
  | _,_,.done v => .done v
  | _,_,.see a next => .see (back a) fun z => turn (next z.swap)
  | _,_,.count a k next => .count (back a) k fun z v => turn (next z.swap v)

def reversedDevice (d : Device R) : Device (rev R) := fun s a =>
  let e := d s (back a)
  (e.1.swap,e.2)

omit [DecidableEq S] in
theorem transfer (d : Device R) (T : Trial (rev R) j b) (s : State S) :
    run d (turn T) s = run (reversedDevice d) T s := by
  induction T generalizing s with
  | done => rfl
  | see a next ih => rw [turn,run,run,ih]; rfl
  | count a k next ih => rw [turn,run,run,ih]; rfl

omit [DecidableEq S] in
theorem undoLength (x y : S) (h : Memory S) (e : Reply S) :
    (undo x y h e).2.book.length = e.2.book.length := by
  simp only [undo]
  split <;> simp_all

theorem truthful (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (h : Memory S) (f : Split x y) :
    faithful N lag o life w h (pin h f) (reversedDevice (real R N lag o life w f)) := by
  intro s same a
  subst h
  have resp := response s a.1.val a.2 N lag o life w f
  have signEq := congrArg Prod.fst resp.1
  exact ⟨signEq,
    (undoLength y x s.book (real R N lag o life w f s (back a))).symm.trans
      (congrArg (fun e : Reply S => e.2.book.length) resp.1),
    fun k => (resp.2 (Nat.le_of_eq (congrArg List.length k))).2.symm⟩

theorem sameAnswer (m : Valid o life p) {v : Bool × Bool}
    (yes : gives edge o w h (pin h f) v) : gives edge o w h f v := by
  have a := (valid m).hi
  have b := (valid m).lo
  have swapDiff (z : Pulses) : diff (swap z) = -diff z := by simp [swap,diff]; omega
  rw [gives,(splitIff a b w (pin h f) h).1,(splitIff a b w (pin h f) h).2] at yes
  rw [gives,(splitIff m.hi m.lo w f h).1,(splitIff m.hi m.lo w f h).2]
  simp only [pin,if_true,swapDiff,flip_read x y,CanExplain] at yes
  unfold CanExplain
  constructor
  · rw [yes.1]; omega
  · rw [yes.2]; omega

#print axioms valid
#print axioms transfer
#print axioms undoLength
#print axioms truthful
#print axioms sameAnswer

end TurnScript
