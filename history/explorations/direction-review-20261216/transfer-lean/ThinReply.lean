import SamePreparation

/-!
# An observer with a sign on each round and a limited number of extra bits
-/
set_option autoImplicit false
namespace ThinReply

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale

/-- The observer can use the sign and, at most b times along any
branch, ask whether at most k traces were added by this very step. -/
inductive Script (Q : Type u) : Nat → Nat → Type u where
  | done {j b : Nat} (out : Bool × Bool) : Script Q j b
  | see {j b : Nat} (a : Q) (next : Ordering → Script Q j b) : Script Q (j+1) b
  | count {j b : Nat} (a : Q) (k : Nat) (next : Ordering → Bool → Script Q j b) :
      Script Q (j+1) (b+1)

abbrev Action (R : Round edge x y → Prop) := MovingAssay.Query R
abbrev Trial (R : Round edge x y → Prop) := Script (Action R)
abbrev Device (R : Round edge x y → Prop) := State S → Action R → Reply S

variable {Q : Type u}

def bit (k : Nat) (s : State S) (e : Reply S) :=
  decide (e.2.book.length ≤ s.book.length + k)

def run (d : State S → Q → Reply S) :
    {j b : Nat} → Script Q j b → State S → Bool × Bool
  | _,_,.done v,_ => v
  | _,_,.see a next,s =>
    let e := d s a
    run d (next e.1) e.2
  | _,_,.count a k next,s =>
    let e := d s a
    run d (next e.1 (bit k s e)) e.2

def real (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat)
    (f : Split x y) : Device R :=
  fun s a => shot N lag o life w s f a.1.val a.2

def gives (edge : S → S → Prop) (o : S) (w : Nat) (h : Memory S)
    (f : Split x y) (v : Bool × Bool) :=
  (v.1 = true ↔ supported edge o w f h GateReading.means) ∧
  (v.2 = true ↔ supported edge o w f h GateReading.polarity)

def solvesWith (N lag : Nat) (o : S) (life w : Nat) (s : State S)
    (T : Trial R j b) :=
  ∀ f : Split x y, gives edge o w s.book f (run (real R N lag o life w f) T s)

def full : {j b : Nat} → Trial R j b → State S → Test R j
  | _,_,.done _,_ => .stop
  | _,_,.see a next,_ => .ask a fun e => full (next e.1) e.2
  | _,_,.count a k next,s => .ask a fun e => full (next e.1 (bit k s e)) e.2

theorem sameRun (T : Trial R j b) :
    log N lag o life w f (full T s) s = log N lag o life w g (full T s) s →
    run (real R N lag o life w f) T s = run (real R N lag o life w g) T s := by
  induction T generalizing s with
  | done => intro; rfl
  | see a next ih =>
    intro e
    have u := tail e
    have v := first e
    simp only [run,real]
    rw [v] at u ⊢
    exact ih _ u
  | count a k next ih =>
    intro e
    have u := tail e
    have v := first e
    simp only [run,real]
    rw [v] at u ⊢
    exact ih _ _ u

theorem sound {T : Trial R j b} (ok : solvesWith N lag o life w s T) :
    within R N lag o life w s j := by
  refine ⟨full T s,fun f g e => ?_⟩
  have hf := ok f
  rw [sameRun T e] at hf
  exact ⟨hf.1.symm.trans (ok g).1,hf.2.symm.trans (ok g).2⟩

/-- A sufficient interface for running a plan. Once a write has occurred
there is no further requirement on the environment. -/
def faithful (N lag : Nat) (o : S) (life w : Nat) (h : Memory S)
    (f : Split x y) (d : Device R) :=
  ∀ s : State S, s.book = h → ∀ a : Action R,
    let e := real R N lag o life w f s a
    (d s a).1 = e.1 ∧ (d s a).2.book.length = e.2.book.length ∧
    (e.2.book = s.book → (d s a).2 = e.2)

theorem physical (N lag : Nat) (o : S) (life w : Nat) (h : Memory S) (f : Split x y) :
    faithful N lag o life w h f (real R N lag o life w f) :=
  fun _ _ _ => ⟨rfl,rfl,fun _ => rfl⟩

def reads (x y : S) (w : Nat) (h : Memory S) (f : Split x y) (v : Bool × Bool) :=
  (v.1 = true ↔ gap x y h - level x y w h ≤ amt f h) ∧
  (v.2 = true ↔ amt f h ≤ level x y w h)

theorem correct (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y h) {v : Bool × Bool}
    (yes : reads x y w h f v) : gives edge o w h f v :=
  ⟨yes.1.trans (sides hi lo lead pos f).1.symm,yes.2.trans (sides hi lo lead pos f).2.symm⟩

#print axioms sameRun
#print axioms sound
#print axioms physical
#print axioms correct

end ThinReply
