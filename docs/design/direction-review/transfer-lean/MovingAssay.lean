import ReadAssay
import Feedback

/-!
# One history, including the attempt to read it

Only the gate feeding the early pair reactions is varied. The amount
of free space, local capture and occupancy update are those of Window.
The visible answer consists of the sign and the whole new public state.
-/
set_option autoImplicit false
namespace MovingAssay

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

abbrev Reply (S : Type u) := Ordering × State S
abbrev Query (R : Round edge x y → Prop) := {q // R q} × Gate

def receive (N lag : Nat) (o : S) (life w : Nat) (s : State S)
    (q : Round edge x y) (p : Pulses) : State S :=
  let u := min (free N lag s.busy) (demand p)
  post o life w q s u (leftOver p u)

def pulses (f : Split x y) (o : S) (w : Nat) (h : Memory S) (q : Round edge x y) (gate : Gate) :=
  wire f quiet h (supply w o q) gate true

def shot (N lag : Nat) (o : S) (life w : Nat)
    (s : State S) (f : Split x y) (q : Round edge x y) (gate : Gate) : Reply S :=
  let p := pulses f o w s.book q gate
  (sign (diff p),receive N lag o life w s q p)

theorem live (N lag : Nat) (o : S) (life w : Nat) (s : State S)
    (f : Split x y) (q : Round edge x y) :
    shot N lag o life w s f q .live =
      (sign (diff (contest w o q s.book true)),tick N lag o life w s q) := by
  simp only [shot,pulses,hidden]
  rfl

theorem polarity (N lag : Nat) (o : S) (life w : Nat) (s : State S)
    (f : Split x y) (q : Round edge x y) (gate : Gate) :
    (shot N lag o life w s f q gate).1 =
      sign (score gate (diff (read x y s.book)) (diff (f.outside s.book)) (diff (supply w o q))) := by
  simp only [shot,pulses,readout,if_true]

theorem length (N lag : Nat) (o : S) (life w : Nat) (s : State S)
    (f : Split x y) (q : Round edge x y) (gate : Gate) :
    s.book.length ≤ (shot N lag o life w s f q gate).2.book.length := by
  simp only [shot,receive,post,capture,save]
  split <;> split <;> simp <;> omega

/-- Variable stopping time. The next query sees all past answers via
the branch on which it occurs. The choice of tree precedes the split. -/
inductive Test {S : Type u} {edge : S → S → Prop} {x y : S}
    (R : Round edge x y → Prop) : Nat → Type u where
  | stop {k} : Test R k
  | ask {k} (act : Query R) (next : Reply S → Test R k) : Test R (k+1)

def log (N lag : Nat) (o : S) (life w : Nat) (f : Split x y) :
    {j : Nat} → Test R j → State S → List (Reply S)
  | _,.stop,_ => []
  | _,.ask a next,s =>
    let e := shot N lag o life w s f a.1.val a.2
    e :: log N lag o life w f (next e) e.2

def solves (N lag : Nat) (o : S) (life w : Nat) (s : State S) (T : Test R j) :=
  ∀ f g : Split x y, log N lag o life w f T s = log N lag o life w g T s →
    AgreesOn edge o w s.book f g

def within (R : Round edge x y → Prop) (N lag : Nat) (o : S) (life w : Nat) (s : State S) (k : Nat) :=
  ∃ T : Test R k, solves N lag o life w s T

def one (a : Query R) : Test R (j+1) := .ask a fun _ => .stop

theorem first {a : Query R} {k : Reply S → Test R j}
    (h : log N lag o life w f (.ask a k) s = log N lag o life w g (.ask a k) s) :
    shot N lag o life w s f a.1.val a.2 = shot N lag o life w s g a.1.val a.2 :=
  (List.cons.inj h).1

theorem frozenZero (hi : FirstOnly o life r) (lo : SecondOnly o life t) (pos : 0 < w)
    (R : Round edge x y → Prop) (N lag : Nat) (s : State S) :
    within R N lag o life w s 0 ↔ (diff (read x y s.book)).natAbs < w := by
  rw [← noQuery hi lo pos]
  constructor
  · rintro ⟨T,ok⟩
    cases T
    exact fun f g => ok f g rfl
  · exact fun all => ⟨.stop,fun f g _ => all f g⟩

/-- The update can also be obtained by the two local pair reactions,
with their actual residual marks and the two original Write rules. -/
theorem localStep {p : Pulses} {last : State S} :
    last = receive N lag o life w s q p ↔
      ∃ u z v residual mid, Early (free N lag s.busy) p u z ∧
        Early u ⟨u,(frame o life w q s.book).back z⟩ v residual ∧
        (z.l = 0 ∧ mid = s.book ∨ 0 < z.l ∧ Write o life q.first s.book mid) ∧
        (z.r = 0 ∧ last.book = mid ∨ 0 < z.r ∧ Write o life q.second mid last.book) ∧
        last.busy = v :: s.busy := by
  simp only [early_iff,← save_iff]
  let u := min (free N lag s.busy) (demand p)
  let z := leftOver p u
  let v := hold (frame o life w q s.book) u z
  have e : v = min u (demand ⟨u,(frame o life w q s.book).back z⟩) := by
    simp [v,hold,demand]
  constructor
  · rintro rfl
    exact ⟨u,z,v,_,_,⟨rfl,rfl⟩,⟨e,rfl⟩,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,b,c⟩
    rw [← e] at c
    exact (show last = ⟨last.book,last.busy⟩ by rfl).trans (by rw [b,c]; rfl)

theorem tail {a : Query R} {k : Reply S → Test R j}
    (h : log N lag o life w f (.ask a k) s = log N lag o life w g (.ask a k) s) :
    let e := shot N lag o life w s f a.1.val a.2
    log N lag o life w f (k e) e.2 = log N lag o life w g (k e) e.2 := by
  have same := first h
  simp only [log,← same,List.cons.injEq,true_and] at h
  exact h

#print axioms live
#print axioms polarity
#print axioms length
#print axioms first
#print axioms frozenZero
#print axioms localStep
#print axioms tail

end MovingAssay
