import Charges
import OtherReading

/-! A controlled interruption after the first live sign. Spend the
single draft unit, then reinsert a unit, preserving or reversing its
sign. No other trace changes. Both operations cost two events. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Author

def replaceFirst (reverse : Bool) (s : Author) :=
  let h := s.pen.text
  let b := (port h).getD false
  let u := inject (spend h) (single (if reverse then b else !b))
  {s with pen := {s.pen with text := u}}

theorem change_one (s : Author) (reverse b : Bool) (unit : size s.pen.text = 1)
    (mark : port s.pen.text = some b) :
    let v := replaceFirst reverse s
    size v.pen.text = 1 ∧ port v.pen.text = some (via reverse b) ∧
    v.pen.text.length = s.pen.text.length + 2 ∧ v.marks = s.marks ∧ v.pen.stock = s.pen.stock := by
  have cleared : port (spend s.pen.text) = none := by rw [silent,spend_size,unit]
  dsimp only [replaceFirst]
  rw [mark,Option.getD_some]
  have e := first_mark _ (if reverse then b else !b) cleared
  exact ⟨e.2,by rw [e.1]; cases reverse <;> simp [via],rfl,rfl,rfl⟩

def intervene (f : Author → Option Bool → Author) (reverse : Bool) (s : Author) :
    Log → Author
  | [] => s
  | none::xs => intervene f reverse (f s none) xs
  | some b::xs => xs.foldl f (replaceFirst reverse (f s (some b)))

def trial (copy reverse : Bool) (xs : Log) :=
  let f := if copy then listenInstead false else step (testing false)
  intervene f reverse (begin sample) xs

def short : Log := [none,some false,none,some true,none,some true,none]
def long : Log := [some false,some true,none,some true,none,some false,none,some false,none]

theorem exposures :
    stream (backlog sample 0) 0 [] [quiet] = short ∧
    stream (backlog sample 1) 2 [quiet] [] = long := by
  have zero : outside (backlog sample 0).desk.ear = outside [] := by rw [owed]; decide
  have two : outside (backlog sample 1).desk.ear = outside [single false,single false] :=
    by rw [owed]; decide
  rw [as_wave,as_wave,Window.heard,Window.heard,Window.early,Window.early,
    size,zero,size,two,
    same_signals (d := []) (e := []) zero rfl,same_signals (d := [quiet]) (e := [quiet]) two rfl]
  exact ⟨rfl,rfl⟩

def inspected (copy reverse : Bool) (xs : Log) :=
  let s := trial copy reverse xs
  (port s.pen.text,size s.pen.text,s.pen.text.length,result s.marks)

theorem controls : ∀ copy : Bool,
    inspected copy false short = (some false,3,5,none) ∧
    inspected copy false long = (some true,3,6,some false) := by decide +kernel

theorem altered :
    inspected false true short = (some false,3,6,some true) ∧
    inspected false true long = (some false,3,6,some true) ∧
    inspected true true short = (some true,3,5,none) ∧
    inspected true true long = (some true,3,5,some false) := by decide +kernel

/-- The gate has already diverged at the third live sign. Check
this before the final cost on the receiver. -/
theorem third_sign :
    result (trial false true (short.take 6)).marks = some true ∧
    result (trial true true (short.take 6)).marks = none ∧
    result (trial false true (long.take 4)).marks = some true ∧
    result (trial true true (long.take 4)).marks = none := by decide +kernel

end Organizing.Ports.Drafts.Feedback.Arrival.Author
