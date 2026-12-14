import EffectReading

/-!
# Future differences actually made by a repertoire of return paths

Each alternative permits some repeatable rounds. Its outcomes are all
the contrasts it can form from the memory under investigation, with a
common positive budget. The outcomes themselves may change on each
history. No outcomes or order on outcomes are supplied as data.
-/
set_option autoImplicit false
namespace FlightEnds

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize ProbeCount FlightCount
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w v : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

open Reopening EffectReading Reinforcement
open ChoiceTests (Apart)
variable {P : Bool → Round edge x y → Prop} {j : Nat}

def uses (P : Bool → Round edge x y → Prop) (o : S) (life w : Nat)
    (h : Memory S) (j : Nat) (b : Bool) (z : Int) :=
  Trained (P b) w o life h z j

def contact (Q : Round edge x y → Prop) (o : S) (life : Nat) (b : Bool) :=
  ∃ q, Q q ∧ (if b then timely o life q.first else timely o life q.second)

def exclusive (P : Bool → Round edge x y → Prop) (o : S) (life : Nat) (b : Bool) :=
  contact (P b) o life b ∧ ¬ contact (P (!b)) o life b

theorem apart (P : Bool → Round edge x y → Prop) (ne : x ≠ y) (time : 0 < j)
    (o : S) (life w : Nat) (h : Memory S) (b : Bool) :
    let f := advance (edge := edge) (x := x) (y := y) w o life
    let n := diff (read x y h)
    Apart (uses P o life w h j) b (!b) ↔
      (Up f (P b) n ∧ ¬ Up f (P (!b)) n) ∨ (Down f (P b) n ∧ ¬ Down f (P (!b)) n) := by
  intro f n
  rw [← separation (law edge x y w o life) _ _ _ time]
  simp only [Apart,uses,access _ ne,Reinforcement.reach (law edge x y w o life),n]

theorem upper (Q : Round edge x y → Prop) (o : S) (life w : Nat) {n : Int} (pos : 0 < n) :
    Up (advance w o life) Q n ↔ contact Q o life true := by
  simp only [Up,contact,if_true]
  constructor
  · rintro ⟨q,m,g⟩
    rcases (directions w o life n q).1.mp g with h|h
    · exact ⟨q,m,h.2.1⟩
    · exact ⟨q,m,h.2⟩
  · rintro ⟨q,m,t⟩
    exact ⟨q,m,(directions w o life n q).1.mpr (.inr ⟨pos,t⟩)⟩

theorem lower (Q : Round edge x y → Prop) (o : S) (life w : Nat) {n : Int} (neg : n < 0) :
    Down (advance w o life) Q n ↔ contact Q o life false := by
  simp only [Down,contact,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨q,m,g⟩
    rcases (directions w o life n q).2.mp g with h|h
    · exact ⟨q,m,h.2.1⟩
    · exact ⟨q,m,h.2⟩
  · rintro ⟨q,m,t⟩
    exact ⟨q,m,(directions w o life n q).2.mpr (.inr ⟨neg,t⟩)⟩

def distinct (P : Bool → Round edge x y → Prop) (o : S) (life w : Nat)
    (h : Memory S) (j : Nat) :=
  Apart (uses P o life w h j) (direction (diff (read x y h))) (!(direction (diff (read x y h))))

theorem persists (ne : x ≠ y) (time : 0 < j) (w : Nat) (h : Memory S)
    (both : ∀ b, exclusive P o life b) (nz : diff (read x y h) ≠ 0) :
    distinct P o life w h j := by
  apply (apart P ne time o life w h _).mpr
  by_cases a : 0 ≤ diff (read x y h)
  · have p : 0 < diff (read x y h) := by omega
    exact .inl (by simp only [upper _ _ _ _ p,direction,decide_eq_true a]; exact both true)
  · have m : diff (read x y h) < 0 := by omega
    exact .inr (by simp only [lower _ _ _ _ m,direction,decide_eq_false a]; exact both false)

/-- Once the initial gap cannot be reduced, all discriminating ability
must be in the direction of the lead. A joint timely return still counts. -/
theorem locked (P : Bool → Round edge x y → Prop) (ne : x ≠ y) (time : 0 < j)
    (pos : 0 < w) (large : w ≤ (diff (read x y h)).natAbs) :
    distinct P o life w h j → exclusive P o life (direction (diff (read x y h))) := by
  intro ok
  let n := diff (read x y h)
  change w ≤ n.natAbs at large
  have e := (apart P ne time o life w h _).mp ok
  by_cases p : 0 ≤ n
  · have hi : 0 < n := by omega
    have yes : direction (diff (read x y h)) = true := decide_eq_true p
    rw [yes]
    rw [yes] at e
    rcases e with up | ⟨⟨q,_,m⟩,_⟩
    · exact ⟨(upper _ _ _ _ hi).mp up.1,fun a => up.2 ((upper _ _ _ _ hi).mpr a)⟩
    · have := (directions w o life n q).2.mp m
      rcases this with a|a <;> omega
  · have lo : n < 0 := by omega
    have no : direction (diff (read x y h)) = false := decide_eq_false p
    rw [no]
    rw [no] at e
    rcases e with ⟨⟨q,_,m⟩,_⟩ | down
    · have := (directions w o life n q).1.mp m
      rcases this with a|a <;> omega
    · exact ⟨(lower _ _ _ _ lo).mp down.1,fun a => down.2 ((lower _ _ _ _ lo).mpr a)⟩

/-- The uses are re-derived at every reached memory. The network,
collector, return deadline and strength for a use may all differ from
those available to restore the earlier balance. -/
theorem calibration {other : S → S → Prop} (P : Bool → Round other x y → Prop)
    (site : S) (expiry : Nat) (ne : x ≠ y)
    (one : FirstOnly o life r) (two : SecondOnly o life s)
    {a u : Nat} (train : 0 < a) (pos : 0 < w) (probe : 0 < v)
    (use : 0 < u) (time : 0 < j) (d : Nat) :
    (∀ h, Formed edge o x y life a h →
      (viable (uses P site expiry u h j) edge o x y v h ↔ ¬ restore edge o x y life w h d)) ↔
    v = min w (d+1) ∧ ∀ b, exclusive P site expiry b :=
  varying (fun h => uses P site expiry u h j) (exclusive P site expiry) ne one two
    train pos probe d u
    (fun _ large => locked P ne time use large)
    (fun both h => persists ne time u h both)

#print axioms apart
#print axioms upper
#print axioms lower
#print axioms persists
#print axioms locked
#print axioms calibration

end FlightEnds
