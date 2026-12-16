import AssayMarks

/-!
# How material on the two sides determines the two observable thresholds
-/
set_option autoImplicit false
namespace AssayScale

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayMarks

def gap (x y : S) (h : Memory S) := diff (read x y h)
def level (x y : S) (w : Nat) (h : Memory S) := (gap x y h - w) / 2
def cut (x y : S) (w : Nat) (h : Memory S) : Int :=
  (read x y h).r + level x y w h + 2
def low (x y : S) (w : Nat) (h : Memory S) : Int :=
  if level x y w h = 0 then cut x y w h - 1 else cut x y w h

def amt (f : Split x y) (h : Memory S) := diff (f.outside h)

theorem sides (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (lead : (w : Int) ≤ gap x y h) (pos : 0 < w) (f : Split x y) :
    (supported edge o w f h GateReading.means ↔ gap x y h - level x y w h ≤ amt f h) ∧
    (supported edge o w f h GateReading.polarity ↔ amt f h ≤ level x y w h) := by
  rw [(splitIff hi lo ..).1,(splitIff hi lo ..).2]
  unfold level amt gap CanExplain at *
  omega

theorem inverse (f : Split x y) (o : S) (w : Nat) (h : Memory S) (q : Round edge x y) :
    let p := pulses f o w h q .invert
    (p.l : Int) = (read x y h).r + 2 + amt f h + (if q.second.stop = o then (w : Int) else 0) ∧
    (p.r : Int) = (read x y h).l + 2 - amt f h + (if q.first.stop = o then (w : Int) else 0) := by
  have a := congrArg Pulses.l (f.accounts h)
  have b := congrArg Pulses.r (f.accounts h)
  simp only [pulses,wire,assay,quiet,route,if_true,mix,pass,swap,amt,diff,supply] at *
  split <;> split <;> omega

theorem high (hi : FirstOnly o life r) (f : Split x y) (w : Nat) (h : Memory S) :
    let p := pulses f o w h r .invert
    (p.l : Int) = (read x y h).r + 2 + amt f h ∧
    (p.r : Int) = (read x y h).l + 2 - amt f h + w := by
  simpa only [hi.1.1,hi.2,if_true,if_false,Int.add_zero] using inverse f o w h r

theorem joint (both : timely o life q.first ∧ timely o life q.second)
    (f : Split x y) (w : Nat) (h : Memory S) :
    let p := pulses f o w h q .invert
    (p.l : Int) = (read x y h).r + 2 + amt f h + w ∧
    (p.r : Int) = (read x y h).l + 2 - amt f h + w := by
  simpa only [both.1.1,both.2.1,if_true] using inverse f o w h q

theorem measured {gate : Gate}
    (eq : shot N lag o life w s f q gate = shot N lag o life w s g q gate) :
    Signs (diff (pulses f o w s.book q gate)) (diff (pulses g o w s.book q gate)) := by
  have e : sign (diff (pulses f o w s.book q gate)) = sign (diff (pulses g o w s.book q gate)) :=
    congrArg Prod.fst eq
  rw [Signs,← (signs _).1,← (signs _).1,← (signs _).2.1,← (signs _).2.1,e]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem holdSame {gate : Gate}
    (eq : shot N lag o life w s f q gate = shot N lag o life w s g q gate) :
    receive N lag o life w s q (pulses f o w s.book q gate) =
      receive N lag o life w s q (pulses g o w s.book q gate) := congrArg Prod.snd eq

theorem readBack {gate : Gate}
    (eq : shot N lag o life w s f q gate = shot N lag o life w s g q gate) :
    Same (wire f quiet s.book (supply w o q) gate) (wire g quiet s.book (supply w o q) gate) := by
  have e := measured eq
  simp only [pulses,readout,if_true] at e
  exact (sameIff ..).mpr e

#print axioms sides
#print axioms inverse
#print axioms high
#print axioms joint
#print axioms measured
#print axioms holdSame
#print axioms readBack

end AssayScale
