import SamePreparation

/-!
# Which strict rows were actually produced along the preparation?
-/
set_option autoImplicit false
namespace ActualRecord

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open GateReading LiveRecord LongPreparation AssayScale

def before (N lag : Nat) (o : S) (life w : Nat) (r : Round edge x y) (i : Nat) :=
  play N lag o life w ⟨[],[]⟩ (List.replicate i r)

def rows (N lag : Nat) (o : S) (life w : Nat) (r : Round edge x y) (m : Nat)
    (f : Split x y) (code : Label) : Concern.History Bool :=
  StrictRecord.log fun b => ∃ i, i < m ∧
    won (pulses f o w (before N lag o life w r i).book r .live) (code .live) b

theorem emitted (hi : FirstOnly o life r) (ne : x ≠ y) (pos : 0 < w)
    (f : Split x y) (N lag i : Nat) :
    let s := before N lag o life w r i
    Left (pulses f o w s.book r .live) ∧
    (shot N lag o life w s f r .live).2 = before N lag o life w r (i+1) := by
  intro s
  constructor
  · apply (left_iff _).mpr
    have eq : pulses f o w s.book r .live = contest w o r s.book true := hidden ..
    rw [eq,margin]
    simp only [s,before,series ne hi pos,Concern.Reaction.Window.amount ne,
      supply,hi.1.1,hi.2,if_true,if_false,diff]
    omega
  · rw [live]
    exact (play_repeat ..).symm

theorem produced (hi : FirstOnly o life r) (ne : x ≠ y) (pos : 0 < w)
    (f : Split x y) (N lag m : Nat) (nonempty : 0 < m)
    {code : Label} (live : code .live = true) :
    rows N lag o life w r m f code = StrictRecord.log (fun b => b = true) := by
  apply congrArg StrictRecord.log
  funext b
  apply propext
  constructor
  · rintro ⟨i,_,⟨_,e⟩|⟨p,_⟩⟩
    · exact e.symm.trans live
    · have l := (left_iff _).mp (emitted hi ne pos f N lag i).1
      have d := (right_iff _).mp p
      exact (Int.lt_asymm l d).elim
  · rintro rfl
    exact ⟨0,nonempty,.inl ⟨(emitted hi ne pos f N lag 0).1,live⟩⟩

theorem rivals (hi : FirstOnly o life r) (lo : SecondOnly o life t) (ne : x ≠ y)
    (both : timely o life q.first ∧ timely o life q.second)
    (pos : 0 < w) (N lag m : Nat) (many : w ≤ m) :
    let s := before N lag o life w r m
    let f := bypassAll x y
    let g := predictAll x y
    rows N lag o life w r m f means = rows N lag o life w r m g GateReading.polarity ∧
    Concern.Fits id (rows N lag o life w r m f means) ∧
    ¬ AgreesOn edge o w s.book f g ∧
    (shot N lag o life w s f q .invert).1 = .gt ∧
    (shot N lag o life w s g q .invert).1 = .lt := by
  intro s f g
  have lead : (w : Int) ≤ gap x y s.book := by
    simp only [s,before,series ne hi pos,gap,Concern.Reaction.Window.amount ne,diff]
    omega
  have nonempty := Nat.lt_of_lt_of_le pos many
  rw [produced hi ne pos _ _ _ _ nonempty (show means .live = true from rfl),
    produced hi ne pos _ _ _ _ nonempty (show GateReading.polarity .live = true from rfl)]
  exact ⟨rfl,StrictRecord.names.mpr (fun h => Bool.false_ne_true h.2),
    (contrast hi lo both pos lead N lag).2.2⟩

#print axioms emitted
#print axioms produced
#print axioms rivals

end ActualRecord
