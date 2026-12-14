import StableSplit

/-!
# Two opposite accounts of one and the same live record
-/
set_option autoImplicit false
namespace LiveRecord

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize ProbeCount ReadAssay MovingAssay
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}


open AssayScale GateReading
open Concern.Reaction.Window.Feedback (Log Policy current run SameInput indistinguishable)
universe i
variable {A : Type i}

def wired (f : Split x y) (N lag : Nat) (o : S) (life w : Nat)
    (env : Log A S → A → Round edge x y) (choose : Policy A S) : Nat → Log A S
  | 0 => []
  | j+1 =>
    let h := wired f N lag o life w env choose j
    let a := choose h
    (a,(shot N lag o life w (current h) f (env h a) .live).2)::h

theorem original (f : Split x y) (N lag : Nat) (o : S) (life w : Nat)
    (env : Log A S → A → Round edge x y) (choose : Policy A S) (k : Nat) :
    wired f N lag o life w env choose k = run N lag o life w env choose k := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [wired,Feedback.run,live,ih]

/-- Even different return environments may have the same observed
feedback. Only inputs actually encountered need to coincide. -/
theorem coincide (f g : Split x y) {E F : Log A S → A → Round edge x y} {choose : Policy A S}
    (ok : ∀ j, let h := wired f N lag o life w E choose j
               SameInput o life (E h (choose h)) (F h (choose h))) (k : Nat) :
    wired f N lag o life w E choose k = wired g N lag o life w F choose k := by
  simp only [original] at ok ⊢
  exact indistinguishable ok k

def record (edge : S → S → Prop) (o : S) (w : Nat) (f : Split x y) (h : Memory S) (code : Label) :=
  StrictRecord.log (fun b => ∃ q : Round edge x y,
    observed (wire f quiet h (supply w o q)) .live (code .live) b)

theorem sameRecord (edge : S → S → Prop) (o : S) (w : Nat) (f g : Split x y) (h : Memory S)
    {a b : Label} (same : a .live = b .live) :
    record edge o w f h a = record edge o w g h b := by
  simp only [record,GateReading.observed,hidden,same]

theorem restrict {code : Label} (good : supported edge o w f h code) :
    Concern.Fits id (record edge o w f h code) := by
  rw [record,StrictRecord.names]
  rw [supported,fits,StrictRecord.names] at good
  rintro ⟨⟨p,l⟩,⟨q,r⟩⟩
  exact good ⟨⟨_,⟨p,rfl⟩,_,.inl rfl,l⟩,⟨_,⟨q,rfl⟩,_,.inl rfl,r⟩⟩

theorem opposite (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y h) :
    supported edge o w (bypassAll x y) h means ∧
    ¬ supported edge o w (bypassAll x y) h GateReading.polarity ∧
    ¬ supported edge o w (predictAll x y) h means ∧
    supported edge o w (predictAll x y) h GateReading.polarity := by
  rw [(sides hi lo lead pos _).1,(sides hi lo lead pos _).2,
    (sides hi lo lead pos _).1,(sides hi lo lead pos _).2]
  have z : diff zero = 0 := rfl
  simp only [level,amt,bypassAll,predictAll,z,gap] at lead ⊢
  omega

/-- The same live trials yield the same signed record, coherent under
both conventions. Inversion with equal live delivery separates these
two particular conserved wirings in one shot, even with no free sites. -/
theorem contrast (hi : FirstOnly o life r) (lo : SecondOnly o life t)
    (both : timely o life q.first ∧ timely o life q.second)
    (pos : 0 < w) (lead : (w : Int) ≤ gap x y s.book) (N lag : Nat) :
    let f := bypassAll x y
    let g := predictAll x y
    record edge o w f s.book means = record edge o w g s.book GateReading.polarity ∧
    Concern.Fits id (record edge o w f s.book means) ∧
    ¬ AgreesOn edge o w s.book f g ∧
    (shot N lag o life w s f q .invert).1 = .gt ∧
    (shot N lag o life w s g q .invert).1 = .lt := by
  intro f g
  have p := opposite hi lo pos lead
  refine ⟨sameRecord _ _ _ _ _ _ rfl,restrict p.1,fun e => p.2.2.1 (e.1.mp p.1),?_⟩
  have z : diff (supply w o q) = 0 := by simp [supply,both.1.1,both.2.1,diff]
  rw [MovingAssay.polarity,MovingAssay.polarity]
  simp only [score,z,f,g,bypassAll,predictAll,show diff zero = 0 from rfl]
  unfold gap at lead
  simp only [← beq_iff_eq (b := Ordering.gt),← beq_iff_eq (b := Ordering.lt),(signs _).1,(signs _).2.1]
  omega

#print axioms original
#print axioms coincide
#print axioms sameRecord
#print axioms restrict
#print axioms opposite
#print axioms contrast

end LiveRecord
