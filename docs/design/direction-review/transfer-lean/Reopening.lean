import FlightCount

/-!
# When is a consistent interpretation evidence of lost reversibility?

Restoration concerns just the measured difference. It does not erase
either trace. Training, future intervention and assay strength need not
coincide, and the intervention deadline counts rounds.
-/
set_option autoImplicit false
namespace Reopening

open Concern.Reaction Concern.Reaction.OldUse GateReading FlightUse AssaySize ProbeCount FlightCount
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w v : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

def restore (edge : S → S → Prop) (o x y : S) (life w : Nat) (h : Memory S) (d : Nat) :=
  Trained (fun _ : Round edge x y => True) w o life h 0 d

def admits (edge : S → S → Prop) (o x y : S) (v : Nat) (h : Memory S) :=
  ∃ f : Split x y, supported edge o v f h means ∨ supported edge o v f h polarity

theorem recover (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < w) (h : Memory S) (d : Nat) :
    restore edge o x y life w h d ↔ (diff (read x y h)).natAbs < min w (d+1) := by
  rw [restore,fullRange ne one two pos]
  omega

theorem unlimited (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < w) (h : Memory S) :
    (∃ d, restore edge o x y life w h d) ↔ (diff (read x y h)).natAbs < w := by
  constructor
  · rintro ⟨d,a⟩
    have := (recover ne one two pos h d).mp a
    omega
  · exact fun a => ⟨w,(recover ne one two pos h w).mpr (by omega)⟩

theorem possible (one : FirstOnly o life r) (two : SecondOnly o life s)
    (v : Nat) (h : Memory S) :
    admits edge o x y v h ↔ v ≤ (diff (read x y h)).natAbs := by
  constructor
  · rintro ⟨f,m|m⟩
    · have := (splitIff one two v f h).1.mp m
      unfold CanExplain at this
      omega
    · have := (splitIff one two v f h).2.mp m
      unfold CanExplain at this
      omega
  · intro le
    refine ⟨bypassAll x y,.inl ((splitIff one two v _ h).1.mpr ?_)⟩
    simp only [CanExplain,bypassAll]
    omega

theorem noTest (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < v) (h : Memory S) :
    budget edge o x y v h 0 ↔ ¬ admits edge o x y v h := by
  rw [ProbeCount.exact one two pos,possible one two]
  unfold count
  split
  · omega
  · split <;> omega

/-- The preparation strength is arbitrary and can itself differ from
the strength during intervention and during the tests. -/
def Formed (edge : S → S → Prop) (o x y : S) (life a : Nat) (h : Memory S) :=
  ∃ rs : List (Round edge x y), ∀ f : Split x y,
    HistoryWith (wiredAt f a o) o life rs [] h

theorem witness (ne : x ≠ y) (one : FirstOnly o life r)
    {a : Nat} (pos : 0 < a) (n : Nat) :
    ∃ h, Formed edge o x y life a h ∧ diff (read x y h) = n := by
  obtain ⟨rs,h,_,ok,e⟩ := (attainable edge o life ne pos n n).mpr
    ⟨by omega,fun _ => ⟨r,one⟩,fun _ => by omega⟩
  exact ⟨h,⟨rs,ok⟩,e⟩

/-- A consistent hypothesis can coexist with a timely restoration. -/
theorem early (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    {a : Nat} (train : 0 < a) (pos : 0 < w) (v d : Nat) :
    (∃ h, Formed edge o x y life a h ∧ admits edge o x y v h ∧
      restore edge o x y life w h d) ↔ v < min w (d+1) := by
  constructor
  · rintro ⟨h,_,e,c⟩
    exact Nat.lt_of_le_of_lt ((possible one two v h).mp e) ((recover ne one two pos h d).mp c)
  · intro small
    obtain ⟨h,done,e⟩ := witness ne one train v
    exact ⟨h,done,(possible one two ..).mpr (by rw [e]; omega),
      (recover ne one two pos ..).mpr (by rw [e]; omega)⟩

/-- Even failure of all interpretations can come too late. -/
theorem late (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    {a : Nat} (train : 0 < a) (pos : 0 < w) (v d : Nat) :
    (∃ h, Formed edge o x y life a h ∧ ¬ admits edge o x y v h ∧
      ¬ restore edge o x y life w h d) ↔ min w (d+1) < v := by
  constructor
  · rintro ⟨h,_,e,c⟩
    rw [possible one two] at e
    rw [recover ne one two pos] at c
    omega
  · intro large
    obtain ⟨h,done,e⟩ := witness ne one train (min w (d+1))
    refine ⟨h,done,?_,?_⟩
    · rw [possible one two,e]
      omega
    · rw [recover ne one two pos,e]
      omega

theorem calibration (ne : x ≠ y) (one : FirstOnly o life r) (two : SecondOnly o life s)
    {a : Nat} (train : 0 < a) (pos : 0 < w) (v d : Nat) :
    (∀ h, Formed edge o x y life a h →
      (admits edge o x y v h ↔ ¬ restore edge o x y life w h d)) ↔ v = min w (d+1) := by
  constructor
  · intro all
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro l
      obtain ⟨h,f,no,c⟩ := (late ne one two train pos v d).mpr l
      exact no ((all h f).mpr c)
    · apply Nat.le_of_not_lt
      intro l
      obtain ⟨h,f,e,c⟩ := (early ne one two train pos v d).mpr l
      exact (all h f).mp e c
  · intro eq h _
    rw [possible one two,recover ne one two pos,eq,Nat.not_lt]

/-- Allowing an alternative split in an explanation is material.
This is the strictly stronger question with a universal quantifier. -/
theorem allSplits (one : FirstOnly o life r) (two : SecondOnly o life s)
    (pos : 0 < v) (h : Memory S) :
    (∀ f : Split x y, supported edge o v f h means ∨ supported edge o v f h polarity) ↔
      v = 1 ∧ diff (read x y h) % 2 = 1 := by
  let n := diff (read x y h)
  constructor
  · intro all
    have e : diff ((divert x y (n/2)).outside h) = n/2 :=
      attained (by unfold n; omega)
    have ok := all (divert x y (n/2))
    rw [(splitIff one two v ..).1,(splitIff one two v ..).2,e] at ok
    unfold CanExplain at ok
    unfold n at ok
    omega
  · intro m f
    rw [(splitIff one two v ..).1,(splitIff one two v ..).2]
    unfold CanExplain
    omega

#print axioms recover
#print axioms unlimited
#print axioms possible
#print axioms noTest
#print axioms witness
#print axioms early
#print axioms late
#print axioms calibration
#print axioms allSplits

end Reopening
