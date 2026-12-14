import ThreeComparisons

/-! Count total comparisons. There are no other queries and no constants.
The imitating pair may depend on the experiment. Here the third test
uses precisely the same syntax for the first two steps as the lower bound. -/
set_option autoImplicit false
namespace JointDecision.Field.Currents
open Intrinsic.Formation

abbrev First := Bool × Bool
abbrev Second := Option Bool × Option Bool
abbrev Third := Option (Option Bool) × Option (Option Bool)

def twiceAt (f : Bool → ℤ) (p : First) (q : Second) := compareAt (next f p) q

def twiceSame (f g : Bool → ℤ) (p : First) (q : Second) :=
  sameResult (compareAt f p) (compareAt g p) ∧ sameResult (twiceAt f p q) (twiceAt g p q)

def afterTwo (f : Bool → ℤ) (p : First) (q : Second) : Option (Option Bool) → ℤ
  | none => twiceAt f p q
  | some i => next f p i

def thirdSame (f g : Bool → ℤ) (p : First) (q : Second) (r : Third) :=
  twiceSame f g p q ∧ sameResult (compareAt (afterTwo f p q) r) (compareAt (afterTwo g p q) r)

theorem adaptiveTwo (f : Bool → ℤ) (p : First) (choose : ℤ → Second)
    (readsOnly : ∀ x y, sameResult x y → choose x = choose y) :
    ∃ g, supply tiny g ∧ choose (compareAt f p) = choose (compareAt g p) ∧
      twiceSame f g p (choose (compareAt f p)) := by
  obtain ⟨g,real,one,two⟩ := twoEnoughToImitate f p (choose (compareAt f p))
  exact ⟨g,real,readsOnly _ _ one,one,two⟩

theorem exactThree :
    (∀ f p q, ∃ g, supply tiny g ∧ twiceSame f g p q) ∧
    ∃ f p q r, recombine (supply tiny) f ∧ ¬∃ g, supply tiny g ∧ thirdSame f g p q r := by
  refine ⟨twoEnoughToImitate,inputs 3 1,(true,false),(none,some false),(some none,none),
    apart ⟨0,by unfold tiny;decide⟩ _,?_⟩
  rintro ⟨g,real,⟨one,two⟩,three⟩
  have range := (source ..).mp real
  simp only [sameResult,compareAt,afterTwo,next,twiceAt,inputs,Bool.false_eq_true,
    if_false,if_true] at one two three
  unfold tiny net at range
  omega

/-- A fixed matching pair would have to match two distinct experiments.
If the second port must be positive, even the first experiment fails. -/
theorem needsFreedom (g : Bool → ℤ) (real : supply tiny g)
    (imitates : twiceSame (inputs 3 1) g (true,false) (none,some false)) :
    g false ≤ 0 ∧ ¬ twiceSame (inputs 3 1) g (false,false) (some false,none) := by
  have range := (source ..).mp real
  unfold tiny net at range
  simp only [twiceSame,twiceAt,sameResult,compareAt,next,inputs,Bool.false_eq_true,if_false,
    if_true] at imitates ⊢
  omega

end JointDecision.Field.Currents
