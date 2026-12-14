import TwoPlaces

/-!
The same observation pattern in two actual products of division.
One needs an initial encounter. In the other, the two sites that keep
the readings both lose *all* contact strength in the very act observed.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division Division.Demo

theorem lineFork :
    Grown line ∧ Meets line m b ∧ Fork (retain line m b) a m b := by
  refine ⟨origin,right,by decide,by decide,by decide,?_,?_⟩ <;>
    simp [retain,effect,gain,line,Demo.three,a,b,m,Fintype.sum_option]

namespace Four
abbrev J := Option I
abbrev H := Option K
def fromA : J := some a
def first : J := none
def last : J := some b

def middle : J := some m

def family (q : ℤ) : Stock J H
  | _, none => 0
  | _, some none => 0
  | none, some (some _) => -1
  | some none, some (some _) => 1
  | some (some none), some (some _) => q
  | some (some (some _)), some (some _) => -q

def split := family 1

theorem divides {q : ℤ} (nonneg : 0 ≤ q) : Event (Demo.three 1 q 0) b (family q) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (_|(_|⟨⟩)) ne
    · funext k; rcases k with _|(_|k) <;> rfl
    · funext k; rcases k with _|(_|k) <;> rfl
    · exact False.elim (ne rfl)
  · rintro (_|(_|(_|k)))
    · rfl
    · rfl
    · simp [family,extend,b,Demo.three];ring
    · nomatch k
  · rintro (_|(_|k))
    · exact le_refl _
    · simpa [family,b] using nonneg
    · nomatch k

theorem formed {q : ℤ} (nonneg : 0 ≤ q) : Formed (family q) :=
  .next (Demo.formed 1 q 0 (by simpa using nonneg)) (divides nonneg)

theorem born : Formed split := formed (by decide)

theorem fork : Fork split fromA first last := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩ <;>
    simp [gain,split,family,fromA,first,last,a,b,Fintype.sum_option]

theorem unit (i : J) : size split i = 1 := by
  rcases i with _|(_|(_|⟨⟩)) <;> simp [size,gain,split,family,Fintype.sum_option]

/-- Even changing the entire plan and keeping every other participant
on hand would not let either one, alone, solve the same task. -/
theorem noSolo (P L : Plan J) (x : ℤ) :
    ¬ separates split fromA first P L x ∧ ¬ separates split fromA last P L x := by
  have low : ∀ i, size split i ≤ 1 := fun i => (unit i).le
  have thin : small split := fun i => le_trans (low i) (by decide)
  exact ⟨noReference thin fork.ab (low _) (low _) P L x,
    noReference thin fork.ac (low _) (low _) P L x⟩

theorem bothGone :
    let t := stock split [(fromA,first),(fromA,last)]
    ∀ i, gain (t first) (t i) = 0 ∧ gain (t last) (t i) = 0 :=
  (fork.exhausted (unit _) (unit _) (unit _)).2.2

end Four
end JointDecision.Raw
