import AllComparisons

/-! Two named inputs, no constants, queries only about which side
remains. A first comparison can feed either port of the second.
The attainable two outcomes still need only one of each sign. -/
set_option autoImplicit false
namespace JointDecision.Field.Currents

def sameResult (x y : ℤ) :=
  (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0)

theorem sameResult.all {x y : ℤ} (h : sameResult x y) (r : Result) :
    shows r x ↔ shows r y := by
  cases r
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def compareAt {I : Type} (f : I → ℤ) (p : I × I) := f p.1 - f p.2

def next (f : Bool → ℤ) (p : Bool × Bool) : Option Bool → ℤ
  | none => compareAt f p
  | some i => f i

def shift (δ n : ℤ) := inputs (n+δ) n

theorem starts (δ n : ℤ) : net (shift δ n) = δ := by
  rw [shift,netInputs,add_sub_cancel_left]

theorem firstEq {f g : Bool → ℤ} (p : Bool × Bool)
    (h : sameResult (net f) (net g)) : sameResult (compareAt f p) (compareAt g p) := by
  rcases p with ⟨_|_,_|_⟩ <;> simp only [compareAt,sameResult,net] at * <;> omega

theorem shiftKeeps (δ n : ℤ) (p : Bool × Bool) :
    compareAt (shift δ n) p = compareAt (shift δ 0) p := by
  rcases p with ⟨_|_,_|_⟩ <;> simp [shift,compareAt,inputs]

theorem fit (δ x : ℤ) (i : Bool) : ∃ n, shift δ n i = x := by
  cases i
  · exact ⟨x,rfl⟩
  · exact ⟨x-δ,sub_add_cancel x δ⟩

theorem twice (f : Bool → ℤ) (δ : ℤ) (h : sameResult (net f) δ)
    (p : Bool × Bool) (q : Option Bool × Option Bool) :
    ∃ g, net g = δ ∧ sameResult (compareAt f p) (compareAt g p) ∧
      sameResult (compareAt (next f p) q) (compareAt (next g p) q) := by
  have good (n : ℤ) : sameResult (net f) (net (shift δ n)) := by rwa [starts]
  have choose (n : ℤ) := firstEq p (good n)
  rcases q with ⟨_|i,_|j⟩
  · exact ⟨_,starts δ 0,choose 0,by simp [compareAt,sameResult]⟩
  · obtain ⟨n,e⟩ := fit δ (compareAt (shift δ 0) p - (compareAt f p - f j)) j
    refine ⟨_,starts δ n,choose n,?_⟩
    change sameResult (compareAt f p - f j) (compareAt (shift δ n) p - shift δ n j)
    rw [shiftKeeps,e,sub_sub_cancel]
    simp [sameResult]
  · obtain ⟨n,e⟩ := fit δ (f i - compareAt f p + compareAt (shift δ 0) p) i
    refine ⟨_,starts δ n,choose n,?_⟩
    change sameResult (f i - compareAt f p) (shift δ n i - compareAt (shift δ n) p)
    rw [shiftKeeps,e,add_sub_cancel_right]
    simp [sameResult]
  · exact ⟨_,starts δ 0,choose 0,firstEq (i,j) (good 0)⟩

end JointDecision.Field.Currents
