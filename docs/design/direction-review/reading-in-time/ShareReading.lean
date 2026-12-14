import WhoActs
import Mathlib.Tactic.Ring

/-! Resolve the three necessary distinctions for arbitrary integer
shares. A modulus of zero means equality, including at unit gain. -/
set_option autoImplicit false
namespace InTime.WhoActs

def modulus (c : ℤ) := c^2 - 1
def source (paid : Bool) (c u : ℤ) := if paid then -(modulus c * u) else u
def result (c total u : ℤ) := total + modulus c * u

theorem apart (c a b : ℤ) :
    (∀ i j, result c a i ≠ result c b j) ↔ ¬ modulus c ∣ a-b := by
  constructor
  · rintro diff ⟨k, eq⟩
    exact diff 0 k (by simp [result]; omega)
  · intro nd i j eq
    unfold result at eq
    exact nd ⟨j-i, by rw [mul_sub]; omega⟩

theorem fromSource (paid : Bool) (c a : ℤ) :
    (∀ i j, source paid c i ≠ result c a j) ↔ paid = true ∧ ¬ modulus c ∣ a := by
  cases paid
  · exact iff_of_false (fun d => d _ 0 (show source false c (result c a 0) = _ from rfl))
      (by simp)
  · constructor
    · intro d
      refine ⟨rfl, ?_⟩
      rintro ⟨k, rfl⟩
      exact d (-k) 0 (by simp [source, result])
    · rintro ⟨_, nd⟩ i j eq
      simp only [source, result, if_true] at eq
      exact nd ⟨-i-j, by rw [mul_sub, mul_neg]; omega⟩

theorem classes (paid : Bool) (c a b : ℤ) :
    separate (source paid c) (result c a) (result c b) ↔
      paid = true ∧ ¬ modulus c ∣ a ∧ ¬ modulus c ∣ b ∧ ¬ modulus c ∣ a-b := by
  rw [separate, fromSource, fromSource, apart]
  tauto

/-- Every nonzero integer component has modulus zero or at least three. -/
theorem gap {c : ℤ} (live : c ≠ 0) : modulus c = 0 ∨ 3 ≤ modulus c := by
  by_cases unit : c = 1 ∨ c = -1
  · left
    rcases unit with rfl | rfl <;> decide
  right
  unfold modulus
  rw [sq]
  rcases (by omega : 2 ≤ c ∨ 2 ≤ -c) with high | low
  · have := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2) high
    omega
  · have h := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2) low
    rw [neg_mul_neg] at h
    omega

/-- A designated recipient can distinguish either pair of totals even
if the source keeps its whole reading. -/
theorem twoSigns {c : ℤ} (live : c ≠ 0) :
    (¬ modulus c ∣ 1) ∧ (¬ modulus c ∣ 2) := by
  rcases gap live with h | h
  · rw [h]
    decide
  · constructor <;> intro bad
    · have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) bad
      omega
    · have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) bad
      omega

def firstValue (forward : Bool) : ℤ := if forward then -1 else 0

theorem recipientCanTell {c : ℤ} (live : c ≠ 0) (f : Bool) :
    ∀ i j, result c (firstValue f) i ≠ result c 1 j := by
  rw [apart]
  cases f
  · rw [show firstValue false - 1 = -1 from rfl, dvd_neg]
    exact (twoSigns live).1
  · rw [show firstValue true - 1 = -2 from rfl, dvd_neg]
    exact (twoSigns live).2

theorem bothNeeded {c : ℤ} (live : c ≠ 0) (paid forward : Bool) :
    separate (source paid c) (result c (firstValue forward)) (result c 1) ↔
      paid = true ∧ forward = true := by
  rw [separate, fromSource, fromSource, and_iff_left (recipientCanTell live forward)]
  have no := (twoSigns live).1
  cases forward <;> simp [firstValue, no]

/-- Knowing the possible component matters, even if every fixed nonzero
component admits a solution. A sender at 3 can look like a recipient at 2. -/
theorem unknown :
    source true 3 (-1) = result 2 (-1) 3 := by decide

end InTime.WhoActs
