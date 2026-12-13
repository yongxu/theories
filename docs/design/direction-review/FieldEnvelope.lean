import FieldThreshold
import Mathlib.Data.Real.Archimedean

/-!
# The whole trajectory of the four-neighbour scalar field

For a globally Lipschitz initial profile, the error relative to the supremum
over a growing interval stays O(h), uniformly in the number of ticks. The
two interval lemmas do not require smoothness or even boundedness elsewhere.
-/

namespace FieldEnvelope

open FieldThreshold

variable {u : ℝ → ℝ} {x y h L t r m : ℝ}

/-- Two votes suffice. A high interval of radius at least 3h/2 grows by h
at both ends. Near the middle use the two inner votes. -/
theorem spread (hh : 0 < h) (wide : 3*h/2 ≤ r)
    (high : ∀ z, |z-y| ≤ r → m ≤ u z) (n : ℕ)
    (hx : |x-y| ≤ r + n*h) : m ≤ run h u n x := by
  induction n generalizing x with
  | zero => exact high x (by simpa using hx)
  | succ n ih =>
    have nh := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le
    rw [abs_le, Nat.cast_succ, add_mul, one_mul] at hx
    simp only [run, advance, second, le_max_iff, le_min_iff]
    by_cases right : y + h/2 ≤ x
    · exact Or.inl (Or.inl ⟨ih (by rw [abs_le]; constructor <;> linarith),
        ih (by rw [abs_le]; constructor <;> linarith)⟩)
    by_cases left : x ≤ y - h/2
    · exact Or.inl (Or.inr ⟨ih (by rw [abs_le]; constructor <;> linarith),
        ih (by rw [abs_le]; constructor <;> linarith)⟩)
    exact Or.inr ⟨Or.inr (ih (by rw [abs_le]; constructor <;> linarith)),
      Or.inl (ih (by rw [abs_le]; constructor <;> linarith))⟩

/-- Three votes suffice to keep an upper bound. Before each tick there
must still be a radius of at least 2h so that three neighbours fit. -/
theorem shield (hh : 0 < h) (low : ∀ z, |z-y| ≤ r → u z ≤ m) (n : ℕ)
    (wide : n*h + h ≤ r) (hx : |x-y| ≤ r - n*h) : run h u n x ≤ m := by
  induction n generalizing x with
  | zero => exact low x (by simpa using hx)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at wide hx
    rw [abs_le] at hx
    have prev {p : ℝ} (hp : |p-y| ≤ r - n*h) := ih (by linarith) hp
    have b : run h u n (x-h) ≤ m := prev (by rw [abs_le]; constructor <;> linarith)
    have c : run h u n (x+h) ≤ m := prev (by rw [abs_le]; constructor <;> linarith)
    simp only [run, advance, second, max_le_iff, min_le_iff]
    refine ⟨⟨Or.inr b, Or.inl c⟩, ?_⟩
    rcases le_total y x with right | left
    · exact Or.inl ⟨prev (by rw [abs_le]; constructor <;> linarith), b⟩
    · exact Or.inr ⟨c, prev (by rw [abs_le]; constructor <;> linarith)⟩

def values (u : ℝ → ℝ) (t x : ℝ) : Set ℝ := {a | ∃ y, |y-x| ≤ t ∧ u y = a}

noncomputable def envelope (u : ℝ → ℝ) (t x : ℝ) : ℝ := sSup (values u t x)

/-- No error accumulation. The same estimate holds between consecutive
tick times, including their endpoints. -/
theorem uniform (hh : 0 < h) (hL : 0 ≤ L)
    (lip : ∀ a b, |u a - u b| ≤ L * |a-b|) (n : ℕ) (x : ℝ)
    (start : n*h ≤ t) (stop : t ≤ n*h + h) :
    -(3*L*h/2) ≤ run h u n x - envelope u t x ∧
    run h u n x - envelope u t x ≤ L*(n*h + h - t) := by
  have ht := le_trans (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hh.le) start
  have change (a b d : ℝ) (near : |a-b| ≤ d) : u a - u b ≤ L*d :=
    (le_abs_self _).trans ((lip a b).trans (mul_le_mul_of_nonneg_left near hL))
  have inside (z : ℝ) (near : |z-x| ≤ t) : u z ≤ envelope u t x := by
    have bounded : BddAbove (values u t x) := by
      refine ⟨u x + L*t, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      linarith [change a x t ha]
    exact le_csSup bounded ⟨z, near, rfl⟩
  constructor
  · have bound : envelope u t x ≤ run h u n x + 3*L*h/2 := by
      have ne : (values u t x).Nonempty := ⟨u x, x, by simpa using ht, rfl⟩
      apply csSup_le ne
      rintro _ ⟨y, hy, rfl⟩
      have high (z : ℝ) (near : |z-y| ≤ 3*h/2) : u y - 3*L*h/2 ≤ u z := by
        rw [abs_sub_comm] at near
        linarith [change y z _ near]
      have reach : |x-y| ≤ 3*h/2 + n*h := by rw [abs_sub_comm]; linarith
      linarith [spread hh le_rfl high n reach]
    linarith
  · have low (z : ℝ) (near : |z-x| ≤ n*h + h) :
        u z ≤ envelope u t x + L*(n*h + h - t) := by
      obtain ⟨a, ha, close⟩ : ∃ a : ℝ, |a-x| ≤ t ∧ |z-a| ≤ n*h + h - t := by
        rw [abs_le] at near
        by_cases right : x+t ≤ z
        · exact ⟨x+t, by rw [abs_le]; constructor <;> linarith,
            by rw [abs_le]; constructor <;> linarith⟩
        by_cases left : z ≤ x-t
        · exact ⟨x-t, by rw [abs_le]; constructor <;> linarith,
            by rw [abs_le]; constructor <;> linarith⟩
        exact ⟨z, by rw [abs_le]; constructor <;> linarith, by simpa using sub_nonneg.mpr stop⟩
      linarith [inside a ha, change z a _ close]
    have center : |x-x| ≤ n*h + h - n*h := by simpa using hh.le
    linarith [shield hh low n le_rfl center]

#print axioms spread
#print axioms shield
#print axioms uniform

end FieldEnvelope
