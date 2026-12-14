import Changing
import Inheritance
import ReflectionLaw

/-! Uniform two-division family. Every entry is accounted for by a
division. The first component is shared to varying degrees at the second
division, with no new access to another occurrence's old component. -/
namespace Division.Demo

abbrev I := Option (Option Unit)
abbrev K := Option (Option Empty)
def a : I := none
def m : I := some none
def b : I := some (some ())

def pair (n : ℤ) := divide seed () (fun _ => false) n

def three (u v c : ℤ) : Stock I K
  | none, none => c
  | some none, none => -c
  | some (some _), none => 0
  | none, some _ => u
  | some none, some _ => v
  | some (some _), some _ => -(u+v)

theorem pair_grown (n : ℤ) : Grown (pair n) :=
  .divide .start (division _ _ _ _)

theorem divides (u v c : ℤ) (h : 0 ≤ u*v) :
    Event (pair (u+v)) none (three u v c) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (_|i) ne
    · exact False.elim (ne rfl)
    · funext k
      rcases k with _|(_|k)
      · rfl
      · rfl
      · nomatch k
  · rintro (_|(_|k))
    · simp [three,extend]
    · rfl
    · nomatch k
  · rintro (_|k)
    · exact h
    · nomatch k

theorem formed (u v c : ℤ) (h : 0 ≤ u*v) : Formed (three u v c) :=
  .next (pair_grown _).formed (divides u v c h)

theorem exclusive (v c : ℤ) : Grown (three 0 v c) := by
  refine .divide (pair_grown _) ⟨(divides 0 v c (by simp)).toBalance,?_⟩
  rintro (_|k)
  · exact Or.inl rfl
  · nomatch k

theorem am (u v c : ℤ) :
    gain (three u v c a) (three u v c m) = c^2-u*v := by
  simp [gain,Fintype.sum_option,three,a,m]; ring
theorem ab (u v c : ℤ) :
    gain (three u v c a) (three u v c b) = u*(u+v) := by
  simp [gain,Fintype.sum_option,three,a,b]; ring
theorem mb (u v c : ℤ) :
    gain (three u v c m) (three u v c b) = v*(u+v) := by
  simp [gain,Fintype.sum_option,three,m,b]; ring

/-- Old contact strength four is divided equally. The two children can
meet with no fresh amplitude, lose this ability at one, regain it at two. -/
theorem shares (c : ℤ) :
    Formed (three 1 1 c) ∧ Meets (three 1 1 c) a b ∧ Meets (three 1 1 c) m b ∧
      (Meets (three 1 1 c) a m ↔ c^2 ≠ 1) := by
  refine ⟨formed _ _ _ (by decide),⟨by decide,?_⟩,⟨by decide,?_⟩,?_⟩
  · rw [ab]; decide
  · rw [mb]; decide
  · rw [Meets,and_iff_right (by decide : a ≠ m),am,one_mul,ne_eq,sub_eq_zero]

/-- Under exclusive inheritance, the proof uses reachable thinness, not
just the local rule that each old coefficient goes to only one child. -/
theorem cannot_share {J H : Type} [Fintype H] {s : Stock J H} {p i : J}
    {t : Stock (Option J) (Option H)} (g : Grown s) (h : Split s p t) (off : i ≠ p) :
    ¬(Meets t none (some i) ∧ Meets t (some p) (some i)) := by
  rintro ⟨x,y⟩
  rcases h.exactly g off with e|e
  · exact y.2 e.2
  · exact x.2 e.1

/-- Same contact pattern, opposite answers to a unit correction when b
is no longer available. The comparison includes all changing schedules. -/
theorem different_correction :
    Meets (three 1 1 0) a m ∧ Meets (three 1 1 2) a m ∧
    Correct (three 1 1 0) (both a m) a m 1 ∧
    ¬Correct (three 1 1 2) (both a m) a m 1 := by
  refine ⟨(shares 0).2.2.2.mpr (by decide),(shares 2).2.2.2.mpr (by decide),?_⟩
  rw [exact_two (by decide : a ≠ m),exact_two (by decide : a ≠ m),am,am]
  decide

end Division.Demo
