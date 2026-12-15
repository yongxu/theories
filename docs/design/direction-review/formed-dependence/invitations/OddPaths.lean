import WhoWillTakeOver
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Measure exactly the effect of independent swaps on a nonnegative
mixture of four-letter walks. Scores omit the common positive normalizer
and temperature. Real-valued weights, no floating-point hypotheses. -/
noncomputable section
namespace Composite.Invitation.Walk
open Equiv Finset

abbrev Key := Fin 4
abbrev Word := Key × Key × Key × Key
abbrev Table (A : Type) := Key → Perm A
abbrev Weights := Word → ℝ

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def read (C : Table A) (w : Word) := C w.1 * C w.2.1 * C w.2.2.1 * C w.2.2.2
def points (p : Perm A) := ∑ i : A, if p i = i then (1 : ℝ) else 0
def score (μ : Weights) (C : Table A) := ∑ w, μ w * points (read C w)
def mass (μ : Weights) := ∑ w, μ w

theorem full (p : Perm A) : points p = Fintype.card A ↔ p = 1 := by
  constructor
  · intro e
    apply Equiv.ext
    intro i
    by_contra n
    have u : points p < ∑ _ : A, (1 : ℝ) := by
      refine sum_lt_sum (fun a _ => ?_) ⟨i,mem_univ _,?_⟩
      · split <;> simp
      · change p i ≠ i at n
        simp [n]
    simp [e] at u
  · rintro rfl
    simp [points]

theorem bounds (p : Perm A) : 0 ≤ points p ∧ points p ≤ Fintype.card A := by
  constructor
  · exact sum_nonneg fun _ _ => by split <;> simp
  · calc
      _ ≤ ∑ _ : A, (1 : ℝ) := sum_le_sum fun _ _ => by split <;> simp
      _ = _ := by simp

theorem score_bounds (C : Table A) {μ : Weights} (pos : ∀ w, 0 ≤ μ w) :
    0 ≤ score μ C ∧ score μ C ≤ mass μ * Fintype.card A := by
  refine ⟨sum_nonneg fun w _ => mul_nonneg (pos w) (bounds _).1,?_⟩
  rw [mass,sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (bounds _).2 (pos w)

theorem separate (p : Perm A) (q : Perm B) :
    points (sumCongr p q) = points p + points q := by
  simp [points,Fintype.sum_sum_type]

def extend (C : Table A) (D : Table B) : Table (A ⊕ B) := fun i => sumCongr (C i) (D i)

theorem add_score (μ : Weights) (C : Table A) (D : Table B) :
    score μ (extend C D) = score μ C + score μ D := by
  simp only [score,extend,read,Perm.sumCongr_mul,separate,mul_add,sum_add_distrib]

/-- Channel numbers 0,1,2,3 stand for X,L,R,K. The true child occupies
L in one orientation and R in the other. -/
def moves (d : Bool) (i : Key) : Bool := i == 3 || i == (if d then 1 else 2)

def odd (d : Bool) (w : Word) :=
  ((moves d w.1 ^^ moves d w.2.1) ^^ moves d w.2.2.1) ^^ moves d w.2.2.2

def extra (d : Bool) (τ : Perm B) : Table B := fun i => if moves d i then τ else 1

def oddMass (μ : Weights) (d : Bool) := ∑ w, if odd d w then μ w else 0

omit [Fintype B] [DecidableEq B] in
theorem parity {τ : Perm B} (t : τ * τ = 1) (d : Bool) (w : Word) :
    read (extra d τ) w = if odd d w then τ else 1 := by
  simp only [read,extra,odd]
  have pair (a b : Bool) :
      (if a then τ else 1) * (if b then τ else 1) = (if a ^^ b then τ else 1) := by
    cases a <;> cases b <;> simp [t]
  rw [pair,pair,pair]
  rfl

theorem passive (μ : Weights) (d : Bool) :
    score μ (extra d (1 : Perm B)) = mass μ * Fintype.card B := by
  simp [score,read,extra,points,mass,sum_mul]

theorem moving (μ : Weights) (d : Bool) {τ : Perm B}
    (t : τ * τ = 1) (f : ∀ i, τ i ≠ i) :
    score μ (extra d τ) = (mass μ - oddMass μ d) * Fintype.card B := by
  have z : points τ = 0 := by simp [points,f]
  rw [mass,oddMass,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro w _
  rw [parity t]
  by_cases b : odd d w = true <;> simp [b,z,(full (1 : Perm B)).mpr rfl]

theorem some_odd (d : Bool) {μ : Weights} (pos : ∀ w, 0 ≤ μ w)
    (nonzero : 0 < μ (3,0,0,0)) : 0 < oddMass μ d := by
  refine sum_pos' (fun i _ => ?_) ⟨(3,0,0,0),mem_univ _,?_⟩
  · split <;> simp [pos]
  · rw [if_pos (by cases d <;> decide)]
    exact nonzero

/-- No assumption on how much the true candidate wins by at the old
size. Added swaps can overturn even the largest possible lead. -/
theorem reverses (C D : Table A) {μ : Weights} (pos : ∀ w, 0 ≤ μ w)
    (d : Bool) {τ : Perm B} (t : τ * τ = 1) (f : ∀ i, τ i ≠ i)
    (many : mass μ * Fintype.card A < oddMass μ d * Fintype.card B) :
    score μ (extend C (extra d τ)) < score μ (extend D (extra d (1 : Perm B))) := by
  rw [add_score,add_score,moving μ d t f,passive,sub_mul]
  linarith only [many,(score_bounds C pos).2,(score_bounds D pos).1]

theorem protects (C D : Table A) {μ : Weights} (pos : ∀ w, 0 ≤ μ w)
    (d : Bool) {τ : Perm B} (t : τ * τ = 1) (f : ∀ i, τ i ≠ i)
    (better : score μ D < score μ C) :
    score μ (extend D (extra d τ)) < score μ (extend C (extra d (1 : Perm B))) := by
  have o : 0 ≤ oddMass μ d := sum_nonneg fun _ _ => by split <;> simp [pos]
  rw [add_score,add_score,moving μ d t f,passive,sub_mul]
  linarith only [better,mul_nonneg o (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]

end Composite.Invitation.Walk
