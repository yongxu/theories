import DelayClock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases

/-! The same countable abelian group embeds injectively into real
Euclidean spaces of different dimensions, spanning each. -/
namespace Relay.Lattice
noncomputable section
open Set
abbrev Grid (n : ℕ) := Fin n → ℤ
abbrev Sites := Grid 4
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def grid (n : ℕ) : Grid n →+ E n where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℝ))
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

abbrev four := grid 4

def three : Sites →+ E 3 where
  toFun x := WithLp.toLp 2 (fun i : Fin 3 =>
    (x i.castSucc : ℝ) + if i = 0 then Real.sqrt 2 * x 3 else 0)
  map_zero' := by ext; simp
  map_add' x y := by
    ext i
    by_cases h : i = 0 <;> simp [h]
    ring

theorem distinct_grid (n : ℕ) : Function.Injective (grid n) := by
  intro x y h
  funext i
  have e : (x i:ℝ) = (y i:ℝ) := congrArg (fun z : E n => z i) h
  exact_mod_cast e

theorem distinct_four : Function.Injective four := distinct_grid 4

theorem distinct_three : Function.Injective three := by
  intro x y h
  have e : (x 0:ℝ) + Real.sqrt 2 * x 3 = (y 0:ℝ) + Real.sqrt 2 * y 3 := by
    simpa [three] using congrArg (fun z : E 3 => z 0) h
  have last : x 3 = y 3 := by
    by_contra bad
    refine irrational_sqrt_two.ne_rational (y 0-x 0) (x 3-y 3) ?_
    rw [eq_div_iff (by exact_mod_cast sub_ne_zero.mpr bad)]
    push_cast
    linarith
  funext i
  fin_cases i
  · rw [last] at e
    exact_mod_cast add_right_cancel e
  · simpa [three] using congrArg (fun z : E 3 => z 1) h
  · simpa [three] using congrArg (fun z : E 3 => z 2) h
  · exact last

theorem generate {G : Type*} [AddCommGroup G] {n : ℕ} (a : G →+ E n)
    (h : ∀ i, ∃ x, a x = EuclideanSpace.single i 1) :
    Submodule.span ℝ (range a) = ⊤ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [eq_top_iff]
  intro v _
  rw [← b.sum_repr v]
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ _]
  exact h i

theorem full_grid (n : ℕ) : Submodule.span ℝ (range (grid n)) = ⊤ := by
  apply generate
  intro i
  refine ⟨Pi.single i 1,?_⟩
  ext j
  by_cases d : j = i <;> simp [grid,Pi.single_apply,d]

theorem full_four : Submodule.span ℝ (range four) = ⊤ := full_grid 4

theorem full_three : Submodule.span ℝ (range three) = ⊤ := by
  apply generate
  intro i
  refine ⟨Pi.single i.castSucc 1,?_⟩
  ext j
  have n : (3:Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
  by_cases d : j = i <;> simp [three,Pi.single_apply,n,d]

theorem bounded_grid (m n : ℕ) : {x : Grid m | ‖grid m x‖ ≤ n}.Finite := by
  apply (Set.finite_Icc (fun _ : Fin m => -(n:ℤ)) (fun _ => (n:ℤ))).subset
  intro x p
  have step (i : Fin m) : -(n:ℤ) ≤ x i ∧ x i ≤ (n:ℤ) := by
    have h : ‖(x i:ℝ)‖ ≤ n := ((grid m x).norm_apply_le i).trans p
    rw [Real.norm_eq_abs,abs_le] at h
    exact_mod_cast h
  exact ⟨fun i => (step i).1,fun i => (step i).2⟩

theorem bounded (n : ℕ) : {x : Sites | ‖four x‖ ≤ n}.Finite := bounded_grid 4 n

end
end Relay.Lattice
