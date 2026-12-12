import Feedback
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A necessary condition on the *unnormalized* weights of a two-visit experiment.
A fresh equatorial qubit is the only input to each visit. Arbitrary finite
ancilla and retained memory are allowed. Positive real-linear branch maps
suffice here. We do not assume every such map is a physical instrument.
As in Feedback, false denotes + (east) and true denotes - (west).
-/

noncomputable section
namespace QubitWitness

open Echo.Port
open scoped ComplexOrder Kronecker

abbrev Op (A : Type) := Matrix A A ℂ
abbrev Event := Op Bool →ₗ[ℝ] ℝ

/-- (I + xX + yY)/2, affine also away from the four preparations. -/
def rho (x y : ℝ) : Op Bool := fun i j =>
  if i = j then ⟨1/2, 0⟩ else ⟨x/2, if i then y/2 else -(y/2)⟩

def probe : Echo.Port → Op Bool
  | east => rho 1 0
  | north => rho 0 1
  | west => rho (-1) 0
  | south => rho 0 (-1)

theorem pure {x y : ℝ} (unit : x^2 + y^2 = 1) : (rho x y).PosSemidef := by
  let v : Bool → ℂ := fun i => if i then ⟨x,y⟩ else 1
  have h : rho x y = (1/2 : ℝ) • Matrix.vecMulVec v (star v) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> apply Complex.ext <;>
      simp [rho, v, Matrix.vecMulVec, Complex.mul_re, Complex.mul_im] <;>
      nlinarith only [unit]
  rw [h]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul (by norm_num : (0:ℝ) ≤ 1/2)

/-- The negative coefficient in this identity requires positivity beyond
the classical four-direction diamond. -/
theorem interpolate (p : Event) (x y : ℝ) :
    p (rho x y) = (1+x-y)/2 * p (probe east) + (1-x-y)/2 * p (probe west) +
      y * p (probe north) := by
  have h : rho x y = ((1+x-y)/2) • probe east + ((1-x-y)/2) • probe west +
      y • probe north := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> apply Complex.ext <;> simp [probe, rho] <;> ring
  rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- Both instruments may keep classical or quantum information in M.
There is one fixed initial ancilla. The second instrument knows r but
receives no external setting label, flag for feedback, or other side input. -/
structure Circuit (A M : Type) where
  initial : Op A
  initial_psd : initial.PosSemidef
  first : Bool → Op (Bool × A) →ₗ[ℝ] Op M
  first_pos : ∀ r z, z.PosSemidef → (first r z).PosSemidef
  last : Bool → Bool → Op (Bool × M) →ₗ[ℝ] ℝ
  last_pos : ∀ r t z, z.PosSemidef → 0 ≤ last r t z

variable {A M : Type} (c : Circuit A M)

def event (d r t : Bool) : Event where
  toFun z := c.last r t (probe (if d then west else east) ⊗ₖ c.first r (z ⊗ₖ c.initial))
  map_add' := by
    intro a b
    rw [Matrix.add_kronecker, map_add, Matrix.kronecker_add, map_add]
  map_smul' := by
    intro k a
    rw [Matrix.smul_kronecker, map_smul, Matrix.kronecker_smul, map_smul]
    rfl

variable [Finite A] [Finite M]

theorem nonneg (d r t : Bool) {x y : ℝ} (unit : x^2 + y^2 = 1) :
    0 ≤ event c d r t (rho x y) := by
  have h : (probe (if d then west else east)).PosSemidef := by
    cases d <;> apply pure <;> norm_num
  exact c.last_pos r t _ (h.kronecker (c.first_pos r _
    ((pure unit).kronecker c.initial_psd)))

/-- Three fixed experiments. No calibration, averaging or feedback needed. -/
theorem three (d r t : Bool) :
    event c d r t (probe east) ≤
      3 * event c d r t (probe west) + 3 * event c d r t (probe north) := by
  have h := nonneg c d r t (x := -4/5) (y := 3/5) (by norm_num)
  rw [interpolate] at h
  linarith only [h]

theorem excludeTable
    (matchTable : ∀ j ∈ [east, west, north],
      event c false false true (probe j) = (Feedback.witness j : ℝ) / 400) : False := by
  have h := three c false false true
  rw [matchTable east (by simp), matchTable west (by simp), matchTable north (by simp),
      ← Feedback.gap] at h
  push_cast at h
  linarith only [h]

#print axioms pure
#print axioms three
#print axioms excludeTable

end QubitWitness
