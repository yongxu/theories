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

/-- Each fixed setting d uses only the first marginal with r=d and the
second positive marginal. There is no calibration of joint outcomes. -/
def firstEdge (d : Bool) : Event := event c d d false + event c d d true

def lastPlus (d : Bool) : Event := event c d false false + event c d true false

def onFour (p : Event) (a b : ℝ) : Prop :=
  ∀ j, p (probe j) = (1 + a * (Echo.xy j).1 + b * (Echo.xy j).2) / 2

structure Calibrated (a k : ℝ) : Prop where
  eastFirst : onFour (firstEdge c false) a 0
  westFirst : onFour (firstEdge c true) (-a) 0
  eastLast : onFour (lastPlus c false) 0 k
  westLast : onFour (lastPlus c true) 0 (-k)

/-- Send east on the + branch, west on the - branch. Both terms use
the same circuit as calibration. There is no access to its memory. -/
def follow : Event := event c false false false + event c true true false

def average (p : Event) :=
  (p (probe east) + p (probe west) + p (probe north) + p (probe south)) / 4

private theorem extendFour {p : Event} {a b : ℝ} (h : onFour p a b) (x y : ℝ) :
    p (rho x y) = (1 + a*x + b*y)/2 := by
  rw [interpolate, h east, h west, h north]
  norm_num [Echo.xy]
  ring

private theorem opposite (p : Event) (x y : ℝ) :
    average p = (p (rho (-x) y) + p (rho x (-y))) / 2 := by
  unfold average
  rw [show probe south = rho 0 (-1) from rfl, interpolate, interpolate, interpolate]
  ring

/-- An entire family of bounds, one for every pair of antipodal directions.
Each feedback event is included in two different marginal events. -/
theorem directional {a k : ℝ} (cal : Calibrated c a k)
    {x y : ℝ} (unit : x^2 + y^2 = 1) :
    average (follow c) ≤ 1 - (a*x + k*y) / 2 := by
  have l : (-x)^2 + y^2 = 1 := by simpa only [neg_sq] using unit
  have r : x^2 + (-y)^2 = 1 := by simpa only [neg_sq] using unit
  have left := add_le_add
    (le_add_of_nonneg_right (a := event c false false false (rho (-x) y))
      (nonneg c false false true l))
    (le_add_of_nonneg_left (a := event c true true false (rho (-x) y))
      (nonneg c true false false l))
  change follow c (rho (-x) y) ≤
    firstEdge c false (rho (-x) y) + lastPlus c true (rho (-x) y) at left
  rw [extendFour cal.eastFirst, extendFour cal.westLast] at left
  have right := add_le_add
    (le_add_of_nonneg_right (a := event c false false false (rho x (-y)))
      (nonneg c false true false r))
    (le_add_of_nonneg_right (a := event c true true false (rho x (-y)))
      (nonneg c true true true r))
  change follow c (rho x (-y)) ≤
    lastPlus c false (rho x (-y)) + firstEdge c true (rho x (-y)) at right
  rw [extendFour cal.eastLast, extendFour cal.westFirst] at right
  rw [opposite _ x y]
  linarith only [left, right]

theorem bound {a k : ℝ} (cal : Calibrated c a k) :
    average (follow c) ≤ 1 - Real.sqrt (a^2 + k^2) / 2 := by
  let L := Real.sqrt (a^2 + k^2)
  have sq : L^2 = a^2 + k^2 := Real.sq_sqrt (by positivity)
  by_cases h : L = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg k]
    have w := directional c cal (x := 1) (y := 0) (by norm_num)
    change average _ ≤ 1 - L / 2
    simpa only [h, ha, zero_mul, mul_zero, add_zero] using w
  have unit : (a/L)^2 + (k/L)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← sq, div_self (pow_ne_zero 2 h)]
  have eq : a * (a/L) + k * (k/L) = L := by
    field_simp
    nlinarith only [sq]
  have w := directional c cal unit
  rw [eq] at w
  exact w

/-- The rational pair (4/5,3/5) already suffices, with no numerical
evaluation of the square root. -/
theorem exclude58 (cal : Calibrated c (4/5) (12/25))
    (score : average (follow c) = 29/50) : False := by
  have w := directional c cal (x := 4/5) (y := 3/5) (by norm_num)
  rw [score] at w
  norm_num at w

def averageTable : ℝ :=
  let n := fun j => (Feedback.second 1 j east west false : ℝ)
  (n east + n west + n north + n south) / (4 * 400)

/-- Link directly to the earlier switch. Only the separate fixed-setting
marginals and the uniform feedback score must match. -/
theorem excludeMarginals
    (fst : ∀ d j, firstEdge c d (probe j) = (Feedback.first 1 j d : ℝ) / 20)
    (snd : ∀ (d : Bool) j, let v := if d then west else east
      lastPlus c d (probe j) = (Feedback.second 1 j v v false : ℝ) / 400)
    (score : average (follow c) = averageTable) : False := by
  have f (d : Bool) (j : Echo.Port) : firstEdge c d (probe j) =
      (1 + (Feedback.sign d : ℝ) * (4/5) * (Echo.xy j).1) / 2 := by
    have h : (Feedback.first 1 j d : ℤ) = 10 + 8 * Feedback.sign d * (Echo.xy j).1 := by
      cases j <;> cases d <;> rfl
    have r := congrArg (fun n : ℤ => (n : ℝ)) h
    push_cast at r
    rw [fst]
    linarith only [r]
  have g (d : Bool) (j : Echo.Port) : lastPlus c d (probe j) =
      (1 + (Feedback.sign d : ℝ) * (12/25) * (Echo.xy j).2) / 2 := by
    let v := if d then west else east
    have h : (Feedback.second 1 j v v false : ℤ) =
        200 + 96 * Feedback.sign d * (Echo.xy j).2 := by
      unfold v
      cases j <;> cases d <;> decide +kernel
    have r := congrArg (fun n : ℤ => (n : ℝ)) h
    push_cast at r
    rw [snd d j]
    linarith only [r]
  apply exclude58 c
  · constructor
    · intro j; rw [f]; norm_num [Feedback.sign]
    · intro j; rw [f]; norm_num [Feedback.sign]
    · intro j; rw [g]; norm_num [Feedback.sign]
    · intro j; rw [g]; norm_num [Feedback.sign]
  · have each (j : Echo.Port) : Feedback.second 1 j east west false = 232 :=
      (Feedback.followOrReverse j).2.1
    rw [score]
    norm_num [averageTable, each]

#print axioms pure
#print axioms nonneg
#print axioms three
#print axioms excludeTable
#print axioms directional
#print axioms bound
#print axioms exclude58
#print axioms excludeMarginals

end QubitWitness
