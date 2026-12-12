import TrialInformation
import Mathlib.Analysis.Matrix.Order

/-!
# A physical realization and a two-query guessing bound

Each running lamp prepares one independent pure qubit, with swapped
amplitude profiles in the computational basis. Measurement in that basis
realizes the earlier symmetric read noise. For an upper bound on guessing
the entire mechanism we even allow a relaxation of physical protocols:
the complete outcome branches are real bilinear in the two incoming
density matrices. We need positivity and normalization only on products
of the two prepared states and the two computational basis states.
-/

namespace QubitReport

open NoisyTrials GapProbe
noncomputable section

abbrev Op := Matrix Bool Bool ℂ
abbrev Event := Op →ₗ[ℝ] Op →ₗ[ℝ] ℝ

def ket (q : ℝ) (x i : Bool) : ℂ := (Real.sqrt (bit q x i) : ℂ)
def basis (x : Bool) : Op := fun i j => if i = x ∧ j = x then 1 else 0
def rho (q : ℝ) (x : Bool) : Op :=
  fun i j => if i = j then (bit q x i : ℂ) else (Real.sqrt ((1-q)*q) : ℂ)
def cover (q : ℝ) : Op :=
  fun i j => if i = j then ((1-q : ℝ) : ℂ) else (Real.sqrt ((1-q)*q) : ℂ)

variable {q : ℝ}

theorem pure (h : Rate q) (x : Bool) :
    rho q x = Matrix.vecMulVec (ket q x) (star (ket q x)) := by
  have p : 0 ≤ 1-q := by linarith [h.2]
  ext i j
  cases x <;> cases i <;> cases j <;> simp [rho,Matrix.vecMulVec,ket,bit]
  all_goals
    rw [← Complex.ofReal_mul]
    first | rw [Real.mul_self_sqrt p,Complex.ofReal_sub,Complex.ofReal_one]
          | rw [Real.mul_self_sqrt h.1]
          | rw [Real.sqrt_mul p]
  all_goals rw [mul_comm]

theorem trace (q : ℝ) (x : Bool) : (rho q x false false).re + (rho q x true true).re = 1 := by
  cases x <;> simp [rho,bit]

/-- Add the unused basis state with weight 1−2q to either carrier.
The same matrix covers both possible messages. -/
theorem pad (q : ℝ) (x : Bool) :
    cover q = rho q x + (1-2*q) • basis (!x) := by
  ext i j
  all_goals cases x <;> cases i <;> cases j <;> simp [rho,cover,bit,basis] <;> ring

def entry (x : Bool) : Op →ₗ[ℝ] ℝ where
  toFun z := (z x x).re
  map_add' z w := by simp
  map_smul' k z := by simp

def observe (w : Word) : Event := (entry w.1).smulRight (entry w.2)

theorem exact (q : ℝ) (p : Plan) (m : Method) (w : Word) :
    observe w (rho q (AdaptiveTrials.get p.first m))
      (rho q (AdaptiveTrials.get (p.second w.1) m)) = mass q p m w := by
  simp [observe,entry,rho,mass]

def input (q : ℝ) (cal : Bool) (x : Bool) : Op :=
  if cal then basis x else rho q x

variable {Y : Type} [Fintype Y]

/-- The second setting may be a function of the earlier branch.
The bound holds even if a relaxation labels it by the full transcript.
A strategy must normalize when the two carriers are supplied directly. -/
structure Protocol (q : ℝ) (Y : Type) [Fintype Y] where
  event : Y → Event
  safe : ∀ i j x z y, 0 ≤ event y (input q i x) (input q j z)
  total : ∀ i j x z, ∑ y, event y (input q i x) (input q j z) = 1

theorem decompose (q : ℝ) (f : Event) (x y : Bool) :
    f (cover q) (cover q) =
      f (rho q x) (rho q y) +
      (1-2*q) * f (rho q x) (basis (!y)) +
      (1-2*q) * f (basis (!x)) (rho q y) +
      (1-2*q)^2 * f (basis (!x)) (basis (!y)) := by
  have a : f (cover q) = f (rho q x) + (1-2*q) • f (basis (!x)) := by
    rw [pad q x,map_add,map_smul]
  rw [a,pad q y]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
  ring

theorem coverTotal (z : Protocol q Y) : ∑ i, z.event i (cover q) (cover q) = 4*(1-q)^2 := by
  have t (i j : Bool) :
      ∑ w, z.event w (input q i false) (input q j false) = 1 := z.total i j _ _
  have ff := t false false
  have ft := z.total false true false true
  have tf := z.total true false true false
  have tt := z.total true true true true
  simp only [input,if_true,Bool.false_eq_true,if_false] at ff ft tf tt
  simp only [fun i => decompose q (z.event i) false false,Finset.sum_add_distrib,
    ← Finset.mul_sum,Bool.not_false,ff,ft,tf,tt]
  ring

theorem bound (h : Rate q) (z : Protocol q Y) (x y : Y → Bool) :
    (∑ i, z.event i (rho q (x i)) (rho q (y i)))/4 ≤ (1-q)^2 := by
  have s : 0 ≤ 1-2*q := by linarith [h.2]
  have each (i : Y) : z.event i (rho q (x i)) (rho q (y i)) ≤
      z.event i (cover q) (cover q) := by
    rw [decompose _ _ (x i) (y i)]
    apply le_trans (le_add_of_nonneg_right
      (mul_nonneg s (z.safe false true (x i) (!(y i)) i)))
    apply le_trans (le_add_of_nonneg_right
      (mul_nonneg s (z.safe true false (!(x i)) (y i) i)))
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (z.safe true true (!(x i)) (!(y i)) i))
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [coverTotal z] at k
  linarith only [k]

/-- The label on a branch is its final guess. Under the uniform prior
only that true origin contributes to correct identification there. -/
theorem guess (h : Rate q) (z : Protocol q Y)
    (first : Method → Bool) (second : Y → Method → Bool) (label : Y → Method) :
    (∑ i, z.event i (rho q (first (label i))) (rho q (second i (label i))))/4 ≤
      (1-q)^2 := bound h z _ _

#print axioms pure
#print axioms trace
#print axioms pad
#print axioms exact
#print axioms coverTotal
#print axioms bound
#print axioms guess

end
end QubitReport
