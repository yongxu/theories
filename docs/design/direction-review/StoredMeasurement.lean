import DelayedChoice

/-!
# From an arbitrary finite POVM on the two stored qubits to the bounds

All prepared amplitudes in this experiment are real. Complex effects
are unrestricted: on real vectors the real part of their quadratic
form is exactly the form with the real parts of their entries.
No componentwise nonnegativity is assumed for those entries.
-/

namespace StoredMeasurement

open NoisyTrials QubitReport MissingCorner DelayedChoice
open scoped ComplexOrder Matrix

noncomputable section

abbrev Operator := Matrix Word Word ℂ
abbrev Vec := Word → ℝ
abbrev Vector := Bool → ℝ

structure POVM (Y : Type) [Fintype Y] where
  effect : Y → Operator
  positive : ∀ i, (effect i).PosSemidef
  total : ∑ i, effect i = 1

def bil (A : Operator) (x y : Vec) : ℝ :=
  ∑ i, ∑ j, (A i j).re * x i * y j

def cast (x : Vec) : Word → ℂ := fun i => (x i : ℂ)

theorem born (A : Operator) (x y : Vec) :
    bil A x y = (star (cast x) ⬝ᵥ (A *ᵥ cast y)).re := by
  simp only [bil,dotProduct,Matrix.mulVec,Finset.mul_sum,Complex.re_sum,Pi.star_apply,
    cast,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,mul_zero,sub_zero]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem positive {A : Operator} (h : A.PosSemidef) (x : Vec) : 0 ≤ bil A x x := by
  rw [born]
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg _)).1

theorem identity (x y : Vec) : bil 1 x y = ∑ i, x i * y i := by
  rw [born,Matrix.one_mulVec]
  simp [dotProduct,cast,Complex.re_sum]

theorem symmetric {A : Operator} (h : A.PosSemidef) (x y : Vec) :
    bil A x y = bil A y x := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have e := congrArg Complex.re (h.1.apply i j)
  simp only [Complex.star_def,Complex.conj_re] at e
  rw [e]
  ring

variable {Y : Type} [Fintype Y]

theorem total (M : POVM Y) (x y : Vec) : ∑ i, bil (M.effect i) x y = bil 1 x y := by
  conv => rhs; rw [← M.total]
  unfold bil
  simp only [Matrix.sum_apply,Complex.re_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- On products with real entries this is the Born probability. This
real-linear extension off that domain is used only as a proof device. -/
def event (A : Operator) : Event where
  toFun L := {
    toFun := fun R => ∑ i : Word, ∑ j : Word,
      (A i j).re * (L i.1 j.1).re * (R i.2 j.2).re
    map_add' := by
      intro R S
      simp only [Matrix.add_apply,Complex.add_re,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r R
      simp only [Matrix.smul_apply,Complex.smul_re,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
  }
  map_add' L S := by
    ext R
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_apply,
      Complex.add_re,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' r L := by
    ext R
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_apply,
      Complex.smul_re,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring

def outer (x : Vector) : Op := fun i j => ((x i * x j : ℝ) : ℂ)
def tensor (x y : Vector) : Vec := fun i => x i.1 * y i.2

theorem productRule (A : Operator) (x y : Vector) :
    event A (outer x) (outer y) = bil A (tensor x y) (tensor x y) := by
  simp only [event,LinearMap.coe_mk,AddHom.coe_mk,outer,Complex.ofReal_re,bil,tensor]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

def vector (q : ℝ) (cal x i : Bool) :=
  if cal then (if i = x then (1:ℝ) else 0) else (ket q x i).re

variable {q : ℝ}

theorem realInput (h : Rate q) (c x : Bool) :
    input q c x = outer (vector q c x) := by
  cases c
  · change rho q x = _
    rw [pure h]
    ext i j
    simp [Matrix.vecMulVec,ket,outer,vector]
  · ext i j
    cases x <;> cases i <;> cases j <;> simp [input,basis,outer,vector]

theorem normOne (h : Rate q) (c x : Bool) : ∑ i, vector q c x i * vector q c x i = 1 := by
  have p : 0 ≤ 1-q := by linarith [h.2]
  rw [Fintype.sum_bool]
  cases c <;> cases x <;>
    simp [vector,ket,bit,Real.mul_self_sqrt p,Real.mul_self_sqrt h.1]

def protocol (h : Rate q) (M : POVM Y) : Protocol q Y where
  event i := event (M.effect i)
  safe i j x y k := by
    rw [realInput h,realInput h,productRule]
    exact positive (M.positive k) _
  total i j x y := by
    simp only [realInput h,productRule,total,identity]
    let a := vector q i x
    let b := vector q j y
    change (∑ w : Word, tensor a b w * tensor a b w) = 1
    have z : (∑ p, a p*a p) * (∑ p, b p*b p) = 1 := by
      unfold a b
      rw [normOne h,normOne h,one_mul]
    apply Eq.trans _ z
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold tensor
    ring

def extraVector (q : ℝ) (x i : Bool) :=
  if i = x then Real.sqrt (1-q) else 2 * Real.sqrt q

theorem realTilt (h : Rate q) (x : Bool) : tilt q x = outer (extraVector q x) := by
  rw [rankOne h]
  have m : amp q x = fun i => (extraVector q x i : ℂ) := by
    funext i
    by_cases eq : i = x <;> simp [extraVector,amp,eq]
  rw [m]
  ext i j
  simp [Matrix.vecMulVec,outer]

theorem more (h : Rate q) (M : POVM Y) (i : Y) : extra q ((protocol h M).event i) := by
  intro x y
  have k (u : Bool) : basis u = outer (vector q true u) := realInput h true u
  change 0 ≤ event (M.effect i) (tilt q x) (basis y) ∧
    0 ≤ event (M.effect i) (basis x) (tilt q y)
  rw [realTilt h,realTilt h,k,k,productRule,productRule]
  exact ⟨positive (M.positive i) _,positive (M.positive i) _⟩

#print axioms born
#print axioms productRule
#print axioms realInput
#print axioms protocol
#print axioms more

end
end StoredMeasurement
