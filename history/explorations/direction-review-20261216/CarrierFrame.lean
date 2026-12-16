import StoredMeasurement

/-!
# Coordinates for three occupied words

For a pair of independently prepared carriers, any three of the four
product words form a triangle. In a real orthonormal frame they are
e, s e + d b ± d c. Complex measurements are still unrestricted.
-/

namespace CarrierFrame

open NoisyTrials StoredMeasurement
open scoped ComplexOrder
noncomputable section

def mix (x y : Vec) (a b : ℝ) : Vec := fun i => a*x i + b*y i

theorem left (A : Operator) (x y z : Vec) (a b : ℝ) :
    bil A (mix x y a b) z = a*bil A x z + b*bil A y z := by
  simp only [bil,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem right (A : Operator) (x y z : Vec) (a b : ℝ) :
    bil A x (mix y z a b) = a*bil A x y + b*bil A x z := by
  simp only [bil,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem add (A B : Operator) (x y : Vec) :
    bil (A+B) x y = bil A x y + bil B x y := by
  simp only [bil,Matrix.add_apply,Complex.add_re,add_mul,Finset.sum_add_distrib]

theorem quadratic {A : Operator} (h : A.PosSemidef) (x y : Vec) (a b : ℝ) :
    bil A (mix x y a b) (mix x y a b) =
      a^2*bil A x x + 2*a*b*bil A x y + b^2*bil A y y := by
  rw [left,right,right,symmetric h y x]
  ring

def r := Real.sqrt 2 / 2
def s (q : ℝ) := 2 * Real.sqrt (1-q) * Real.sqrt q
def t (q : ℝ) := 1-2*q
def d (q : ℝ) := t q * r

theorem half : r^2 = 1/2 := by
  unfold r
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem root : 0 < r := by unfold r; positivity

variable {q : ℝ}

theorem params (h : Rate q) :
    0 ≤ s q ∧ 0 ≤ d q ∧ (s q)^2 + 2*(d q)^2 = 1 := by
  have k : 0 ≤ 1-q := by linarith only [h.2]
  refine ⟨by unfold s; positivity, mul_nonneg (show 0 ≤ t q by unfold t; linarith [h.2])
    root.le,?_⟩
  unfold d t s
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt k,Real.sq_sqrt h.1,half]
  ring

structure Frame where
  e : Vec
  b : Vec
  c : Vec
  f : Vec
  ee : bil 1 e e = 1
  bb : bil 1 b b = 1
  cc : bil 1 c c = 1
  eb : bil 1 e b = 0
  ec : bil 1 e c = 0
  bc : bil 1 b c = 0
  full : ∀ i j : Word, e i*e j + b i*b j + c i*c j + f i*f j =
    if i = j then 1 else 0

def light (q : ℝ) (x : Bool) := vector q false x
def perp (q : ℝ) (x i : Bool) := if i = x then -Real.sqrt q else Real.sqrt (1-q)

theorem localAxes (h : Rate q) (x : Bool) :
    (∑ i, light q x i * light q x i) = 1 ∧
    (∑ i, perp q x i * perp q x i) = 1 ∧
    (∑ i, light q x i * perp q x i) = 0 ∧
    (∑ i, perp q x i * light q x i) = 0 := by
  have k : 0 ≤ 1-q := by linarith only [h.2]
  refine ⟨normOne h false x,?_⟩
  cases x <;> simp [light,perp,vector,QubitReport.ket,bit,Real.mul_self_sqrt k,
    Real.mul_self_sqrt h.1] <;> constructor <;> ring

theorem localFull (h : Rate q) (x i j : Bool) :
    light q x i * light q x j + perp q x i * perp q x j =
      if i = j then 1 else 0 := by
  have k : 0 ≤ 1-q := by linarith only [h.2]
  cases x <;> cases i <;> cases j <;>
    simp [light,perp,vector,QubitReport.ket,bit,Real.mul_self_sqrt k,
      Real.mul_self_sqrt h.1] <;> ring

theorem localOther (h : Rate q) (x i : Bool) :
    light q (!x) i = s q * light q x i + t q * perp q x i := by
  have k : 0 ≤ 1-q := by linarith only [h.2]
  cases x <;> cases i <;> simp [light,perp,vector,QubitReport.ket,bit,s,t]
  all_goals first
    | linear_combination (-2 * Real.sqrt q) * Real.sq_sqrt k
    | linear_combination (-2 * Real.sqrt (1-q)) * Real.sq_sqrt h.1

theorem factor (a b x y : Bool → ℝ) :
    bil 1 (tensor a b) (tensor x y) = (∑ i, a i*x i)*(∑ j, b j*y j) := by
  rw [identity,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold tensor
  ring

def state (q : ℝ) (w : Word) := tensor (light q w.1) (light q w.2)
def first (q : ℝ) (w : Word) := tensor (perp q w.1) (light q w.2)
def second (q : ℝ) (w : Word) := tensor (light q w.1) (perp q w.2)
def fourth (q : ℝ) (w : Word) := tensor (perp q w.1) (perp q w.2)
def one (w : Word) : Word := (!w.1,w.2)
def two (w : Word) : Word := (w.1,!w.2)
def opposite (w : Word) : Word := (!w.1,!w.2)

private theorem full (h : Rate q) (w i j : Word) :
    state q w i * state q w j +
    mix (first q w) (second q w) r r i * mix (first q w) (second q w) r r j +
    mix (first q w) (second q w) r (-r) i * mix (first q w) (second q w) r (-r) j +
    fourth q w i * fourth q w j = if i = j then 1 else 0 := by
  have prod := congrArg₂ (· * ·) (localFull h w.1 i.1 j.1) (localFull h w.2 i.2 j.2)
  have aux : (if i.1 = j.1 then (1:ℝ) else 0) * (if i.2 = j.2 then 1 else 0) =
      if i = j then 1 else 0 := by
    by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [Prod.ext_iff,a,b]
  apply Eq.trans _ (prod.trans aux)
  unfold state first second fourth mix tensor
  linear_combination
    2 * (perp q w.1 i.1 * light q w.2 i.2 * (perp q w.1 j.1 * light q w.2 j.2) +
    light q w.1 i.1 * perp q w.2 i.2 * (light q w.1 j.1 * perp q w.2 j.2)) * half

def axes (h : Rate q) (w : Word) : Frame := by
  refine ⟨state q w,mix (first q w) (second q w) r r,
    mix (first q w) (second q w) r (-r),fourth q w,?_,?_,?_,?_,?_,?_,full h w⟩
  all_goals
    obtain ⟨a,b,c,f⟩ := localAxes h w.1
    obtain ⟨j,k,l,m⟩ := localAxes h w.2
    simp only [left,right,state,first,second,factor,a,b,c,f,j,k,l,m]
    first | ring1 | linear_combination 2 * half

def mid (F : Frame) (s d : ℝ) := mix F.e F.b s d
def plus (F : Frame) (s d : ℝ) := mix (mid F s d) F.c 1 d
def minus (F : Frame) (s d : ℝ) := mix (mid F s d) F.c 1 (-d)

theorem words (h : Rate q) (w : Word) :
    state q w = (axes h w).e ∧
    state q (one w) = plus (axes h w) (s q) (d q) ∧
    state q (two w) = minus (axes h w) (s q) (d q) := by
  refine ⟨rfl,?_,?_⟩
  · funext i
    simp only [plus,mid,d,axes,mix,state,first,second,tensor,one,localOther h]
    linear_combination -2*t q*perp q w.1 i.1*light q w.2 i.2 * half
  · funext i
    simp only [minus,mid,d,axes,mix,state,first,second,tensor,two,localOther h]
    linear_combination -2*t q*light q w.1 i.1*perp q w.2 i.2 * half

#print axioms params
#print axioms localOther
#print axioms axes
#print axioms words

end
end CarrierFrame
