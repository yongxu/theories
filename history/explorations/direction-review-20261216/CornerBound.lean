import CarrierFrame

/-!
# Reduction to one real coordinate for an arbitrary measurement

J is the sum of the effects naming either endpoint, or the effect
answering "same". Compress J to e,b without assuming it is real or
projective. The same family of axes saturates the two bounds, with
the angle selected separately for each question.
-/

namespace CornerBound

open NoisyTrials StoredMeasurement CarrierFrame
open scoped ComplexOrder
noncomputable section

structure Effect (J : Operator) : Prop where
  pos : J.PosSemidef
  cap : ∀ x, bil J x x ≤ bil 1 x x

theorem effect {J X : Operator} (p : J.PosSemidef) (h : X.PosSemidef) (sum : J+X=1) :
    Effect J := by
  refine ⟨p,fun x => ?_⟩
  have tot := CarrierFrame.add J X x x
  rw [sum] at tot
  linarith only [tot,positive h x]

def y (z : ℝ) := Real.sqrt (1-z^2)
def radial (s d z : ℝ) := s*z + d*y z
def name (s d z : ℝ) := (1-z^2+(radial s d z + d)^2)/4
def agree (s d z : ℝ) := (1-z^2+(radial s d z)^2+d^2)/2

theorem unit {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) : z^2+(y z)^2=1 := by
  have l := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  unfold y
  rw [Real.sq_sqrt (by linarith only [l,h.2])]
  ring

variable {J : Operator} {s d : ℝ}

private theorem bessel (F : Frame) (h : Effect J) (v : Vec) :
    (bil J F.e v)^2 + (bil J F.b v)^2 ≤ bil J v v := by
  let a := bil J F.e v
  let b := bil J F.b v
  let u := mix F.e F.b a b
  have l := positive h.pos (mix u v 1 (-1))
  rw [quadratic h.pos] at l
  have uv : bil J u v = a^2+b^2 := by
    rw [show u = mix F.e F.b a b from rfl,left]
    unfold a b
    ring
  have uu : bil 1 u u = a^2+b^2 := by
    rw [show u = mix F.e F.b a b from rfl,quadratic Matrix.PosSemidef.one,F.ee,F.bb,F.eb]
    ring
  rw [uv] at l
  have cap := h.cap u
  rw [uu] at cap
  change a^2+b^2 ≤ _
  linarith only [l,cap]

private theorem cs (A : Operator) (p : A.PosSemidef) (x v : Vec)
    (ok : 0 < bil A v v) : (bil A x v)^2 ≤ bil A x x * bil A v v := by
  have nn := positive p (mix x v (bil A v v) (-(bil A x v)))
  rw [quadratic p] at nn
  apply le_of_mul_le_mul_right _ ok
  linarith only [nn]

theorem compress (F : Frame) (h : Effect J) (a : 0 ≤ s) (b : 0 ≤ d) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, z^2 ≤ bil J F.e F.e ∧
      Real.sqrt (bil J (mid F s d) (mid F s d)) ≤ radial s d z := by
  let v := mid F s d
  let m := Real.sqrt (bil J v v)
  have sqr : m^2 = bil J v v := Real.sq_sqrt (positive h.pos v)
  rcases (positive h.pos v).eq_or_lt with eq|pos
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using positive h.pos F.e,?_⟩
    change Real.sqrt (bil J v v) ≤ _
    rw [← eq,Real.sqrt_zero]
    unfold radial y
    positivity
  have mp : 0 < m := Real.sqrt_pos.mpr pos
  let u := bil J F.e v / m
  let w := bil J F.b v / m
  have cost : u^2 ≤ bil J F.e F.e := by
    unfold u
    rw [div_pow,sqr,div_le_iff₀ pos]
    exact cs J h.pos F.e v pos
  have disk : u^2+w^2 ≤ 1 := by
    unfold u w
    rw [div_pow,div_pow,← add_div,sqr,div_le_iff₀ pos,one_mul]
    exact bessel F h v
  have l : w ≤ y |u| := by
    unfold y
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [disk]
  have um : |u| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [disk,sq_nonneg w,sq_nonneg (1+u),sq_nonneg (1-u)]
  refine ⟨|u|,⟨abs_nonneg _,um⟩,by rwa [sq_abs],?_⟩
  have eq : m = s*u+d*w := by
    unfold u w
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff mp.ne',← sq m]
    rw [sqr]
    exact CarrierFrame.left J F.e F.b v s d
  exact eq.le.trans (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) a)
    (mul_le_mul_of_nonneg_left l b))

private theorem endpoints (F : Frame) (s : ℝ) (b : 0 ≤ d) {P N : Operator}
    (p : P.PosSemidef) (n : N.PosSemidef) (h : Effect (P+N)) :
    bil P (plus F s d) (plus F s d) + bil N (minus F s d) (minus F s d) ≤
      (Real.sqrt (bil (P+N) (mid F s d) (mid F s d)) + d)^2 := by
  let v := mid F s d
  let k := bil P v F.c - bil N v F.c
  have cc := h.cap F.c
  rw [F.cc,CarrierFrame.add] at cc
  have k2 : k^2 ≤ bil (P+N) v v := by
    have one := positive p (mix v F.c 1 (-k))
    have two := positive n (mix v F.c 1 k)
    rw [quadratic p] at one
    rw [quadratic n] at two
    have l := mul_le_mul_of_nonneg_left cc (sq_nonneg k)
    rw [CarrierFrame.add]
    unfold k at *
    linarith only [one,two,l]
  have f := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le k2) b
  have g := mul_le_mul_of_nonneg_left cc (sq_nonneg d)
  have m := Real.sq_sqrt (positive h.pos v)
  unfold k v at f m
  unfold plus minus
  rw [quadratic p,quadratic n,add_sq,m]
  linarith only [f,g,CarrierFrame.add P N (mid F s d) (mid F s d)]

theorem naming (F : Frame) (a : 0 ≤ s) (b : 0 ≤ d) {X P N : Operator}
    (x : X.PosSemidef) (p : P.PosSemidef) (n : N.PosSemidef) (sum : P + N + X = 1) :
    ∃ z ∈ Set.Icc (0:ℝ) 1,
      (bil X F.e F.e + bil P (plus F s d) (plus F s d) +
        bil N (minus F s d) (minus F s d))/4 ≤ name s d z := by
  have h := effect (p.add n) x sum
  obtain ⟨z,u,k,l⟩ := compress F h a b
  have g := endpoints F s b p n h
  have e := CarrierFrame.add (P+N) X F.e F.e
  rw [sum,F.ee] at e
  have v := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) b) (add_le_add_left l d) 2
  refine ⟨z,u,?_⟩
  unfold name
  linarith only [k,g,e,v]

theorem comparing (F : Frame) (a : 0 ≤ s) (b : 0 ≤ d) (h : Effect J) :
    ∃ z ∈ Set.Icc (0:ℝ) 1,
      (2 - 2*bil J F.e F.e + bil J (plus F s d) (plus F s d) +
        bil J (minus F s d) (minus F s d))/4 ≤ agree s d z := by
  obtain ⟨z,u,k,l⟩ := compress F h a b
  have cc := h.cap F.c
  rw [F.cc] at cc
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2
  rw [Real.sq_sqrt (positive h.pos _)] at q
  refine ⟨z,u,?_⟩
  unfold plus minus agree
  rw [quadratic h.pos,quadratic h.pos]
  linarith only [k,q,mul_le_mul_of_nonneg_left cc (sq_nonneg d)]

#print axioms compress
#print axioms naming
#print axioms comparing

end
end CornerBound
