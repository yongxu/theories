import ContactRepair

/-!
The same two-contact output as ContactRepair, read once by a fixed
finite POVM. Only its classical outcome survives until the pair is known.
The decoder may randomize separately for every outcome and pair.
-/
namespace LateRead

open AfterLoss RepairVisit ContactEcho ContactRepair QuantumOperatorLayer
open scoped Matrix
noncomputable section

abbrev Effect := Matrix (Fin 2) (Fin 2) ℂ
structure Fixed (Y : Type) [Fintype Y] where
  E : Y → Effect
  psd : ∀ y, IsPosSemidef (E y)
  total : ∑ y, E y = 1

variable {Y : Type} [Fintype Y]

def mass (E : Effect) (s : BitState) := (E * s.mat).trace.re

def prob (k : ℝ) (E : Effect) (v : Phase) :=
  k * mass E (second (ContactEcho.first v)) +
  (1-k) * mass E (second (replaceBath (ContactEcho.first v)))

def a (E : Effect) := mass E bath
def x (E : Effect) := ((E 0 1).re + (E 1 0).re) / 2
def y (E : Effect) := ((E 1 0).im - (E 0 1).im) / 2
def dot (E : Effect) (v : Phase) := x E * v.x + y E * v.y

theorem bornForm (E : Effect) (v : Phase) :
    mass E (source v) = a E + dot E v := by
  unfold a mass dot x y
  rw [sourceMat]
  norm_num [bath, DensityState.maxMixed, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.one_apply, Fin.sum_univ_two, z, div_eq_mul_inv]
  ring

theorem probForm (k : ℝ) (E : Effect) (v : Phase) :
    prob k E v = a E + k * dot E v := by
  rw [prob, recovered, ContactEcho.erased, bornForm]
  unfold a
  ring

theorem totalMass (M : Fixed Y) (s : BitState) : ∑ o, mass (M.E o) s = 1 := by
  unfold mass
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, M.total, one_mul, s.trace_one]
  rfl

theorem totalProb (M : Fixed Y) (k : ℝ) (v : Phase) :
    ∑ o, prob k (M.E o) v = 1 := by
  simp only [prob, Finset.sum_add_distrib, ← Finset.mul_sum, totalMass]
  ring

theorem nonneg (E : Effect) (pos : IsPosSemidef E) (v : Phase)
    {k : ℝ} (hk : 0 ≤ k) (top : k ≤ 1) : 0 ≤ prob k E v :=
  add_nonneg (mul_nonneg hk (pos.trace_mul_nonneg (second (ContactEcho.first v)).psd))
    (mul_nonneg (sub_nonneg.mpr top)
      (pos.trace_mul_nonneg (second (replaceBath (ContactEcho.first v))).psd))

/-- Support in every equatorial direction, including the zero effect case. -/
theorem support (E : Effect) (pos : IsPosSemidef E) (v : Phase) :
    |dot E v| ≤ a E := by
  have h := pos.trace_mul_nonneg (source v).psd
  have g := pos.trace_mul_nonneg (source (opp v)).psd
  change 0 ≤ mass E (source v) at h
  change 0 ≤ mass E (source (opp v)) at g
  rw [bornForm] at h g
  have opposite : dot E (opp v) = -dot E v := by unfold dot opp; dsimp; ring
  rw [opposite] at g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def t := Real.sqrt 5 / 5
theorem tsq : t*t = 1/5 := by
  unfold t
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
theorem tpos : 0 ≤ t := by unfold t; positivity

def far : Phase := ⟨2*t, -t, by nlinarith [tsq]⟩
def other : Phase := ⟨2*t, t, by nlinarith [tsq]⟩
def vertical : Phase := ⟨0, 1, by norm_num⟩
def horizontal : Phase := ⟨1, 0, by norm_num⟩

def port (i : Nat) := mark (alone i)

private theorem diameter (E : Effect) (pos : IsPosSemidef E) :
    |dot E (port 0) - dot E (port 2)| ≤ 4*t*a E ∧
    |dot E (port 0) - dot E (port 3)| ≤ 4*t*a E ∧
    |dot E (port 2) - dot E (port 3)| ≤ 4*t*a E := by
  have circle (u : ℝ) : 4*t * (t*u) = 4/5*u := by
    calc
      _ = 4*(t*t)*u := by ring
      _ = _ := by rw [tsq]; ring
  have h (v : Phase) : |4*t * dot E v| ≤ 4*t*a E := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) tpos)]
    exact mul_le_mul_of_nonneg_left (support E pos v) (mul_nonneg (by norm_num) tpos)
  have u : dot E (port 0) - dot E (port 2) = 4*t * dot E far := by
    norm_num [port, mark, alone, dot, far]
    linarith only [circle (x E), circle (y E)]
  have v : dot E (port 0) - dot E (port 3) = 4*t * dot E other := by
    norm_num [port, mark, alone, dot, other]
    linarith only [circle (x E), circle (y E)]
  have w : dot E (port 2) - dot E (port 3) = 8/5 * dot E vertical := by
    norm_num [port, mark, alone, dot, vertical]
    ring
  rw [u, v, w]
  refine ⟨h _, h _, ?_⟩
  have ht : 8/5 ≤ 4*t := by nlinarith [tsq, tpos]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8/5)]
  exact mul_le_mul ht (support E pos vertical) (abs_nonneg _) (mul_nonneg (by norm_num) tpos)

private theorem threeRange (u v w d : ℝ)
    (uv : |u-v| ≤ d) (uw : |u-w| ≤ d) (vw : |v-w| ≤ d) :
    |u-v| + |u-w| + |v-w| ≤ 2*d := by
  rw [abs_le] at uv uw vw
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem spread (E : Effect) (pos : IsPosSemidef E) {k : ℝ} (hk : 0 ≤ k) :
    |prob k E (port 0) - prob k E (port 2)| +
    |prob k E (port 0) - prob k E (port 3)| +
    |prob k E (port 2) - prob k E (port 3)| ≤ 8*k*t*a E := by
  obtain ⟨u,v,w⟩ := diameter E pos
  have gap (i j : Nat) : |prob k E (port i) - prob k E (port j)| =
      k * |dot E (port i) - dot E (port j)| := by
    rw [probForm, probForm, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hk]
  rw [gap, gap, gap]
  linarith only [mul_le_mul_of_nonneg_left (threeRange _ _ _ _ u v w) hk]

theorem radial (E : Effect) (pos : IsPosSemidef E) :
    Real.sqrt (x E ^ 2 + y E ^ 2) ≤ a E := by
  let r := Real.sqrt (x E ^ 2 + y E ^ 2)
  have sq : r^2 = x E ^ 2 + y E ^ 2 := Real.sq_sqrt (by positivity)
  change r ≤ _
  by_cases h : r = 0
  · rw [h]
    exact pos.trace_mul_nonneg bath.psd
  let v : Phase := ⟨x E/r, y E/r, by
    rw [← pow_two, ← pow_two, div_pow, div_pow, ← add_div, ← sq, div_self (pow_ne_zero 2 h)]⟩
  have e : dot E v = r := by
    change x E * (x E/r) + y E * (y E/r) = r
    field_simp
    nlinarith only [sq]
  exact e ▸ (le_abs_self (dot E v)).trans (support E pos v)


structure Decoder (Y : Type) where
  left : Pair → Y → ℝ
  unit : ∀ p o, 0 ≤ left p o ∧ left p o ≤ 1

def chooseLeft (M : Fixed Y) (d : Decoder Y) (k : ℝ) (p : Pair) (h : Bool) :=
  ∑ o, prob k (M.E o) (written p h) * d.left p o

/-- Use the old terminal event (protect, remaining stock 5, no ticks left). -/
def repaired (M : Fixed Y) (d : Decoder Y) (k : ℝ) (p : Pair) (h : Bool) :=
  let q := chooseLeft M d k p h
  (if win p h true then q else 0) + (if win p h false then 1 - q else 0)

theorem byOutcome (M : Fixed Y) (d : Decoder Y) (k : ℝ) (p : Pair) (h : Bool) :
    repaired M d k p h =
      if h then 1 - chooseLeft M d k p h else chooseLeft M d k p h := by
  have e := win_eq p h
  cases h <;> simp_all [repaired]

def distance (M : Fixed Y) (k : ℝ) (i j : Nat) :=
  ∑ o, |prob k (M.E o) (port i) - prob k (M.E o) (port j)|

private theorem decoderBound (s u q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) :
    s*q - u*q ≤ (s-u+|s-u|)/2 := by
  rcases le_total s u with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_right h hq.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr h)]

theorem pairBound (M : Fixed Y) (d : Decoder Y) (k : ℝ) (p : Pair) :
    repaired M d k p false + repaired M d k p true ≤
      1 + distance M k p.left p.right / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun o _ =>
    decoderBound (prob k (M.E o) (port p.left)) (prob k (M.E o) (port p.right))
      (d.left p o) (d.unit p o))
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, totalProb, totalProb] at h
  simp only [byOutcome, chooseLeft, beforeLoss, cause, Bool.false_eq_true, if_false, if_true,
    distance]
  unfold port at h ⊢
  linarith only [h]

def optimum (k : ℝ) := 1/2 + 2 * Real.sqrt 5 * k / 15

/-- No dependence on the size of the finite alphabet. The two signs of h
are both scored, and every decoder may depend on the entire candidate pair. -/
theorem upper (M : Fixed Y) (d : Decoder Y) {k : ℝ} (hk : 0 ≤ k) :
    meanSix (repaired M d k) ≤ optimum k := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun o _ => spread (M.E o) (M.psd o) hk)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    show (∑ o, a (M.E o)) = 1 from totalMass M bath] at h
  change distance M k 0 2 + distance M k 0 3 + distance M k 2 3 ≤ _ at h
  have b := pairBound M d k
  have h02 := b .zeroTwo
  have h03 := b .zeroThree
  have h23 := b .twoThree
  simp only [Pair.left, Pair.right] at h02 h03 h23
  unfold meanSix optimum
  unfold t at h
  linarith only [h, h02, h03, h23]

/-- The same two projectors are installed for all pairs. -/
def project (v : Phase) : Fixed Bool where
  E o := if o then (source v).mat else (source (opp v)).mat
  psd o := by cases o; exact (source (opp v)).psd; exact (source v).psd
  total := by simpa [Fintype.sum_bool, add_comm] using (projective v).1

def reverseOn23 : Decoder Bool where
  left p o := if (match p with | .twoThree => !o | _ => o) then 1 else 0
  unit p o := by cases p <;> cases o <;> norm_num

def direct : Decoder Bool where
  left _ o := if o then 1 else 0
  unit p o := by cases o <;> norm_num

theorem axisProb (v : Phase) (k : ℝ) (s : Phase) (o : Bool) :
    prob k ((project v).E o) s =
      (1 + k * ((if o then v else opp v).x*s.x + (if o then v else opp v).y*s.y)) / 2 := by
  cases o
  · exact law k (opp v) s
  · exact law k v s

theorem attainedFixed (k : ℝ) :
    meanSix (repaired (project far) reverseOn23 k) = optimum k := by
  norm_num [meanSix, byOutcome, chooseLeft, Fintype.sum_bool, axisProb,
    beforeLoss, cause, Pair.left, Pair.right, reverseOn23, mark, alone, far, opp, t, optimum]
  ring

/-- One coarse bit of *question* information at measurement time.
The output remains binary. This violates only the fixed-measurement condition. -/
def hint : Pair → Phase
  | .twoThree => vertical
  | _ => horizontal

/-- One predicate of the receipts suffices. Supplying it to the meter
before the measurement is a change in timing, not part of Fixed. -/
theorem hintFromReceipts (p : Pair) :
    hint p = if candidates p 10 4 == [2, 3] then vertical else horizontal := by
  rw [(question p 10 4).1]
  cases p <;> rfl

def helped (k : ℝ) (p : Pair) (h : Bool) :=
  repaired (project (hint p)) direct k p h

theorem oneHint (k : ℝ) : meanSix (helped k) = 1/2 + 2*k/5 := by
  norm_num [meanSix, helped, byOutcome, chooseLeft, Fintype.sum_bool, axisProb,
    beforeLoss, cause, Pair.left, Pair.right, direct, mark, alone, horizontal, vertical, hint, opp]
  ring

theorem comparison {k : ℝ} (hk : 0 < k) :
    optimum k < meanSix (helped k) ∧
    meanSix (helped k) < meanSix (ContactRepair.success k) := by
  rw [oneHint, ContactRepair.average]
  unfold optimum
  have r : Real.sqrt 5 < 3 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  constructor <;> nlinarith only [hk, mul_lt_mul_of_pos_right r hk]

theorem belowBit {k : ℝ} (top : k ≤ 1) : optimum k < 5/6 := by
  have e := mul_le_mul_of_nonneg_left top (Real.sqrt_nonneg (5:ℝ))
  have r : Real.sqrt 5 < 5/2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  unfold optimum
  linarith only [e, r]

theorem zero : meanSix (ContactRepair.success 0) = optimum 0 := by
  rw [ContactRepair.average]; unfold optimum; ring

/-- The source before phase preparation can instead retain the actual
port (three allowed values). This is not a measurement on the output. -/
theorem directStorage :
    meanSix (fun p h => if win p h (cause p h == p.left) then 1 else 0) = 1 := by
  norm_num [meanSix, threeSymbols]

#print axioms directStorage
#print axioms bornForm
#print axioms probForm
#print axioms totalProb
#print axioms nonneg
#print axioms radial
#print axioms spread
#print axioms pairBound
#print axioms upper
#print axioms attainedFixed
#print axioms hintFromReceipts
#print axioms oneHint
#print axioms comparison
#print axioms belowBit
#print axioms zero
end
end LateRead
