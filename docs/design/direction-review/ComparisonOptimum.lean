import CornerReadout

/-!
# Exact comparison value for three corners

Completing a square gives both the optimum and the measurement
direction attaining it. A coincident pair of opposite labels can
only leave a binary discrimination problem, bounded separately.
-/

namespace ComparisonOptimum

open NoisyTrials StoredMeasurement CarrierFrame CornerBound
open scoped ComplexOrder
noncomputable section

def gain (d : ℝ) := (d^2 + Real.sqrt (d^4+4*d^2))/2
def height (d : ℝ) := (1+gain d)/2

theorem relation (d : ℝ) : gain d ^ 2 = d^2 * (1 + gain d) := by
  unfold gain
  linear_combination Real.sq_sqrt (show 0 ≤ d^4+4*d^2 by positivity) / 4

theorem floor (d : ℝ) : d ≤ gain d := by
  have pos : 0 ≤ gain d := by unfold gain; positivity
  nlinarith only [pos,relation d,mul_nonneg (sq_nonneg d) pos,sq_nonneg (gain d-d)]

variable {s d z : ℝ}

theorem square (eq : s^2+2*d^2=1) (u : z ∈ Set.Icc (0:ℝ) 1) :
    (gain d + d^2) * (1+gain d - 2*agree s d z) =
    ((gain d + d^2)*z - s*d*y z)^2 := by
  unfold agree radial
  linear_combination
    -(gain d+d^2)*(gain d-d^2)*CornerBound.unit u -
    ((gain d+d^2)*z^2+d^2*(y z)^2)*eq + (y z)^2 * relation d

theorem bound (b : 0 ≤ d) (eq : s^2+2*d^2=1) (u : z ∈ Set.Icc (0:ℝ) 1) :
    agree s d z ≤ height d := by
  rcases b.eq_or_lt with e|lt
  · subst d
    simp [agree,radial,height,gain]
    linarith only [congrArg (· * z^2) eq]
  have a : 0 < gain d + d^2 := by linarith only [floor d,lt,sq_nonneg d]
  have nn := nonneg_of_mul_nonneg_right ((square eq u).symm ▸ sq_nonneg
    ((gain d + d^2)*z - s*d*y z)) a
  unfold height
  linarith only [nn]

theorem maximum (a : 0 ≤ s) (b : 0 ≤ d) (eq : s^2+2*d^2=1) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, agree s d z = height d := by
  rcases b.eq_or_lt with e|lt
  · subst d
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by norm_num [agree,radial,height,gain]⟩
  have p : 0 < gain d + d^2 := by linarith only [floor d,lt,sq_nonneg d]
  let f : ℝ → ℝ := fun x => (gain d + d^2)*x - s*d*y x
  have c : Continuous f := by unfold f y; fun_prop
  have l : f 0 ≤ 0 := by
    simp only [f,mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg (mul_nonneg a b) (Real.sqrt_nonneg _)
  have r : 0 ≤ f 1 := by simpa [f,y] using p.le
  obtain ⟨v,h,e⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one
    c.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨l,r⟩)
  have k := square eq h
  change (gain d + d^2)*v - s*d*y v = 0 at e
  rw [e,zero_pow (by decide : 2 ≠ 0)] at k
  have zero := (mul_eq_zero.mp k).resolve_left p.ne'
  exact ⟨v,h,by unfold height; linarith only [zero]⟩

theorem nameMax (s d : ℝ) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, name s d u ≤ name s d z := by
  have c : Continuous (name s d) := by unfold name radial y; fun_prop
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) c.continuousOn

noncomputable def atName (s d : ℝ) := Classical.choose (nameMax s d)
def bestName (s d : ℝ) := name s d (atName s d)

theorem nameBound (s d : ℝ) {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    name s d u ≤ bestName s d := (Classical.choose_spec (nameMax s d)).2 _ h

variable {q : ℝ}

theorem dot (q : ℝ) (h : Rate q) (x i : Bool) :
    (∑ j, light q x j * light q i j) = if x = i then 1 else CarrierFrame.s q := by
  by_cases e : x = i
  · rw [if_pos e,e]; exact (localAxes h i).1
  cases x <;> cases i <;>
    simp [light,vector,QubitReport.ket,bit,CarrierFrame.s] at * <;> ring

theorem overlap (h : Rate q) (x u : Word) :
    (CarrierFrame.s q)^2 ≤ bil 1 (state q x) (state q u) := by
  obtain ⟨a,_,eq⟩ := params h
  have b : CarrierFrame.s q ≤ 1 := by
    nlinarith only [eq,sq_nonneg (CarrierFrame.d q),sq_nonneg (CarrierFrame.s q - 1)]
  unfold state
  rw [factor,dot q h,dot q h]
  split_ifs <;> nlinarith only [a,b,eq,sq_nonneg (CarrierFrame.d q)]

theorem norm (h : Rate q) (w : Word) :
    bil 1 (state q w) (state q w) = 1 := (axes h w).ee

private theorem pair {A : Operator} (p : Effect A) (x u : Vec) (b : 0 < d)
    (le : d^2 ≤ 1) (xo : bil 1 x x = 1) (uo : bil 1 u u = 1)
    (close : 1-2*d^2 ≤ bil 1 x u) :
    bil A x x - bil A u u ≤ 2*d := by
  have hi := p.cap (mix x u (1+d) (d-1))
  have lo := positive p.pos (mix x u (1-d) (-1-d))
  rw [quadratic p.pos,quadratic Matrix.PosSemidef.one,xo,uo] at hi
  rw [quadratic p.pos] at lo
  have l := mul_le_mul_of_nonneg_left close (sub_nonneg.mpr le)
  apply le_of_mul_le_mul_left _ b
  linarith only [hi,lo,l,sq_nonneg (d^2)]

theorem pairBound (h : Rate q) {A : Operator} (p : Effect A) (x u : Word) :
    bil A (state q x) (state q x) - bil A (state q u) (state q u) ≤
    2*gain (CarrierFrame.d q) := by
  obtain ⟨_,b,e⟩ := params h
  apply le_trans _ (mul_le_mul_of_nonneg_left (floor _) (by norm_num : (0:ℝ) ≤ 2))
  rcases b.eq_or_lt with l|lt
  · have t0 := (mul_eq_zero.mp l.symm).resolve_right root.ne'
    have m : 1-q=q := by unfold t at t0; linarith
    have same (j k : Bool) : light q j = light q k := by
      funext i
      simp [light,vector,QubitReport.ket,bit,m]
    unfold state
    rw [same x.1 u.1,same x.2 u.2,sub_self,← l,mul_zero]
  · apply pair p _ _ lt _ (norm h x) (norm h u)
    · linarith only [e,overlap h x u]
    · linarith only [e,sq_nonneg (CarrierFrame.s q)]

#print axioms relation
#print axioms bound
#print axioms maximum
#print axioms nameBound
#print axioms pairBound

end
end ComparisonOptimum
