import StoredFrontier

/-!
# A parameter for the optimal measurement, without spectral search

Write x for the square of the half-angle parameter. The physical range
is [0,1/3]. The optimum follows by factoring the deficit at any other
measurement direction, without differentiating a maximum.
-/

namespace MeterAngle

open NoisyTrials CarrierFrame CornerBound ComparisonOptimum
noncomputable section

def radius (x : ℝ) := Real.sqrt ((1+x)^2+2*x^3)
def param (q x : ℝ) := x ∈ Set.Icc (0:ℝ) (1/3) ∧ t q * radius x = 1-3*x
def peak (x : ℝ) := 2*(1+2*x)/((1+x)*radius x)
def value (q x : ℝ) := (1+t q * peak x)/4

variable {q x z u v : ℝ}

theorem rad (h : 0 ≤ x) : 0 < radius x := by unfold radius; positivity

theorem radiusSq (h : 0 ≤ x) : (radius x)^2 = (1+x)^2+2*x^3 :=
  Real.sq_sqrt (by positivity)

theorem existsParam (h : Rate q) : ∃ x, param q x := by
  let f := fun z => t q * radius z + 3*z
  have c : Continuous f := by unfold f radius; fun_prop
  have lo : f 0 ≤ 1 := by
    simpa [f,t,radius] using h.1
  have hi : 1 ≤ f (1/3) := by
    have k : 0 ≤ t q := by unfold t; linarith [h.2]
    unfold f
    linarith only [mul_nonneg k (rad (by norm_num : (0:ℝ) ≤ 1/3)).le]
  obtain ⟨p,i,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/3)
    c.continuousOn (show (1:ℝ) ∈ Set.Icc (f 0) (f (1/3)) from ⟨lo,hi⟩)
  exact ⟨p,i,eq_sub_of_add_eq e⟩

theorem ordered {q' x' : ℝ} (h : Rate q) (p : param q x) (p' : param q' x')
    (lt : q < q') : x < x' := by
  have diff : t q' < t q := by unfold t; linarith
  have k : 0 ≤ t q := by unfold t; linarith [h.2]
  by_contra! f
  have m : radius x' ≤ radius x := by
    apply Real.sqrt_le_sqrt
    exact add_le_add (pow_le_pow_left₀ (by linarith [p'.1.1]) (by linarith only [f]) _)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p'.1.1 f _) (by norm_num))
  have r := (mul_lt_mul_of_pos_right diff (rad p'.1.1)).trans_le
    (mul_le_mul_of_nonneg_left m k)
  rw [p.2,p'.2] at r
  linarith only [r,f]

theorem dSquare (q : ℝ) : (d q)^2 = (t q)^2/2 := by
  unfold d
  rw [mul_pow,half]
  ring

private theorem calibrated (h : Rate q) (p : param q x) (a : 0 ≤ u) (e : u^2 = x) :
    s q * d q * radius x = t q * u * (2-x) := by
  obtain ⟨j,k,m⟩ := params h
  have n : 0 ≤ t q := by unfold t; linarith [h.2]
  have l : 0 ≤ 2-x := by linarith [p.1.2]
  have s2 : (s q)^2 = 1 - (t q)^2 := by linarith only [m,dSquare q]
  have scale := congrArg (fun z => z^2) p.2
  dsimp only at scale
  rw [mul_pow,radiusSq p.1.1] at scale
  have sq : (s q * d q * radius x)^2 = (t q * u * (2-x))^2 := by
    rw [mul_pow,mul_pow,mul_pow (t q * u),mul_pow (t q),s2,dSquare,radiusSq p.1.1,e]
    linear_combination -(t q)^2/2 * scale
  have b := rad p.1.1
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp sq

private theorem embed (h : z ∈ Set.Icc (0:ℝ) 1) :
    ∃ v : ℝ, z*(1+v^2)=2*v ∧ (1+y z)*(1+v^2)=2 := by
  have pos : 0 < 1+y z := by unfold y; positivity
  refine ⟨z/(1+y z),?_,?_⟩
  · field_simp
    linear_combination z * CornerBound.unit h
  · field_simp
    linear_combination CornerBound.unit h

private theorem realize (a : 0 ≤ u) (e : u^2 ≤ 1/3) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, z*(1+u^2)=2*u ∧ (1+y z)*(1+u^2)=2 := by
  have nz : 0 < 1+u^2 := by positivity
  let v := 2*u/(1+u^2)
  have r : y v = (1-u^2)/(1+u^2) := by
    have k : 1-v^2 = ((1-u^2)/(1+u^2))^2 := by
      unfold v
      field_simp
      ring
    unfold y
    rw [k,Real.sqrt_sq (div_nonneg (by linarith) nz.le)]
  refine ⟨v,⟨by unfold v; positivity,(div_le_iff₀ nz).mpr (by nlinarith [sq_nonneg (u-1)])⟩,
    div_mul_cancel₀ _ nz.ne',?_⟩
  rw [r]
  field_simp
  ring

private theorem report (h : Rate q) (p : param q x) (a : 0 ≤ u) (e : u^2 = x)
    (f : z*(1+v^2)=2*v) (g : (1+y z)*(1+v^2)=2) :
    radius x*(1+v^2)^2*(4*name (s q) (d q) z-1) =
    2*t q*((1-3*x)*(1-2*v^2)+4*u*(2-x)*v) := by
  have vec : (radial (s q) (d q) z+d q)*(1+v^2) = 2*s q*v + 2*d q := by
    unfold radial
    linear_combination s q*f + d q*g
  have grow : (1+v^2)^2*(4*name (s q) (d q) z-1) =
      (2*s q*v+2*d q)^2 - (2*v)^2 := by
    unfold name
    rw [← vec,← f]
    ring
  have reduced : (2*s q*v+2*d q)^2 - (2*v)^2 =
      2*(t q)^2*(1-2*v^2)+8*s q*d q*v := by
    linear_combination 4*v^2*(params h).2.2 + (4-8*v^2)*dSquare q
  rw [mul_assoc,grow,reduced]
  linear_combination
    2*t q*(1-2*v^2)*p.2 + 8*v*calibrated h p a e

private theorem deficit (h : Rate q) (p : param q x) (a : 0 ≤ u) (e : u^2 = x)
    (f : z*(1+v^2)=2*v) (g : (1+y z)*(1+v^2)=2) :
    (4*(1+x)*radius x*(1+v^2)^2)*(value q x - name (s q) (d q) z) =
      2*t q*(v-u)^2*((1+2*x)*(v+u)^2+2*(2-x)*(1+x)) := by
  have val : (1+x)*radius x*(4*value q x-1)=2*t q*(1+2*x) := by
    have b := rad p.1.1
    have c : 0 < 1+x := by linarith [p.1.1]
    unfold value peak
    field_simp
    ring
  have coeff :
      (1+2*x)*(1+v^2)^2 - (1+x)*((1-3*x)*(1-2*v^2)+4*u*(2-x)*v) =
      (v-u)^2*((1+2*x)*(v+u)^2+2*(2-x)*(1+x)) := by rw [← e]; ring
  linear_combination
    (1+v^2)^2 * val - (1+x)*report h p a e f g + 2*t q*coeff

theorem exact (h : Rate q) (p : param q x) : bestName (s q) (d q) = value q x := by
  let u := Real.sqrt x
  have a : 0 ≤ u := Real.sqrt_nonneg _
  have e : u^2=x := Real.sq_sqrt p.1.1
  have c : 0 < 1+x := by linarith [p.1.1]
  have l := rad p.1.1
  have n : 0 ≤ t q := by unfold t; linarith [h.2]
  have k : 0 ≤ 2-x := by linarith [p.1.2]
  have j : 0 ≤ 1+2*x := by linarith [p.1.1]
  apply le_antisymm
  · obtain ⟨v,f,g⟩ := embed (Classical.choose_spec (nameMax (s q) (d q))).1
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(1+x)*radius x*(1+v^2)^2 by positivity)
    exact (deficit h p a e f g).symm ▸
      (show 0 ≤ 2*t q*(v-u)^2*((1+2*x)*(v+u)^2+2*(2-x)*(1+x)) by positivity)
  · obtain ⟨w,b,f,g⟩ := realize a (e.trans_le p.1.2)
    have eq := deficit h p a e f g
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at eq
    have zero := (mul_eq_zero.mp eq).resolve_left (by positivity)
    exact le_trans (sub_eq_zero.mp zero).le (nameBound _ _ b)

#print axioms existsParam
#print axioms ordered
#print axioms exact

end
end MeterAngle
