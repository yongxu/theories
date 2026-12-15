import ResonantChain

/-! A moving upper bound, from the unforced equations. Keeping the
mixed term is important: the loss in c alone cannot detect b. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Real
variable {s T t h b L : ℝ} {x : Track}

def gapEnergy (s L : ℝ) (x : Track) (t : ℝ) :=
  s * (L - x.h t) + x.c t ^ 2

private def V (s L : ℝ) (x : Track) (t : ℝ) :=
  gapEnergy s L x t - x.b t * x.c t / 8

private def slope (s : ℝ) (x : Track) (t : ℝ) :=
  -2 * x.c t ^ 2 + (x.h t * x.c t ^ 2 - s * x.b t ^ 2 + x.b t * x.c t)/8

private theorem diff (p : Live s T x) (L : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivAt (V s L x) (slope s x t) t := by
  obtain ⟨dh,db,dc⟩ := p t ht
  unfold V gapEnergy slope
  convert ((((dh.const_sub L).const_mul s).add (dc.pow 2)).sub
    ((db.mul dc).div_const 8)) using 1
  ring

private theorem estimates (p : Live s T x) (init : From x h b)
    (hs : s ∈ Icc (1/2:ℝ) 1) (hl : L ∈ Icc (0:ℝ) 3) (eq : h^2 + 2*b^2 = L^2)
    (ht : t ∈ Icc (0:ℝ) T) :
    0 ≤ L - x.h t ∧ gapEnergy s L x t ≤ 2 * V s L x t ∧
    (L+h) * V s L x t + 96 * slope s x t ≤ 0 ∧ slope s x t ≤ 0 := by
  have e := Rates.radius p ht
  rw [init.1,init.2.1,eq] at e
  have loss := Rates.loss p (fun _ => zero_le_one) ht
  rw [init.2.2,init.1] at loss
  have hs' : 0 < s := by linarith [hs.1]
  have low : h ≤ x.h t := by
    apply le_of_mul_le_mul_left _ hs'
    nlinarith [sq_nonneg (x.c t)]
  have top : x.h t ≤ L := by nlinarith [hl.1,sq_nonneg (x.b t)]
  have δ : 0 ≤ L+h := by nlinarith [hl.1,sq_nonneg b]
  have δ' : L+h ≤ 6 := by linarith [hl.2]
  have root : 0 ≤ L - x.h t := sub_nonneg.mpr top
  have bnd : x.b t^2 ≤ 3 * (L-x.h t) := by
    nlinarith only [e, mul_nonneg (show 0 ≤ 6 - L - x.h t by linarith [hl.2]) root]
  have tight : (L+h) * (L-x.h t) ≤ 2 * x.b t^2 := by
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr low) root]
  have vlow : gapEnergy s L x t ≤ 2 * V s L x t := by
    unfold V gapEnergy
    nlinarith only [mul_le_mul_of_nonneg_right hs.1 root,bnd,
      sq_nonneg (x.b t - x.c t),sq_nonneg (x.c t)]
  have small : slope s x t ≤ -x.b t^2/32 - x.c t^2 := by
    unfold slope
    nlinarith only [mul_le_mul_of_nonneg_right hs.1 (sq_nonneg (x.b t)),
      mul_le_mul_of_nonneg_right (top.trans hl.2) (sq_nonneg (x.c t)),
      sq_nonneg (x.b t - 2*x.c t),sq_nonneg (x.c t)]
  have wide : V s L x t ≤ (L-x.h t) + x.b t^2/16 + 17*x.c t^2/16 := by
    unfold V gapEnergy
    nlinarith only [mul_le_mul_of_nonneg_right hs.2 root, sq_nonneg (x.b t+x.c t)]
  refine ⟨root, vlow, ?_, by nlinarith [sq_nonneg (x.b t),sq_nonneg (x.c t)]⟩
  nlinarith only [small, tight, mul_le_mul_of_nonneg_left wide δ,
    mul_le_mul_of_nonneg_right δ' (sq_nonneg (x.b t)),
    mul_le_mul_of_nonneg_right δ' (sq_nonneg (x.c t)),
    sq_nonneg (x.c t),sq_nonneg (x.b t)]

/-- The estimate is uniform over all trajectories and requires no
observation-dependent stopping time. -/
theorem Live.fades (p : Live s T x) (init : From x h b)
    (hs : s ∈ Icc (1/2:ℝ) 1) (hl : L ∈ Icc (0:ℝ) 3) (eq : h^2 + 2*b^2 = L^2)
    (ht : t ∈ Icc (0:ℝ) T) :
    x.h t ≤ L ∧ (96 + (L+h)*t) * gapEnergy s L x t ≤ 192 * s * (L-h) := by
  have δ : 0 ≤ L+h := by nlinarith [hl.1,sq_nonneg b]
  have bound : (96 + (L+h)*t) * V s L x t ≤ (96 + (L+h)*0) * V s L x 0 := by
    refine falls (f := fun u => (96 + (L+h)*u) * V s L x u) ?_ ht
    intro u hu
    obtain ⟨_,_,d,le⟩ := estimates p init hs hl eq hu
    have der := ((((hasDerivAt_id' u).const_mul (L+h)).const_add 96).mul (diff p L hu))
    refine ⟨_,der,?_⟩
    simp only [mul_one]
    nlinarith only [d, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg δ hu.1) le]
  have e0 : V s L x 0 = s * (L-h) := by simp [V,gapEnergy,init.1,init.2.2]
  rw [e0] at bound
  obtain ⟨root,small,_⟩ := estimates p init hs hl eq ht
  have pos : 0 ≤ 96+(L+h)*t := by linarith [mul_nonneg δ ht.1]
  exact ⟨sub_nonneg.mp root, by nlinarith only [bound,mul_le_mul_of_nonneg_left small pos]⟩

end Music.Chain
