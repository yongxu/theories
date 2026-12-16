import Fading
import ChainLaunch
import Mathlib.Tactic.FieldSimp

/-! A finite-time handoff. After removal only the upper amplitude
survives. A weak middle mode can restore the lower, but the reverse
direction has a cost that no extra waiting can discharge. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Real
variable {x y : Track} {s r e T t : ℝ}

theorem Live.first (p : Live 1 T x) (i : From x 1 2)
    (ht : t ∈ Icc (0:ℝ) T) (wait : 168 ≤ t) :
    -upper 1 x t ∈ Icc (3/4:ℝ) 1 := by
  obtain ⟨top,bound⟩ := p.fades i (L := 3) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num) ht
  unfold gapEnergy at bound
  unfold upper
  constructor
  · have g : 0 ≤ 1 * (3 - x.h t) + x.c t^2 := by nlinarith [sq_nonneg (x.c t)]
    nlinarith only [bound, mul_le_mul_of_nonneg_right wait g,sq_nonneg (x.c t)]
  · linarith

theorem Live.restore (p : Live r T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) (wait : 2880 ≤ e^2 * t) :
    7*r/8 ≤ lower r x t ∧ |upper r x t| ≤ r/8 := by
  let L := √(r^2 + 2*e^2)
  have nn : 0 ≤ L := sqrt_nonneg _
  have eq : (-r)^2 + 2*e^2 = L^2 := by
    rw [neg_sq]
    exact (Real.sq_sqrt (by nlinarith [sq_nonneg r,sq_nonneg e])).symm
  have s0 : 0 < r := by linarith [hr.1]
  have el : 0 < e := he.1
  have eh : e ≤ 1/8 := he.2
  have small : L ≤ 5*r/4 := by nlinarith [hr.1]
  have large : r ≤ L := by nlinarith [sq_nonneg e]
  have l3 : L ≤ 3 := by linarith [hr.2]
  obtain ⟨top,bound⟩ := p.fades i ⟨by linarith [hr.1],hr.2⟩ ⟨nn,l3⟩ eq ht
  have factor : e^2 ≤ 2*(L-r) := by
    nlinarith only [eq, mul_nonneg (show 0 ≤ 4 - (L+r) by linarith [hr.2])
      (sub_nonneg.mpr large)]
  have step : 1536 ≤ 96 + (L + -r)*t := by
    nlinarith only [wait,mul_le_mul_of_nonneg_right factor ht.1]
  have g : 0 ≤ gapEnergy r L x t :=
    add_nonneg (mul_nonneg s0.le (sub_nonneg.mpr top)) (sq_nonneg _)
  have final := (mul_le_mul_of_nonneg_right step g).trans bound
  unfold gapEnergy at final
  have bot : 3*r/4 ≤ x.h t := by
    apply le_of_mul_le_mul_left _ s0
    nlinarith only [final, sq_nonneg (x.c t),mul_le_mul_of_nonneg_left large s0.le]
  unfold lower upper
  rw [abs_le]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- No upper tone at the start. Bound the cost of making one from
an arbitrary lower amplitude s and a new middle amplitude e. -/
theorem Live.rebuild (p : Live s T x) (i : From x s e) (hs : 0 < s)
    (ht : t ∈ Icc (0:ℝ) T) :
    upper s x t ≤ 0 ∧
    2 * |upper s x t| * (s + |upper s x t|) + (x.b t)^2 = e^2 := by
  have loss := Rates.loss p (fun _ => zero_le_one) ht
  have rad := Rates.radius p ht
  rw [i.2.2,i.1] at loss
  rw [i.1,i.2.1] at rad
  have high : s ≤ x.h t := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith [sq_nonneg (x.c t)]
  have neg : upper s x t ≤ 0 := by unfold upper; linarith
  refine ⟨neg,?_⟩
  rw [abs_of_nonpos neg]
  unfold upper
  nlinarith only [rad]

/-- Selective removal and phase convention. In stage two the surviving
upper mode is the reference, so we work with positive r = -upper. -/
theorem handoff (e : ℝ) (he : e ∈ Ioc (0:ℝ) (1/8)) :
    ∃ x y : Track,
      let r := -upper 1 x 168
      let T := 2880 / e^2
      (From x 1 2 ∧ Live 1 168 x) ∧ r ∈ Icc (3/4:ℝ) 1 ∧
      (From y (-r) e ∧ Live r T y) ∧
      7*r/8 ≤ lower r y T ∧ |upper r y T| ≤ r/8 := by
  obtain ⟨x,i,p⟩ := existsLive (s := 1) (h := 1) (b := 2) (T := 168)
    (by constructor <;> norm_num) (by norm_num) (by norm_num)
  let r := -upper 1 x 168
  have hr : r ∈ Icc (3/4:ℝ) 1 := p.first i ⟨by norm_num,le_rfl⟩ le_rfl
  have pos := he.1
  have ht : 0 ≤ 2880/e^2 := by positivity
  have bound : (-r)^2 + 2*e^2 ≤ 10 := by nlinarith [hr.1,hr.2,he.2]
  obtain ⟨y,j,g⟩ := existsLive (s := r) ⟨by linarith [hr.1],hr.2⟩ bound ht
  refine ⟨x,y,⟨i,p⟩,hr,⟨j,g⟩,g.restore j hr he ⟨ht,le_rfl⟩ ?_⟩
  rw [mul_div_cancel₀ _ (pow_pos pos 2).ne']

end Music.Chain
