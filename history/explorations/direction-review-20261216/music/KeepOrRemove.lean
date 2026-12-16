import ClockReplay

/-! Compare the middle mode against itself. Both runs preserve
the very same upper tone and receive exactly the same new input.
One run additionally preserves the old lower tone. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Real
variable {x y z : Track} {r s h e T t : ℝ}

/-- A change of reference signs, with no change to the middle amplitude. -/
def flip (x : Track) : Track := ⟨fun u => -x.h u,x.b,fun u => -x.c u⟩

theorem Live.flip (p : Live s T x) : Live (-s) T (Chain.flip x) := by
  intro u hu
  obtain ⟨dh,db,dc⟩ := p u hu
  dsimp [Chain.flip]
  refine ⟨?_,?_,?_⟩
  · convert dh.neg using 1
    ring
  · convert db using 1
    ring
  · convert dc.neg using 1
    ring

/-- If the lower mode starts at least as strong as the upper one,
the middle mode never exceeds its initial magnitude. -/
theorem Live.noGrowth (p : Live s T x) (i : From x h e)
    (hs : 0 < s) (hh : 0 ≤ h) (ht : t ∈ Icc (0:ℝ) T) : (x.b t)^2 ≤ e^2 := by
  have loss := Rates.loss p (fun _ => zero_le_one) ht
  have rad := Rates.radius p ht
  rw [i.1,i.2.2] at loss
  rw [i.1,i.2.1] at rad
  have low : h ≤ x.h t := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith [sq_nonneg (x.c t)]
  nlinarith

theorem Live.cancel (p : Live 0 T x) (i : From x h e)
    (ht : t ∈ Icc (0:ℝ) T) : x.c t = 0 ∧ x.b t = e := by
  have zero (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : x.c u = 0 := by
    have loss := Rates.loss p (fun _ => zero_le_one) hu
    rw [i.2.2] at loss
    nlinarith
  refine ⟨zero t ht, (constant (f := x.b) ?_ ht).trans i.2.1⟩
  intro u hu
  simpa [zero u hu] using (p u hu).2.1

/-- Crossing h=0 attains the largest possible squared middle amplitude. -/
theorem Live.peak (p : Live r T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/8))
    (hT : 0 ≤ T) (wait : 2880 ≤ e^2*T) :
    (∃ t ∈ Icc (0:ℝ) T, (x.b t)^2 = e^2 + r^2/2) ∧
    (∀ u ∈ Icc (0:ℝ) T, (x.b u)^2 ≤ e^2 + r^2/2) := by
  have endpt := (p.restore i hr he ⟨hT,le_rfl⟩ wait).1
  unfold lower at endpt
  have cont : ContinuousOn x.h (Icc 0 T) := fun u hu =>
    (p u hu).1.continuousAt.continuousWithinAt
  have mid : (0:ℝ) ∈ Icc (x.h 0) (x.h T) := by
    rw [i.1]
    constructor <;> linarith [hr.1]
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc hT cont mid
  constructor
  · have rad := Rates.radius p ht
    rw [i.1,i.2.1,zero] at rad
    exact ⟨t,ht,by nlinarith⟩
  · intro u hu
    have rad := Rates.radius p hu
    rw [i.1,i.2.1] at rad
    nlinarith [sq_nonneg (x.h u)]

/-- In the original signed coordinates, the only different preparation
is whether the original lower amplitude is removed. -/
theorem sameSeed (e : ℝ) (he : e ∈ Ioc (0:ℝ) (1/8)) :
    ∃ x y z : Track,
      let r := -upper 1 x 168
      let T := 2880/e^2
      (From x 1 2 ∧ Live 1 168 x) ∧ r ∈ Icc (3/4:ℝ) 1 ∧
      (From y (1+2*r) e ∧ Live 1 T y) ∧
      (From z r e ∧ Live (-r) T z) ∧
      lower 1 y 0 = lower 1 x 168 ∧ lower (-r) z 0 = 0 ∧
      upper 1 y 0 = -r ∧ upper (-r) z 0 = -r ∧
      (∀ t ∈ Icc (0:ℝ) T, (y.b t)^2 ≤ e^2) ∧
      (∃ t ∈ Icc (0:ℝ) T, (z.b t)^2 = e^2 + r^2/2 ∧ 1/2 < |z.b t|) := by
  obtain ⟨x,w,hx,hr,hw,_⟩ := handoff e he
  let r := -upper 1 x 168
  let T := 2880/e^2
  change r ∈ Icc (3/4:ℝ) 1 at hr
  change From w (-r) e ∧ Live r T w at hw
  have pos := he.1
  have hT : 0 ≤ T := by unfold T; positivity
  have wait : 2880 ≤ e^2*T := by unfold T; rw [mul_div_cancel₀ _ (pow_pos pos 2).ne']
  have bnd : (1+2*r)^2 + 2*e^2 ≤ 10 := by nlinarith [hr.1,hr.2,he.2]
  obtain ⟨y,j,g⟩ := existsLive (s := 1) ⟨by norm_num,le_rfl⟩ bnd hT
  obtain ⟨t,ht,peak⟩ := (hw.2.peak hw.1 hr he hT wait).1
  have k : From (flip w) r e := by
    simp [From,flip,hw.1.1,hw.1.2.1,hw.1.2.2]
  refine ⟨x,y,flip w,hx,hr,⟨j,g⟩,⟨k,hw.2.flip⟩,?_,?_,?_,?_,
    fun u hu => g.noGrowth j zero_lt_one (by linarith [hr.1]) hu, t,ht,peak,?_⟩
  · unfold lower
    rw [j.1]
    unfold r upper
    ring
  · unfold lower
    rw [k.1]
    ring
  · unfold upper
    rw [j.1]
    unfold r upper
    ring
  · unfold upper
    rw [k.1]
    unfold r upper
    ring
  · change 1/2 < |w.b t|
    by_contra! bad
    obtain ⟨l,u⟩ := abs_le.mp bad
    nlinarith [hr.1,sq_nonneg e]

end Music.Chain
