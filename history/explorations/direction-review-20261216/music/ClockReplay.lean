import ReturnCost

/-! Waiting, and the difference between a live response and replay
of the slow mode of an actually attainable trajectory. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Real
variable {x y : Track} {r e T t : ℝ}

private def amount (r : ℝ) (x : Track) (t : ℝ) :=
  x.b t^2 + x.c t^2 + (x.h t + r)

/-- A trigger cannot be made arbitrarily small at a fixed deadline. -/
theorem Live.deadline (p : Live r T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/8)) (ht : t ∈ Icc (0:ℝ) T) :
    0 ≤ lower r x t ∧ 2 * lower r x t ≤ e^2 * exp (5*t) := by
  have base (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : -r ≤ x.h u ∧ x.h u ≤ 3 := by
    have loss := Rates.loss p (fun _ => zero_le_one) hu
    have rad := Rates.radius p hu
    rw [i.1,i.2.2] at loss
    rw [i.1,i.2.1] at rad
    constructor
    · apply le_of_mul_le_mul_left _ (by linarith [hr.1] : 0 < r)
      nlinarith [sq_nonneg (x.c u)]
    · nlinarith [sq_nonneg (x.b u),hr.1,hr.2,he.1,he.2]
  have decay : amount r x t * exp (-5*t) ≤ amount r x 0 * exp (-5*0) := by
    refine falls (f := fun u => amount r x u * exp (-5*u)) ?_ ht
    intro u hu
    obtain ⟨dh,db,dc⟩ := p u hu
    let a := 2*(r - x.h u + 1)*x.b u*x.c u - 2*x.c u^2
    have da : HasDerivAt (amount r x) a u := by
      unfold amount a
      convert ((db.pow 2).add (dc.pow 2)).add (dh.add_const r) using 1
      ring
    have bound : a ≤ 5 * amount r x u := by
      obtain ⟨l,h⟩ := base u hu
      have lq : 0 ≤ 5 + (r - x.h u + 1) := by linarith [hr.1]
      have uq : 0 ≤ 5 - (r - x.h u + 1) := by linarith [hr.2]
      unfold amount a
      nlinarith only [l,sq_nonneg (x.c u),
        mul_nonneg lq (sq_nonneg (x.b u-x.c u)),mul_nonneg uq (sq_nonneg (x.b u+x.c u))]
    refine ⟨(a-5*amount r x u)*exp (-5*u),?_,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bound) (exp_pos _).le⟩
    convert da.mul (((hasDerivAt_id' u).const_mul (-5)).exp) using 1
    ring
  have e0 : amount r x 0 * exp (-5*0) = e^2 := by
    simp [amount,i.1,i.2.1,i.2.2]
  rw [e0,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at decay
  unfold amount at decay
  unfold lower
  exact ⟨by linarith [(base t ht).1], by nlinarith [sq_nonneg (x.b t),sq_nonneg (x.c t)]⟩

/-- The imposed signal is the *same* slow trajectory. There is no
equation for its production in the driven copy. -/
def Replay (T : ℝ) (x y : Track) : Prop :=
  y.c = x.c ∧ ∀ u ∈ Icc (0:ℝ) T,
    HasDerivAt y.h (2 * y.b u * x.c u) u ∧ HasDerivAt y.b (-y.h u * x.c u) u

theorem Live.playsItself (p : Live r T x) : Replay T x x :=
  ⟨rfl,fun u hu => by
    obtain ⟨a,b,_⟩ := p u hu
    exact ⟨by simpa using a,by simpa using b⟩⟩

theorem Live.replayExists (p : Live r T x) (i : From x (-r) e) (hr : 0 < r) :
    ∃ y, Replay T x y ∧ From y (-r) 0 := by
  let D := r^2 + 2*e^2
  have pos : 0 < D := by unfold D; positivity
  let α := r^2 / D
  let β := -r*e / D
  let y : Track := ⟨fun u => α*x.h u + 2*β*x.b u,fun u => α*x.b u - β*x.h u,x.c⟩
  refine ⟨y,⟨rfl,?_⟩,?_,?_,i.2.2⟩
  · intro u hu
    obtain ⟨a,b,_⟩ := p u hu
    dsimp only [y]
    constructor
    · convert (a.const_mul α).add (b.const_mul (2*β)) using 1
      ring
    · convert (b.const_mul α).sub (a.const_mul β) using 1
      ring
  · dsimp only [y,α,β]
    rw [i.1,i.2.1]
    field_simp
    unfold D
    ring
  · dsimp only [y,α,β]
    rw [i.1,i.2.1]
    field_simp
    ring

theorem Live.distance (p : Live r T x) (q : Replay T x y) (ht : t ∈ Icc (0:ℝ) T) :
    (x.h t - y.h t)^2 + 2*(x.b t-y.b t)^2 =
    (x.h 0 - y.h 0)^2 + 2*(x.b 0-y.b 0)^2 := by
  refine constant (f := fun u => (x.h u - y.h u)^2 + 2*(x.b u-y.b u)^2) ?_ ht
  intro u hu
  obtain ⟨a,b,_⟩ := p u hu
  obtain ⟨d,f⟩ := q.2 u hu
  convert ((a.sub d).pow 2).add (((b.sub f).pow 2).const_mul 2) using 1
  simp only [Pi.sub_apply]
  ring

/-- A nonzero replay from the triggered run still plays the lower mode
without the trigger. With a live slow mode it stays at zero. -/
theorem Live.test (p : Live r T x) (i : From x (-r) e)
    (hr : r ∈ Icc (3/4:ℝ) 1) (he : e ∈ Ioc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) (wait : 2880 ≤ e^2*t) :
    (∃ y, Replay T x y ∧ From y (-r) 0 ∧ 1/2 < lower r y t) ∧
    (∀ z, Live r T z → From z (-r) 0 → lower r z t = 0) := by
  obtain ⟨y,q,j⟩ := p.replayExists i (by linarith [hr.1])
  have d := p.distance q ht
  rw [i.1,j.1,i.2.1,j.2.1] at d
  have live := (p.restore i hr he ht wait).1
  have close : x.h t - y.h t ≤ 1/4 := by
    nlinarith [sq_nonneg (x.b t-y.b t),he.1,he.2]
  refine ⟨⟨y,q,j,?_⟩,?_⟩
  · unfold lower at *
    linarith [hr.1]
  · intro z g k
    have off := g.deadline k hr ⟨le_rfl, by norm_num⟩ ht
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at off
    linarith [off.1,off.2]

end Music.Chain
