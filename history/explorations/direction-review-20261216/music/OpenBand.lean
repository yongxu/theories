import ResonantChain

/-! Adjacent triads on 324, 330, 336, 342, 348 Hz. The sixth amplitude
is the 6 Hz mode. q records its integral and never enters the field. -/
set_option autoImplicit false
noncomputable section
namespace Music.Band
open Set Real Music.Chain

structure Run where
  z : ℝ → ℝ
  y : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  d : ℝ → ℝ
  c : ℝ → ℝ
  q : ℝ → ℝ

def Start (x : Run) (e : ℝ) : Prop :=
  x.z 0 = 0 ∧ x.y 0 = 0 ∧ x.a 0 = 1 ∧ x.b 0 = e ∧
  x.d 0 = 0 ∧ x.c 0 = 0 ∧ x.q 0 = 0

def drive (x : Run) (t : ℝ) : ℝ :=
  x.z t*x.y t + x.y t*x.a t + x.a t*x.b t + x.b t*x.d t

-- The common multiplier is only for the existence proof.
def Rates (x : Run) (T : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T,
    HasDerivAt x.z (w t * (x.y t*x.c t)) t ∧
    HasDerivAt x.y (w t * ((x.a t-x.z t)*x.c t)) t ∧
    HasDerivAt x.a (w t * ((x.b t-x.y t)*x.c t)) t ∧
    HasDerivAt x.b (w t * ((x.d t-x.a t)*x.c t)) t ∧
    HasDerivAt x.d (w t * (-x.b t*x.c t)) t ∧
    HasDerivAt x.c (w t * (drive x t-x.c t)) t ∧
    HasDerivAt x.q (w t * x.c t) t

def Live (x : Run) (T : ℝ) := Rates x T (fun _ => 1)

variable {x : Run} {T e t : ℝ} {w : ℝ → ℝ}

theorem Rates.norm (p : Rates x T w) (i : Start x e) (ht : t ∈ Icc (0:ℝ) T) :
    x.z t^2+x.y t^2+x.a t^2+x.b t^2+x.d t^2 = 1+e^2 := by
  have v := constant (f := fun u => x.z u^2+x.y u^2+x.a u^2+x.b u^2+x.d u^2)
    (T := T) (fun u hu => by
      obtain ⟨z,y,a,b,d,_⟩ := p u hu
      convert ((((z.pow 2).add (y.pow 2)).add (a.pow 2)).add (b.pow 2)).add (d.pow 2) using 1
      ring) ht
  obtain ⟨z,y,a,b,d,_⟩ := i
  simpa [z,y,a,b,d] using v

theorem Rates.radius (p : Rates x T w) (i : Start x e) (ht : t ∈ Icc (0:ℝ) T) :
    (x.d t-x.z t)^2 + (x.b t+x.y t)^2 = e^2 := by
  have v := constant (f := fun u => (x.d u-x.z u)^2 + (x.b u+x.y u)^2)
    (T := T) (fun u hu => by
      obtain ⟨z,y,_,b,d,_⟩ := p u hu
      convert ((d.sub z).pow 2).add ((b.add y).pow 2) using 1
      simp only [Pi.sub_apply, Pi.add_apply]
      ring) ht
  obtain ⟨z,y,_,b,d,_⟩ := i
  simpa [z,y,b,d] using v

def cost (x : Run) (t : ℝ) : ℝ :=
  x.y t^2+2*x.a t^2+3*x.b t^2+4*x.d t^2+x.c t^2

theorem Rates.budget (p : Rates x T w) (i : Start x e) (hw : ∀ u, 0 ≤ w u)
    (ht : t ∈ Icc (0:ℝ) T) : cost x t ≤ 2+3*e^2 := by
  have v := falls (f := cost x) (T := T) (fun u hu => by
    obtain ⟨_,y,a,b,d,c,_⟩ := p u hu
    refine ⟨-2*w u*x.c u^2, ?_, by nlinarith [mul_nonneg (hw u) (sq_nonneg (x.c u))]⟩
    unfold cost
    convert ((((y.pow 2).add ((a.pow 2).const_mul 2)).add ((b.pow 2).const_mul 3)).add
      ((d.pow 2).const_mul 4)).add (c.pow 2) using 1
    unfold drive
    ring) ht
  obtain ⟨_,y,a,b,d,c,_⟩ := i
  simpa [cost,y,a,b,d,c] using v

theorem Live.slope (p : Live x T) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivAt (drive x) ((x.d t^2-x.z t^2)*x.c t) t := by
  obtain ⟨z,y,a,b,d,_⟩ := p t ht
  unfold drive
  convert (((z.mul y).add (y.mul a)).add (a.mul b)).add (b.mul d) using 1
  ring

theorem Live.bounds (p : Live x T) (i : Start x e) (he : e ∈ Icc (0:ℝ) (1/8))
    (ht : t ∈ Icc (0:ℝ) T) :
    x.z t^2-x.d t^2 ≤ 3*e/2 ∧ x.a t-x.d t ≤ 3/2 ∧ x.b t+x.y t ≤ e ∧
    drive x t ≤ 2*e ∧ -(2*e) ≤ drive x t ∧ x.d t-x.a t ≤ 3/2 := by
  have n := Rates.norm p i ht
  have r := Rates.radius p i ht
  have small : e^2 ≤ 1/64 := by nlinarith [he.1, he.2]
  have z := sq_nonneg (x.z t)
  have a := sq_nonneg (x.a t)
  have y := sq_nonneg (x.y t)
  have b := sq_nonneg (x.b t)
  have d := sq_nonneg (x.d t)
  have lim : (x.z t+x.d t)^2 ≤ (3/2:ℝ)^2 := by
    nlinarith only [n,small,a,b,y,sq_nonneg (x.z t-x.d t)]
  have first : (x.z t^2-x.d t^2)^2 ≤ (3*e/2)^2 := by
    have sub : (x.d t-x.z t)^2 ≤ e^2 := by linarith [sq_nonneg (x.b t+x.y t)]
    nlinarith only [mul_le_mul sub lim (sq_nonneg _) (sq_nonneg _)]
  have last : (drive x t)^2 ≤ (2*e)^2 := by
    have v : (x.a t+x.z t)^2 + x.b t^2 ≤ 4 := by
      nlinarith only [n,small,y,b,d,sq_nonneg (x.a t-x.z t)]
    have m := mul_le_mul_of_nonneg_right v (sq_nonneg e)
    rw [← r] at m
    unfold drive
    nlinarith only [m,r,sq_nonneg ((x.a t+x.z t)*(x.d t-x.z t)-x.b t*(x.b t+x.y t))]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [he.1,first]
  · nlinarith only [n,small,z,y,b,sq_nonneg (x.a t+x.d t)]
  · nlinarith only [he.1,r,sq_nonneg (x.d t-x.z t)]
  · nlinarith only [he.1,last]
  · nlinarith only [he.1,last]
  · nlinarith only [n,small,z,y,b,sq_nonneg (x.a t+x.d t)]

end Music.Band
