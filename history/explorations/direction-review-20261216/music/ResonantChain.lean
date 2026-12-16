import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed, resonant amplitudes. Two adjacent triads share two modes.
No coefficient is triggered by observing an event. Time is slow time. -/
set_option autoImplicit false
noncomputable section
namespace Music.Chain
open Set Real

structure Track where
  h : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ

-- h = lower - upper, s = lower + upper, b = middle, c = slow.
def lower (s : ℝ) (x : Track) (t : ℝ) := (s + x.h t)/2
def upper (s : ℝ) (x : Track) (t : ℝ) := (s - x.h t)/2

def From (x : Track) (h b : ℝ) := x.h 0 = h ∧ x.b 0 = b ∧ x.c 0 = 0

-- q is only used to prove existence via a smooth cutoff. In a live
-- run it is identically one.
def Rates (s T : ℝ) (x : Track) (q : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T,
    HasDerivAt x.h (q t * (2 * x.b t * x.c t)) t ∧
    HasDerivAt x.b (q t * (-x.h t * x.c t)) t ∧
    HasDerivAt x.c (q t * (s * x.b t - x.c t)) t

def Live (s T : ℝ) (x : Track) := Rates s T x (fun _ => 1)

variable {s T t h b L : ℝ} {x : Track} {q : ℝ → ℝ}

theorem falls {f : ℝ → ℝ}
    (p : ∀ u ∈ Icc (0:ℝ) T, ∃ v, HasDerivAt f v u ∧ v ≤ 0)
    (ht : t ∈ Icc (0:ℝ) T) : f t ≤ f 0 := by
  have hf (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) := (p u hu).choose_spec.1
  refine antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) T)
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => ?_) ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1
  obtain ⟨v,d,le⟩ := p u (interior_subset hu)
  rwa [d.deriv]

theorem constant {f : ℝ → ℝ}
    (p : ∀ u ∈ Icc (0:ℝ) T, HasDerivAt f 0 u)
    (ht : t ∈ Icc (0:ℝ) T) : f t = f 0 := by
  refine le_antisymm (falls (fun u hu => ⟨_,p u hu,le_rfl⟩) ht) ?_
  have r := falls (f := fun u => - f u)
    (fun u hu => ⟨_, (p u hu).neg, by simp⟩) ht
  exact neg_le_neg_iff.mp r

theorem Rates.radius (p : Rates s T x q) (ht : t ∈ Icc (0:ℝ) T) :
    x.h t ^ 2 + 2 * x.b t ^ 2 = x.h 0 ^ 2 + 2 * x.b 0 ^ 2 := by
  refine constant (f := fun u => x.h u ^ 2 + 2 * x.b u ^ 2) ?_ ht
  intro u hu
  obtain ⟨dh,db,_⟩ := p u hu
  convert (dh.pow 2).add ((db.pow 2).const_mul 2) using 1
  ring

theorem Rates.loss (p : Rates s T x q) (hq : ∀ u, 0 ≤ q u)
    (ht : t ∈ Icc (0:ℝ) T) :
    x.c t ^ 2 - s * x.h t ≤ x.c 0 ^ 2 - s * x.h 0 := by
  refine falls (f := fun u => x.c u ^ 2 - s * x.h u) ?_ ht
  intro u hu
  obtain ⟨dh,_,dc⟩ := p u hu
  refine ⟨-2 * q u * (x.c u)^2, ?_, by nlinarith [mul_nonneg (hq u) (sq_nonneg (x.c u))]⟩
  convert (dc.pow 2).sub (dh.const_mul s) using 1
  ring

theorem Live.four (p : Live s T x) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivAt (lower s x) (x.b t * x.c t) t ∧
    HasDerivAt x.b ((upper s x t - lower s x t) * x.c t) t ∧
    HasDerivAt x.c ((lower s x t + upper s x t) * x.b t - x.c t) t ∧
    HasDerivAt (upper s x) (-x.b t * x.c t) t := by
  obtain ⟨dh,db,dc⟩ := p t ht
  unfold lower upper
  refine ⟨?_,?_,?_,?_⟩
  · convert ((dh.const_add s).div_const 2) using 1
    ring
  · convert db using 1
    ring
  · convert dc using 1
    ring
  · convert ((dh.const_sub s).div_const 2) using 1
    ring

/-- The individual high modes exchange energy. Only the slow mode loses it. -/
def energy (s : ℝ) (x : Track) (t : ℝ) : ℝ :=
  336*(lower s x t)^2 + 342*(x.b t)^2 + 348*(upper s x t)^2 + 6*(x.c t)^2

theorem Live.balance (p : Live s T x) (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivAt (energy s x) (-12 * (x.c t)^2) t := by
  obtain ⟨da,db,dc,dd⟩ := p.four ht
  convert ((((da.pow 2).const_mul 336).add ((db.pow 2).const_mul 342)).add
    ((dd.pow 2).const_mul 348)).add ((dc.pow 2).const_mul 6) using 1
  ring

end Music.Chain
