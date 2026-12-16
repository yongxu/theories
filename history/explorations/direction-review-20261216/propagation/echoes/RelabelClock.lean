import Mathlib.Tactic.LinearCombination
import FirstReturn
import ConnectionChange
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Changing coordinates, clock origins and a common unit. Earliest
reception will need reflection of causal reachability, not just
a smooth local embedding. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {l m n : V} (q : g.Basis3 l m n)
  {F H : LocalFrame (ℝ × V) (ℝ × V)} {O : Overlap F H} {c : ℝ}

theorem carries_path (d : O.SameCones g) {x y : W}
    (path : LocalFrame.Joined F.region (F.causal g) x y) :
    LocalFrame.Joined H.region (H.causal g) (O.atPoint x) (O.atPoint y) := by
  induction path with
  | join _ _ a b => exact a.join b
  | segment u v a b i =>
    exact .segment (O.atPoint ∘ u) (fun s => fderiv ℝ O.atPoint (u s) (v s))
      (fun s h => O.inside _ (a s h))
      (fun s h => ((O.smooth _ (a s h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        s (b s h)) (fun s h => (d _ (a s h) _).mp (i s h))

structure Relabel (O : Overlap F H) (g : Metric V) (c : ℝ) : Prop where
  future : O.SameCones g
  positive : 0 < c
  scale : ∀ x ∈ F.region, O.factor g x = c^2
  reflects : ∀ x ∈ F.region, ∀ y ∈ F.region,
    LocalFrame.Joined H.region (H.causal g) (O.atPoint x) (O.atPoint y) →
    LocalFrame.Joined F.region (F.causal g) x y

theorem relabel (d : O.SameCones g) (f : 0 < c)
    (s : ∀ x ∈ F.region, O.factor g x = c^2)
    {P : Overlap H F} (b : P.SameCones g)
    (inv : ∀ x ∈ F.region, P.atPoint (O.atPoint x) = x) : Relabel O g c := by
  refine ⟨d,f,s,?_⟩
  intro x i y j path
  simpa only [inv x i,inv y j] using carries_path b path

def old (c z u : ℝ) := c⁻¹ * (u-z)

theorem undo {c : ℝ} (d : 0 < c) (z u : ℝ) : old c z (c*u+z) = u := by
  simp [old,inv_mul_cancel_left₀ d.ne']

theorem old_deriv (c z u : ℝ) : HasDerivAt (old c z) c⁻¹ u := by
  simpa [old] using (((hasDerivAt_id' u).sub_const z).const_mul c⁻¹)

theorem old_increasing {c : ℝ} (d : 0 < c) (z : ℝ) : StrictMono (old c z) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h z) (inv_pos.mpr d)

namespace Relabel

variable (d : Relabel O g c) (C : Clock F p) (z : ℝ)

def moved : Clock H q where
  duration := (old c z) ⁻¹' C.duration
  interval := by
    intro x i y j a b ha hb h
    change old c z (a*x+b*y) ∈ C.duration
    rw [show old c z (a*x+b*y) = a*old c z x+b*old c z y by
      unfold old
      linear_combination c⁻¹*z*h]
    exact C.interval i j ha hb h
  pos s := O.atPoint (C.pos (old c z s))
  vel s := c⁻¹ • O.matrix (C.pos (old c z s)) (C.vel (old c z s))
  inside _ h := O.inside _ (C.inside _ h)
  future s h := by
    have k := (d.future.test (C.inside _ h) _).mp (C.future _ h)
    rw [Future,Prod.smul_snd,Prod.smul_fst,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr d.positive),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left k (inv_pos.mpr d.positive).le
  normalized s h := by
    have m := d.positive
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,d.future.scale
      (C.inside _ h),d.scale _ (C.inside _ h),C.normalized _ h]
    field_simp
  time s h := by
    rw [map_smul,O.link]
    exact (((O.smooth _ (C.inside _ h)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      _ (C.time _ h)).scomp s (old_deriv _ _ _)

end Relabel
end
end Radar.Gradiometer
