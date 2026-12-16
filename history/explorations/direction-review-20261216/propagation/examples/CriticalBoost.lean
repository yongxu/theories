import WordCode
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-! An integer relation at M can always be chosen
to break at M² when M > 1. Otherwise its common real root set
would be closed under squaring and have no largest element. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Set Polynomial

def weight (M : ℝ) (w : List Bool) := aeval M (code w)

theorem finite_roots {p : ℤ[X]} (n : p ≠ 0) :
    Set.Finite {x : ℝ | aeval x p = 0} := by
  have k : Function.Injective (algebraMap ℤ ℝ) := Int.cast_injective
  have i : p.map (algebraMap ℤ ℝ) ≠ 0 := (Polynomial.map_ne_zero_iff k).mpr n
  apply (finite_setOf_isRoot i).subset
  intro x h
  rw [mem_setOf_eq,IsRoot,eval_map_algebraMap]
  exact h

theorem separates {M : ℝ} (i : 1 < M) (h : IsAlgebraic ℤ M) :
    ∃ p : ℤ[X], aeval M p = 0 ∧ aeval (M^2) p ≠ 0 := by
  by_contra! m
  obtain ⟨p,n,b⟩ := h
  let S := {x : ℝ | M ≤ x ∧ ∀ p : ℤ[X], aeval M p = 0 → aeval x p = 0}
  have t : S.Finite := (finite_roots n).subset fun _ k => k.2 _ b
  have s : M ∈ S := ⟨le_rfl,fun _ e => e⟩
  obtain ⟨x,j,u⟩ := t.exists_maximal ⟨M,s⟩
  have r := i.trans_le j.1
  have k : x < x^2 := by nlinarith
  have a : x^2 ∈ S := by
    refine ⟨j.1.trans k.le,fun q e => ?_⟩
    have f : aeval M (q.comp (X^2)) = 0 := by
      rw [aeval_comp,map_pow,aeval_X,m q e]
    have z := j.2 _ f
    rwa [aeval_comp,map_pow,aeval_X] at z
  exact k.not_ge (u a k.le)

def Crosses (M : ℝ) (w v : List Bool) :=
  depth w = depth v ∧ weight M w = weight M v ∧ weight (M^2) w ≠ weight (M^2) v

theorem critical {M : ℝ} (i : 1 < M) (h : IsAlgebraic ℤ M) :
    ∃ w v, Crosses M w v := by
  obtain ⟨p,a,b⟩ := separates i h
  obtain ⟨w,v,k,rfl⟩ := realize p
  rw [map_sub,sub_eq_zero] at a
  rw [map_sub,sub_ne_zero] at b
  exact ⟨w,v,k,a,b⟩

theorem generic {M : ℝ} (h : Transcendental ℤ M) {w v : List Bool}
    (i : depth w = depth v) (k : weight M w = weight M v) : w = v :=
  recover i ((transcendental_iff_injective.mp h) k)

def off (M : ℝ) (w v : List Bool) :=
  depth w = depth v → weight M w = weight M v → w = v

theorem exceptional (w v : List Bool) : Set.Finite {M : ℝ | ¬off M w v} := by
  by_cases h : code w = code v
  · apply Set.finite_empty.subset
    intro x m
    exact False.elim (m (fun i _ => recover i h))
  apply (finite_roots (sub_ne_zero.mpr h)).subset
  intro x m
  rw [mem_setOf_eq,map_sub,sub_eq_zero]
  by_contra! j
  exact m (fun _ k => False.elim (j k))

end
end Radar.Radiation.Signal.Menu
