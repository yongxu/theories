import BounceTest

/-! A second, linear time window reads the relative
initial speed. The clock is on only one of the two probes.
Even its initial rate will cancel from the comparison. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

open LocalFrame Radiation

variable {v : ℝ × V}

theorem relative_lower (t : g.tensor u u = 1) (l : 0 < u.1)
    (s : g.tensor v v = 1) (m : 0 < v.1) : 1 ≤ g.tensor u v := by
  by_contra! n
  have d (a b : W) (i : g.tensor a a = 1) (j : g.tensor b b = 1)
      (k : g.tensor a b < 1) (r : 0 < b.1) (o : b.1 ≤ a.1) : False := by
    have f : Future (a-b) := by
      apply (g.future_iff _).mpr
      refine ⟨sub_nonneg.mpr o,?_⟩
      change 0 ≤ g.tensor (a-b) (a-b)
      simp only [map_sub,LinearMap.sub_apply,i,j,g.tensor_symm b a]
      linarith
    have z := ((against j r).mp f).2
    rw [map_sub,j,g.tensor_symm b a] at z
    linarith
  rcases le_total v.1 u.1 with a|a
  · exact d u v t s n m a
  exact d v u s t (by rw [g.tensor_symm];exact n) l a

def Ratio (R : U → U → Prop) (C : ℝ → U) (valid : Set ℝ) (mirror : Set U) (a t : ℝ) :=
  t ∈ valid ∧ a*(a*t) ∈ valid ∧ ∃ y ∈ mirror, R (C t) y ∧ R y (C (a*(a*t)))

def Relative (test : ℝ → ℝ → Prop) (r : ℝ) :=
  1 ≤ r ∧ ∀ a : ℝ, 1 < a →
    (2*a*r < a^2+1 → ∀ᶠ t in 𝓝[>] (0:ℝ), test a t) ∧
    (a^2+1 < 2*a*r → ∀ᶠ t in 𝓝[>] (0:ℝ), ¬test a t)

theorem Relative.unique {T : ℝ → ℝ → Prop} {r z : ℝ}
    (b : Relative T r) (c : Relative T z) : r = z := by
  have le {r z : ℝ} (m : Relative T r) (n : Relative T z) : z ≤ r := by
    by_contra! h
    let s := (r+z)/2
    have d : 1 < s := by unfold s;linarith [m.1]
    let a := s + Real.sqrt (s^2-1)
    have j : 1 < a := by unfold a; linarith [Real.sqrt_nonneg (s^2-1)]
    have k : 0 < 2*a := by linarith
    have y : a^2+1 = 2*a*s := by
      unfold a
      nlinarith [Real.sq_sqrt (show 0 ≤ s^2-1 by nlinarith)]
    have v := (m.2 a j).1 (by rw [y];exact mul_lt_mul_of_pos_left (by unfold s;linarith) k)
    have w := (n.2 a j).2 (by rw [y];exact mul_lt_mul_of_pos_left (by unfold s;linarith) k)
    obtain ⟨_,p,q⟩ := (v.and w).exists
    exact q p
  exact le_antisymm (le c b) (le b c)

theorem ratio_sign (t : g.tensor u u = 1) (l : 0 < u.1)
    (s : g.tensor v v = 1) {a : ℝ} (j : 1 < a) :
    (2*a*g.tensor u v < a^2+1 → 0 < slack (a • u - v)) ∧
    (a^2+1 < 2*a*g.tensor u v → slack (a • u - v) < 0) := by
  have h : g.tensor (a • u - v) (a • u - v) = a^2+1-2*a*g.tensor u v := by
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      g.tensor_symm v u,t,s]
    ring
  constructor
  · intro m
    have z : 0 < g.tensor (a • u-v) (a • u-v) := by linarith
    have w : g.tensor u v ≤ a := by
      apply (mul_le_mul_iff_right₀ (show 0 < 2*a by linarith)).mp
      nlinarith
    have y : Future (a • u - v) := by
      apply (against t l).mpr
      simp only [map_sub,map_smul,smul_eq_mul,t,mul_one]
      exact ⟨by simpa only [map_sub,map_smul,smul_eq_mul,t,mul_one] using z.le,sub_nonneg.mpr w⟩
    exact sub_pos.mpr (lt_of_le_of_ne y (by
      intro q
      rw [Metric.tensor_apply,g.square,q] at z
      nlinarith))
  intro m
  exact sub_neg.mpr (lt_of_not_ge fun d =>
    (show g.tensor (a • u - v) (a • u - v) < 0 by linarith).not_ge ((g.future_iff _).mp d).2)

variable {σ : ℝ → ℝ} {k z : ℝ}
theorem first_leg (p : M.Probe x u e) {f : ℝ} (q : M.Probe x v f)
    (c : Jet σ 0 k z) (a : ℝ) :
    LimitRay M.frame x (fun r => r⁻¹)
      (q.path ∘ σ) (fun t => p.path (σ (a*t))) (k • (a • u - v)) := by
  have b : HasDerivAt (fun t => p.path (σ (a*t))) (a • k • M.frame.vec x u) 0 := by
    have d := (p.jet.clock c).slope
    have i : HasDerivAt (fun t : ℝ => a*t) a 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_mul a
    exact (show HasDerivAt (p.path ∘ σ) _ (a*0) by rw [mul_zero];exact d).scomp 0 i
  have n := (q.jet.clock c).slope
  refine ⟨?_,(q.jet.clock c).tend,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r h using inv_pos.mpr h
  · simpa only [mul_zero,c.starts,p.start] using
      b.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simpa only [zero_add,mul_zero,c.starts,Function.comp_apply,p.start,q.start,sub_self,sub_zero,
    Pi.sub_apply,map_smul,map_sub,smul_sub,smul_comm a k] using (b.sub n).tendsto_slope_zero_right

end Model
end
end Radar.Optics.Extra
