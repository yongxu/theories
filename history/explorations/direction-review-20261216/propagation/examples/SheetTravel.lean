import SheetRound
import Signals
import OneProbe

/-! The phase along every causal route is nondecreasing. A
positive radial segment is a single generator and no relay can
reach an event with an earlier phase. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {s r t z : ℝ} {y : ℝ × V}

omit [FiniteDimensional ℝ V] in
theorem forward (one : S.k.1 = 1) (u : W) (h : Future u) : 0 ≤ S.α u := by
  have a := S.axes.beam.1
  rw [Metric.tensor_apply,one,one_mul] at a
  rw [α,Metric.tensor_apply,one,one_mul]
  exact sub_nonneg.mpr ((g.cauchy_unit (sub_eq_zero.mp a).symm _).trans h)

theorem ordered (one : S.k.1 = 1)
    (p : LocalFrame.Joined S.zone ((S.frame m).causal g) x y) : S.α x ≤ S.α y := by
  let L := S.α.toContinuousLinearMap
  induction p with
  | join _ _ a b => exact a.trans b
  | segment c d inside regular go =>
    have r (u) (i : u ∈ Icc (0:ℝ) 1) : HasDerivAt (L ∘ c) (S.α (d u)) u :=
      L.hasFDerivAt.comp_hasDerivAt u (regular u i)
    have mon : MonotoneOn (L ∘ c) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t i =>
        (r t i).continuousAt.continuousWithinAt)
        (fun t i => (r t (interior_subset i)).differentiableAt.differentiableWithinAt)
      intro t i
      have e := interior_subset i
      rw [(r _ e).deriv]
      have j := S.forward one _ (((S.frame m).causal_iff g _ _).mp (go _ e))
      simpa [S.back m (inside _ e),S.kk,S.kP] using j
    exact mon (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

def leg (s r z t : ℝ) := S.pointAt s (r+t*(z-r))

omit [FiniteDimensional ℝ V] in
theorem launch (s r z : ℝ) : S.leg s r z 0 = S.pointAt s r := by simp [leg]

omit [FiniteDimensional ℝ V] in
theorem arrival (s r z : ℝ) : S.leg s r z 1 = S.pointAt s z := by simp [leg]

omit [FiniteDimensional ℝ V] in
theorem crosses (s : ℝ) (i : 0 < r) (a : r ≤ z) (h : t ∈ Icc (0:ℝ) 1) :
    S.leg s r z t ∈ S.zone :=
  S.at_positive s (add_pos_of_pos_of_nonneg i (mul_nonneg h.1 (sub_nonneg.mpr a)))

omit [FiniteDimensional ℝ V] in
theorem leg_deriv (s r z t : ℝ) :
    HasDerivAt (S.leg s r z) ((z-r) • S.k) t := by
  simpa only [one_mul] using
    (((((hasDerivAt_id' t).mul_const (z-r)).const_add r).smul_const S.k).const_add (s • S.l))

theorem travels (h : S.FutureAxes) (s : ℝ) (i : 0 < r) (a : r ≤ z) :
    LocalFrame.Joined S.zone ((S.frame m).causal g) (S.pointAt s r) (S.pointAt s z) := by
  rw [← S.launch s r z,← S.arrival s r z]
  refine .segment _ (fun _ => (z-r) • S.k) (fun _ j => S.crosses s i a j)
    (fun _ _ => S.leg_deriv _ _ _ _) ?_
  intro t j
  rw [LocalFrame.causal_iff,map_smul,S.back m (S.crosses s i a j) S.k]
  simp only [S.kk,S.pk,mul_zero,zero_smul,smul_zero,add_zero]
  exact Future.stretch (sub_nonneg.mpr a) ((g.future_iff _).mpr ⟨h.1.le,S.axes.beam.1.ge⟩)

variable {m S} {q : (ℝ × V) → ℝ} {j Λ : ℝ}

theorem Solution.channel (p : S.Solution m q j Λ) (s : ℝ) (i : 0 < r) (a : r ≤ z) :
    Channel (S.frame m) g S.α (fun _ => S.k) (S.arm q) (S.pointAt s r) (S.pointAt s z) ↔
      S.Full := by
  constructor
  · rintro ⟨γ,h,_,_,u,_⟩
    exact (p.isotropic (S.at_positive s i)).mp (h ▸ u 0 (left_mem_Icc.mpr zero_le_one))
  intro b
  refine ⟨S.leg s r z,S.launch _ _ _,S.arrival _ _ _,
    fun t _ => (S.leg_deriv s r z t).continuousAt.continuousWithinAt,
    fun t h => (p.isotropic (S.crosses s i a h)).mpr b,fun t h => ⟨z-r,?_⟩⟩
  simpa only [S.vec m (S.crosses s i a (Ioo_subset_Icc_self h)) S.k,
    S.pk,S.kk,mul_zero,zero_smul,smul_zero,sub_zero,add_zero] using S.leg_deriv s r z t

end Sheet
end
end Radar.Optics
