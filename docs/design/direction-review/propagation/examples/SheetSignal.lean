import SheetDials

/-! A bright or dark reading is intrinsic to these fronts for any
unit future observer. First arrival at the moving outer receiver
uses every causal route, not a chosen ray in isolation. -/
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

open Maxwell.Cone

def roundChannel (m : Potential) (q : W → ℝ) (s : ℝ) :=
  Channel (S.frame m) g S.α (fun _ => S.k) (S.arm q)
    (S.pointAt s 1) (S.pointAt s (cruise s))

def fromInner (m : Potential) (s t : ℝ) :=
  LocalFrame.Joined S.zone ((S.frame m).causal g)
    (S.pointAt s 1) (S.pointAt t (cruise t))

theorem first (one : S.k.1 = 1) (a : S.FutureAxes) {s : ℝ} (i : s ∈ Icc (0:ℝ) 1) :
    S.fromInner m s s ∧ ∀ t, t < s → ¬ S.fromInner m s t := by
  refine ⟨S.travels m a _ zero_lt_one (by unfold cruise; linarith [i.1]),?_⟩
  intro t lt p
  have z := S.ordered m one p
  rw [S.at_phase,S.at_phase] at z
  exact lt.not_ge z

omit [FiniteDimensional ℝ V] in
theorem alpha_pos (one : S.k.1 = 1) (t : g.tensor v v = 1) (p : 0 < v.1) : 0 < S.α v := by
  have a := S.axes.beam.1
  rw [Metric.tensor_apply,one,one_mul] at a
  rw [Metric.tensor_apply,g.square] at t
  have k : ‖v.2‖ < v.1 := by nlinarith [norm_nonneg v.2]
  rw [α,Metric.tensor_apply,one,one_mul]
  exact sub_pos.mpr ((g.cauchy_unit (sub_eq_zero.mp a).symm _).trans_lt k)

theorem measures_light (one : S.k.1 = 1) {s r : ℝ} (i : 0 < r)
    (t : g.tensor v v = 1) (p : 0 < v.1) :
    0 < Optics.energy g (fun _ => S.k) (S.arm (S.strength flashes)) (S.pointAt s r) v ↔
      LitTime s := by
  change 0 < S.matter (S.strength flashes) (S.pointAt s r) v v ↔ _
  have pos : 0 < g.tensor S.k v := S.alpha_pos one t p
  rw [S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,
    mul_pos_iff_of_pos_right (mul_pos pos pos),sq_pos_iff,strength,S.at_phase,
    mul_ne_zero_iff,and_iff_left (S.positive (S.at_positive s i)).ne',flashes_on]

theorem radiation {j s r : ℝ} (n : S.active = 2) (pos : 0 < j)
    (i : 0 < r) (h : LitTime s) :
    0 < S.ric (engine j) (S.pointAt s r) S.l S.l := by
  have c := (S.coupled n pos).source (S.at_positive s i)
  have b := ((S.light_iff _ n _ _ _).mp c).1
  rw [S.contracted,beamRic,b,n,S.kl,S.ll,S.h_l,strength,S.at_phase]
  have q := (flashes_on s).mpr h
  simpa using mul_pos zero_lt_two (mul_pos pos (sq_pos_of_ne_zero
    (mul_ne_zero q (S.positive (S.at_positive s i)).ne')))

end Sheet
end
end Radar.Optics
