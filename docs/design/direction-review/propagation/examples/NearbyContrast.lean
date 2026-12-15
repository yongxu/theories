import SheetContrast

/-! Allow a zero or signed mass. At a lit event its phase
derivative is nonzero. Thus every neighborhood contains points
at which the transverse and axial curvature coefficients differ. -/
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

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ} {M : Mass} {f : ℝ → ℝ}

namespace Matches
variable (d : S.Matches m q j Λ M f)
include d

theorem nearby (pos : 0 < j) (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∃ᶠ y in 𝓝 x, y ∈ S.zone ∧ M.value (S.α y) ≠ 0 := by
  have w : f (S.α x) ≠ 0 := by
    intro z
    apply lit
    rw [d.2.2.1 i,strength,z,zero_mul]
  by_contra a
  have u : ∀ᶠ y in 𝓝 x, M.value (S.α y) = 0 := by
    filter_upwards [not_frequently.mp a,S.open_zone.mem_nhds i] with y r t
    exact not_ne_iff.mp (fun b => r ⟨t,b⟩)
  let c (s : ℝ) := x + (s-S.α x) • S.l
  have h : Tendsto c (𝓝 (S.α x)) (𝓝 x) := by
    have r : Continuous c := by unfold c;fun_prop
    simpa [c] using r.continuousAt (x := S.α x) |>.tendsto
  have eq : M.value =ᶠ[𝓝 (S.α x)] fun _ => 0 := by
    filter_upwards [h.eventually u] with t r
    simpa [c,S.kl] using r
  exact (mul_ne_zero pos.ne' (pow_ne_zero 2 w))
    ((d.2.1 _).unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq eq))

theorem lit_fixed (pos : 0 < j) (h : S.Aligned m p A) (full : S.Full)
    (i : x ∈ S.zone) (lit : q x ≠ 0) :
    A.grad p x = 0 ∧ ∀ v, A.hess p x v = 0 := by
  have n := d.nearby pos i lit
  constructor
  · by_contra z
    obtain ⟨y,⟨t,r⟩,ne⟩ := (n.and_eventually
      ((A.regular p i).continuousAt.eventually_ne z)).exists
    exact ne (d.fixed h t full r).1
  intro v
  by_contra z
  obtain ⟨y,⟨t,r⟩,ne⟩ :=
    (n.and_eventually ((A.smooth_hess p i v).continuousAt.eventually_ne z)).exists
  exact ne ((d.fixed h t full r).2 v)

end Matches
end Sheet
end
end Radar.Optics
