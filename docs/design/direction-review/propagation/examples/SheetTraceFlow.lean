import SheetLevel
import SizeDerivative

/-! The trace part left invisible by all null tests has
an observable derivative. Keeping that part constant rules out
a change of radiation wherever the new rays still expand. -/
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

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

variable (n : S.active = 2) (h : S.Aligned m p A)
include n h

theorem scalar_change (i : x ∈ S.zone) :
    A.frame.ricci p x S.l S.k = A.rate x ^ 2 * Λ +
    6 * A.rate x * A.level p S.k S.l x - 3 * A.length p x := by
  obtain ⟨t,r⟩ := h x i
  rw [r.scalar_change i S.kk S.lk,d.scalar_part p n i,LocalFrame.Units.length]

theorem trace_flow (i : x ∈ S.zone) {t : ℝ} (z : A.Shape p x S.k t) :
    (S.frame m).D S.l (fun y => A.frame.ricci p y S.l S.k) x =
      6*t * (A.rate x*S.δ x - S.α (A.grad p x)) := by
  have u := S.point m ((A.smooth i).differentiableAt (by simp)) S.l
  have w := S.point m ((A.smooth_level p i S.k S.l).differentiableAt (by simp)) S.l
  have v := S.point m ((A.smooth_length p i).differentiableAt (by simp)) S.l
  have l := ((((u.pow 2).mul_const Λ).add ((u.const_mul 6).mul w)).sub (v.const_mul 3))
  have r := S.point m (f := fun y => A.frame.ricci p y S.l S.k)
    ((A.frame.smooth_ricci p i S.l S.k).differentiableAt (by simp)) S.l
  have e : Continuous (fun b : ℝ => x+b • (S.frame m).vec x S.l) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have j : ∀ᶠ b : ℝ in 𝓝 0, x+b • (S.frame m).vec x S.l ∈ S.zone :=
    e.continuousAt.eventually (S.open_zone.mem_nhds (by simpa using i))
  rw [r.unique (l.congr_of_eventuallyEq (j.mono fun y a => d.scalar_change n h a)),
    d.level_rate n h i z,z.norm_rate i S.kk S.lk,A.gradient p,g.tensor_symm (A.grad p x)]
  simp only [zero_smul,add_zero,α,β]
  ring

end Solution
end Sheet
end
end Radar.Optics
