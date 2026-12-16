import SheetShape
import RatePair

/-! Expansion transfers stationarity along the light ray to
stationarity in every active transverse direction. -/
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

namespace Aligned
variable (d : S.Aligned m p A)
include d

theorem transverse (i : x ∈ S.zone) (h : ∀ᶠ y in 𝓝 x, S.α (A.grad p y) = 0) :
    A.level p S.k S.l x = 0 ∧ ∀ v, g.tensor (S.P v) (A.grad p x) = 0 := by
  obtain ⟨t,r⟩ := d x i
  have z : g.tensor S.k (A.grad p x) = 0 := h.self_of_nhds
  have a (v : W) := A.orthogonal p i v S.k h
  have b (v : W) : S.δ x * g.tensor (S.P v) (A.grad p x) +
      A.level p S.k S.l x * S.α v = 0 := by
    have u := a v
    rw [S.match_omega m p i,S.Ωk,S.L_apply,r.side S.kk S.lk S.kk] at u
    simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      z,mul_zero,zero_add] using u
  have c : A.level p S.k S.l x = 0 := by
    simpa [S.pl,S.kl] using b S.l
  refine ⟨c,fun v => ?_⟩
  apply (mul_eq_zero.mp ?_).resolve_left (S.positive i).ne'
  simpa [c] using b v

theorem longitudinal (i : x ∈ S.zone)
    (h : ∀ᶠ y in 𝓝 x, S.α (A.grad p y) = 0)
    (j : ∀ᶠ y in 𝓝 x, S.pol (A.grad p y) = 0) : S.β (A.grad p x) = 0 := by
  obtain ⟨t,r⟩ := d x i
  have z : g.tensor S.k (A.grad p x) = 0 := h.self_of_nhds
  have eq := A.orthogonal p i S.a S.a j
  rw [S.match_omega m p i,S.Ωa,S.aa,r.side S.kk S.lk S.ak,(d.transverse i h).1,Z] at eq
  apply (mul_eq_zero.mp ?_).resolve_left (S.positive i).ne'
  simpa [z,β] using eq

end Aligned
end Sheet
end
end Radar.Optics
