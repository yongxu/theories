import SheetRank
import SheetEinstein

/-! Separate the equations read along the pulse, in the active
plane and in the remaining directions. The cosmological term is
kept throughout. -/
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

def LightLaw (x : W) (q j Λ : ℝ) :=
  S.FieldLaw m x (q^2 • flux g S.k) (2*j) Λ

theorem components (n : S.active = 2) (q j Λ : ℝ) :
    S.LightLaw m x q j Λ ↔ ∀ v w,
    2*S.J m x*S.α v*S.α w + S.baseRic m x*(S.α v*S.β w + S.β v*S.α w) +
      S.sideRic m x*S.H v w - (2*S.baseRic m x + 2*S.sideRic m x)/2*g.tensor v w +
      Λ*g.tensor v w = 2*j*(q^2*(S.α v*S.α w)) := by
  simp only [LightLaw,FieldLaw,S.contracted,S.scalar,beamRic,n,
    LinearMap.smul_apply,smul_eq_mul,flux_apply,α]

theorem light_iff (n : S.active = 2) (q j Λ : ℝ) :
    S.LightLaw m x q j Λ ↔
    S.J m x = j*q^2 ∧ S.sideRic m x = Λ ∧ S.baseRic m x = Λ ∧ (Λ = 0 ∨ S.Full) := by
  rw [S.components m n]
  constructor
  · intro z
    have l : S.J m x = j*q^2 := by
      have eq := z S.l S.l
      rw [S.kl,S.ll,S.h_l,show g.tensor S.l S.l = 0 from S.ll] at eq
      linarith
    have s : S.sideRic m x = Λ := by
      have eq := z S.k S.l
      rw [S.kk,S.kl,S.lk,S.ll,S.h_k,show g.tensor S.k S.l = 1 from S.kl] at eq
      linarith
    have b : S.baseRic m x = Λ := by
      have eq := z S.a S.a
      rw [S.ka,S.la,S.h_a,S.aa,show g.tensor S.a S.a = -1 from S.aa] at eq
      linarith
    refine ⟨l,s,b,or_iff_not_imp_left.mpr ?_⟩
    intro c v
    apply g.nondegenerate
    intro w
    rw [S.visible_read]
    have r := z v w
    rw [l,s,b] at r
    apply mul_left_cancel₀ c
    linarith only [r]
  rintro ⟨l,s,b,c⟩ v w
  rw [l,b,s]
  rcases c with h|h
  · rw [h]
    ring
  have eq := S.visible_read v w
  rw [h v] at eq
  rw [eq]
  ring

theorem lit_four (n : S.active = 2) {q j Λ : ℝ}
    (h : S.LightLaw m x q j Λ) (live : Λ ≠ 0) : Module.finrank ℝ (W) = 4 :=
  (S.all_four n).mp (((S.light_iff m n q j Λ).mp h).2.2.2.resolve_left live)

end Sheet
end
end Radar.Optics
