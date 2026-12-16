import ExtraDirections
import MaxwellObserverLaw

/-! Compute the stress and every component of the Einstein
residual in the extended metric. The magnetic induction and
surface curvature start independent. Both equations for their
values follow by testing one timelike and one extra unit vector. -/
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

namespace Split
variable (P : Split g h)

def addFlux (A : Op) (B : ℝ) := P.block A (B • J)
def addRic (Y : Op) (μ : ℝ) := P.block Y (μ • LinearMap.id)

theorem flux_skew {A : Op} (hA : Skew g A) (B : ℝ) : Skew h (P.addFlux A B) := by
  intro u v
  simp only [addFlux,P.units,P.block_apply,P.base_both,P.side_both,LinearMap.smul_apply,
    dot,rotate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hA _ _]
  ring

theorem ric_value (Y : Op) (μ : ℝ) (u v : L) :
    h.tensor (P.addRic Y μ u) v =
      g.tensor (Y (P.base u)) (P.base v) - μ * dot (P.side u) (P.side v) := by
  simp [addRic,P.units,P.block_apply,dot]
  ring

theorem area_square (B : ℝ) :
    (B • J).comp (B • J) = (-(B^2)) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext <;> simp [rotate] <;> ring

variable [FiniteDimensional ℝ V]

theorem flux_trace (A : Op) (B : ℝ) :
    trace ℝ (L) ((P.addFlux A B).comp (P.addFlux A B)) =
      trace ℝ (W) (A.comp A) - 2*B^2 := by
  rw [addFlux,P.square_block,P.trace_block,area_square,map_smul,trace_id]
  simp only [Plane,Module.finrank_prod,Module.finrank_self,Nat.cast_add,Nat.cast_one,smul_eq_mul]
  ring

theorem scalar_trace (Y : Op) (μ : ℝ) :
    trace ℝ (L) (P.addRic Y μ) = trace ℝ (W) Y + 2*μ := by
  rw [addRic,P.trace_block,map_smul,trace_id]
  simp only [Plane,Module.finrank_prod,Module.finrank_self,Nat.cast_add,Nat.cast_one,smul_eq_mul]
  ring

theorem lifted_energy (A : Op) (B : ℝ) (u v : L) :
    stress h (P.addFlux A B) u v =
      stress g A (P.base u) (P.base v) +
      (B^2/2)*g.tensor (P.base u) (P.base v) +
      (B^2/2 + trace ℝ (W) (A.comp A)/4)*dot (P.side u) (P.side v) := by
  simp only [stress,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,P.flux_trace]
  change h.tensor (((P.addFlux A B).comp (P.addFlux A B)) u) v - _ = _
  rw [addFlux,P.square_block,area_square,P.units,P.block_apply,P.base_both,P.side_both,P.units]
  simp only [LinearMap.comp_apply,LinearMap.id_apply,LinearMap.smul_apply,dot,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {A Y : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {κ Λ c : ℝ}

def Shift (Y A : Op) (κ Λ : ℝ) :=
  trace ℝ (W) Y/2 - κ*trace ℝ (W) (A.comp A)/4 - Λ

theorem residual (p : LocalLaw g Y A κ Λ) (B μ D : ℝ) (u v : L) :
    h.tensor (P.addRic Y μ u) v - trace ℝ (L) (P.addRic Y μ)/2*h.tensor u v +
      D*h.tensor u v - κ*stress h (P.addFlux A B) u v =
    (D-Λ-μ-κ*B^2/2)*g.tensor (P.base u) (P.base v) +
      (Λ + Shift Y A κ Λ - D - κ*B^2/2)*dot (P.side u) (P.side v) := by
  rw [P.ric_value,P.scalar_trace,P.lifted_energy,P.units,Shift]
  linear_combination p (P.base u) (P.base v)

theorem extension_iff (p : LocalLaw g Y A κ Λ) (B μ D : ℝ) :
    LocalLaw h (P.addRic Y μ) (P.addFlux A B) κ D ↔
      D = Λ + Shift Y A κ Λ - κ*B^2/2 ∧ μ = Shift Y A κ Λ - κ*B^2 := by
  constructor
  · intro t
    have a (u : L) := (sub_eq_zero.mpr (t u u)).symm.trans (P.residual p B μ D u u)
    have i := a (P.both (1,0) 0)
    have j := a (P.both 0 (1,0))
    simp [dot,g.clock_unit] at i j
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩ u v
  apply sub_eq_zero.mp
  rw [P.residual p]
  ring

theorem same_shift (Y A : Op) (κ Λ B : ℝ) :
    Shift (P.addRic Y (Shift Y A κ Λ - κ*B^2)) (P.addFlux A B) κ
      (Λ + Shift Y A κ Λ - κ*B^2/2) = Shift Y A κ Λ := by
  unfold Shift
  rw [P.scalar_trace,P.flux_trace]
  ring

end Split
end
end Radar.Optics.Extra
