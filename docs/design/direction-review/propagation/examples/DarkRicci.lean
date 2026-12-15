import DarkHessian
import SheetScalar
import SizeDerivative

/-! Compute the comparison Ricci tensor. Its null part is
positive. The term missed by all light directions varies. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

def brightness (x : W) :=
  (alternative S).rate x ^ 2 * S.strength glow x ^ 2 +
    (alternative S).rate x * S.β x * change (S.α x)

theorem incoming (n : S.active = 2) (i : x ∈ S.zone) (v w : W) :
    (S.frame start).ricci p x v w =
      2*S.strength glow x ^ 2 * S.α v * S.α w := by
  have r := solution S n
  obtain ⟨c,h⟩ := r.ray p i
  have q := h S.l S.k
  rw [r.scalar_part p n i,show g.tensor S.l S.k = 1 from S.lk,
    show g.tensor S.k S.k = 0 from S.kk] at q
  have e : c = 0 := by linarith
  rw [h,e]
  simp [Sheet.α]

theorem gradient_norm (i : x ∈ S.zone) :
    (alternative S).length p x =
      2 * offset (S.α x) * S.β x * slope (S.α x) := by
  rw [LocalFrame.Units.length,gradient S p i,N]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    show g.tensor S.l S.k = 1 from S.lk,show g.tensor S.k S.l = 1 from S.kl,
    show g.tensor S.k S.k = 0 from S.kk,show g.tensor S.l S.l = 0 from S.ll]
  ring

theorem level (full : S.Full) (i : x ∈ S.zone) :
    (alternative S).level p S.k S.l x = slope (S.α x) := by
  rw [LocalFrame.Units.level,hessian S p full i,S.kk,mul_zero,zero_smul,add_zero,
    map_smul,smul_eq_mul,show g.tensor S.l S.k = 1 from S.lk,mul_one]

theorem ricci (full : S.Full) (n : S.active = 2) (i : x ∈ S.zone) (v w : W) :
    (alternative S).frame.ricci p x v w = 6*slope (S.α x)*g.tensor v w +
      2*brightness S x*S.α v*S.α w := by
  have q := (shaped S p full i).trace S.kk S.lk
  have t := gradient_norm S p i
  unfold LocalFrame.Units.length at t
  rw [(alternative S).ricci p i,incoming S p n i,q,level S p full i,t,
    hessian S p full i,brightness,scale S i]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,Sheet.α]
  ring

end Dark
end
end Radar.Optics
