import DarkStress
import RateMap
import SheetReading

/-! The altered radiation passes every null equality at coupling
two and hence all nine bundle tests. Its covariant weight differs
from its value in the alternative orthonormal frame. -/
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

def data := S.matter (amp S)
def weight (x : W) := ((alternative S).rate x)⁻¹ ^ 2 * amp S x ^ 2

theorem values (x v w : W) :
    data S x v w = amp S x ^ 2 * (S.α v * S.α w) := by
  rw [data,S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply]
  rfl

theorem aligned (x v w : W) :
    data S ((alternative S).compare.atPoint x) ((alternative S).compare.matrix x v)
      ((alternative S).compare.matrix x w) = weight S x * S.α v * S.α w := by
  rw [LocalFrame.Units.change,LocalFrame.Units.change]
  change data S x _ _ = _
  rw [values,weight,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem differentiable : ((alternative S).frame.patch p).Smooth (data S) := by
  intro x i v w
  simp only [values]
  exact (((regular S i).differentiableAt (by simp)).pow 2).mul_const _

theorem symmetric (x v w : W) : data S x v w = data S x w v := by
  rw [values,values,mul_comm (S.α v)]

theorem all_null (full : S.Full) (n : S.active = 2) (i : x ∈ S.zone) (v : W)
    (light : g.tensor v v = 0) :
    (alternative S).frame.ricci p x v v = 2 * data S x v v := by
  rw [ricci S p full n i,light,values,amount S i]
  ring

theorem passes (full : S.Full) (n : S.active = 2)
    (K : Horizon.Constants) (c : K.coupling = 2) :
    (alternative S).frame.Chosen p (data S) K := by
  apply (LocalFrame.chosen_iff p K (differentiable S p)).mpr
  rw [c]
  exact fun _ h i => all_null S p full n h _ (p.lightlike i).2

end Dark
end
end Radar.Optics
