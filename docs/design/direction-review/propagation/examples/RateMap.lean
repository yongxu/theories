import MovingUnits

/-! Compare the rescaled geometry on the same events, keeping
the covariant tensors distinct from orthonormal components. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

def compare : Overlap F A.frame where
  atPoint := id
  inside _ i := i
  smooth _ _ := contDiffAt_id

theorem comparison (g : Metric V) : A.compare.SameCones g := by
  intro y _ u
  change F.causal g y u ↔ A.frame.causal g y (fderiv ℝ id y u)
  rw [fderiv_id,ContinuousLinearMap.id_apply,A.future]

theorem change (x : U) (u : W) : A.compare.matrix x u = (A.rate x)⁻¹ • u := by
  change A.frame.back x (fderiv ℝ id x (F.vec x u)) = _
  rw [fderiv_id,ContinuousLinearMap.id_apply,A.back,F.retract]

theorem factor (g : Metric V) (x : U) : A.compare.factor g x = (A.rate x)⁻¹ ^ 2 := by
  rw [Overlap.factor,A.change]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,g.clock_unit,mul_one,sq]

theorem paths (g : Metric V) (x y : U) :
    Joined F.region (F.causal g) x y ↔ Joined A.frame.region (A.frame.causal g) x y :=
  ⟨Joined.agree fun z _ v => (A.future g z v).symm,
   Joined.agree fun z _ v => A.future g z v⟩

end LocalFrame.Units
end
end Radar
