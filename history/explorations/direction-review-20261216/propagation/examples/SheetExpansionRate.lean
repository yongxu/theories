import SheetFixed

/-! Transverse expansion in the comparison geometry. At a
stationary scale the transformed expansion is strictly positive. -/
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

def rescaledOpening (S : Sheet g) (m : Potential) (p : g.Basis3 e a b) (A : (S.frame m).Units)
    (x : W) := A.rate x * S.δ x - S.α (A.grad p x)

def expanding (S : Sheet g) (m : Potential) (p : g.Basis3 e a b) (A : (S.frame m).Units) :=
  {x ∈ S.zone | S.rescaledOpening m p A x ≠ 0}

theorem expanding_open (S : Sheet g) (m : Potential) (p : g.Basis3 e a b)
    (A : (S.frame m).Units) : IsOpen (S.expanding m p A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨i,r⟩
  have t : ContinuousAt (S.rescaledOpening m p A) x :=
    (((A.smooth i).mul (S.delta_smooth i)).sub
      (p.linear_smooth S.α (A.regular p i))).continuousAt
  exact inter_mem (S.open_zone.mem_nhds i) (t.eventually_ne r)

theorem opened_at (i : x ∈ S.zone) (r : A.grad p x = 0) : x ∈ S.expanding m p A := by
  refine ⟨i,?_⟩
  rw [rescaledOpening,r,map_zero,sub_zero]
  exact (mul_pos (A.pos x) (S.positive i)).ne'

theorem measures_opening (p : g.Basis3 e a b) (A : (S.frame m).Units) (i : x ∈ S.zone) :
    A.frame.omega p x S.a S.k = S.rescaledOpening m p A x • S.a := by
  rw [A.omega p i,S.match_omega m p i,S.Ωk,S.L_apply,S.pa,S.ka,mul_zero,
    zero_smul,zero_add,g.tensor_symm (A.grad p x) S.k,
    show g.tensor S.a S.k = 0 from S.ak,zero_smul,zero_sub,← sub_eq_add_neg,rescaledOpening,
    sub_smul,smul_smul]
  rfl

end Sheet
end
end Radar.Optics
