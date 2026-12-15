import SheetRank
import Five

/-! Use the same triad of directions in any spatial ambient
dimension where it exists. Nothing in the construction requires
the triad to be a basis. -/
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

variable {e A B : V}

def planeOp (g : Metric V) (u v : W) : Op :=
  -((g.tensor u).smulRight u) - (g.tensor v).smulRight v

theorem plane_apply (u v w : W) :
    planeOp g u v w = -(g.tensor u w • u) - g.tensor v w • v := rfl

theorem plane_sym (a b u v : W) :
    g.tensor (planeOp g a b u) v = g.tensor u (planeOp g a b v) := by
  simp only [plane_apply,map_neg,map_sub,map_smul,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,smul_eq_mul,g.tensor_symm u a,g.tensor_symm u b]
  ring

def two (t : g.Triad e A B) : Sheet g where
  k := (1,e)
  l := opposite e
  a := (0,A)
  P := planeOp g (0,A) (0,B)
  axes := parallel_axes t.ee t.ea t.aa
  sym := plane_sym _ _
  proj w := by
    let p : W := (0,A)
    let q : W := (0,B)
    have a : g.tensor p p = -1 := by simp [p,Metric.tensor_apply,t.aa]
    have b : g.tensor q q = -1 := by simp [q,Metric.tensor_apply,t.bb]
    have c : g.tensor p q = 0 := by simp [p,q,Metric.tensor_apply,t.ab]
    change planeOp g p q (planeOp g p q w) = planeOp g p q w
    simp [plane_apply,a,b,c,g.tensor_symm q p]
  pk := by simp [plane_apply,Metric.tensor_apply,g.sym A e,g.sym B e,t.ea,t.eb]
  pl := by simp [plane_apply,opposite,Metric.tensor_apply,g.sym A e,g.sym B e,t.ea,t.eb]
  pa := by simp [plane_apply,Metric.tensor_apply,t.aa,g.sym B A,t.ab]

theorem two_active [FiniteDimensional ℝ V] (t : g.Triad e A B) : (two t).active = 2 := by
  simp [active,two,planeOp,trace_smulRight,Metric.tensor_apply,t.aa,t.bb]
  norm_num

def FutureAxes := 0 < S.k.1 ∧ 0 < S.l.1

theorem two_future (t : g.Triad e A B) : (two t).FutureAxes := by
  simp [FutureAxes,two,opposite]

end Sheet
end
end Radar.Optics
