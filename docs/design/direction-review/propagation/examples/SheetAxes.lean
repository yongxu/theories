import SheetPlane

/-! Match two experiments along three orthogonal spatial axes.
The same operation can lift one experiment or discard directions
orthogonal to all three axes. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

structure Axes (g : Metric V) where
  e : V
  a : V
  b : V
  ortho : g.Triad e a b

namespace Axes
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {h : Metric U}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Metric Z}
  (X : Axes g) (Y : Axes h) (L : Axes f)

def patch := Sheet.two X.ortho
def Complete := g.Basis3 X.e X.a X.b

def space (v : V) :=
  g.dot X.e v • Y.e + g.dot X.a v • Y.a + g.dot X.b v • Y.b

def send : (ℝ × V) →ₗ[ℝ] (ℝ × U) where
  toFun z := (z.1,X.space Y z.2)
  map_add' := by
    intro u v
    ext <;> simp [space,add_smul]
    abel
  map_smul' := by
    intro t v
    ext <;> simp [space,smul_add,smul_smul]

theorem fst (v : W) : (X.send Y v).1 = v.1 := rfl

theorem k : X.send Y X.patch.k = Y.patch.k := by
  change ((1:ℝ),X.space Y X.e) = (1,Y.e)
  simp [space,X.ortho.ee,g.sym X.a X.e,g.sym X.b X.e,X.ortho.ea,X.ortho.eb]

theorem l : X.send Y X.patch.l = Y.patch.l := by
  simp [send,space,patch,Sheet.two,opposite,X.ortho.ee,g.sym X.a X.e,g.sym X.b X.e,
    X.ortho.ea,X.ortho.eb]

theorem one : X.send Y (0,X.a) = (0,Y.a) := by
  change ((0:ℝ),X.space Y X.a) = (0,Y.a)
  simp [space,X.ortho.aa,X.ortho.ea,g.sym X.b X.a,X.ortho.ab]

theorem other : X.send Y (0,X.b) = (0,Y.b) := by
  change ((0:ℝ),X.space Y X.b) = (0,Y.b)
  simp [space,X.ortho.bb,X.ortho.eb,X.ortho.ab]

theorem compose (v : W) : Y.send L (X.send Y v) = X.send L v := by
  change (v.1,Y.space L (X.space Y v.2)) = (v.1,X.space L v.2)
  simp [space,Y.ortho.ee,Y.ortho.aa,Y.ortho.bb,Y.ortho.ea,Y.ortho.eb,Y.ortho.ab,
    h.sym Y.a Y.e,h.sym Y.b Y.e,h.sym Y.b Y.a]

theorem undo (p : X.Complete) (v : W) : Y.send X (X.send Y v) = v := by
  rw [X.compose Y X]
  exact Prod.ext rfl (p.covers v.2).symm

theorem paired (u : W) (v : ℝ × U) :
    h.tensor (X.send Y u) v = g.tensor u (Y.send X v) := by
  change u.1*v.1 - h.dot (X.space Y u.2) v.2 = u.1*v.1 - g.dot u.2 (Y.space X v.2)
  simp only [space,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    g.sym u.2 X.e,g.sym u.2 X.a,g.sym u.2 X.b]
  ring

theorem preserves (p : X.Complete) (u v : W) :
    h.tensor (X.send Y u) (X.send Y v) = g.tensor u v := by rw [X.paired Y,X.undo Y p]

end Axes
end
end Radar.Optics
