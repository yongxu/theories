import CurvedTest
import Widening

/-! A pair of null coordinates, one polarization and a variable
number of directions that expand. No rank or ambient dimension is
specified yet. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

structure Sheet (g : Metric V) where
  k : W
  l : W
  a : W
  P : Op
  axes : Pencil g k l a
  sym : ∀ u v, g.tensor (P u) v = g.tensor u (P v)
  proj : ∀ u, P (P u) = P u
  pk : P k = 0
  pl : P l = 0
  pa : P a = a

namespace Sheet
variable (S : Sheet g)

def α := g.tensor S.k
def β := g.tensor S.l
def pol := g.tensor S.a
def H := g.tensor.comp S.P
def axis : Op := S.β.smulRight S.k + S.α.smulRight S.l
def turn : Op := S.β.smulRight S.k - S.α.smulRight S.l

theorem kk : S.α S.k = 0 := S.axes.beam.1
theorem kl : S.α S.l = 1 := S.axes.kl
theorem lk : S.β S.k = 1 := (g.tensor_symm _ _).trans S.axes.kl
theorem ll : S.β S.l = 0 := S.axes.ll
theorem ka : S.α S.a = 0 := S.axes.beam.2.1
theorem la : S.β S.a = 0 := (g.tensor_symm _ _).trans S.axes.al
theorem ak : S.pol S.k = 0 := (g.tensor_symm _ _).trans S.axes.beam.2.1
theorem al : S.pol S.l = 0 := S.axes.al
theorem aa : S.pol S.a = -1 := S.axes.beam.2.2

theorem kP (u : W) : S.α (S.P u) = 0 := by
  rw [α,← S.sym,S.pk,map_zero,LinearMap.zero_apply]

theorem lP (u : W) : S.β (S.P u) = 0 := by
  rw [β,← S.sym,S.pl,map_zero,LinearMap.zero_apply]

theorem aP (u : W) : S.pol (S.P u) = S.pol u := by rw [pol,← S.sym,S.pa]

theorem h_apply (u v : W) : S.H u v = g.tensor (S.P u) v := rfl

theorem h_sym (u v : W) : S.H u v = S.H v u :=
  (S.sym u v).trans (g.tensor_symm _ _)

theorem h_k (v : W) : S.H S.k v = 0 := by rw [S.h_apply,S.pk,map_zero,LinearMap.zero_apply]
theorem h_l (v : W) : S.H S.l v = 0 := by rw [S.h_apply,S.pl,map_zero,LinearMap.zero_apply]
theorem h_a (v : W) : S.H S.a v = S.pol v := by rw [S.h_apply,S.pa,pol]
theorem h_P (u v : W) : S.H (S.P u) v = S.H u v := by rw [S.h_apply,S.proj,S.h_apply]

theorem axis_apply (v : W) : S.axis v = S.β v • S.k + S.α v • S.l := rfl
theorem turn_apply (v : W) : S.turn v = S.β v • S.k - S.α v • S.l := rfl

end Sheet
end
end Radar.Optics
