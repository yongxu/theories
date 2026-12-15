import BeamStress

/-! A light front with curvature in just one spatial direction.
The changing null direction and the field are explicit on a
half-space. At the reference event the normalized expansion
will have the limiting shape allowed in five dimensions. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {l : ℝ × V} {s t : ℝ}

structure Pencil (g : Metric V) (k l a : W) : Prop where
  beam : Beam g k a
  kl : g.tensor k l = 1
  ll : g.tensor l l = 0
  al : g.tensor a l = 0

def widening (k l a : W) (t : ℝ) := k + t • a + (t^2/2) • l
def sliding (l a : W) (t : ℝ) := a + t • l

def depth (g : Metric V) (l y : W) := 1+g.tensor l y
def slope (g : Metric V) (l a y : W) := -g.tensor a y / depth g l y

def sheet (g : Metric V) (k l a x : W) :=
  widening k l a (slope g l a x)
def tangent (g : Metric V) (l a x : W) :=
  sliding l a (slope g l a x)
def fan (g : Metric V) (k l a x : W) :=
  (depth g l x)⁻¹ • polar g (sheet g k l a x) (tangent g l a x)

namespace Pencil
variable (p : Pencil g k l a)
include p

theorem move (x : W) :
    Pencil g (sheet g k l a x) l (tangent g l a x) := by
  have lk := (g.tensor_symm l k).trans p.kl
  have la := (g.tensor_symm l a).trans p.al
  have ak := (g.tensor_symm a k).trans p.beam.2.1
  constructor
  · unfold Beam
    simp only [sheet,widening,tangent,sliding,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,p.beam.1,p.beam.2.1,p.beam.2.2,p.kl,p.ll,p.al,lk,la,ak]
    constructor
    · ring
    constructor <;> ring
  · simp [sheet,widening,p.kl,p.al,p.ll]
  · exact p.ll
  · simp [tangent,sliding,p.al,p.ll]

end Pencil

theorem depth_gradient (pos : 0 < depth g l x) :
    Gradient g (depth g l) x ((depth g l x)⁻¹ • l) := by
  refine ⟨pos,fun u => ?_⟩
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ pos.ne']
  exact (phase g l x u).const_add 1

end
end Radar.Maxwell
