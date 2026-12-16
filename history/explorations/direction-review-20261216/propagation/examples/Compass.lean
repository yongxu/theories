import ScaleCurvature

/-! A necessary relation between four measured curvature entries
for a metric obtained by rescaling flat spacetime. It is valid in
any adapted null frame, even after a local Lorentz transformation. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

structure Compass (g : Metric V) where
  k : W
  l : W
  a : W
  b : W
  kk : g.tensor k k = 0
  kl : g.tensor k l = 1
  ll : g.tensor l l = 0
  ka : g.tensor k a = 0
  kb : g.tensor k b = 0
  la : g.tensor l a = 0
  lb : g.tensor l b = 0
  aa : g.tensor a a = -1
  ab : g.tensor a b = 0
  bb : g.tensor b b = -1

namespace Compass
variable (D : Compass g) (R : (ℝ × V) → (ℝ × V) → (ℝ × V) → ℝ × V)

def along := g.tensor (R D.k D.l D.k) D.l
def first := g.tensor (R D.k D.a D.l) D.a
def second := g.tensor (R D.l D.b D.k) D.b
def across := -g.tensor (R D.a D.b D.a) D.b
def difference := D.along R - D.first R - D.second R + D.across R

/-- No symmetry of the input d is needed. -/
theorem pure (d : W → W → ℝ) (c : ℝ)
    (p : ∀ u v w z, g.tensor (R u v w) z =
      g.tensor v w * d u z - d u w * g.tensor v z -
      (g.tensor u w * d v z - d v w * g.tensor u z) +
      c * (g.tensor u w * g.tensor v z - g.tensor v w * g.tensor u z)) :
    D.difference R = 0 := by
  simp only [difference,along,first,second,across,p,D.kk,D.ll,D.kl,D.ka,D.kb,D.la,
    D.lb,D.aa,D.ab,D.bb,g.tensor_symm D.l D.k,g.tensor_symm D.b D.k,
    g.tensor_symm D.a D.l,g.tensor_symm D.b D.a]
  ring

theorem dilation {A : Ruler (ℝ × V)} {e a b : V} (p : g.Basis3 e a b)
    {B : (ℝ × V) → ℝ × V} (d : A.Gradient g B) (i : x ∈ A.region) :
    D.difference (A.frame.riem p x) = 0 := by
  apply D.pure _ (fun v z => g.tensor (A.frame.D v B x) z) (g.tensor (B x) (B x))
  intro u v w z
  simp only [d.curvature p i,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]

end Compass
end
end Radar.Optics
