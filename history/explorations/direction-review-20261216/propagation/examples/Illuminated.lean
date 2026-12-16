import NullMatter
import ScalarDerivative

/-! Allow every smooth positive conformal factor, without any
prescribed dependence on time or on a phase. Test just the nine
null equations, with the same nonzero coordinate two-form. The
coupling is 2j. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

def light (A : Ruler (ℝ × V)) (g : Metric V) (k l : W) : Field (ℝ × V) V :=
  fun y => stress g (A.rate y^2 • polar g k l)

def Illuminated (A : Ruler (ℝ × V)) (p : g.Basis3 e a b) (j : ℝ) :=
  (A.frame.patch p).Nine e a b (A.frame.ricci p) (light A g (1,e) (0,a)) (2*j)

theorem light_value [FiniteDimensional ℝ V] (t : Beam g k l) (A : Ruler (ℝ × V)) (x : W) :
    light A g k l x = A.rate x^4 • flux g k := by
  rw [light,t.energy,← pow_mul]

theorem model_light [FiniteDimensional ℝ V] (g : Metric V) (k l : W) (unit : s^2 = 1) :
    light (model g k unit) g k l = source g k l s := by
  funext x
  rw [source,raised,field,light]
  simp only [model,inv_pow]

def residue (A : Ruler (ℝ × V)) (g : Metric V) (N : W → W) (j : ℝ) (x : W) :=
  Ruler.traceClock g N x - j * A.rate x^3

theorem directional (d : A.Gradient g N) (h : x ∈ A.region)
    (u : g.tensor k O = 1) (c : ℝ)
    (law : ∀ i, let r := Metric.rays e a b i
      A.frame.ricci p x r r = 2*A.rate x*(c*(g.tensor k r * g.tensor k r))) (v : W) :
    fderiv ℝ N x v = (c*g.tensor k v) • k + (Ruler.traceClock g N x - c) • v := by
  let Q := g.tensor.comp (fderiv ℝ N x).toLinearMap -
    (c) • flux g k
  have eq (y z : W) : Q y z = g.tensor (fderiv ℝ N x y) z -
      c * (g.tensor k y * g.tensor k z) := rfl
  have tests (i : Fin 9) : Q (Metric.rays e a b i) (Metric.rays e a b i) = 0 := by
    have r := (d.focus p h _ (p.lightlike i).1 (p.lightlike i).2).symm.trans (law i)
    rw [eq]
    apply mul_left_cancel₀ (mul_pos zero_lt_two (A.positive _ h)).ne'
    linear_combination r
  have sym (y z : W) : Q y z = Q z y := by
    rw [eq,eq,d.sym p h y z,mul_comm (g.tensor k y)]
  have m := (p.nine Q sym).mp tests
  apply g.nondegenerate
  intro w
  have z := LinearMap.congr_fun (LinearMap.congr_fun m v) w
  rw [eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,eq,u] at z
  simp only [Ruler.traceClock,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  linear_combination z

namespace Illuminated
variable (t : Illuminated A p j) (d : A.Gradient g N)
include t d

theorem second (h : x ∈ A.region) (v : W) :
    fderiv ℝ N x v = (j*A.rate x^3*g.tensor (1,e) v) • ((1,e) : W)
      + residue A g N j x • v := by
  haveI := p.finite
  refine directional (p := p) d h (paired g e) (j*A.rate x^3) ?_ v
  intro i
  dsimp only
  rw [t x h i, light_value (beam_axes p.ee p.ea p.aa),LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,flux_apply]
  ring

end Illuminated
end
end Radar.Radiation
