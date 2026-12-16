import NullRicci

/-! Keep the coordinate two-form fixed. Solve both source-free
Maxwell equations and use the stress of exactly that field in
the Einstein equation. The two possible scales share both
constants, including the cosmological term. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable (p : g.Basis3 e a b) (unit : s^2 = 1)
def field (g : Metric V) (k l : W) (_ : W) := polar g k l

def source (g : Metric V) (k l : W) (s : ℝ) : Field (ℝ × V) V :=
  fun y => stress g (raised (factor g k s) (field g k l) y)

include unit in
theorem maxwell (t : Beam g k l) (h : x ∈ interval g k) :
    FreeAt g (factor g k s) (field g k l) x := by
  have m := polar_mode t.1 ((g.tensor_symm _ _).trans t.2.1)
  have f : FreeAt g (fun _ => 1) (field g k l) x := by
    have j : wave g k (polar g k l) (fun _ => 1) = field g k l := by
      funext y
      simp [wave,field]
    rw [← j]
    exact m.flat (x := x) (hasDerivAt_const (g.tensor k x) (1:ℝ))
  apply (f.change (factor_gradient unit h)).mpr
  right
  rw [field,map_smul,(transverse m.1).mp m.2.2,smul_zero]

theorem source_value (t : Beam g k l) (x : W) :
    source g k l s x = (model g k unit).rate x^4 • flux g k := by
  rw [source,raised,field,t.energy,← inv_pow,← pow_mul]
  rfl

theorem source_apply (t : Beam g k l) (x v w : W) :
    source g k l s x v w = (model g k unit).rate x^4 *
      (g.tensor k v * g.tensor k w) := by
  rw [source_value unit t]
  rfl

theorem source_smooth (t : Beam g k l) :
    ((model g k unit).frame.patch p).Smooth (source g k l s) := by
  intro y h v w
  simp_rw [source_apply unit t]
  exact ((((model g k unit).smooth y h).differentiableAt (by simp)).pow 4).mul_const _

include p in
theorem coupled :
    let A := model g (1,e) unit
    (A.frame.patch p).Einstein e a b (A.frame.ricci p) (source g (1,e) (0,a) s) 4 0 := by
  let A := model g (1,e) unit
  have q := beam_axes p.ee p.ea p.aa
  change (A.frame.patch p).Einstein e a b (A.frame.ricci p) (source g (1,e) (0,a) s) 4 0
  intro y h
  have t := ricci p unit q.1 h
  have z : Patch.halfTrace e a b (A.frame.ricci p) y = 0 := by
    unfold Patch.halfTrace
    simp [A,t,flux_apply,Metric.tensor_apply,p.ee,p.ea,p.eb]
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  rw [z]
  simp [A,source_value unit q,t,smul_smul,mul_assoc]

end
end Radar.Radiation
