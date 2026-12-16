import PhaseGradient

/-! Maxwell equations on the measured components in a moving
orthonormal frame. Identify the tensor derivative used by the
field equations with the product rule on a null two-form. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {k l a u v : ℝ × V} {L M : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {θ : ℝ}

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}
  {F : LocalFrame U (ℝ × V)} {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {K A : U → ℝ × V} {s : U → ℝ}

variable {B : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def Read (F : LocalFrame U (ℝ × V)) (Ω : W → W → W) (g : Metric V) (x : U)
    (B : U → (Op)) (P : W → (Op)) :=
  ∀ u v w, g.tensor (P v u) w =
    F.D u (fun y => g.tensor (B y v) w) x -
    g.tensor (B x (Ω u v)) w - g.tensor (B x v) (Ω u w)

def Vacuum (F : LocalFrame U (ℝ × V)) (Ω : W → W → W) (g : Metric V) (x : U)
    (B : U → (Op)) :=
  Skew g (B x) ∧ (∀ v, DifferentiableAt ℝ (fun y => B y v) x) ∧
    ∃ P, Read F Ω g x B P ∧ Closed g P ∧ Silent P

theorem Read.unique {Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
    (h : Read F Ω g x B P) (z : Read F Ω g x B Q) : P = Q := by
  funext v
  apply LinearMap.ext
  intro u
  apply g.nondegenerate
  intro w
  rw [h,z]

variable [FiniteDimensional ℝ V]

def wave (g : Metric V) (K A : U → W) (x : U) := polar g (K x) (A x)

theorem smooth_wave (g : Metric V) (d : DifferentiableAt ℝ K x)
    (a : DifferentiableAt ℝ A x) (v : W) :
    DifferentiableAt ℝ (fun y => wave g K A y v) x :=
  ((slot g d v).differentiableAt.smul a).sub ((slot g a v).differentiableAt.smul d)

theorem pair_product (g : Metric V) (F : LocalFrame U (ℝ × V))
    (d : DifferentiableAt ℝ K x) (a : DifferentiableAt ℝ A x) (u v w : W) :
    F.D u (fun y => g.tensor (K y) v * g.tensor (A y) w) x =
      g.tensor v (F.D u K x) * g.tensor (A x) w +
      g.tensor (K x) v * g.tensor w (F.D u A x) := by
  have m := (slot g d v).mul (slot g a w)
  erw [LocalFrame.D,m.fderiv]
  change g.tensor (K x) v * g.tensor w (F.D u A x) +
    g.tensor (A x) w * g.tensor v (F.D u K x) = _
  ring

theorem read_wave (t : Levi F g x Ω) (d : Cov F Ω x K L) (z : Cov F Ω x A M) :
    Read F Ω g x (wave g K A) (Cone.change g (K x) (A x) L M) := by
  intro u v w
  have p := ((slot g d.1 v).mul (slot g z.1 w)).sub ((slot g z.1 v).mul (slot g d.1 w))
  have h (u : W) :
      F.D u (fun y => g.tensor (K y) v * g.tensor (A y) w - g.tensor (A y) v * g.tensor (K y) w) x =
      F.D u (fun y => g.tensor (K y) v * g.tensor (A y) w) x -
      F.D u (fun y => g.tensor (A y) v * g.tensor (K y) w) x := by
    change fderiv ℝ _ x (F.vec x u) = _
    erw [p.fderiv,LocalFrame.D,LocalFrame.D,((slot g d.1 v).mul (slot g z.1 w)).fderiv,
      ((slot g z.1 v).mul (slot g d.1 w)).fderiv]
    rfl
  have m (v w : W) : g.tensor v (Ω u w) = -g.tensor (Ω u v) w :=
    by linarith only [t.metric u v w]
  simp only [wave,polar_apply,Cone.variation,d.2,z.2,map_sub,map_add,map_smul,
    LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [h,pair_product g F d.1 z.1,pair_product g F z.1 d.1]
  simp only [m,g.tensor_symm v (F.D u K x),g.tensor_symm w (F.D u A x),
    g.tensor_symm v (F.D u A x),g.tensor_symm w (F.D u K x)]
  ring

end
end Radar.Optics
