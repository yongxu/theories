import FrameMaxwell
import LightFlux

/-! Local data in physical frames. These conditions impose no
restriction on ambient curvature. Isotropic expansion enters only
when explicitly stated. -/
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

structure PulseAt (F : LocalFrame U (ℝ × V)) (g : Metric V) (s : U → ℝ) (K A : U → W)
    (x : U) (Ω : W → W → W) (L M : Op) : Prop where
  inside : x ∈ F.region
  metric : Levi F g x Ω
  phase : Fronts F g s K x
  regular : ∃ l, g.tensor (K x) l = 1
  null : ∀ᶠ y in 𝓝 x, g.tensor (K y) (K y) = 0
  side : ∀ᶠ y in 𝓝 x, g.tensor (K y) (A y) = 0
  direction : Cov F Ω x K L
  amplitude : Cov F Ω x A M
  free : Vacuum F Ω g x (wave g K A)

def OpenBeam (F : LocalFrame U (ℝ × V)) (g : Metric V) (s : U → ℝ) (K A : U → W) (x : U) :=
  ∃ Ω L M θ, PulseAt F g s K A x Ω L M ∧ Round g (K x) L θ

def level (g : Metric V) (A : U → W) (x : U) := -g.tensor (A x) (A x)

def energy (g : Metric V) (K A : U → W) (x : U) (v : W) :=
  stress g (wave g K A x) v v

variable [FiniteDimensional ℝ V]

theorem vacuum_iff (t : Levi F g x Ω) (d : Cov F Ω x K L) (z : Cov F Ω x A M) :
    Vacuum F Ω g x (wave g K A) ↔ Closed g (Cone.change g (K x) (A x) L M) ∧
      Silent (Cone.change g (K x) (A x) L M) := by
  have r := read_wave t d z
  constructor
  · rintro ⟨_,_,P,h,c,j⟩
    rw [r.unique h]
    exact ⟨c,j⟩
  rintro ⟨c,j⟩
  exact ⟨polar_skew _ _ _,smooth_wave g d.1 z.1,_,r,c,j⟩

namespace PulseAt
variable (p : PulseAt F g s K A x Ω L M)
include p

theorem law : Law g (K x) (A x) L M :=
  ⟨p.null.self_of_nhds,p.side.self_of_nhds,phase_rule p.inside p.metric p.phase p.direction,
    normal p.metric p.direction p.null,orthogonal p.metric p.direction p.amplitude p.side,
    ((vacuum_iff p.metric p.direction p.amplitude).mp p.free).1,
    ((vacuum_iff p.metric p.direction p.amplitude).mp p.free).2⟩

theorem power (v : W) : energy g K A x v = level g A x * g.tensor (K x) v ^ 2 := by
  have n := p.null.self_of_nhds
  have m := p.side.self_of_nhds
  rw [energy,wave,stress_apply (polar_skew _ _ _),polar_square g n,m]
  simp only [polar_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    level,g.tensor_symm (A x) (K x),n,m]
  ring

theorem rate : F.D (K x) (level g A) x = -2*g.tensor (M (K x)) (A x) := by
  have r := p.amplitude.pair p.metric p.amplitude (K x)
  have d := (pair_deriv g p.amplitude.1 p.amplitude.1).neg
  have q : F.D (K x) (level g A) x = -F.D (K x) (fun y => g.tensor (A y) (A y)) x := by
    unfold level LocalFrame.D
    erw [d.fderiv,(pair_deriv g p.amplitude.1 p.amplitude.1).fderiv]
    rfl
  rw [q,r,g.tensor_symm (A x)]
  ring

end PulseAt

theorem OpenBeam.propagates (p : OpenBeam F g s K A x)
    (other : Module.finrank ℝ (W) ≠ 4) :
    DifferentiableAt ℝ (level g A) x ∧ F.D (K x) (level g A) x = 0 := by
  obtain ⟨_,_,_,_,h,w⟩ := p
  obtain ⟨l,i⟩ := h.regular
  refine ⟨(pair_deriv g h.amplitude.1 h.amplitude.1).differentiableAt.neg,?_⟩
  rw [h.rate,h.law.still i w other,mul_zero]

end
end Radar.Optics
