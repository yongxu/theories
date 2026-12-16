import SheetLocalTrace
import SurfaceStress

/-! An ambient-dimension-independent specification using measured
frame components. The proposed tidal operator and raised Ricci
are checked on every argument against the connection, frame
derivatives and genuine linear traces. The field is the only source. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

structure Model (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  frame : LocalFrame U (ℝ × V)
  Ω : U → (ℝ × V) → (ℝ × V) → (ℝ × V)
  tide : U → (ℝ × V) → (ℝ × V) → ((ℝ × V) →ₗ[ℝ] (ℝ × V))
  Y : U → ((ℝ × V) →ₗ[ℝ] (ℝ × V))
  field : U → ((ℝ × V) →ₗ[ℝ] (ℝ × V))

namespace Model
variable (M : Model U V)

def bend (x : U) (u v w : W) :=
  M.frame.D u (fun y => M.Ω y v w) x - M.frame.D v (fun y => M.Ω y u w) x +
    M.Ω x u (M.Ω x v w) - M.Ω x v (M.Ω x u w) - M.Ω x (M.frame.bracket x u v) w

structure Geometry (g : Metric V) (x : U) : Prop where
  levi : Levi M.frame g x (M.Ω x)
  regular : ∀ v w, DifferentiableAt ℝ (fun y => M.Ω y v w) x
  curvature : ∀ u v w, M.bend x u v w = M.tide x v w u
  ricci : ∀ v w, g.tensor (M.Y x v) w = trace ℝ (W) (M.tide x v w)

structure Solution (g : Metric V) (κ Λ : ℝ) : Prop where
  positive : 0 < κ
  geometry : ∀ x ∈ M.frame.region, M.Geometry g x
  free : ∀ x ∈ M.frame.region, Vacuum M.frame (M.Ω x) g x M.field
  gravity : ∀ x ∈ M.frame.region, LocalLaw g (M.Y x) (M.field x) κ Λ

def Fixed (κ Λ c : ℝ) :=
  ∀ x ∈ M.frame.region, Split.Shift (M.Y x) (M.field x) κ Λ = c

variable [FiniteDimensional ℝ V] (S : Sheet g) (m : Potential) (q : (ℝ × V) → ℝ)

def fromSheet : Model (ℝ × V) V where
  frame := S.frame m
  Ω := S.Ω m
  tide := S.radial m
  Y := S.raisedRic m
  field := S.emitter q

variable {S m q} {j Λ : ℝ}

theorem actual (p : S.Solution m q j Λ) :
    (fromSheet S m q).Solution g (2*j) Λ := by
  refine ⟨mul_pos two_pos p.positive,fun x i => ?_,fun x i => p.free x i,fun x i => p.localLaw i⟩
  obtain ⟨a,b,c⟩ := S.geometry m i
  refine ⟨a,fun v w => ?_,b,c⟩
  change DifferentiableAt ℝ (fun y => S.Ω m y v w) x
  simp only [S.split m]
  exact ((((S.b_smooth m i).differentiableAt (by simp)).smul_const _).add
    (((S.c_smooth m i).differentiableAt (by simp)).smul_const _)).add
    (((S.delta_smooth i).differentiableAt (by simp)).smul_const _)

theorem constant_shift (p : S.Solution m q j Λ) (n : S.active = 2) :
    (fromSheet S m q).Fixed (2*j) Λ Λ := by
  intro x i
  change Split.Shift (S.raisedRic m x) (S.emitter q x) (2*j) Λ = Λ
  rw [Split.Shift,p.trace n i,S.no_trace]
  ring

end Model
end
end Radar.Optics.Extra
