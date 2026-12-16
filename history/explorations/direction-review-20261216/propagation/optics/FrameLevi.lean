import ScreenTraceLaw
import Koszul

/-! Use any number of local Lorentz axes. A proposed expression for
the connection must agree with the derivatives of the actual frame. -/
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

structure Levi (F : LocalFrame U (ℝ × V)) (g : Metric V) (x : U)
    (Ω : W → W → W) : Prop where
  torsion : ∀ u v, Ω u v - Ω v u = F.bracket x u v
  metric : ∀ u v w, g.tensor (Ω u v) w + g.tensor v (Ω u w) = 0

theorem Levi.lower (h : Levi F g x Ω) (u v w : W) :
    g.tensor (Ω u v) w = F.koszul g x u v w := by
  rw [LocalFrame.koszul,← h.torsion,← h.torsion,← h.torsion]
  simp only [map_sub,LinearMap.sub_apply]
  have z (q i j : W) : g.tensor (Ω q i) j + g.tensor (Ω q j) i = 0 :=
    (by rw [g.tensor_symm (Ω q j)]; exact h.metric _ _ _)
  linarith only [z u v w,z v u w,z w u v]

theorem Levi.unique {Ψ : (ℝ × V) → (ℝ × V) → (ℝ × V)} (h : Levi F g x Ω)
    (q : Levi F g x Ψ) : Ω = Ψ := by
  funext u v
  apply g.nondegenerate
  intro w
  rw [h.lower,q.lower]

theorem Levi.in_four {e a b : V} (p : g.Basis3 e a b) (h : Levi F g x Ω) (u v : W) :
    F.connection p x u v = Ω u v := by
  apply g.nondegenerate
  intro w
  rw [F.connection_eq,h.lower]

def Cov (F : LocalFrame U (ℝ × V)) (Ω : W → W → W)
    (x : U) (K : U → W) (L : Op) :=
  DifferentiableAt ℝ K x ∧ ∀ u, L u = F.D u K x + Ω u (K x)

variable [FiniteDimensional ℝ V]

theorem pair_deriv (g : Metric V) (m : DifferentiableAt ℝ K x) (n : DifferentiableAt ℝ A x) :
    HasFDerivAt (fun y => g.tensor (K y) (A y))
      ((g.tensor (A x)).toContinuousLinearMap.comp (fderiv ℝ K x) +
        (g.tensor (K x)).toContinuousLinearMap.comp (fderiv ℝ A x)) x := by
  let H : (W) →ₗ[ℝ] (W) →L[ℝ] ℝ := {
    toFun := fun y => (g.tensor y).toContinuousLinearMap
    map_add' := fun i j => ContinuousLinearMap.ext fun k => LinearMap.congr_fun (map_add g.tensor i j) k
    map_smul' := fun t i => ContinuousLinearMap.ext fun k => LinearMap.congr_fun (map_smul g.tensor t i) k }
  have d := (H.toContinuousLinearMap.hasFDerivAt.comp x m.hasFDerivAt).clm_apply n.hasFDerivAt
  convert d using 1
  apply ContinuousLinearMap.ext
  intro z
  change g.tensor (A x) (fderiv ℝ K x z) + g.tensor (K x) (fderiv ℝ A x z) =
    g.tensor (K x) (fderiv ℝ A x z) + g.tensor (fderiv ℝ K x z) (A x)
  rw [g.tensor_symm (A x),add_comm]

theorem Cov.pair (t : Levi F g x Ω) (d : Cov F Ω x K L) (z : Cov F Ω x A M) (u : W) :
    F.D u (fun y => g.tensor (K y) (A y)) x = g.tensor (L u) (A x) + g.tensor (K x) (M u) := by
  rw [d.2 u,z.2 u,LocalFrame.D,(pair_deriv g d.1 z.1).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap',map_add,LinearMap.add_apply,LocalFrame.D]
  rw [g.tensor_symm (A x) (fderiv ℝ K x _)]
  linarith only [t.metric u (K x) (A x)]

end
end Radar.Optics
