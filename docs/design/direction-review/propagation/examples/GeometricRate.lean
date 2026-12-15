import RicciOperator
import BasisIndependence

/-! The two contractions of the measured covariant
derivative are genuine operator traces, independent of
the choice of resolving directions. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

variable {f : U → ℝ} {κ : ℝ}

variable {Γ : U → (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {S : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

local notation "O" => ((1,0) : ℝ × V)

variable {r : g.Resolution} {Y : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

omit [FiniteDimensional ℝ V] in
theorem Raised.change_axes (h : Raised F r Y) (a : g.Resolution) :
    Raised F a Y := by
  intro z i v w
  rw [F.same_ricci a r]
  exact h z i v w

omit [FiniteDimensional ℝ V] in
theorem differentiates (F : LocalFrame U (ℝ × V)) (r : g.Resolution)
    (Y : U → (Op)) (z : U) :
    ∃ P, Change F (fun u v => F.omega r z u v) z Y P := by
  let D (v u : W) :=
    F.D u (fun y => Y y v) z + F.omega r z u (Y z v) - Y z (F.omega r z u v)
  let P (v : W) : Op := {
    toFun := D v
    map_add' := by
      intro u w
      simp only [D,LocalFrame.D,map_add,ContinuousLinearMap.add_apply]
      abel
    map_smul' := by
      intro t u
      simp only [D,LocalFrame.D,map_smul,ContinuousLinearMap.smul_apply,
        smul_add,smul_sub,RingHom.id_apply] }
  exact ⟨P,fun _ _ => rfl⟩

omit [FiniteDimensional ℝ V] in
theorem Raised.contraction (h : Raised F r Y) (i : z ∈ F.region)
    (d : Read F (fun u v => F.omega r z u v) g z Y P) (v : W) :
    trace ℝ (W) (P v) = r.diagonal (fun j => (F.patch r).cov (F.ricci r) z j j v) := by
  rw [r.contract]
  apply congrArg r.diagonal
  funext u
  rw [F.cov_sym r i u u v,d]
  have e := F.D_congr i (f := fun y => g.tensor (Y y v) u)
    (g := fun y => F.ricci r y v u) (fun y j => h y j v u) u
  rw [e,h z i,h z i]
  rfl

theorem Raised.bianchi (h : Raised F r Y) (i : z ∈ F.region) (l : Levi F g z Ω) :
    ∃ P, Change F Ω z Y P ∧
      ∀ v, F.D v (fun y => trace ℝ (W) (Y y)) z = 2 * trace ℝ (W) (P v) := by
  obtain ⟨P,d⟩ := differentiates F r Y z
  have m := (raise (rotation_is_levi F r z) (h.columns i)).mpr d
  rw [l.unique (rotation_is_levi F r z)]
  refine ⟨P,d,fun v => ?_⟩
  rw [h.contraction i m]
  exact (F.D_congr i (g := fun y => r.diagonal (fun j => F.ricci r y j j)) (fun y j => h.scalar j) v).trans
    (F.contracted r i v)

end Source
end
end Radar.Optics
