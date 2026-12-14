import Ricci
import FieldLaw

/-! The basis used to raise indices and to select the probes can
be changed. No assumption that the basis changes continuously. -/
namespace Radar.LocalFrame
noncomputable section
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)

theorem same_connection : F.connection p = F.connection q := by
  funext x
  exact F.unique_connection q x _ (F.compatible p x) (F.torsion_free p x)

theorem same_omega : F.omega p = F.omega q := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [F.omega_apply,F.omega_apply,F.same_connection p q]

theorem same_curvature : F.riem p = F.riem q := by
  funext x u v w
  unfold riem
  rw [F.same_omega p q]

theorem same_ricci : F.ricci p = F.ricci q := by
  funext x
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [F.ricci_diagonal p p,F.ricci_diagonal q p,F.same_curvature p q]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
include p q in
theorem same_scalar (R : Field U V) : Patch.halfTrace e a b R = Patch.halfTrace l m n R := by
  funext x
  obtain ⟨A,h⟩ := p.raise_map (R x)
  have eq := (p.trace A).symm.trans (q.trace A)
  simp only [h] at eq
  exact congrArg (fun c : ℝ => (1/2:ℝ) * c) eq

theorem same_law (T : Field U V) (κ Λ : ℝ) :
    (F.patch p).Einstein e a b (F.ricci p) T κ Λ ↔
      (F.patch q).Einstein l m n (F.ricci q) T κ Λ := by
  unfold Patch.Einstein
  rw [same_scalar p q,F.same_ricci p q]
  rfl

end
end Radar.LocalFrame
