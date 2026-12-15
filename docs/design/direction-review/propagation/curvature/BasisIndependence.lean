import Ricci
import FieldLaw

/-! Raising indices and taking scalar contractions are
independent of any finite resolution. The original four-axis
comparison follows by specialization. -/
namespace Radar.LocalFrame
noncomputable section
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (F : LocalFrame U (ℝ × V)) {g : Metric V}

section
variable {P Q : Sort*} [Metric.Resolves g P] [Metric.Resolves g Q] (p : P) (q : Q)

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
  rw [F.ricci_trace,F.ricci_trace]
  apply congrArg (LinearMap.trace ℝ _)
  apply LinearMap.ext
  intro w
  change F.riem p x w u v = F.riem q x w u v
  rw [F.same_curvature p q]

end

theorem same_diagonal (a b : g.Resolution) (T : Form (ℝ × V)) :
    a.diagonal (fun i => T i i) = b.diagonal (fun i => T i i) := by
  obtain ⟨A,h⟩ := a.raise_map T
  simpa only [h] using (a.contract A).symm.trans (b.contract A)

variable {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
include p q in
theorem same_scalar (R : Field U V) : Patch.halfTrace e a b R = Patch.halfTrace l m n R := by
  funext x
  have eq := same_diagonal (Metric.Resolves.data (g := g) p)
    (Metric.Resolves.data (g := g) q) (R x)
  rw [p.diagonal_eq,q.diagonal_eq] at eq
  exact congrArg (fun c : ℝ => (1/2:ℝ) * c) eq

theorem same_law (T : Field U V) (κ Λ : ℝ) :
    (F.patch p).Einstein e a b (F.ricci p) T κ Λ ↔
      (F.patch q).Einstein l m n (F.ricci q) T κ Λ := by
  unfold Patch.Einstein
  rw [same_scalar p q,F.same_ricci p q]
  rfl

end
end Radar.LocalFrame
