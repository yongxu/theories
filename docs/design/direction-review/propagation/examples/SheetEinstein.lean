import SheetRicci
import NineGaps

/-! Verify the Einstein equation for a general dimension by taking
the metric trace. In four dimensions this is exactly the equation
formed from the moving frame in the local heat experiment. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

def FieldLaw (x : W) (T : Form (W)) (κ Λ : ℝ) :=
  ∀ v w, S.ric m x v w - (trace ℝ (W) (S.raisedRic m x))/2 * g.tensor v w +
    Λ*g.tensor v w = κ*T v w

theorem geometry (h : x ∈ S.zone) :
    Levi (S.frame m) g x (S.Ω m x) ∧
    (∀ u v w, S.curvature m x u v w = S.radial m x v w u) ∧
    ∀ v w, g.tensor (S.raisedRic m x v) w = trace ℝ (W) (S.radial m x v w) :=
  ⟨S.levi m h,S.curvature_eq m h,S.lower_Ric m x⟩

variable {e a b : V} (p : g.Basis3 e a b)

theorem match_omega (h : x ∈ S.zone) (u v : W) :
    (S.frame m).omega p x u v = S.Ω m x u v := (S.levi m h).in_four p u v

theorem match_riem (h : x ∈ S.zone) (u v w : W) :
    (S.frame m).riem p x u v w = S.curvature m x u v w := by
  have d (i j k : W) : (S.frame m).D i ((S.frame m).omega p) x j k =
      (S.frame m).D i (fun y => S.Ω m y j k) x := by
    rw [← (S.frame m).omega_deriv p h]
    exact (S.frame m).D_congr h (fun _ f => S.match_omega m p f j k) i
  simp only [LocalFrame.riem,d,S.match_omega m p h,curvature]

theorem match_ricci (h : x ∈ S.zone) (v w : W) :
    (S.frame m).ricci p x v w = S.ric m x v w := by
  rw [LocalFrame.ricci_trace,ric]
  exact congrArg _ (LinearMap.ext fun u =>
    (S.match_riem m p h u v w).trans (S.curvature_eq m h u v w))

theorem match_half (h : x ∈ S.zone) :
    Patch.halfTrace e a b ((S.frame m).ricci p) x = trace ℝ (W) (S.raisedRic m x)/2 := by
  rw [p.trace]
  simp only [Metric.diagonal,Patch.halfTrace,S.lower_Ric,S.match_ricci m p h]
  ring

theorem equation (T : Field W V) (κ Λ : ℝ) :
    ((S.frame m).patch p).Einstein e a b ((S.frame m).ricci p) T κ Λ ↔
      ∀ x ∈ S.zone, S.FieldLaw m x (T x) κ Λ := by
  constructor
  · intro i y h v w
    have z := LinearMap.congr_fun (LinearMap.congr_fun (i y h) v) w
    simpa only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      S.match_half m p h,S.match_ricci m p h] using z
  intro i y h
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    S.match_half m p h,S.match_ricci m p h]
  exact i _ h v w

end Sheet
end
end Radar.Optics
