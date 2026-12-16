import NineGaps
import BasisIndependence

/-! In four dimensions, vacuum with this sign convention means
Ric = Λ G. The nine-gap law can be applied without additional
hypotheses on the zero source. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {g : Metric V} {e a b : V} {p : g.Basis3 e a b}
  {x : U} {k : ℝ × V}
open Horizon

variable (F p)

def Vacuum (Λ : ℝ) := ∀ y ∈ F.region, F.ricci p y = Λ • g.tensor

theorem vacuum_iff (κ Λ : ℝ) :
    (F.patch p).Einstein e a b (F.ricci p) 0 κ Λ ↔ F.Vacuum p Λ := by
  have trace (y : U) {c : ℝ} (hy : F.ricci p y = c • g.tensor) :
      Patch.halfTrace e a b (F.ricci p) y = 2*c := by
    simp [Patch.halfTrace,hy,Metric.tensor_apply,p.ee,p.aa,p.bb]
    ring
  constructor
  · intro h y hy
    let r := Patch.halfTrace e a b (F.ricci p) y
    have a := h y hy
    change F.ricci p y - r • g.tensor + Λ • g.tensor = κ • (0:Form (W)) at a
    have d : F.ricci p y = (r-Λ) • g.tensor := by
      rw [smul_zero] at a
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      have m := LinearMap.congr_fun (LinearMap.congr_fun a u) v
      simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        LinearMap.zero_apply] at m ⊢
      linarith only [m]
    have j : r = 2 * (r-Λ) := trace _ d
    rwa [show r-Λ = Λ by linarith] at d
  · intro h y hy
    rw [trace y (h _ hy),h y hy,Pi.zero_apply,smul_zero]
    module

theorem empty_smooth : (F.patch p).Smooth (0 : Field U V) := by
  intro y _ u v
  exact differentiableAt_const _

theorem empty_conserved : (F.patch p).Conserved e a b (0 : Field U V) := by
  intro y _ v
  simp [Patch.div,Patch.cov,Patch.along]

theorem vacuum_gaps (K : Constants) {α : ℝ} {s : ℕ → ℝ} (pos : 0 < α)
    (past : Tendsto s atTop (𝓝[<] (0:ℝ))) (live : F.region.Nonempty) :
    F.NineGaps p 0 K α s ↔ ∃! Λ, F.Vacuum p Λ := by
  have r := nine_gaps_law K (F.empty_smooth p) pos past live (by simp)
  simpa only [F.empty_conserved p,true_and,F.vacuum_iff] using r


end
end Radar.LocalFrame
