import MaxwellObserverLaw
import SheetDials

/-! The pulse gives a singular reading when the cosmological
term vanishes. With nonzero cosmological term it fixes the three
quantities to which another spacetime must answer. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable [FiniteDimensional ℝ V] {S : Sheet g} {m : Potential} {q : (ℝ × V) → ℝ}
  {j Λ : ℝ}

theorem Solution.localLaw (p : S.Solution m q j Λ) (i : x ∈ S.zone) :
    Maxwell.LocalLaw g (S.raisedRic m x) (S.emitter q x) (2*j) Λ := by
  intro v w
  rw [S.lower_Ric]
  exact p.gravity _ i v w

theorem no_trace (S : Sheet g) (q : W → ℝ) (x : W) :
    trace ℝ (W) ((S.emitter q x).comp (S.emitter q x)) = 0 := by
  rw [S.amplitude,S.axes.beam.square,map_smul,trace_smulRight]
  simp only [S.axes.beam.1,smul_zero]

theorem Solution.trace (p : S.Solution m q j Λ) (n : S.active = 2) (i : x ∈ S.zone) :
    LinearMap.trace ℝ (W) (S.raisedRic m x) = 4*Λ := by
  obtain ⟨_,a,b,_⟩ := (S.light_iff m n _ _ _).mp (p.source i)
  rw [S.scalar,n,a,b]
  ring

theorem Solution.survey (p : S.Solution m q j Λ) (n : S.active = 2)
    (i : x ∈ S.zone) (v w : W) :
    g.tensor (S.raisedRic m x v) w =
    Λ * g.tensor v w + 2*j * stress g (S.emitter q x) v w := by
  have a := p.localLaw i v w
  rw [p.trace n i] at a
  linarith

theorem Solution.readings (p : S.Solution m q j Λ) (n : S.active = 2)
    (i : x ∈ S.zone) (t : g.tensor u u = 1) :
    stress g (S.emitter q x) u u = electricSq g (S.emitter q x) u ∧
    g.tensor (S.raisedRic m x u) u = Λ + 2*j * electricSq g (S.emitter q x) u := by
  have z : stress g (S.emitter q x) u u = electricSq g (S.emitter q x) u := by
    rw [stress_apply (p.free x i).1,S.no_trace,zero_div,zero_mul,sub_zero]
    rfl
  exact ⟨z,by rw [p.survey n i,t,mul_one,z]⟩

open Maxwell.Cone
def pulseWith (Λ : ℝ) := (Mass.fromPulse 1 smooth_flashes).make Λ

theorem pulse_law (n : S.active = 2) (a : S.Full) (Λ : ℝ) :
    S.Solution (pulseWith Λ) (S.strength flashes) 1 Λ :=
  S.make_solution (Mass.fromPulse 1 smooth_flashes) flashes one_pos n (.inr a)
    (smooth_flashes.differentiable (by simp)) (Mass.amount_rate 1 smooth_flashes.continuous)

end Sheet
end
end Radar.Optics
