import Timetables
import Trial
import EveryScale

/-! Test a proposed clock against sends between arbitrary actual
reference ports. The target test uses mixed ports at all sufficiently
large integer scales. No action on the real span is postulated. -/
namespace Relay.Medium
noncomputable section
open Set Radar
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P) (a : G →+ V)

def Respects (u : ℝ × V) (r : G →+ (ℝ × V)) := ∀ x y k,
  Delivers L k (P x M.ref) (P y M.ref) →
    let z := k • u + r (y-x)
    M.EventuallyCovers a z.1 z.2

/-- State this entirely with the controls on actual sites, and
the independently measured position and clock readings. -/
def Varies (v : V) :=
  ∃ (u : ℝ → ℝ × V) (r : ℝ → G →+ (ℝ × V)) (c : ℝ),
    u 0 = (1,0) ∧ (∀ x, r 0 x = (-M.clock.gauge.drift x,a x)) ∧
    (∀ s, M.Respects a (u s) (r s)) ∧ HasDerivAt u (c,v) 0 ∧
    ∀ x, DifferentiableAt ℝ (fun s => r s x) 0

def Freedom := Submodule.span ℝ {v | M.Varies a v} = ⊤

variable {a} (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
include comp sync full size

theorem respects_iff (u : ℝ × V) (r : G →+ (ℝ × V)) :
    M.Respects a u r ↔ M.clock.Passes u r := by
  constructor
  · intro h x k p
    have d := h 0 x k ((M.sends _ _ _).mpr (by simpa))
    rw [sub_zero] at d
    exact (M.eventual a comp sync full size _ _).mp d
  · intro p x y k h
    apply (M.eventual a comp sync full size _ _).mpr
    exact p _ k ((M.sends _ _ _).mp h)

theorem free_test : M.Freedom a ↔ Nonempty (Radar.Metric V) := by
  have eq : M.Freedom a ↔ M.clock.Free a := by
    simp only [Freedom,Varies,M.respects_iff comp sync full size,Travel.Free,Travel.Can]
  exact eq.trans (M.clock.free_iff a sync full size)

omit comp sync full size in
private theorem span_all (h : ∀ v, M.Varies a v) : M.Freedom a := by
  rw [Freedom,eq_top_iff]
  exact fun v _ => Submodule.subset_span (h v)

theorem all_velocities : M.Freedom a ↔ ∀ v, M.Varies a v := by
  constructor
  · intro h v
    obtain ⟨g⟩ := (M.free_test comp sync full size).mp h
    simp only [Varies,M.respects_iff comp sync full size]
    apply (M.clock.can_iff a sync full size _).mpr
    refine ⟨g.boost ((1/2:ℝ) • v),?_⟩
    rw [g.boost_drift,smul_smul]
    norm_num
  · exact M.span_all

end
end Relay.Medium
