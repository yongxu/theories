import OperationalTest
import Bearing
import Reusable
import Coordinates
import ClockScale
import Standard

/-! The local chain in one statement. The same readout space is
used for every step. Keep transmission, calibration and the two
dimension tests logically separate. -/
namespace Relay.Medium
noncomputable section
open Set Radar
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P) (a : G →+ V)

def Readable (F : Chart V) := ∃ r : G →+ (ℝ × V),
  M.Respects a (F.act (1,0)) r ∧
  ∀ x, F.act (0,a x) = M.clock.gauge.drift x • F.act (1,0) + r x

structure Reconstruction (g : Radar.Metric V) : Prop where
  unique : ∀ h : Radar.Metric V, g.dot = h.dot
  cone : ∀ z : ℝ × V, M.EventuallyCovers a z.1 z.2 ↔ 0 ≤ z.1 ∧ 0 ≤ g.tensor z z
  readings : ∀ F : Chart V, M.Readable a F
  index : ∀ u v : ℝ × V, M.EventuallyCovers a u.1 u.2 → 0 < g.tensor u u →
    g.tensor u v = 0 → v ≠ 0 → g.tensor v v < 0
  turn : g.Remembers ↔ g.ReadsBearing
  rank : g.Remembers ↔ Module.finrank ℝ V = 3
  four : g.Remembers ∨ g.ReadsBearing → g.Three ∧ Module.finrank ℝ (ℝ × V) = 4
  changes : ∀ v (p : g.dot v v < 1), g.straight (g.standard p) ∧
    (∀ F : Chart V, g.straight F → F.act (1,0) = g.change v (1,0) →
      ∀ z, F.act z = g.change v z)

variable {a} (comp : Comparable L P) (sync : M.clock.gauge.Reciprocal)
    (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
include comp sync full size

theorem readable (F : Chart V) : M.Readable a F := by
  let r : G →+ (ℝ × V) := {
    toFun := fun x => F.act (0,a x) - M.clock.gauge.drift x • F.act (1,0)
    map_zero' := by simp [Gauge.drift]; exact map_zero F.act
    map_add' := by
      intro x y
      rw [map_add,M.clock.gauge.reciprocal_iff.mp sync,add_smul,
        show ((0,a x+a y):ℝ × V) = (0,a x)+(0,a y) by simp,map_add]
      abel }
  have eq (x) : F.act (0,a x) = M.clock.gauge.drift x • F.act (1,0) + r x := by
    dsimp only [r,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    abel
  exact ⟨r,(M.respects_iff comp sync full size _ _).mpr
    ((M.clock.pass_iff sync full size).mpr ⟨F,rfl,eq⟩),eq⟩

theorem reconstruct : M.Freedom a ↔ ∃ g : Radar.Metric V, M.Reconstruction a g := by
  rw [M.free_test comp sync full size]
  refine ⟨?_,fun ⟨g,_⟩ => ⟨g⟩⟩
  rintro ⟨g⟩
  refine ⟨g,g.determined,fun z =>
    (M.eventual a comp sync full size z.1 z.2).trans (g.future_iff z),
    M.readable comp sync full size,fun u v h t =>
    g.oriented.index_one (v := v) ((M.eventual a comp sync full size _ _).mp h) t,
    Metric.remembers_iff.trans Metric.bearing_iff.symm,
    Metric.remembers_iff.trans Metric.rank_iff,?_,?_⟩
  · intro h
    have t : g.Three := h.elim Metric.remembers_iff.mp Metric.bearing_iff.mp
    exact ⟨t,t.spacetime⟩
  · exact fun _ p => ⟨g.standard_straight p,fun _ h eq => h.unique (g.standard_straight p) eq⟩

omit full size in
theorem from_clocks : M.Freedom M.clock.gauge.build.position ↔
    ∃ g : Radar.Metric M.clock.gauge.build.carrier, M.Reconstruction M.clock.gauge.build.position g :=
  M.reconstruct comp sync M.clock.gauge.build.generating M.clock.gauge.build.measured

end
end Relay.Medium
