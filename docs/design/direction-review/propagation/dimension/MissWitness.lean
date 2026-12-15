import MeasuredFour
import Potential

/-! A negative answer asks about all multipliers. Under the
stated local assumptions it has a witness whose inequality
is checked on each direct influence. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

def Denial (X Y : ℤ × G) :=
  ∃ φ : G →+ ℝ, M.Potential φ ∧ (Y.1:ℝ)-X.1 ≤ φ (Y.2-X.2)

theorem envelope (s : M.clock.gauge.Reciprocal) (w : G) :
    ∃ φ : G →+ ℝ, (∀ x, φ x ≤ M.clock.rate x) ∧ φ w = M.clock.rate w := by
  let a := M.clock.gauge.build.position
  obtain ⟨f,h,r⟩ := supporting (a w)
  let φ : G →+ ℝ := f.toLinearMap.toAddMonoidHom.comp a + M.clock.gauge.offset s
  have a1 (x : G) : φ x = f (a x) + M.clock.gauge.drift x := rfl
  have a2 (x : G) : M.clock.rate x = ‖a x‖ + M.clock.gauge.drift x := by
    rw [M.clock.gauge.build.measured]
    exact M.clock.gauge.split x
  refine ⟨φ,fun x => ?_,?_⟩
  · rw [a1,a2]
    exact add_le_add_left (h _) _
  rw [a1,a2,r]

variable {M} {X Y : ℤ × G}
  (trace : S.Explained L) (start : (P 0 M.ref).isolated)
include trace start

theorem Denial.excludes (d : M.Denial X Y) : ¬ M.DirectTest X Y := by
  obtain ⟨φ,h,k⟩ := d
  rw [(M.forward_cost _ _).1]
  exact not_lt.mpr (k.trans (M.lower trace start h _))

theorem denial_iff (s : M.clock.gauge.Reciprocal)
    (cover : ∀ i, ∃ x, (P x M.ref).site = i)
    (send : ∀ x y, S.Direct L (P x M.ref).site (P y M.ref).site →
      Delivers L 1 (P x M.ref) (P y M.ref))
    (same : ∀ x y, (P x M.ref).site = (P y M.ref).site → P x M.ref = P y M.ref) :
    (¬ M.DirectTest X Y) ↔ M.Denial X Y := by
  refine ⟨fun h => ?_,Denial.excludes trace start⟩
  obtain ⟨φ,b,r⟩ := M.envelope s (Y.2-X.2)
  exact ⟨φ,(M.exact_potential trace start cover send same φ).mpr b,
    (not_lt.mp ((M.forward_cost _ _).1.not.mp h)).trans_eq r.symm⟩

end
end Relay.Medium
