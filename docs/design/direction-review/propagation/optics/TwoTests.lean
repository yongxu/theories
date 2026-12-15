import ScalarProbe
import SignalDimension
import OneIsShort

/-! Compare the handoff and field tests in one radar space.
Neither protocol supplies the physical hypotheses of the other. -/
noncomputable section
open Set Radar Radar.Maxwell
namespace Relay.Medium
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P) {a : G →+ V}

theorem two_tests [FiniteDimensional ℝ V] (comp : Comparable L P)
    (sync : M.clock.gauge.Reciprocal) (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x) (mobile : M.Freedom a) :
    ∃ g, M.Reconstruction a g ∧ (M.LeavesSignal a ↔ Survives g) ∧
      (Survives g ↔ Module.finrank ℝ (ℝ × V) = 4) := by
  obtain ⟨g,d⟩ := (M.reconstruct comp sync full size).mp mobile
  refine ⟨g,d,(M.signal_rank comp sync full size mobile).trans (survives_iff g).symm,?_⟩
  rw [survives_iff,Module.finrank_prod,Module.finrank_self]
  omega

end Relay.Medium

namespace Radar.Maxwell
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

theorem same_ruler (g : Metric V) (x : ℝ × V) :
    ruler g (1,0) x = ((Ruler.expanding V).rate x)⁻¹ := by
  simp [ruler,Ruler.expanding,Metric.tensor_apply]

include p in
theorem across_slice [FiniteDimensional ℝ V] (h : x ∈ (Ruler.expanding V).region) :
    FreeAt g (fun _ => 1) (probe g e a) x ∧
    FreeAt g (ruler g (1,0)) (probe g e a) x := by
  let t := beam_iff.mp (screen_beam p.ee ((Metric.side_iff p.ee _).mpr p.ea))
  have f : FreeAt g (fun _ => 1) (probe g e a) x :=
    t.flat ((hasDerivAt_id' _).const_add 1)
  have n := (Ruler.expanding V).positive _ h
  have d : Gradient g (ruler g (1,0)) x (-(ruler g (1,0) x) • ((1,0) : ℝ × V)) := by
    have s : 0 < 1+g.tensor (1,0) x := by simpa [Metric.tensor_apply,Ruler.expanding] using n
    refine ⟨inv_pos.mpr s,fun u => ?_⟩
    have k := ((phase g (1,0) x u).const_add 1).inv (by simpa using s.ne')
    simp only [zero_smul,add_zero] at k
    convert k using 1
    simp only [ruler,map_smul,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,← inv_pow]
    ring
  exact ⟨f,(f.change d).mpr (.inl (show g.Three from ⟨e,a,b,p⟩).spacetime)⟩

end Radar.Maxwell
end
