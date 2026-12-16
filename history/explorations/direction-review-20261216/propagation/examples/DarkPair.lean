import DarkBalance

/-! Agreement on the whole lit region and all causal comparisons
fails to replace a conservation law on the earlier open half.
The same coupling works for both sets of light tests. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

omit [FiniteDimensional ℝ V] in
theorem switched (i : x ∈ S.zone) : S.strength glow x ≠ 0 ↔ 0 < S.α x := by
  constructor
  · intro l
    exact lt_of_not_ge fun h => l (off S i h).2.2
  intro l
  exact (mul_pos (expNegInvGlue.pos_of_pos l) (S.positive i)).ne'

theorem hidden (i : x ∈ S.zone) (past : S.α x < 0) (future : Future v)
    (unit : g.tensor v v = 1) :
    (alternative S).compare.factor g x < 1 ∧ S.matter (S.strength glow) x v v = 0 ∧
    0 < data S x v v := by
  have a := earlier S i past
  have r : ((alternative S).rate x)⁻¹ < 1 := by
    simpa using (inv_lt_inv₀ ((alternative S).pos x) one_pos).mpr a
  rw [LocalFrame.Units.factor,S.matter_eq,(off S i past.le).2.2,values]
  refine ⟨?_,by simp,?_⟩
  · simpa using pow_lt_pow_left₀ r (inv_pos.mpr ((alternative S).pos x)).le (by decide : 2 ≠ 0)
  rw [← sq]
  exact mul_pos (added S i past) (sq_pos_of_ne_zero (S.phase_ne_zero future unit))

theorem common (i : x ∈ S.zone) (day : 0 ≤ S.α x) :
    (∀ u, (alternative S).compare.matrix x u = u) ∧
    S.emitter (amp S) x = S.emitter (S.strength glow) x ∧ data S x =
      S.matter (S.strength glow) x := by
  have eq : S.emitter (amp S) x = S.emitter (S.strength glow) x := by
    simp only [Sheet.emitter,wave,Sheet.arm,same S i day]
  refine ⟨fun u => ?_,eq,congrArg (stress g) eq⟩
  rw [LocalFrame.Units.change,later S i day,inv_one,one_smul]

theorem failure (n : S.active = 2) (K : Horizon.Constants) (c : K.coupling = 2) :
    let A := alternative S
    S.Solution start (S.strength glow) 1 0 ∧
    (∃ y ∈ S.zone, S.strength glow y ≠ 0) ∧
    (∀ y z, LocalFrame.Joined S.zone ((S.frame start).causal g) y z ↔
      LocalFrame.Joined S.zone (A.frame.causal g) y z) ∧ A.compare.SameCones g ∧
    A.frame.Chosen p (data S) K ∧
    (∀ y ∈ S.zone, S.strength glow y ≠ 0 → ∀ u, A.compare.matrix y u = u ∧
      data S y u u = S.matter (S.strength glow) y u u) ∧
    ¬ A.compare.Calibrated g ∧ ¬ (A.frame.patch p).Conserved e a b (data S) := by
  have full := (S.all_four n).mpr (show g.Three from ⟨e,a,b,p⟩).spacetime
  have f : Future ((1,0) : W) := by simp [Future]
  have z := S.at_positive (-1) one_pos
  have t : S.α (S.pointAt (-1) 1) < 0 := by rw [S.at_phase];norm_num
  have y := S.at_positive 1 one_pos
  have lit := (switched S y).mpr (by rw [S.at_phase];exact one_pos)
  refine ⟨solution S n,⟨_,y,lit⟩,(alternative S).paths g,(alternative S).comparison g,passes S p full n K c,
    ?_,fun h => (hidden S z t f g.clock_unit).1.ne (h.tick _ z),?_⟩
  · intro y j l u
    obtain ⟨d,_,r⟩ := common S j (((switched S j).mp l).le)
    exact ⟨d u,by rw [r]⟩
  intro h
  exact t.not_ge ((detected S p full n z f g.clock_unit).mp (h _ z _))

end Dark
end
end Radar.Optics
