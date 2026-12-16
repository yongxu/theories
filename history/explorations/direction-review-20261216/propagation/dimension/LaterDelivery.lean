import EveryRepeat

/-! If a full positive-scale table passes once and no such
table can recur, at least one rejection becomes a permanent
acceptance. With a symmetric rate both clocks agree on that cell. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

variable {J : Type*} [Finite J] {p : J → ℤ × G} {y z : Set J → ℤ × G}

theorem accepted_later (ok : Table M.SendsBefore p y z 1)
    (short : ¬ Recurs M.SendsBefore J) :
    ∃ (A : Set J) (i : J), i ∉ A ∧ (M.DirectTest (p i) (y A) ∨ M.DirectTest (z A) (p i)) := by
  by_contra! all
  apply short
  rw [M.send_table.1]
  refine ⟨p,fun A => ⟨⟨y A,fun i => ?_⟩,⟨z A,fun i => ?_⟩⟩⟩
  · exact ⟨fun h => Classical.byContradiction fun n => (all A i n).1 h,
      fun iA => ⟨1,by decide,(ok A i).1.mpr iA⟩⟩
  exact ⟨fun h => Classical.byContradiction fun n => (all A i n).2 h,
    fun iA => ⟨1,by decide,(ok A i).2.mpr iA⟩⟩

def BothLater (X Y : ℤ × G) :=
  ∀ᶠ m in atTop, M.SendsBefore X Y m ∧ M.ReturnsBefore X Y m

def Broken {J : Type*} (p : J → ℤ × G) (y z : Set J → ℤ × G) :=
  ∃ (A : Set J) (i : J), i ∉ A ∧ (M.BothLater (p i) (y A) ∨ M.BothLater (z A) (p i))

theorem broken (even : ∀ x, M.clock.rate x = M.clock.gauge.radar.time x)
    (ok : Table M.SendsBefore p y z 1) (short : ¬ Recurs M.SendsBefore J) :
    M.Broken p y z := by
  have later (X Y) (a : M.DirectTest X Y) : M.BothLater X Y := by
    apply ((M.forward_cost X Y).2 a).and
    apply (M.round_cost X Y).2
    rw [(M.round_cost X Y).1,← even]
    exact (M.forward_cost X Y).1.mp a
  obtain ⟨A,i,n,k⟩ := M.accepted_later ok short
  exact ⟨A,i,n,k.imp (later _ _) (later _ _)⟩

end
end Relay.Medium
