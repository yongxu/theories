import PulseTrain

/-! Only observer events up to the final chosen
neutral return enter the tally. The equality convention keeps a
simultaneous charged return in the interval that just ended. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x : X}
  {u v : ℕ → X} {n m i j k : ℕ}

def Tally (R : X → X → Prop) (u v : ℕ → X) (m j k : ℕ) :=
  k ≤ m ∧ R (u k) (v j) ∧ (k < m → ¬R (u (k+1)) (v j))

variable (chain : ∀ {x y z : X}, R x y → R y z → R x z)
include chain

theorem Train.ordered (a : Train R D Q P x u n) (j : i ≤ k) (l : k ≤ n) :
    R (u i) (u k) :=
  before_more (R := R) chain (first_seen (a.2.2 i (j.trans l)))
    (first_seen (a.2.2 k l)) (rep_le _ j)

theorem Train.seen (a : Train R D Q P x u n) (b : Train R D Q B x v j)
    (l : k ≤ n) (h : i ≤ j) :
    Route R Q (List.replicate k P) x (v i) ↔ R (u k) (v i) :=
  ⟨(a.2.2 k l).2.2.2 _ (b.2.2 i h).1,
    deadline (R := R) chain (a.2.2 k l).2.2.1⟩

theorem Train.tally (a : Train R D Q P x u (m+1)) (b : Train R D Q B x v j)
    (end_of_run : ¬R (u (m+1)) (v j)) (h : i ≤ j) :
    CountAt R Q P B x i k ↔ Tally R u v m i k := by
  have l := b.2.2 i h
  have g := a.seen (R := R) chain b (k := m+1) le_rfl h
  have s : ¬ Route R Q (List.replicate (m+1) P) x (v i) := fun t =>
    end_of_run (chain (g.mp t) (b.ordered (R := R) chain h le_rfl))
  constructor
  · rintro ⟨y,r,z,w⟩
    have o := deadline (R := R) chain z (r.2.2 _ l.1 l.2.2.1)
    have k' : k ≤ m := le_of_not_gt fun q => s (forget (R := R) chain (rep_le P q) o)
    refine ⟨k',(a.seen (R := R) chain b (Nat.le_succ_of_le k') h).mp o,fun q t => ?_⟩
    exact w (deadline (R := R) chain
      ((a.seen (R := R) chain b (Nat.succ_le_succ k') h).mpr t) (l.2.2.2 _ r.1 r.2.1))
  rintro ⟨o,z,w⟩
  refine ⟨_,first_seen l,(a.seen (R := R) chain b (Nat.le_succ_of_le o) h).mpr z,?_⟩
  rcases o.eq_or_lt with rfl|r
  · exact s
  exact fun t => w r ((a.seen (R := R) chain b (Nat.succ_le_succ o) h).mp t)

end Counting
end
end Radar.Radiation.Signal
