import CountChoice
import PastRoutes

/-! Truncation at a later reception keeps every
round-trip count. It suffices that the neutral return itself be
in the record. A missing charged return requires no future data. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X : Type*} {R : X → X → Prop} {Q P B : Set X} {x y z : X}
  {n j p q r : ℕ}

variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

theorem past_rounds (a : R y z) (P : Set X) (n : ℕ) :
    let C := pastOf R z
    Route R (C Q) (List.replicate n (C P)) x y ↔ Route R Q (List.replicate n P) x y := by
  simpa only [List.map_replicate] using cuts (R := R) (Q := Q) (x := x) chain a
    (List.replicate n P)

theorem CountAt.inside (a : CountAt R Q P B x j n)
    (m : Route R Q (List.replicate j B) x z) (i : z ∈ Q) :
    let C := pastOf R z
    CountAt R (C Q) (C P) (C B) x j n := by
  obtain ⟨y,k,l,u⟩ := a
  have g := k.2.2 _ i m
  have t := past_rounds (R := R) (Q := Q) (x := x) chain g
  refine ⟨y,⟨⟨k.1,g⟩,(t B j).mpr k.2.1,?_⟩,(t P n).mpr l,fun h => u ((t P _).mp h)⟩
  intro v c b
  exact k.2.2 v c.1 ((past_rounds (R := R) chain c.2 B j).mp b)

theorem Record.inside (a : Record R Q P B x j p q r)
    (m : Route R Q (List.replicate (3*j) B) x z) (i : z ∈ Q) :
    let C := pastOf R z
    Record R (C Q) (C P) (C B) x j p q r := by
  have v (k : ℕ) (l : k ≤ 3*j) := forget (R := R) chain (rep_le B l) m
  exact ⟨a.1.inside (R := R) chain (v j (by omega)) i,
    a.2.1.inside (R := R) chain (v (2*j) (by omega)) i,
    a.2.2.inside (R := R) chain m i⟩

theorem Survey.inside {s : ℝ} (a : Survey R Q P B x s n)
    (m : Route R Q (List.replicate (3*n) B) x z) (i : z ∈ Q) :
    let C := pastOf R z
    Survey R (C Q) (C P) (C B) x s n := by
  refine ⟨a.1,fun j h => ?_⟩
  obtain ⟨p,q,r,k,u⟩ := a.2 _ h
  have v := forget (R := R) chain (rep_le B (Nat.mul_le_mul_left 3 h.2)) m
  exact ⟨p,q,r,k.inside (R := R) chain v i,u⟩

end Counting
end
end Radar.Radiation.Signal
