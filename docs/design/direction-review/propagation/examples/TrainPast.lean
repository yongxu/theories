import TrainPair

/-! Causality puts every direct reflection of a
completed pulse history inside any later observer cutoff. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Counting
variable {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x y z : X}
  {s : ℝ} {N n i j p q r : ℕ}
variable (chain : ∀ {u v w : X}, R u v → R v w → R u w)
include chain

variable (light : ∀ {u v}, D u v → R u v)
include light

theorem past_rays {L : List (Set X)} (b : Rays D Q L x y) (h : R y z) :
    let C := pastOf R z
    R x z ∧ Rays D (C Q) (L.map C) x y := by
  induction L generalizing x with
  | nil =>
    change x = y at b
    exact ⟨b.symm ▸ h,b⟩
  | cons M L ih =>
    obtain ⟨a,i,⟨v,j,k,l⟩,b⟩ := b
    obtain ⟨q,t⟩ := ih b
    have r := chain (light l) q
    exact ⟨chain (light k) r,_,⟨i,q⟩,⟨v,⟨j,r⟩,k,l⟩,t⟩

theorem first_kept (b : First R D Q (List.replicate n P) x y) (h : R y z) :
    let C := pastOf R z
    First R D (C Q) (List.replicate n (C P)) x y := by
  have k := (past_rays (R := R) (D := D) chain light b.2.1 h).2
  rw [List.map_replicate] at k
  refine ⟨⟨b.1,h⟩,k,(past_rounds (R := R) chain h P n).mpr b.2.2.1,?_⟩
  intro u i g
  exact b.2.2.2 _ i.1 ((past_rounds (R := R) chain i.2 P n).mp g)

theorem Train.inside {u : ℕ → X} (a : Train R D Q P x u n) (h : R (u n) z) :
    let C := pastOf R z
    Train R D (C Q) (C P) x u n := by
  have q (i : ℕ) (k : i ≤ n) := chain (a.ordered (R := R) chain k le_rfl) h
  refine ⟨a.1,fun i k => ?_,fun i l =>
    first_kept (R := R) (D := D) chain light (a.2.2 i l) (q _ l)⟩
  obtain ⟨⟨v,j,r,t⟩,m⟩ := a.2.1 i k
  exact ⟨⟨v,⟨j,chain (light t) (q _ k)⟩,r,t⟩,m⟩

theorem cut_pair {u v : ℕ → X} {m : ℕ}
    (a : Train R D Q P x u (m+1)) (b : Train R D Q B x v n)
    (r : R (u m) (v n)) (o : ¬R (u (m+1)) (v n))
    (i : R (u (m+1)) z) (j : R (v n) z) :
    let C := pastOf R z
    Pair R D (C Q) (C P) (C B) x n m := by
  have g := a.inside (R := R) (D := D) chain light i
  have k := b.inside (R := R) (D := D) chain light j
  exact ⟨u,v,g,k,r,o,fun _ l _ => g.tally (R := R) chain k o l⟩

end Counting
end
end Radar.Radiation.Signal
