import TwoSidedCuts

/-! Use both a receiver for a set and an emitter for its
complement. Their squared intervals give strictly opposite signs. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

def contrast (y z x : W) := sq g (y-x) - sq g (x-z)

structure Opposite (p : I → W) (A : Set I) (y z : W) : Prop where
  later : ∀ i ∈ A, (p i).1 ≤ y.1
  earlier : ∀ i ∉ A, z.1 ≤ (p i).1
  pos : ∀ i ∈ A, 0 < contrast g y z (p i)
  neg : ∀ i ∉ A, contrast g y z (p i) < 0

theorem Splits.opposite (h : Splits Flat p) (A : Set I)
    (a : A.Nonempty) (b : Aᶜ.Nonempty) : ∃ y z, Opposite g p A y z := by
  obtain ⟨y,r⟩ := (h A).1
  obtain ⟨z,s⟩ := (h Aᶜ).2
  refine ⟨y,z,?_,?_,?_,?_⟩
  · exact fun i j => sub_nonneg.mp ((g.future_iff _).mp ((r i).mpr j)).1
  · exact fun i j => sub_nonneg.mp ((g.future_iff _).mp ((s i).mpr j)).1
  · intro i j
    have u : ¬ Flat z (p i) := fun t => (s i).mp t j
    obtain ⟨k,w⟩ := b
    have q : ¬ Flat (p i) z := fun e => h.apart
      (show i ≠ k from fun eq => w (eq ▸ j)) (trans e ((s k).mpr w))
    exact sub_pos.mpr ((outside g u q).trans_le ((g.future_iff _).mp ((r i).mpr j)).2)
  intro i j
  have u : ¬ Flat (p i) y := fun t => j ((r i).mp t)
  obtain ⟨k,w⟩ := a
  have q : ¬ Flat y (p i) := fun e => h.apart
    (show k ≠ i from fun eq => j (eq ▸ w)) (trans ((r k).mpr w) e)
  exact sub_neg.mpr ((outside g u q).trans_le ((g.future_iff _).mp ((s i).mpr j)).2)

end
end Radar.CausalCuts
