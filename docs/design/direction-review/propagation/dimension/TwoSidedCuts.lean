import Coordinates

/-! Test a finite family by possible causal comparisons. No
simultaneity, common emission point or inertial observer is
part of the test. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

def Splits {X : Type*} (R : X → X → Prop) (p : I → X) :=
  ∀ A : Set I, (∃ y, ∀ i, R (p i) y ↔ i ∈ A) ∧
    (∃ z, ∀ i, R z (p i) ↔ i ∈ A)

def Allows {X : Type*} (R : X → X → Prop) (I : Type*) :=
  ∃ p : I → X, Splits R p

theorem Splits.restrict {X : Type*} {R : X → X → Prop} {p : I → X}
    (h : Splits R p) {J : Type*} {a : J → I} (inj : Function.Injective a) :
    Splits R (p ∘ a) := by
  intro B
  obtain ⟨⟨u,r⟩,⟨v,t⟩⟩ := h (a '' B)
  exact ⟨⟨u,fun i => (r _).trans (inj.mem_set_image)⟩,
    ⟨v,fun i => (t _).trans (inj.mem_set_image)⟩⟩

def Flat (x y : W) := Future (y-x)

theorem trans {x y z : ℝ × V} (u : Flat x y) (v : Flat y z) : Flat x z := by
  have h := Future.mix zero_le_one zero_le_one v u
  simpa [Flat] using h

theorem Splits.apart (h : Splits Flat p) {i j} (ne : i ≠ j) : ¬Flat (p i) (p j) := by
  obtain ⟨y,r⟩ := (h {j}).1
  intro b
  exact ne ((r i).mp (trans b ((r j).mpr rfl)))

def sq (z : W) := g.lorentz z z

theorem outside {x y : ℝ × V} (a : ¬ Flat x y) (b : ¬ Flat y x) :
    sq g (y-x) < 0 := by
  by_contra! e
  rcases le_total 0 (y-x).1 with h|h
  · exact a ((g.future_iff _).mpr ⟨h,e⟩)
  apply b
  apply (g.future_iff _).mpr
  rw [← neg_sub]
  exact ⟨neg_nonneg.mpr h,by simpa only [sq,Metric.lorentz,Prod.fst_neg,
    Prod.snd_neg,map_neg,LinearMap.neg_apply,neg_neg,neg_mul_neg] using e⟩

end
end Radar.CausalCuts
