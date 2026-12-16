import RatioTest
import OrderDimension

/-! Choose one common scale for all tests and all anchors. The
order answers persist at every sufficiently large scale. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V}

open Filter Topology
variable {X : Type*} {R : X → X → Prop} {f : X → ℝ × V} [Finite I]

theorem realized (read : ∀ u v, R u v ↔ Early (f u) (f v))
    {a : (ℝ × V) → ℕ → X}
    (sample : ∀ x, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • f (a x n)) atTop (𝓝 x))
    (h : Strict p) : ∀ᶠ n in atTop, Splits R (fun i => a (p i) n) := by
  classical
  unfold Splits
  rw [eventually_all]
  intro A
  obtain ⟨y,z,r⟩ := h A
  have t : ∀ᶠ n in atTop, ∀ i, (R (a (p i) n) (a y n) ↔ i ∈ A) ∧
      (R (a z n) (a (p i) n) ↔ i ∈ A) := by
    rw [eventually_all]
    intro i
    filter_upwards [ratio_test read (sample (p i)) (sample y) (r i).1.1,
      ratio_test read (sample z) (sample (p i)) (r i).2.1] with n b c
    exact ⟨b.trans (r i).1.2,c.trans (r i).2.2⟩
  filter_upwards [t] with n b using ⟨⟨_,fun i => (b i).1⟩,⟨_,fun i => (b i).2⟩⟩

theorem sample_iff (read : ∀ u v, R u v ↔ Early (f u) (f v)) (rich : Samples f) :
    Allows R I ↔ Allows (Flat (V := V)) I := by
  refine ⟨fun h => convention.mp (h.map f read),?_⟩
  choose a d using rich
  rintro ⟨p,h⟩
  obtain ⟨n,r⟩ := (realized read d (from_flat h)).exists
  exact ⟨_,r⟩

theorem sample_exact (read : ∀ u v, R u v ↔ Early (f u) (f v))
    (rich : Samples f) (n : ℕ) :
    Exact R n ↔ Exact (Flat (V := V)) n := by
  rw [Exact,Exact,sample_iff read rich,sample_iff read rich]

end
end Radar.CausalCuts
