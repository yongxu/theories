import TwoSidedCuts

/-! With finitely many anchors, moving only the two testing
events a little makes every answer strict. This works for either
consistent convention on the light cone. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V}

open Filter Topology

def lead (x y : W) := (y-x).1 - ‖(y-x).2‖
def Early (x y : W) := 0 < lead x y

def Strict (p : I → W) :=
  ∀ A : Set I, ∃ y z, ∀ i, (lead (p i) y ≠ 0 ∧ (Early (p i) y ↔ i ∈ A)) ∧
    (lead z (p i) ≠ 0 ∧ (Early z (p i) ↔ i ∈ A))

theorem flat_iff (x y : W) : Flat x y ↔ 0 ≤ lead x y := sub_nonneg.symm

theorem Strict.flat (h : Strict p) : Splits Flat p := by
  intro A
  obtain ⟨y,z,a⟩ := h A
  have q (x y : W) (d : lead x y ≠ 0) : Flat x y ↔ Early x y :=
    (flat_iff x y).trans ⟨fun h => h.lt_of_ne d.symm,le_of_lt⟩
  exact ⟨⟨y,fun i => (q _ _ (a i).1.1).trans (a i).1.2⟩,
    ⟨z,fun i => (q _ _ (a i).2.1).trans (a i).2.2⟩⟩

theorem Strict.early (h : Strict p) : Splits Early p := by
  intro A
  obtain ⟨y,z,a⟩ := h A
  exact ⟨⟨y,fun i => (a i).1.2⟩,⟨z,fun i => (a i).2.2⟩⟩

def change (y : W) (t : ℝ) : W := (y.1+t,y.2)

theorem later (x y : W) (t : ℝ) : lead x (change y t) = lead x y + t := by
  simp only [lead,change,Prod.fst_sub,Prod.snd_sub]
  ring

theorem sooner (x y : W) (t : ℝ) : lead (change x (-t)) y = lead x y + t := by
  simp only [lead,change,Prod.fst_sub,Prod.snd_sub]
  ring

theorem shift {R : (W) → (W) → Prop} [Finite I] (h : Splits R p)
    {f : ℝ → ℝ} (r : ∀ x y, ∀ᶠ t in 𝓝[>] (0:ℝ), lead x y + f t ≠ 0 ∧
      (0 < lead x y + f t ↔ R x y)) : Strict p := by
  intro A
  obtain ⟨⟨y,a⟩,⟨z,b⟩⟩ := h A
  obtain ⟨t,u,v⟩ := ((eventually_all.mpr (fun i => r (p i) y)).and
    (eventually_all.mpr (fun i => r z (p i)))).exists
  refine ⟨change y (f t),change z (-f t),fun i => ?_⟩
  rw [Early,Early,later,sooner]
  exact ⟨⟨(u i).1,(u i).2.trans (a i)⟩,⟨(v i).1,(v i).2.trans (b i)⟩⟩

end
end Radar.CausalCuts
