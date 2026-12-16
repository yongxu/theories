import TwoSidedCuts

/-! The witnesses transport along any map preserving and
reflecting the observed relation. No surjectivity is needed. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V}

variable {X Y : Type*} {R : X → X → Prop} {T : Y → Y → Prop}

theorem Splits.map {q : I → X} (h : Splits R q) (f : X → Y)
    (s : ∀ x y, R x y ↔ T (f x) (f y)) : Splits T (f ∘ q) := by
  intro A
  obtain ⟨⟨y,u⟩,⟨z,v⟩⟩ := h A
  exact ⟨⟨f y,fun i => (s _ _).symm.trans (u i)⟩,⟨f z,fun i => (s _ _).symm.trans (v i)⟩⟩

theorem Allows.map (h : Allows R I) (f : X → Y)
    (s : ∀ x y, R x y ↔ T (f x) (f y)) : Allows T I :=
  let ⟨_,p⟩ := h
  ⟨_,p.map f s⟩

theorem Allows.mono {n m : ℕ} (h : Allows R (Fin m)) (p : n ≤ m) :
    Allows R (Fin n) := by
  obtain ⟨_,q⟩ := h
  exact ⟨_,q.restrict (a := Fin.castLE p) (fun _ _ e => Fin.ext (congrArg (fun i : Fin m => i.val) e))⟩

def Exact (R : X → X → Prop) (n : ℕ) :=
  Allows R (Fin n) ∧ ¬ Allows R (Fin (n+1))

end
end Radar.CausalCuts
