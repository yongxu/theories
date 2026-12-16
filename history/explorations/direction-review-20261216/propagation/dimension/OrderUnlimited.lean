import WitnessMap
import OrderLower
import Mathlib.LinearAlgebra.BilinearMap

/-! If the spatial model is infinite dimensional, subspaces of
arbitrary finite rank already realize all finite tests. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V} (g : Metric V)

def induced (S : Submodule ℝ V) : Metric S where
  dot := g.dot.compl₁₂ S.subtype S.subtype
  sym x y := g.sym x y
  square x := g.square x

def lift (S : Submodule ℝ V) (x : ℝ × S) : W := (x.1,x.2.val)

theorem plain (S : Submodule ℝ V) (x y : ℝ × S) :
    Flat x y ↔ Flat (lift S x) (lift S y) := Iff.rfl

include g in
theorem unlimited (h : ¬FiniteDimensional ℝ V) (n : ℕ) :
    Allows (Flat (V := V)) (Fin (n+1)) := by
  let I := Free.ChooseBasisIndex ℝ V
  let B := Free.chooseBasis ℝ V
  haveI : Infinite I := ⟨fun a => h (Module.Finite.of_basis B)⟩
  let j : Fin n ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  let q := B.linearIndependent.comp j j.injective
  let T := Submodule.span ℝ (range (B ∘ j))
  let b : Basis (Fin n) ℝ T := Basis.span q
  haveI : FiniteDimensional ℝ T := Module.Finite.of_basis b
  have k := (simplex (induced g T) b).restrict (finSuccEquiv n).injective
  exact ⟨_,k.map (lift T) (plain T)⟩

end
end Radar.CausalCuts
