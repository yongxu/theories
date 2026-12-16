import ReturnTest
import TraceEstimate

/-! A directional eraser made of finitely many actual
settings. In odd dimension each nontrivial setting fixes one
axis and reverses its orthogonal complement. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

namespace Test
variable {T : Test V P}
local notation "D" => (Module.finrank ℝ V)

def Flip (T : Test V P) := ∃ a : P, ∀ x, T.port a x = -x

def Poles (T : Test V P) (g : Metric V) :=
  ∀ u, g.dot u u = 1 → ∃ a : P, ∀ x, T.port a x = (2*g.dot u x) • u - x

structure Settings (T : Test V P) (g : Metric V) : Prop where
  flip : Even D ∨ D = 1 → T.Flip
  poles : Odd D → T.Poles g

theorem Flip.erases (h : T.Flip) : ∃ a : Fin 1 → P, T.Erases 1 a := by
  obtain ⟨a,w⟩ := h
  exact ⟨fun _ => a,fun x => by simp [w]⟩

theorem Stable.no_flip (c : T.Stable ε) (h : T.Contrast ε) : ¬T.Flip := by
  intro f
  obtain ⟨_,b⟩ := f.erases
  exact (by norm_num : ¬ 5*1 < 3*1) (c.rare h b (by decide))

variable [FiniteDimensional ℝ V]

theorem frame (g : Metric V) :
    ∃ f : Fin D → V, (∀ i, g.dot (f i) (f i) = 1) ∧
      ∀ x, ∑ i, g.dot (f i) x • f i = x := by
  letI := g.spaceProduct
  let a := stdOrthonormalBasis ℝ V
  exact ⟨a,fun i => by rw [g.square,a.orthonormal.1 i,one_pow],a.sum_repr'⟩

theorem Poles.erases (p : T.Poles g) (m : 2 ≤ D) : ∃ a : Fin D → P, T.Erases (D-2) a := by
  obtain ⟨f,b,c⟩ := frame g
  choose a e using fun i => p (f i) (b i)
  refine ⟨a,fun x => ?_⟩
  have y : ∑ i, (2*g.dot (f i) x) • f i = (2:ℝ) • x := by
    simp only [mul_smul,← Finset.smul_sum,c]
  simp only [e,Finset.sum_sub_distrib,y,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub m,Nat.cast_ofNat]
  module

theorem dimension (b : T.Settings g) (c : T.Stable ε) (h : T.Contrast ε) : D = 3 := by
  have n := c.no_flip h
  have o : Odd D := Nat.not_even_iff_odd.mp fun e => n (b.flip (.inl e))
  have z : D ≠ 1 := fun e => n (b.flip (.inr e))
  have l : 2 < D := by obtain ⟨j,k⟩ := o;omega
  obtain ⟨_,q⟩ := (b.poles o).erases l.le
  have w := c.rare h q (by omega)
  obtain ⟨j,k⟩ := o
  omega

end Test

end
end Radar.Carrier
