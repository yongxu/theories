import FromEnergy
import Constitutive

/-! Superpose solutions with a common light direction. A
scalar modulation is allowed to vary along the normal covector
of the front. Neither the field nor its amplitude must be constant. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {H : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

theorem Skew.plus {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)} (t : Skew g A) (u : Skew g B) :
    Skew g (A+B) := by
  intro y v
  simp only [LinearMap.add_apply,map_add,t y,u y]
  ring

theorem Closed.plus (s : Closed g P) (z : Closed g Q) :
    Closed g (fun v => P v + Q v) := by
  intro u v w
  simp only [LinearMap.add_apply,map_add]
  linarith [s u v w,z u v w]

variable [FiniteDimensional ℝ V]

theorem Mode.plus {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)} (t : Mode g k A) (u : Mode g k B) :
    Mode g k (A+B) := by
  refine ⟨t.1.plus u.1,cyclic.mpr ?_,(transverse (t.1.plus u.1)).mpr ?_⟩
  · intro v y w
    simp only [LinearMap.add_apply,map_add]
    linear_combination cyclic.mp t.2.1 v y w + cyclic.mp u.2.1 v y w
  rw [LinearMap.add_apply,(transverse t.1).mp t.2.2,(transverse u.1).mp u.2.2,add_zero]

theorem solved (d : Gradient g r x b) (s : Skew g (F x)) (t : Partial F x P) (w : Closed g P)
    (u : ∀ v, trace ℝ (W) (P v) + ((Module.finrank ℝ (W) : ℝ)-4)*g.tensor b (F x v) = 0) :
    FreeAt g r F x := by
  refine ⟨d.1,s,_,t.revise d,revised_closed b s _ w,fun v => ?_⟩
  rw [source s,u,mul_zero]

theorem FreeAt.plus (p : FreeAt g r F x) (q : FreeAt g r H x) (d : Gradient g r x b) :
    FreeAt g r (F+H) x := by
  obtain ⟨P,t,w,m⟩ := rules p d
  obtain ⟨Q,u,z,n⟩ := rules q d
  refine solved d (p.2.1.plus q.2.1) (P := fun v => P v + Q v) ?_ (w.plus z) ?_
  · intro i j
    exact (t i j).add (u i j)
  intro v
  simp only [Pi.add_apply,LinearMap.add_apply,map_add]
  linear_combination m v + n v

theorem lit_iff :
    Lit g r F x k ↔ FreeAt g r F x ∧ Along g k (F x) := by
  unfold Lit Along
  exact ⟨fun h => ⟨h.1,(actual_flux h.1.1 h.1.2.1 h.2.1 h.2.2.1).mp h.2.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,(actual_flux h.1.1 h.1.2.1 h.2.1 h.2.2.1).mpr h.2⟩⟩

theorem Lit.plus (p : Lit g r F x k) (q : Lit g r H x k) (d : Gradient g r x b) :
    Lit g r (F+H) x k := by
  rw [lit_iff] at p q ⊢
  exact ⟨p.1.plus q.1 d,p.2.1,p.2.2.1,p.2.2.2.plus q.2.2.2⟩

theorem Lit.modulate {f : (ℝ × V) → ℝ} {a : ℝ} (p : Lit g r F x k) (d : Gradient g r x b)
    (h : ∀ u, HasDerivAt (fun t : ℝ => f (x+t • u)) (a*g.tensor k u) 0) :
    Lit g r (weight F f) x k := by
  rw [lit_iff] at p ⊢
  have v := p.2.2.2
  have m := v.scale a
  refine ⟨?_,p.2.1,p.2.2.1,v.scale (f x)⟩
  obtain ⟨P,t,w,q⟩ := rules p.1 d
  have y : Closed g (fun v => f x • P v) := by
    intro u v z
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
    linear_combination f x * w u v z
  refine solved d (v.1.scale (f x)) (P := fun u => f x • P u + symbol g k (a • F x) u)
    ?_ (y.plus m.2.1) ?_
  · intro u z
    have i := (h u).smul (t u z)
    simp only [zero_smul,add_zero] at i
    convert i using 1
    simp only [LinearMap.add_apply,LinearMap.smul_apply,symbol,smulRight_apply,smul_smul,mul_comm]
  intro u
  rw [map_add,map_smul,m.2.2 u,add_zero,weight,LinearMap.smul_apply,map_smul,smul_eq_mul,
    smul_eq_mul]
  linear_combination f x * q u

end
end Radar.Maxwell
