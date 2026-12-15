import ScalarProbe

/-! Recover ordinary derivatives from the field equations at a
point, instead of assuming a second differentiability hypothesis.
Only positivity at the event and differentiability along each
coordinate line are needed for the local division. -/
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

def raw (g : Metric V) (b : W) (s : ℝ) (A : (Op)) (Q : (ℝ × V) → (Op)) (v : W) :=
  s^2 • Q v - extra g b A v

theorem Data.partial (p : Data g r F x Q) (d : Gradient g r x b) :
    Partial F x (raw g b (r x) (F x) Q) := by
  obtain ⟨C,h,w⟩ := p
  rw [d.unique h] at w
  intro u v
  have a := ((d.2 u).pow 2).smul (w u v)
  have pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < r (x+t • u) :=
    (d.2 u).continuousAt.eventually (lt_mem_nhds (by simpa using d.1))
  have m := a.congr_of_eventuallyEq (f₁ := fun t : ℝ => F (x+t • u) v) (by
    filter_upwards [pos] with t ht
    change F (x+t • u) v = r (x+t • u)^2 • (r (x+t • u)^2)⁻¹ • F (x+t • u) v
    rw [smul_inv_smul₀ (pow_ne_zero 2 ht.ne')])
  simp only [Pi.pow_apply,zero_smul,add_zero] at m
  convert m using 1
  rw [raw,LinearMap.sub_apply,LinearMap.smul_apply,extra_apply]
  have linear (z : W) (s : ℝ) : correction g b u (s • z) = s • correction g b u z := by
    simp only [correction,map_smul,smul_eq_mul]
    module
  have n := pow_ne_zero 2 d.1.ne'
  simp only [raised,LinearMap.smul_apply,linear,smul_add,smul_sub,smul_inv_smul₀ n]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have eq : (2:ℝ)*r x*(r x*g.tensor b u) = 2*g.tensor b u*(r x)^2 := by ring
  rw [eq,← smul_smul (2*g.tensor b u) ((r x)^2),smul_inv_smul₀ n]
  module

theorem rules [FiniteDimensional ℝ V] (h : FreeAt g r F x) (d : Gradient g r x b) :
    ∃ P, Partial F x P ∧ Closed g P ∧
      ∀ v, trace ℝ (W) (P v) + ((Module.finrank ℝ (W) : ℝ)-4) *
        g.tensor b (F x v) = 0 := by
  obtain ⟨_,z,Q,t,u,w⟩ := h
  have p := t.partial d
  let R := raw g b (r x) (F x) Q
  rw [t.unique d (p.revise d)] at u w
  have nz := inv_ne_zero (pow_ne_zero 2 d.1.ne')
  refine ⟨R,p,?_,fun v => ?_⟩
  · intro v y l
    change Closed g (revised g b (r x) (F x) R) at u
    have f := u v y l
    have e := extra_closed b z v y l
    simp only [revised,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,smul_eq_mul] at f
    apply (mul_eq_zero.mp (show (r x ^ 2)⁻¹ * (g.tensor (R y v) l +
      g.tensor (R l y) v + g.tensor (R v l) y) = 0 from ?_)).resolve_left nz
    linear_combination f - (r x ^ 2)⁻¹ * e
  · have f := w v
    rw [source z] at f
    exact (mul_eq_zero.mp f).resolve_left nz

end
end Radar.Maxwell
