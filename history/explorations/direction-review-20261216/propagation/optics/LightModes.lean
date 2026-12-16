import FieldSource

/-! Determine the characteristic amplitudes from the two Maxwell
equations, before choosing the dimension. k is a phase normal
with its index raised. Amplitudes differing by a multiple of k
give exactly the same alternating field. -/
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

def symbol (g : Metric V) (k : W) (A : (Op)) (v : W) : (Op) :=
  (g.tensor k).smulRight (A v)

def Mode [FiniteDimensional ℝ V] (g : Metric V) (k : W) (A : (Op)) :=
  Skew g A ∧ Closed g (symbol g k A) ∧ Silent (symbol g k A)

def polar (g : Metric V) (k a : W) : (Op) :=
  (g.tensor k).smulRight a - (g.tensor a).smulRight k

theorem polar_apply (g : Metric V) (k a u : W) :
    polar g k a u = g.tensor k u • a - g.tensor a u • k := rfl

theorem polar_skew (g : Metric V) (k a : W) : Skew g (polar g k a) := by
  intro u v
  simp only [polar_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,g.tensor_symm u a,g.tensor_symm u k]
  ring

theorem polar_slide (g : Metric V) (k a : W) (c : ℝ) :
    polar g k (a+c • k) = polar g k a := by
  apply LinearMap.ext
  intro v
  simp only [polar_apply,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  module

theorem same_polar {o : W} (norm : g.tensor k o = 1) :
    polar g k a = polar g k b ↔ ∃ t : ℝ, a = b + t • k := by
  constructor
  · intro h
    have f := LinearMap.congr_fun h o
    rw [polar_apply,polar_apply,norm,one_smul,one_smul] at f
    exact ⟨g.tensor a o - g.tensor b o,by
      rw [sub_smul,← sub_eq_zero]
      linear_combination (norm := module) f⟩
  · rintro ⟨c,rfl⟩
    exact polar_slide _ _ _ _

theorem cyclic :
    Closed g (symbol g k A) ↔ ∀ u v w, g.tensor k u * g.tensor (A v) w +
      g.tensor k v * g.tensor (A w) u + g.tensor k w * g.tensor (A u) v = 0 := by
  simp only [Closed,symbol,smulRight_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]

theorem polar_closed (g : Metric V) (k a : W) : Closed g (symbol g k (polar g k a)) := by
  rw [cyclic]
  intro u v w
  simp only [polar_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ V]

theorem transverse (h : Skew g A) : Silent (symbol g k A) ↔ A k = 0 := by
  simp only [Silent,symbol,trace_smulRight]
  constructor
  · intro t
    apply g.nondegenerate
    intro v
    rw [h k v,t,map_zero,LinearMap.zero_apply,neg_zero]
  · intro eq v
    simpa [eq] using (h k v).symm

theorem Mode.null (h : Mode g k A) (n : A ≠ 0) : g.tensor k k = 0 := by
  have b := (transverse h.1).mp h.2.2
  by_contra nz
  apply n
  apply LinearMap.ext
  intro u
  apply g.nondegenerate
  intro v
  have m := cyclic.mp h.2.1 k u v
  rw [h.1.swap v k,b] at m
  simpa [nz] using m

theorem Mode.form (h : Mode g k A) {o : W} (norm : g.tensor k o = 1) :
    A = polar g k (A o) := by
  apply LinearMap.ext
  intro v
  apply g.nondegenerate
  intro w
  have q := cyclic.mp h.2.1 o v w
  rw [norm,h.1.swap w o] at q
  simp only [polar_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  linarith

theorem polar_mode (null : g.tensor k k = 0) (side : g.tensor a k = 0) :
    Mode g k (polar g k a) :=
  ⟨polar_skew _ _ _,polar_closed _ _ _,(transverse (polar_skew _ _ _)).mpr
    (by rw [polar_apply,null,side,zero_smul,zero_smul,sub_self])⟩

end
end Radar.Maxwell
