import NineRays

/-! Even allowing test vectors of arbitrary causal character, fewer
than nine scalar evaluations cannot certify proportionality of an
arbitrary symmetric residual, even when its clock component is fixed. -/
namespace Radar
noncomputable section
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

def crossTerm (u v : W →ₗ[ℝ] ℝ) : Form W := u.smulRight v + v.smulRight u

theorem cross_apply (u v : W →ₗ[ℝ] ℝ) (z w : W) :
    crossTerm u v z w = u z * v w + v z * u w := rfl

theorem cross_swap (u v : W →ₗ[ℝ] ℝ) (z w : W) : crossTerm u v z w = crossTerm u v w z := by
  rw [cross_apply,cross_apply]
  ring

abbrev Coefficients := Fin 9 → ℝ

def family (t x y z : W →ₗ[ℝ] ℝ) : Coefficients →ₗ[ℝ] Form W :=
  (LinearMap.proj (0 : Fin 9)).smulRight (crossTerm t x) +
  (LinearMap.proj (1 : Fin 9)).smulRight (crossTerm t y) +
  (LinearMap.proj (2 : Fin 9)).smulRight (crossTerm t z) +
  (LinearMap.proj (3 : Fin 9)).smulRight (crossTerm x x) +
  (LinearMap.proj (4 : Fin 9)).smulRight (crossTerm y y) +
  (LinearMap.proj (5 : Fin 9)).smulRight (crossTerm z z) +
  (LinearMap.proj (6 : Fin 9)).smulRight (crossTerm x y) +
  (LinearMap.proj (7 : Fin 9)).smulRight (crossTerm x z) +
  (LinearMap.proj (8 : Fin 9)).smulRight (crossTerm y z)

theorem family_value (t x y z : W →ₗ[ℝ] ℝ) (c : Coefficients) (u v : W) :
    family t x y z c u v =
      c 0 * crossTerm t x u v +
      c 1 * crossTerm t y u v +
      c 2 * crossTerm t z u v +
      c 3 * crossTerm x x u v +
      c 4 * crossTerm y y u v +
      c 5 * crossTerm z z u v +
      c 6 * crossTerm x y u v +
      c 7 * crossTerm x z u v +
      c 8 * crossTerm y z u v := rfl

theorem family_symmetric (t x y z : W →ₗ[ℝ] ℝ) (c : Coefficients) (u v : W) :
    family t x y z c u v = family t x y z c v u := by
  simp only [family_value,cross_swap _ _ u v]

def examine (F : Coefficients →ₗ[ℝ] Form W) {n : ℕ} (k : Fin n → W) :
    Coefficients →ₗ[ℝ] (Fin n → ℝ) where
  toFun c i := F c (k i) (k i)
  map_add' a b := by funext i; simp
  map_smul' c a := by funext i; simp

namespace Metric
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

def basisFamily (e a b : V) : Coefficients →ₗ[ℝ] Form (ℝ × V) :=
  family (LinearMap.fst ℝ ℝ V) ((g.dot e).comp (LinearMap.snd ℝ ℝ V))
    ((g.dot a).comp (LinearMap.snd ℝ ℝ V)) ((g.dot b).comp (LinearMap.snd ℝ ℝ V))

theorem base_time (e a b : V) (c : Coefficients) :
    g.basisFamily e a b c (1,0) (1,0) = 0 := by simp [basisFamily,family_value,cross_apply]

variable {g} {e a b : V}

theorem Basis3.independent (p : g.Basis3 e a b) {c : Coefficients}
    (h : g.basisFamily e a b c = 0) : c = 0 := by
  have zero (x y : ℝ × V) : g.basisFamily e a b c x y = 0 := by rw [h]; rfl
  have h0 := zero (1,0) (0,e)
  have h1 := zero (1,0) (0,a)
  have h2 := zero (1,0) (0,b)
  have h3 := zero (0,e) (0,e)
  have h4 := zero (0,a) (0,a)
  have h5 := zero (0,b) (0,b)
  have h6 := zero (0,e) (0,a)
  have h7 := zero (0,e) (0,b)
  have h8 := zero (0,a) (0,b)
  simp [basisFamily,family_value,cross_apply,p.ee,p.aa,p.bb,p.ea,p.eb,p.ab,
    g.sym a e,g.sym b e,g.sym b a] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  funext i
  change c i = 0
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

theorem Basis3.need_nine (p : g.Basis3 e a b) {n : ℕ} (small : n < 9)
    (k : Fin n → ℝ × V) :
    ∃ Q : Form (ℝ × V), (∀ u v, Q u v = Q v u) ∧ Q (1,0) (1,0) = 0 ∧
      (∀ i, Q (k i) (k i) = 0) ∧ ¬∃ c : ℝ, Q = c • g.tensor := by
  obtain ⟨r,ne,h⟩ := missing (examine (g.basisFamily e a b) k) (by simpa [Coefficients])
  refine ⟨g.basisFamily e a b r,family_symmetric _ _ _ _ r,g.base_time _ _ _ _,
    fun i => congrFun h i,?_⟩
  rintro ⟨c,d⟩
  have zero := g.base_time e a b r
  rw [d,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,g.clock_unit,mul_one] at zero
  exact ne (p.independent (by rw [d,zero,zero_smul]))

end Metric
end
end Radar
