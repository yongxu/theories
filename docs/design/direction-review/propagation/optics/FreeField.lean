import MetricChange

/-! The measured object is a covariant alternating two-form.
The operator with one index raised changes if the metric does.
P v u is the covariant derivative of this operator along u,
applied to v. Its trace in u tests the current paired with v. -/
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

def raised (r : (ℝ × V) → ℝ) (F : (ℝ × V) → (Op)) (x : W) :=
  (r x ^ 2)⁻¹ • F x

theorem raises (g : Metric V) (n : 0 < r x) (F : (ℝ × V) → (Op)) (u v : W) :
    r x ^ 2 * g.tensor (raised r F x u) v = g.tensor (F x u) v := by
  simp only [raised,LinearMap.smul_apply,map_smul,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ n.ne'),one_mul]

def Data (g : Metric V) (r : (ℝ × V) → ℝ) (F : (ℝ × V) → (Op)) (x : W)
    (P : (ℝ × V) → (Op)) :=
  ∃ C, Compatible g r x C ∧ ∀ u v : W,
    HasDerivAt (fun t : ℝ => raised r F (x+t • u) v)
      (P v u - C u (raised r F x v) + raised r F x (C u v)) 0

def Closed (g : Metric V) (P : (ℝ × V) → (Op)) :=
  ∀ u v w, g.tensor (P v u) w + g.tensor (P w v) u + g.tensor (P u w) v = 0

def Silent (P : (ℝ × V) → (Op)) := ∀ v, trace ℝ (W) (P v) = 0

/-- Local source-free Maxwell equations. Multiplying the cyclic
sum by the common positive factor r² makes no difference. -/
def FreeAt [FiniteDimensional ℝ V] (g : Metric V) (r : (ℝ × V) → ℝ)
    (F : (ℝ × V) → (Op)) (x : W) :=
  0 < r x ∧ Skew g (F x) ∧ ∃ P, Data g r F x P ∧ Closed g P ∧ Silent P

def Partial (F : (ℝ × V) → (Op)) (x : W) (P : (ℝ × V) → (Op)) :=
  ∀ u v, HasDerivAt (fun t : ℝ => F (x+t • u) v) (P v u) 0

theorem Data.unique (w : Gradient g r x b) (p : Data g r F x P) (q : Data g r F x Q) :
    P = Q := by
  obtain ⟨C,s,a⟩ := p
  obtain ⟨D,t,d⟩ := q
  rw [w.unique s] at a
  rw [w.unique t] at d
  funext v
  apply LinearMap.ext
  intro u
  exact sub_left_inj.mp (add_right_cancel ((a u v).unique (d u v)))

theorem flat_data : Data g (fun _ => 1) F x P ↔ Partial F x P := by
  constructor
  · rintro ⟨C,h,w⟩
    rw [(flat_scale g x).unique h] at w
    simpa [Partial,raised,correction] using w
  · intro p
    exact ⟨_,(flat_scale g x).compatible,fun u v => by
      simpa [raised,correction] using p u v⟩

theorem Data.read [FiniteDimensional ℝ V] (w : Gradient g r x b) (p : Data g r F x P)
    (z : Skew g (F x)) : FreeAt g r F x ↔ Closed g P ∧ Silent P := by
  constructor
  · rintro ⟨_,_,Q,q,c,t⟩
    rw [p.unique w q]
    exact ⟨c,t⟩
  · exact fun l => ⟨w.1,z,P,p,l⟩

theorem Gradient.inverse_rate (w : Gradient g r x b) (u : W) :
    HasDerivAt (fun t : ℝ => (r (x+t • u)^2)⁻¹)
      ((r x^2)⁻¹ * (-2*g.tensor b u)) 0 := by
  have n := w.1.ne'
  have h := ((w.2 u).pow 2).inv (by simpa using pow_ne_zero 2 n)
  convert h using 1
  simp only [zero_smul,add_zero]
  norm_num
  field_simp

end
end Radar.Maxwell
