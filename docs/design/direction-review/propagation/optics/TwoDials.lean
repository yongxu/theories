import AngularRecord

/-! Under the non-four-dimensional alternative, the same
width must be obtained all along each outgoing generator. Hence
the two clocks have a fixed ratio over any run of such fronts. -/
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

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

variable [FiniteDimensional ℝ V] {s S : ℝ}

def band (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t T S : ℝ) :=
  ∀ s ∈ Icc 0 S, ∀ u ∈ Icc t T, Clear g r F (event e s u)

def spanAt (r : W → ℝ) (e : V) (s u : ℝ) := u * r (event e s u)

theorem Clear.width (w : Clear g r F (event e s t)) (one : ‖e‖ = 1) (h : 0 < t)
    (other : Module.finrank ℝ (W) ≠ 4) : HasDerivAt (spanAt r e s) 0 t := by
  obtain ⟨m,z,b,d⟩ := w
  have u := event_radius e one h s
  have j := (alternative (norm_ne_zero_iff.mp (u.trans_ne h.ne')) m z d).resolve_left other
  rw [u,event_ray e one h s] at j
  have a := d.2 ((1,e):W)
  have k := a
  rw [← sub_self t] at k
  have q := k.comp (h := fun x : ℝ => x-t) t ((hasDerivAt_id' t).sub_const t)
  have eq (x : ℝ) : event e s t + (x-t) • ((1,e):W) = event e s x := by
    unfold event
    rw [sub_smul]
    abel
  simp only [Function.comp_def,eq,mul_one] at q
  convert (hasDerivAt_id' t).mul q using 1
  rw [show g.tensor b (1,e) = -t⁻¹ from eq_neg_of_add_eq_zero_right j]
  have n := h.ne'
  field_simp
  ring

def Clock (r : W → ℝ) (e : V) (t S : ℝ) (a : ℝ → ℝ) :=
  ∀ s ∈ Icc 0 S, HasDerivAt a (r (event e s t)) s

variable {c d : ℝ → ℝ}

theorem clock_relation (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : band g r F e t T S) (a : Clock r e t S c) (b : Clock r e T S d)
    (other : Module.finrank ℝ (W) ≠ 4) (i : s ∈ Icc 0 S) :
    T * (d s - d 0) = t * (c s - c 0) := by
  have m (z) (u : z ∈ Icc 0 s) :
      HasDerivAt (fun j => T*d j - t*c j) 0 z := by
    have d' : z ∈ Icc 0 S := ⟨u.1,u.2.trans i.2⟩
    have eq := flat_on le (fun l p => (w z d' l p).width one (h.trans_le p.1) other)
    rw [← sub_eq_zero.mpr eq]
    exact ((b _ d').const_mul T).sub ((a _ d').const_mul t)
  linarith [flat_on i.1 m]

end Cone
end
end Radar.Maxwell
