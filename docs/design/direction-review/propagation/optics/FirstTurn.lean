import TwoDials

/-! The stopping rule uses the first electric direction
perpendicular to the initial one at the same station. No shared
phase calibration or matching of transverse receiver axes. -/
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

variable [FiniteDimensional ℝ V] {s S u : ℝ} {c d : ℝ → ℝ}

def signal (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t s : ℝ) :=
  stress g (raised r F (event e s t)) O O

def crossing (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t s : ℝ) :=
  g.dot (orientation r F e t 0) (orientation r F e t s) = 0

def First (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t s : ℝ) :=
  0 < s ∧ crossing g r F e t s ∧ ∀ z ∈ Ioo 0 s, ¬ crossing g r F e t z

theorem angle_agrees (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : band g r F e t T S) (i : s ∈ Icc 0 S) :
    orientation r F e t s = orientation r F e T s := by
  have m := w _ i
  rw [(m _ (left_mem_Icc.mpr le)).angle h,(m _ (right_mem_Icc.mpr le)).angle (h.trans_le le),
    transfer one h le m]

theorem same_stop (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : band g r F e t T S) (i : s ≤ S) (j : u ≤ S)
    (p : First g r F e t s) (q : First g r F e T u) : s = u := by
  have z (y) (r' : y ∈ Icc 0 S) : crossing g r F e t y ↔ crossing g r F e T y := by
    rw [crossing,crossing,angle_agrees one h le w (left_mem_Icc.mpr (r'.1.trans r'.2)),
      angle_agrees one h le w r']
  rcases lt_trichotomy s u with a|a|a
  · exact False.elim (q.2.2 s ⟨p.1,a⟩ ((z s ⟨p.1.le,i⟩).mp p.2.1))
  · exact a
  exact False.elim (p.2.2 u ⟨q.1,a⟩ ((z u ⟨q.1.le,j⟩).mpr q.2.1))

theorem Clear.scaled (w : Clear g r F (event e s t)) (h : 0 < t) :
    signal g r F e t s / t^2 =
      -g.tensor (emitted F e s t) (emitted F e s t) / spanAt r e s t^4 := by
  have a := w.1.here
  have b := (actual_flux a.1.1 a.1.2.1 a.2.1 a.2.2.1).mp a.2.2.2
  rw [signal,raised,stress_changes,power b,b.1,emitted,map_smul g.tensor,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,spanAt]
  have d := a.1.1.ne'
  have n := h.ne'
  field_simp

theorem finite_test (one : ‖e‖ = 1) (h : 0 < t) (le : t ≤ T)
    (w : band g r F e t T S) (a : Clock r e t S c) (b : Clock r e T S d)
    (i : s ≤ S) (j : u ≤ S) (p : First g r F e t s) (q : First g r F e T u)
    (split : signal g r F e t 0 * (c s - c 0)^2 ≠ signal g r F e T 0 * (d u - d 0)^2) :
    Module.finrank ℝ (W) = 4 := by
  have e' := same_stop one h le w i j p q
  subst u
  have m := w 0 (left_mem_Icc.mpr (p.1.le.trans i))
  by_contra other
  have widths := flat_on le fun z k => (m z k).width one (h.trans_le k.1) other
  have f := clock_relation one h le w a b other ⟨p.1.le,i⟩
  have ratio : signal g r F e t 0 / t^2 = signal g r F e T 0 / T^2 := by
    rw [(m _ (left_mem_Icc.mpr le)).scaled h,(m _ (right_mem_Icc.mpr le)).scaled (h.trans_le le),
      transfer one h le m,widths]
  apply split
  have d' := congrArg₂ (· * ·) ratio (congrArg (fun x : ℝ => x^2) f.symm)
  have n := h.ne'
  have l := (h.trans_le le).ne'
  dsimp only at d'
  field_simp at d'
  exact d'

end Cone
end
end Radar.Maxwell
