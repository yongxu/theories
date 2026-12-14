import Three
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
The finite coherent order test below uses exactly the right side of the archived
sw2_minus_postselect_eq_half_commutator, in the order (A,B) = (p,q).
Preparation is part of the experiment. No claim about obtaining the switch
itself from bare permutations.
-/
namespace Contact.Wave
open Equiv Matrix
open scoped Matrix
noncomputable section

variable {M I : Type*} [DecidableEq M] [Fintype M]

def U (p : Perm M) : Matrix M M ℂ := p⁻¹.toPEquiv.toMatrix

theorem apply_U (p : Perm M) (v : M → ℂ) : U p *ᵥ v = v ∘ (p⁻¹ : Perm M) :=
  PEquiv.toMatrix_toPEquiv_mulVec _ _

theorem U_mul (p q : Perm M) : U (p * q) = U p * U q := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, apply_U, apply_U, apply_U, mul_inv_rev]
  rfl

omit [Fintype M] in
theorem U_inv (p : Perm M) : (U p)ᴴ = U p⁻¹ := by
  ext i j
  simp [U, PEquiv.toMatrix_apply, Perm.inv_def]
  simp only [Equiv.symm_apply_eq, show j = p i ↔ p i = j from eq_comm]

theorem unitary (p : Perm M) : (U p)ᴴ * U p = 1 ∧ U p * (U p)ᴴ = 1 := by
  have h : U (1 : Perm M) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [apply_U, one_mulVec, inv_one]
    rfl
  rw [U_inv, ← U_mul, ← U_mul, inv_mul_cancel, mul_inv_cancel, h]
  exact ⟨rfl, rfl⟩

/-- A transport can be assembled using p once and each direction of g once. -/
theorem build (g p : Perm M) : U (carry g p) = U g * U p * (U g)ᴴ := by
  rw [carry, U_mul, U_mul, U_inv]

def pulse (k : M) : M → ℂ := Pi.single k 1

theorem on_pulse (p : Perm M) (k : M) : U p *ᵥ pulse k = pulse (p k) := by
  rw [apply_U]
  funext z
  simp [pulse, Pi.single_apply, Perm.inv_def, Equiv.symm_apply_eq]

def minus (A B : Matrix M M ℂ) (v : M → ℂ) :=
  ((1 / 2 : ℂ) • (B * A - A * B)) *ᵥ v

theorem amplitudes (p q : Perm M) (k : M) :
    minus (U p) (U q) (pulse k) =
      (1 / 2 : ℂ) • (pulse (q (p k)) - pulse (p (q k))) := by
  rw [minus, smul_mulVec, sub_mulVec, ← U_mul, ← U_mul, on_pulse, on_pulse]
  rfl

theorem dark_iff (p q : Perm M) (k : M) :
    minus (U p) (U q) (pulse k) = 0 ↔ q (p k) = p (q k) := by
  rw [amplitudes]
  constructor
  · intro h
    by_contra ne
    have e := congrFun h (q (p k))
    simp [pulse, ne] at e
  · intro e
    rw [e, sub_self, smul_zero]

/-- Every constant profile cancels, even for a noncommuting pair. -/
theorem flat_dark (p q : Perm M) (z : ℂ) :
    minus (U p) (U q) (fun _ => z) = 0 := by
  rw [minus, smul_mulVec, sub_mulVec, ← U_mul, ← U_mul, apply_U, apply_U]
  have h : (fun _ : M => z) ∘ ((q * p)⁻¹ : Perm M) = (fun _ : M => z) ∘ ((p * q)⁻¹ : Perm M) := rfl
  rw [h, sub_self, smul_zero]

theorem all_dark_iff (p q : Perm M) :
    (∀ k, minus (U p) (U q) (pulse k) = 0) ↔ Commute p q := by
  constructor
  · intro h
    change p * q = q * p
    exact Equiv.ext fun k => ((dark_iff p q k).mp (h k)).symm
  · intro h k
    exact (dark_iff p q k).mpr (congrArg (fun f : Perm M => f k) h.symm.eq)

/-- This equality is checked on density matrices of pure basis inputs, not on
amplitude vectors up to an unexamined phase. -/
def density (v : M → ℂ) : Matrix M M ℂ := Matrix.of fun i j => v i * star (v j)

theorem pulse_density_iff (p q : Perm M) :
    (∀ k, density (U p *ᵥ pulse k) = density (U q *ᵥ pulse k)) ↔ p = q := by
  constructor
  · intro h
    apply Equiv.ext
    intro k
    by_contra ne
    have e := h k
    rw [on_pulse, on_pulse] at e
    have diag := congrArg (fun A : Matrix M M ℂ => A (p k) (p k)) e
    simp [density, pulse, Pi.single_apply, ne] at diag
  · rintro rfl k
    rfl

/-- Equivalence of two operational tests in this permutation representation.
An arbitrary phase-bearing unitary pair would not justify this step. -/
theorem readout (p q : Perm M) :
    (∀ k, minus (U p) (U q) (pulse k) = 0) ↔
    ∀ k, density (U (carry p q) *ᵥ pulse k) = density (U q *ᵥ pulse k) := by
  rw [all_dark_iff, pulse_density_iff, fixed]

omit [DecidableEq M] in
/-- Boundary beyond permutations. For anticommuting matrices both orders give
the same pure-output density, yet the minus port receives the full vector. -/
theorem phase_boundary (A B : Matrix M M ℂ) (h : A * B = -(B * A)) (v : M → ℂ) :
    density ((A * B) *ᵥ v) = density ((B * A) *ᵥ v) ∧
    minus A B v = (B * A) *ᵥ v := by
  constructor
  · rw [h, neg_mulVec]
    ext i j
    simp [density]
  · rw [minus, h, sub_neg_eq_add, smul_mulVec, add_mulVec]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring

variable [DecidableEq I]

theorem after_preparation (s : I → Perm M) {i j : I} (ne : i ≠ j) :
    (∃ t, Reach s t ∧ ∃ k, minus (U (t i)) (U (t j)) (pulse k) ≠ 0) ↔
    ∃ a, Solo s i a ∧ ¬Commute a (s j) := by
  rw [← possible_iff_solo s ne]
  simp only [← all_dark_iff, not_forall]

open Three Three.Site

theorem experiment :
    (∀ v, minus (U a) (U c) v = 0) ∧
    minus (U together * U a * (U together)ᴴ) (U c) (pulse 0) =
      (1 / 2 : ℂ) • (pulse 3 - pulse (2 : Three.M)) ∧
    minus (U together * U a * (U together)ᴴ) (U c) (pulse 0) ≠ 0 ∧
    (∀ t, Reach (setup apart) t → ∀ v, minus (U (t left)) (U (t right)) v = 0) := by
  have dark (p q : Op) (h : Commute p q) (v : Three.M → ℂ) :
      minus (U p) (U q) v = 0 := by
    rw [minus, ← U_mul, ← U_mul, h.eq, sub_self, smul_zero, zero_mulVec]
  rw [← build]
  refine ⟨dark _ _ initial.1, ?_, ?_, fun t ht => dark _ _ (separated _ ht)⟩
  · exact amplitudes _ _ _
  · rw [ne_eq, dark_iff]
    exact (by decide : (3 : Three.M) ≠ 2)

end
end Contact.Wave
