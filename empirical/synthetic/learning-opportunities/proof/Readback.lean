import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

/-! A head can go exactly silent while its original score is recoverable.
No network, probability law or training assumption is needed. -/
set_option autoImplicit false

namespace Asked.Readback
variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A]

def blank (w : V →ₗ[K] K) (d h : V) := h - (w h) • d

def decoder (c : V →ₗ[K] K) (b : K) (d y : V) := (b - c y) / c d

theorem quiet (w : V →ₗ[K] K) {d : V} (one : w d = 1) (h : V) :
    w (blank w d h) = 0 := by
  simp [blank, one]

theorem unchanged (w : V →ₗ[K] K) (M : V →ₗ[K] A) {d : V} (quietMain : M d = 0)
    (h : V) : M (blank w d h) = M h := by
  simp [blank, quietMain]

theorem recover (w c : V →ₗ[K] K) {b : K} {d h : V} (known : c h = b)
    (cross : c d ≠ 0) : decoder c b d (blank w d h) = w h := by
  rw [decoder, blank, map_sub, map_smul, known, sub_sub_cancel, smul_eq_mul]
  exact mul_div_cancel_right₀ _ cross

theorem recoverVector (w c : V →ₗ[K] K) {b : K} {d h : V} (known : c h = b)
    (cross : c d ≠ 0) :
    blank w d h + decoder c b d (blank w d h) • d = h := by
  rw [recover w c known cross]
  exact sub_add_cancel ..

/-- The converse concerns the *entire* nonempty affine slice. A smaller
 family of inputs may contain just one representative of each class. -/
theorem readIff (w c : V →ₗ[K] K) {b : K} {d : V} (one : w d = 1)
    (existsInput : ∃ h, c h = b) :
    (∃ read : V → K, ∀ h, c h = b → read (blank w d h) = w h) ↔ c d ≠ 0 := by
  constructor
  · rintro ⟨read, eq⟩ parallel
    obtain ⟨h, known⟩ := existsInput
    have alt := eq (h+d) (by rw [map_add, known, parallel, add_zero])
    have collapse : blank w d (h+d) = blank w d h := by
      rw [blank, blank, map_add, one, add_smul, one_smul, add_sub_add_right_eq_sub]
    rw [collapse, eq h known, map_add, one] at alt
    exact one_ne_zero (add_left_cancel (show w h + 1 = w h + 0 by rw [add_zero]; exact alt.symm))
  · exact fun cross => ⟨decoder c b d, fun _ known => recover w c known cross⟩

end Asked.Readback
