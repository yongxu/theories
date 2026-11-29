import Mathlib.Data.Real.Basic
import Becoming.Kernel.DissipativeOpen

/-!
# The reals as a kernel ordered scale (`OperationalSpace.RealScale`)

`realOrderedScale` is `ℝ` with `0`, `+` and `≤` as a `Becoming.Kernel.DissipativeOpen.OrderedScale`,
and `realOrderedScale_rightCancellative` proves it right-cancellative (`a + c ≤ b + c` gives `a ≤ b`).
-/

namespace OperationalSpace

/-- The reals as a kernel ordered scale: `0`, `+` and `≤`. -/
def realOrderedScale : Becoming.Kernel.DissipativeOpen.OrderedScale ℝ where
  zero := 0
  add := (· + ·)
  le := (· ≤ ·)
  le_refl := fun _ => le_rfl
  le_trans := fun h₁ h₂ => le_trans h₁ h₂
  zero_add := zero_add
  add_zero := add_zero
  add_le_add := fun h₁ h₂ => add_le_add h₁ h₂

/-- `realOrderedScale` is right-cancellative: `a + c ≤ b + c` gives `a ≤ b`. -/
theorem realOrderedScale_rightCancellative :
    Becoming.Kernel.DissipativeOpen.RightCancellative realOrderedScale :=
  fun {a b c} (h : a + c ≤ b + c) => (le_of_add_le_add_right h : a ≤ b)

end OperationalSpace
