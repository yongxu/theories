import PadReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S}

/-- Two gated runs with the same first-receipt order admit a common summary for any repeat-tolerant
routed observer. -/
theorem Firsts.align {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {step : M → V → V} {fits : S → V → Prop} {x y : S} {ls : List M}
    (hx : Firsts H gate route x ls) (hy : Firsts H gate route y ls)
    (o : Observer H gate route step fits) (rep : Repeats H (pushAt route step) fits) :
    ∃ v, fits x v ∧ fits y v := by
  rcases hx.counted with ⟨i, hi⟩
  rcases hy.counted with ⟨j, hj⟩
  rcases o.start with ⟨v, hv⟩
  exact ⟨pad step v (Nat.max i j) ls,
    (hi.mono (Nat.le_max_left i j)).pad_fits o rep hv,
    (hj.mono (Nat.le_max_right i j)).pad_fits o rep hv⟩

end Intrinsic.Repair.Receipt
