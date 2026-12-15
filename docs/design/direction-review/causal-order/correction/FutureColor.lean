import StableColor
import FiniteReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

universe u

variable {M V : Type u} {B : Type}

/-- Recursive finite palette of depth `n`: current choice plus next-step classes per message. -/
def Palette (M : Type u) (B : Type) : Nat → Type u
  | 0 => ULift.{u} B
  | n + 1 => B × (M → Palette M B n)

private def constant {M : Type u} {B : Type} (b : B) : (n : Nat) → Palette M B n
  | 0 => ULift.up b
  | n + 1 => (b, fun _ => constant (M := M) b n)

/-- Every finite message and answer alphabet yields a finite palette at any finite depth. -/
theorem finite_palette (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun _ : B => True))
    (b : B) (n : Nat) : FinitePred (fun _ : Palette M B n => True) := by
  induction n with
  | zero => exact finite_lift fb
  | succ n ih => exact finite_pairs fb (finite_maps fm ih (fun _ => constant b n))

/-- Depth-`n` future color: current choice together with each message's normalized next class. -/
noncomputable def paint (step : M → V → V) (pick : V → B)
    (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun _ : B => True)) (b : B) :
    (n : Nat) → List M → V → Palette M B n
  | 0, _, v => ULift.up (pick v)
  | n + 1, ls, v =>
    (pick v, fun m =>
      let f := paint step pick fm fb b n (m :: ls)
      f (normalize step (m :: ls) f (finite_palette fm fb b n) (step m v)))

variable (step : M → V → V) (pick : V → B) (fm : FinitePred (fun _ : M => True))
  (fb : FinitePred (fun _ : B => True)) (b : B)

/-- Equal future colors at any depth agree on the immediate answer. -/
theorem paint_answer {n : Nat} {ls : List M} {v w : V}
    (eq : paint step pick fm fb b n ls v = paint step pick fm fb b n ls w) :
    pick v = pick w := by
  cases n with
  | zero =>
    rw [paint, paint] at eq
    exact congrArg ULift.down eq
  | succ n =>
    rw [paint, paint] at eq
    exact congrArg Prod.fst eq

/-- Equal depth-`n + 1` future colors agree on every message's normalized depth-`n` future color. -/
theorem paint_next {n : Nat} {ls : List M} {v w : V}
    (eq : paint step pick fm fb b (n + 1) ls v = paint step pick fm fb b (n + 1) ls w) (m : M) :
    let f := paint step pick fm fb b n (m :: ls)
    f (normalize step (m :: ls) f (finite_palette fm fb b n) (step m v)) =
    f (normalize step (m :: ls) f (finite_palette fm fb b n) (step m w)) := by
  rw [paint, paint] at eq
  exact congrArg (fun p : B × (M → Palette M B n) => p.2 m) eq

end Intrinsic.Repair.Receipt
