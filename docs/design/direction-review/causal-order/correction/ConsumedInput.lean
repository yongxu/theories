import AfterSwitch

/-!
# ConsumedInput: Switching an Unused Input After an Earlier Input Has Already Been Used

This module handles the two-layer open-input interface obtained by taking `pin R x`
as the new base formation law over `OpenPorts P`:

- **Inner layer (`some none`)**: nodes that have already consumed the earlier input `x`
  under the base law `pin R x`. Because `some none ≠ none`, these nodes are allowed to
  lie inside the downward-closed fixed past `A` (`PendingInput D A`), together with the
  entire closed prefix they have already influenced, locked to their recorded values `a`.
- **Outer layer (`none`)**: the fresh, not-yet-used input that is switched from `x` to `w`.

Accordingly, `AfterUse R x w` does **not** reassign the already-consumed input `some none`
to `w`; it asks whether every well-founded diagram whose locked past `A` (possibly already
containing `some none` and its downstream effects) continues when the remaining unused
input is `x` still continues when that unused input becomes `w`. No preset readout or
observer is assumed.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Handoff

open Intrinsic.Formation

universe u

variable {S M N : Type u} {P : S → Type u} {R : Law P M}

/-- 已经以 `x` 固定内层旧输入（`pin R x` 作为新基律）后，尚未使用的外层输入 `none`
由 `x` 改用 `w` 时的可接续性。内层 `some none` 及其已影响到的闭前缀均可留在 `A` 中按原值锁住；
此处不是把已用过的旧输入重新赋值。 -/
def AfterUse (R : Law P M) (x w : M) : Prop :=
  Survives (pin R x) (fun y => y = x) w

/-- 未用外层输入保持为 `x` 时，`AfterUse R x x` 恒成立。 -/
theorem after_use_refl (R : Law P M) (x : M) : AfterUse R x x :=
  survives_old (pin R x) rfl

/-- `AfterUse R x w` 的单图充要刻画，直接由 `survives_iff` 实例化到 `pin R x` 给出。 -/
theorem after_use_trial (R : Law P M) (x w : M) :
    AfterUse R x w ↔
      Continues (pin R x) (Trial (pin R x) (fun y => y = x))
        (Agreed (pin R x) (fun y => y = x)) (fun c => c.1 ⟨x, rfl⟩) w :=
  survives_iff (pin R x) (fun y => y = x) ⟨x, rfl⟩ w

private theorem pin_eq {x w : M} (a : Option S) (ha : a ≠ none)
    (f : OpenPorts P a → M) (m : M) :
    pin R x a f m ↔ pin R w a f m := by
  cases a with
  | none => exact False.elim (ha rfl)
  | some _ => exact Iff.rfl

/-- 在确定性律 `Determinate R` 与良基图下，若不含外层未用输入的闭前缀 `A` 在 `x` 下可按 `a` 接续，
则它在 `w` 下仍可按 `a` 接续当且仅当整个图在 `pin R w` 下可行（`A` 上的取值由前驱唯一决定）。 -/
theorem determinate_continues {D : Diagram (OpenPorts P) N}
    {A : N → Prop} {a : N → M} {x w : M}
    (hd : Determinate R) (hw : WellFounded D.Earlier) (hp : PendingInput D A)
    (hx : Continues R D A a x) :
    Continues R D A a w ↔ D.Feasible (pin R w) := by
  constructor
  · intro ⟨g, hg, _⟩
    exact ⟨g, hg⟩
  · intro ⟨g', hg'⟩
    rcases hx with ⟨g, hg, hga⟩
    have heq : ∀ n, A n → g n = g' n := by
      intro n
      refine hw.induction (C := fun m => A m → g m = g' m) n ?_
      intro m ih hm
      have hsrc : (fun i => g (D.src m i)) = (fun i => g' (D.src m i)) :=
        funext fun i => ih (D.src m i) ⟨i, rfl⟩ (hp.1 m hm i)
      have hgm : pin R x (D.op m) (fun i => g (D.src m i)) (g m) := hg m
      have hg'm : pin R w (D.op m) (fun i => g' (D.src m i)) (g' m) := hg' m
      have hg'mx : pin R x (D.op m) (fun i => g (D.src m i)) (g' m) := by
        rw [hsrc]
        exact (pin_eq (R := R) (D.op m) (hp.2 m hm) (fun i => g' (D.src m i)) (g' m)).mpr hg'm
      exact pin_determinate hd x hgm hg'mx
    exact ⟨g', hg', fun n hn => (heq n hn).symm.trans (hga n hn)⟩

/-- 在确定性律下，单值切换的固定历史可接续性 `Survives R (fun y => y = x) w`
与 `Relabels R x w` 等价。 -/
theorem determinate_switch (hd : Determinate R) (x w : M) :
    Survives R (fun y => y = x) w ↔ Relabels R x w := by
  rw [relabels_iff]
  constructor
  · intro hs N D hw ⟨g, hg⟩
    have hp : PendingInput D (fun _ => False) :=
      ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
    have hx : ∀ m, m = x → Continues R D (fun _ => False) g m := by
      rintro _ rfl
      exact ⟨g, hg, fun _ h => False.elim h⟩
    rcases hs N D hw (fun _ => False) g hp hx with ⟨g', hg', _⟩
    exact ⟨g', hg'⟩
  · intro hr N D hw A a hp hx
    rcases hx x rfl with ⟨g, hg, hga⟩
    exact (determinate_continues hd hw hp ⟨g, hg, hga⟩).mpr (hr N D hw ⟨g, hg⟩)

/-- 在确定性律下，`AfterUse R x w` 与以 `pin R x` 为基律时的 `Relabels (pin R x) x w` 等价。 -/
theorem determinate_after_use (hd : Determinate R) (x w : M) :
    AfterUse R x w ↔ Relabels (pin R x) x w :=
  determinate_switch (pin_determinate hd x) x w

end Intrinsic.Repair.Handoff
