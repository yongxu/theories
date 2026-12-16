import FixedPast

/-!
# AfterSwitch: Fixed-Past Continuation Across Input Switches

This module characterizes when a fixed, already-decided history `A` — closed under
prerequisites and not yet using the open input (`PendingInput D A`) — can still be
continued after the open input switches from an old set `X` to a new value `w` or
target set `Y`.

Scope and boundaries:
- **Unused open input only**: `PendingInput D A` restricts the preserved history `A`
  to nodes that do not depend on the open input `none`; once the open input has
  already been consumed inside `A`, this criterion does not apply.
- **Input-dependent futures**: `Continues` fixes the recorded values `a` on `A`,
  while future nodes outside `A` may take different `R`-permitted values depending
  on which actual input is supplied.
- **Non-learning and non-computational**: `survives_iff` and `continue_each` give
  purely existential, non-computational criteria over the universal trial diagram
  `Trial R X` (with `continue_each` using `Classical.em`), rather than a learning
  rule or an effective procedure for computing continuations.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Handoff

open Intrinsic.Formation

universe u

variable {S M N : Type u} {P : S → Type u}

/-- 输入可由任何 `X` 中的一个值变为 `w`。对所有良基图，保留已决定且不依赖此次输入的历史 `A`
的每项 `a`，在每个旧输入下都能接续，则在新输入下也要能。
注意：此处只问公开输入尚未在 `A` 中使用时是否仍可继续，且 `A` 之外的未来节点可随实际输入不同而不同。 -/
def Survives (R : Law P M) (X : M → Prop) (w : M) : Prop :=
  ∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
    ∀ (A : N → Prop) (a : N → M), PendingInput D A →
      (∀ m, X m → Continues R D A a m) → Continues R D A a w

/-- 单图充要刻画：在公开输入尚未用于已固定历史的前提下，所有旧输入 `X` 均可接续的良基图在
新输入 `w` 下仍可保持原历史接续，当且仅当通用试验图 `Trial R X` 在 `Agreed R X` 处固定为
`fun c => c.1 i` 后能以 `w` 接续。
未来节点可随 `w` 重新选取合法值；该刻画仅表达存在性，是非学习、非计算性的。 -/
theorem survives_iff (R : Law P M) (X : M → Prop) (i : {m // X m}) (w : M) :
    Survives R X w ↔
      Continues R (Trial R X) (Agreed R X) (fun c => c.1 i) w := by
  constructor
  · intro h
    exact h (Point R X) (Trial R X) (catalogue_wf (allInputs R X))
      (Agreed R X) (fun c => c.1 i) (agreed_pending R X)
      (fun m hm => ⟨fun c => c.1 ⟨m, hm⟩, trial_runs R X ⟨m, hm⟩,
        fun c hc => agreed_eq hc ⟨m, hm⟩ i⟩)
  · intro ⟨g, hg, hga⟩ N D hw A a ha hX
    rcases past_maps hw ha hX with ⟨f, hf, hfa⟩
    exact ⟨fun n => g (f n), D.run_pullback hf hg,
      fun n hn => (hga (f n) (hfa n hn).1).trans ((hfa n hn).2 i)⟩

/-- 若新输入 `w` 本身就在旧输入集合 `X` 中，则 `Survives R X w` 直接成立。 -/
theorem survives_old (R : Law P M) {X : M → Prop} {w : M} (hw : X w) : Survives R X w :=
  fun _ _ _ _ _ _ hX => hX w hw

/-- 后续可挑一个适合的输入时，旧记录包含即足够。这个推论保留同一个实际见证。 -/
theorem continue_some {R : Law P M} {X Y : M → Prop} (incl : ∀ m, X m → Y m)
    {D : Diagram (OpenPorts P) N} {A : N → Prop} {a : N → M}
    (old : ∃ m, X m ∧ Continues R D A a m) :
    ∃ m, Y m ∧ Continues R D A a m :=
  let ⟨m, hm, hc⟩ := old
  ⟨m, incl m hm, hc⟩

/-- 后续必须承受实际给定的任一输入 `Y` 时，固定历史的充要条件：只需对每个新增输入
`w ∈ Y \ X` 检验通用试验图 `Trial R X` 能否在 `Agreed R X` 上保持原值接续。
同样只涉及公开输入尚未使用时的可继续性，未来节点可随输入变化；充分性使用经典排中律，是非计算性的。 -/
theorem continue_each (R : Law P M) (X Y : M → Prop) (i : {m // X m}) :
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      ∀ (A : N → Prop) (a : N → M), PendingInput D A →
        (∀ m, X m → Continues R D A a m) → ∀ m, Y m → Continues R D A a m) ↔
      ∀ w, Y w → ¬ X w → Continues R (Trial R X) (Agreed R X) (fun c => c.1 i) w := by
  constructor
  · intro h w hwY _
    exact (survives_iff R X i w).mp
      (fun N D hw A a ha hX => h N D hw A a ha hX w hwY)
  · intro h N D hw A a ha hX w hwY
    cases Classical.em (X w) with
    | inl hwX => exact survives_old R hwX N D hw A a ha hX
    | inr hnwX => exact (survives_iff R X i w).mpr (h w hwY hnwX) N D hw A a ha hX

end Intrinsic.Repair.Handoff
