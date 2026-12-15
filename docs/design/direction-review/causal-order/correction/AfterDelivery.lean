import EvidenceLeft
import ChangingThePast

/-!
# AfterDelivery: Downstream Consumption Criteria on a Single Delivery

Applies the universal source-switch criteria (`continue_some`, `continue_each`,
`refitting_not_enough`) to the two cumulative output archives of a single `Delivery`
history (`archive B v u'` vs `archive B v l`), separating the two downstream
consumption modes:
- `Delivery.supplied`: the unrecovered archive `archive B v u'` contains `v (.inr first)`.
- `Delivery.pick`: when the downstream consumer may choose one suitable input, any
  fixed-past continuation available under `archive B v u'` transfers to `archive B v l`.
- `Delivery.each_iff`: when the downstream consumer must accept whichever input is
  delivered, preserving all fixed-past continuations from `archive B v u'` to
  `archive B v l` is equivalent to continuing `Trial R (archive B v u')` on
  `Agreed R (archive B v u')` at the residual signal `v (.inr second)`.
- `Delivery.some_law_loses`: universal whole-diagram feasibility under `pin R (v (.inr second))`
  does not guarantee `Survives R (archive B v u') (v (.inr second))`.

Scope and boundaries (界限说明):
- 后续接手者一次取一个全图共同输入（`pin R m`）。
- 图 `D` 已固定的过去 `A` 不使用尚未选择的开放输入（`PendingInput D A`），并在同一历史下保持旧值 `a`。
- 本文件不声称同一物理图会自动接上；这里区分的责任范围仅在于后续能自行选择输入（`∃ m`）
  与必须承受被交付的任一输入（`∀ m`）之间的差别。
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.Formation Intrinsic.Repair.Handoff EndPoint

universe u

variable {T M S N : Type u} {P : S → Type u} {B : Background T}
  {gate : Cut B.grow → Node (Plus T) → Prop}
  {x y h z i w u' j l : Cut B.grow} {v : Node (Plus T) → M} {up : (M → Prop) → M}

/-- The unrecovered branch `u'` of a `Delivery` has already emitted `v (.inr first)`
into its cumulative output archive. -/
theorem Delivery.supplied (t : Delivery B gate x y h z i w u' j l) :
    archive B v u' (v (.inr first)) :=
  ⟨.inr first, fun _ h => h, t.race.different.2.2, rfl⟩

/-- When the downstream consumer may pick one suitable input from the archive, any
fixed-past continuation available at `u'` remains available at the recovered state `l`. -/
theorem Delivery.pick (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) up v) (ha : Adequate v)
    {R : Law P M} {D : Diagram (OpenPorts P) N} {A : N → Prop} {a : N → M}
    (old : ∃ m, archive B v u' m ∧ Handoff.Continues R D A a m) :
    ∃ m, archive B v l m ∧ Handoff.Continues R D A a m :=
  continue_some (t.retains trim hv ha).1 old

/-- When the downstream consumer must accept whichever input is delivered from the archive,
fixed-past continuations transfer from `u'` to `l` for all well-founded diagrams with
unused open input iff the universal trial diagram `Trial R (archive B v u')` continues
at the residual signal `v (.inr second)` while keeping `Agreed R (archive B v u')`. -/
theorem Delivery.each_iff (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) up v) (ha : Adequate v) (R : Law P M) :
    let X := archive B v u'
    let Y := archive B v l
    let k : {m // X m} := ⟨v (.inr first), t.supplied⟩
    (∀ (N : Type u) (D : Diagram (OpenPorts P) N), WellFounded D.Earlier →
      ∀ (A : N → Prop) (a : N → M), PendingInput D A →
        (∀ m, X m → Handoff.Continues R D A a m) →
        ∀ m, Y m → Handoff.Continues R D A a m) ↔
      Handoff.Continues R (Trial R X) (Agreed R X) (fun c => c.1 k) (v (.inr second)) := by
  intro X Y k
  rcases t.residue trim hv ha with ⟨_, hna, hiff⟩
  refine (continue_each R X Y k).trans ⟨?_, ?_⟩
  · intro h
    exact h (v (.inr second)) ((hiff (v (.inr second))).mpr (Or.inr rfl)) hna
  · intro h m hmY hnmX
    rcases (hiff m).mp hmY with hmX | rfl
    · exact False.elim (hnmX hmX)
    · exact h

/-- Whole-diagram refitting under `v (.inr second)` is not sufficient for fixed-past
survival from `archive B v u'`: there exists a signature and law `R` where every open
diagram is feasible under `pin R (v (.inr second))`, yet `Survives R (archive B v u') (v (.inr second))`
fails. -/
theorem Delivery.some_law_loses (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    (hv : Signals (immediate B.grow.model) up v) (ha : Adequate v) :
    ∃ (S : Type u) (P : S → Type u) (R : Law P M),
      (∀ (N : Type u) (D : Diagram (OpenPorts P) N), D.Feasible (pin R (v (.inr second)))) ∧
      ¬ Survives R (archive B v u') (v (.inr second)) :=
  refitting_not_enough (archive B v u') t.supplied (t.residue trim hv ha).2.1

end Intrinsic.Repair.Expansion
