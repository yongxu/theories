import Forwarding
import Retrospect
import EffectiveRepair

/-!
# ThreeOutputs: Closing the Handoff Criterion with Three Anonymous Output Values

Combines downstream compatibility (`Transferable` / `Forwarding`) with step-by-step idempotent
retrospective separation (`Tells` / `Retrospect`) and realizes both via a three-value projection
`convey : Letter → Output` of the five-signal machine `update5` / `operate`:
- `Output` has three values (`receipt`, `left`, `right`), and `convey` maps `.mixed ↦ .left`,
  `.plain ↦ .right`, and all other letters (`.root`, `.low`, `.two`) to `.receipt`.
- `Reviewed` requires both `Transferable` over `outputs B.grow.model` and the existence of a
  `Delivery` history whose final archives at `l` and `u'` coincide while `Tells` still separates
  the two branches from `y`.
- `Background.reviewed_iff` characterizes `Reviewed` for `fun c => send (v c)` as `Backup`
  together with `send (v (.inr second)) = send (v (.inr first))` and pairwise distinctness of
  `send (v (.inr report))`, `send (v (.inr first))`, and `send (v (.inr review))`.
- `Background.conveys` shows that `convey ∘ v` together with `operate B v` satisfies `Reviewed`
  for every `update5` signal assignment on an anchored background.

Scope boundaries (范围说明):
- 兼容性（`AllReceivers`）是已消费后两个接口值的统一替代。
- 最终归档（`archive`）按集合累计并忽略重复。
- `Tells` 仅对该对路径按分叉处（`y`）起逐次重读考虑（无外部时钟）。
- 三值（`Output`）仅为在这个约定下对匿名外发字母的下界与达到，无任意跨场景归纳。
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

/-- Three-value anonymous external output alphabet. -/
inductive Output : Type u where
  | receipt | left | right

/-- Three-value projection of the five internal `Letter` signals for external handoff. -/
def convey : Letter.{u} → Output.{u}
  | .mixed => .left
  | .plain => .right
  | _ => .receipt

variable {T W : Type u}

/-- Combined handoff criterion: `out` and `gate` satisfy `Transferable` over `outputs B.grow.model`,
and admit a `Delivery` history whose final archives at `l` and `u'` coincide while `Tells`
separates the two branches from the pre-branch state `y`. -/
def Reviewed (B : Background T) (out : Node (Plus T) → W)
    (gate : Cut B.grow → Node (Plus T) → Prop) : Prop :=
  Transferable B (immediate B.grow.model) (outputs B.grow.model) out gate ∧
    ∃ x y h z i w u' j l, Delivery B gate x y h z i w u' j l ∧
      archive B out l = archive B out u' ∧ Tells B out y i w j l z u'

/-- Under `Anchored B`, `fun c => send (v c)` and `gate` satisfy `Reviewed` iff `gate` satisfies
`Backup`, `send` merges `v (.inr second)` with `v (.inr first)`, and `send` keeps `report`,
`first`, and `review` pairwise distinct. -/
theorem Background.reviewed_iff (B : Background T) (trim : Anchored B)
    {M : Type u} {v : Node (Plus T) → M} {up : (M → Prop) → M}
    (hv : Signals (immediate B.grow.model) up v) (send : M → W)
    {gate : Cut B.grow → Node (Plus T) → Prop} :
    Reviewed B (fun c => send (v c)) gate ↔
      Backup B (immediate B.grow.model) (outputs B.grow.model) gate ∧
      send (v (.inr second)) = send (v (.inr first)) ∧
      send (v (.inr report)) ≠ send (v (.inr first)) ∧
      send (v (.inr report)) ≠ send (v (.inr review)) ∧
      send (v (.inr first)) ≠ send (v (.inr review)) := by
  have next : send (v (job T)) = send (v (.inr first)) :=
    congrArg send ((at_one hv B.job_short).trans (at_one hv B.endpoint_heights.1).symm)
  constructor
  · rintro ⟨ht, x, y, h, z, i, w, u', j, l, t, _, htells⟩
    rcases (B.transferable_iff send hv).mp ht with ⟨run, same⟩
    have hret := (t.retrospect trim (out := fun c => send (v c)) same next).2.mp htells
    exact ⟨run, same, hret⟩
  · rintro ⟨run, same, hneq⟩
    rcases B.delivery run with ⟨x, y, h, z, i, w, u', j, l, t⟩
    rcases t.retrospect trim (out := fun c => send (v c)) same next with ⟨harch, hiff⟩
    exact ⟨(B.transferable_iff send hv).mpr ⟨run, same⟩,
      x, y, h, z, i, w, u', j, l, t, harch, hiff.mpr hneq⟩

/-- On any anchored background, projecting an `update5` signal assignment through `convey`
together with `operate B v` realizes `Reviewed` using three output values. -/
theorem Background.conveys (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}} (hv : Signals (immediate B.grow.model) update5 v) :
    Reviewed B (fun c => convey (v c)) (operate B v) := by
  rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
  refine (B.reviewed_iff trim hv convey).mpr ⟨B.implements trim hv, ?_⟩
  simp [h1, h2, hq, hs, convey]

end Intrinsic.Repair.Expansion
