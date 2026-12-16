import RecordCost
import ActualAccess
import OutcomeSignals
import OutputBus

/-!
# MessageSeparation: Necessary Signal Separation for Anonymous `Backup` Controllers

Derives necessary signal-separation requirements for any anonymous local-feedback `Backup`
controller implemented via `runOn` over `B.grow.model`, without assuming `Signals` or any prior
label assignment:
- `DistinctFour v` states that the four endpoint signals `first`, `second`, `report`, and `review`
  are pairwise distinct.
- `Adequate v` additionally requires `first` and `second` to be separated from the repair source
  `fixup T`.
- `Background.four_values` extracts an `AuditWindow` via `Joint.audit_window` and applies
  `AuditWindow.record_cost` at `fixup T` to prove `DistinctFour v` for any visibility relation `C`.
- `Background.needs_values` strengthens this to `Adequate v` when visibility is the
  recipient-independent sink channel `outputs B.grow.model`, by showing that confusing `first` or
  `second` with `fixup T` would prematurely admit `fixup T` at a settled state.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

/-- Pairwise distinctness of the four endpoint signal values `first`, `second`, `report`, and
`review`. -/
def DistinctFour {M T : Type u} (v : Node (Plus T) → M) : Prop :=
  let a := v (.inr first); let b := v (.inr second); let q := v (.inr report); let s := v (.inr review)
  a ≠ b ∧ a ≠ q ∧ a ≠ s ∧ b ≠ q ∧ b ≠ s ∧ q ≠ s

/-- Signal separation needed over a recipient-independent output channel: the four endpoint signals
are pairwise distinct, and neither initial choice collides with `fixup T`. -/
def Adequate {M T : Type u} (v : Node (Plus T) → M) : Prop :=
  DistinctFour v ∧ v (.inr first) ≠ v (fixup T) ∧ v (.inr second) ≠ v (fixup T)

variable {T M : Type u} (B : Background T) {I : Feed B.grow.model}
  {C : Node (Plus T) → Node (Plus T) → Prop} {v : Node (Plus T) → M}
  {read : M → (M → Prop) → Prop}

/-- Any `Backup` controller implemented by `runOn` over `B.grow.model` must assign pairwise
distinct signal values to `first`, `second`, `report`, and `review`. -/
theorem Background.four_values
    (run : Backup B I C (runOn B.grow.model C (.inr first) (.inr second) (fixup T) v read)) :
    DistinctFour v := by
  rcases Joint.audit_window run B.grow.exclusive B.reserve.distinct B.grow.openPair
      (fun e he => (B.reserve.outside e he).2.2) B.clear B.reserve.readyR
      (fun _ _ h => B.reserve.requires h) with
    ⟨_, _, _, _, _, _, _, win⟩
  exact (win.record_cost (v := v) (C := C) (read (v (fixup T)))
    (fun _ => ⟨fun hgate => hgate.elim (fun hfree => False.elim (hfree (Or.inr rfl))) id,
      Or.inr⟩)).2

/-- Over the recipient-independent sink channel `outputs B.grow.model`, any `Backup` controller
implemented by `runOn` must satisfy `Adequate v`: in addition to `DistinctFour v`, neither
`first` nor `second` can share its signal value with `fixup T`. -/
theorem Background.needs_values
    (run : Backup B I (outputs B.grow.model)
      (runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T) v read)) :
    Adequate v := by
  rcases run.turn_race B.grow.exclusive B.reserve.distinct B.grow.openPair
      (fun e he => (B.reserve.outside e he).2.2) B.clear with
    ⟨x, y, _, z, _, w, _, hturn, hrace, hunspent⟩
  have hnwr : ¬B.grow.model.seen w (fixup T) := fun hwr => hunspent (fixup T) hwr rfl
  have hnzr : ¬B.grow.model.seen z (fixup T) := fun hzr =>
    hnwr ((hrace.possible.seen (fixup T)).mpr (Or.inl hzr))
  have hnyr : ¬B.grow.model.seen y (fixup T) := fun hyr =>
    hnzr ((hturn.forward.second.seen (fixup T)).mpr (Or.inl hyr))
  have hnxr : ¬B.grow.model.seen x (fixup T) := fun hxr =>
    hnyr ((hturn.forward.first.seen (fixup T)).mpr (Or.inl hxr))
  have hngxr : ¬runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T)
      v read x (fixup T) := by
    intro hgr
    rcases B.reserve.readyR x hnxr with ⟨tx, haddx⟩
    exact (run.2.safe x hturn.initial (fixup T) tx haddx hgr).2 rfl
      (fun d hd hxd => False.elim
        (Offer.empty B.grow.exclusive ⟨Or.inl rfl, hturn.forward.start.1⟩ d hxd hd))
  have hngyr : ¬runOn B.grow.model (outputs B.grow.model) (.inr first) (.inr second) (fixup T)
      v read y (fixup T) := by
    intro hgr
    rcases B.reserve.readyR y hnyr with ⟨ty, haddy⟩
    exact (run.2.safe y hrace.reached (fixup T) ty haddy hgr).2 rfl
      (fun d hd hyd => False.elim
        (Offer.empty B.grow.exclusive ⟨Or.inl rfl, hturn.forward.middle.1⟩ d hyd hd))
  refine ⟨B.four_values run, ?_, ?_⟩
  · intro hEq
    have hrx : read (v (.inr first))
        (notice (outputs B.grow.model) (record B.grow.model v x) (.inr first)) :=
      hturn.original.1.elim (fun hfree => False.elim (hfree (Or.inl (Or.inl rfl)))) id
    exact hngxr (Or.inr (hEq ▸ hrx))
  · intro hEq
    have hry : read (v (.inr second))
        (notice (outputs B.grow.model) (record B.grow.model v y) (.inr second)) :=
      hrace.pass.1.elim (fun hfree => False.elim (hfree (Or.inl (Or.inr rfl)))) id
    exact hngyr (Or.inr (hEq ▸ hry))

end Intrinsic.Repair.Expansion
