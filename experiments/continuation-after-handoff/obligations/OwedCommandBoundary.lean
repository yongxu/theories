import OwedRealization

/-! AI-written. Keep the same recipient, queue and public command. An
admissible environment can spend one extra unit on the same service tick.
This tests the dispatcher's exact debit against actual epoch outcomes. -/
namespace OwedCommandBoundary

open Becoming Generative Becoming.OpenEndedComposition OwedDispatch
open OwedUpgrade (Job)
open OwedRealization (Reading)

def family : EpochFamily Bool Unit Bool :=
  { OwedRealization.family with
    channel := fun _ alarm _ _ => alarm
    envDraw := fun extra _ => if extra then 1 else 0
    envCap := fun _ _ => 1
    jointAdm := fun _ _ => True }

def layer : OwedEpoch.Layer family Job Reading :=
  ⟨OwedRealization.layer.actual, OwedRealization.layer.receipt, OwedRealization.layer.read,
   OwedRealization.layer.envelope, OwedRealization.layer.plan, OwedRealization.layer.charge, ()⟩

def command (_ : Reading) (_ : Job) : Unit := ()

def label (extra : Bool) : EpochAct family := .intra extra true () ()

def allows (_ : Unit) (a : EpochAct family) : Prop := ∃ extra, a = label extra

def result (extra : Bool) : family.State :=
  OwedRealization.state (if extra then 2 else 3) true
    (OwedRealization.serve (OwedRealization.initial true))

/-- Both external draws are possible at the very same starting state. -/
theorem outcomes (extra : Bool) :
    allows (command (layer.read OwedRealization.handed) .review) (label extra) ∧
    (epochClosedProcess family OwedUpgrade.allow).step OwedRealization.handed
      (label extra) (result extra) := by
  refine ⟨⟨extra, rfl⟩, ?_⟩
  cases extra <;> exact EpochStep.intra _ _ _ _ _ _ trivial (fun _ => trivial)

/-- Both outcomes deliver the review on time. Only the first preserves a
requested reserve of three. The exogenous draw falsifies the local debit. -/
theorem extra_draw_refutes_effects :
    (∀ extra, OwedEpoch.Emits layer OwedUpgrade.due .review OwedRealization.handed (result extra)) ∧
    OwedDispatch.Ready layer OwedUpgrade.due 3 OwedRealization.handed .review ∧
    3 ≤ (result false).1 () ∧ ¬ 3 ≤ (result true).1 () ∧
    ¬ OwedDispatch.Effects layer OwedUpgrade.due OwedRealization.Current
      (fun s => s.2.2.2.pending) OwedRealization.handed (result true) .review [.credit] := by
  refine ⟨fun extra => ?_, ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _,
    Nat.not_succ_le_self _, ?_⟩
  · cases extra <;> exact OwedRealization.review_received
  · intro effect
    exact (by decide : (4 : Nat) ≠ 1 + 2) effect.debit

/-- One compatible dispatch run retains three units, while the same command
cannot promise to retain them on every compatible run. -/
theorem one_run_preserves_floor_but_not_all :
    (∃ t, Follows layer OwedUpgrade.allow command allows OwedRealization.handed [.review] t ∧
      3 ≤ t.1 ()) ∧
    ¬ ∀ t, Follows layer OwedUpgrade.allow command allows OwedRealization.handed [.review] t →
      3 ≤ t.1 () := by
  have run (extra : Bool) : Follows layer OwedUpgrade.allow command allows
      OwedRealization.handed [.review] (result extra) :=
    .cons (outcomes extra).1 (outcomes extra).2 (.nil _)
  exact ⟨⟨result false, run false, Nat.le_refl _⟩,
    fun all => Nat.not_succ_le_self 2 (all (result true) (run true))⟩

end OwedCommandBoundary
