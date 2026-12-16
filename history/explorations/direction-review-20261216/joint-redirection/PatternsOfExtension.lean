import WhoseLossIsForced
import Reconsider

/-! A family of commitments with a designated evidence decision.
The general reconstruction below uses only three facts about
admission, proved separately from actual attempts for the families
of interest. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Intrinsic
universe u

abbrev Issue (E : Type u) := Option E
abbrev Request (E : Type u) := Issue E → Prop

variable {E : Type u}

def includes (r q : Request E) := ∀ e, r e → q e

/-- The distinguished event none means forgoing a record. This
meaning is supplied by the application, not read from the order. -/
structure Family (E : Type u) where
  possible : Request E → Prop
  finite : FinitePred (fun _ : Issue E => True)
  relax : ∀ {r q}, possible q → includes r q → possible r
  single : ∀ e, possible (fun i => i = e)
  informed : possible (fun i => i ≠ none)

def omitOne (W : Family E) (i : Issue E) := W.possible (fun j => j ≠ i)

theorem passes {W : Family E} {i : Issue E} {r : Request E} (k : omitOne W i)
    (skip : ¬r i) : W.possible r :=
  W.relax k (fun _ m e => skip (e ▸ m))

end JointDecision.Attempts.Futures.Handoff
