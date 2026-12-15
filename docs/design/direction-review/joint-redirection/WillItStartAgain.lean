import AfterAStandingOffer

/-! If a later request may fall through only at an absent right endpoint, the new mechanism stays open without intervening. Prove this along the actual old event histories. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

variable {t : State M} {μ : Field M} {n : Fin 8}

theorem notOnAQuestion (h : stays n t μ) (i : Bool) :
    noOffer t (path t 2 (talk i (key n))) := by
  rw [(receives h.1 i).2.1]
  by_cases z : goal i ∈ t
  · have on : enabled t (key n) (goal i) := ⟨h.1.2.2,z,(goodKey n).2 _
      ((by decide : options goal ⊆ costlyGoals) (member _ i))⟩
    rw [if_pos z]
    exact ofLive ⟨on,Composite.stay on,trivial⟩
  have off : ¬ enabled t (key n) (goal i) := fun e => z e.2.1
  rw [if_neg z,noOffer,step,if_neg off]
  exact ⟨fun yes => (z yes).elim,ofLive ⟨enabledMore (oldWithin h.1) (oldPair i).1,trivial⟩⟩

/-- Derive a plain script from the actual original choices. The
index supplied to the next recursive step is justified below by
uniqueness of the active speaker in the current state. -/
def schedule (t : State M) (n : Fin 8) : List Event → Script M
  | [] => []
  | .ask i :: es =>
    let p := talk i (key n)
    path t 2 p ++ schedule (finish t 2 p) n es
  | .toggle i :: es =>
    let c := pairOf i
    [c] ++ schedule (step t c.1 c.2) n es
  | .replace m o :: es =>
    let L := startPair n :: prep m o
    L ++ schedule (run t L) m es

theorem continueWith (es : List Event) (h : stays n t μ) :
    handlesAll t μ es ∧ noOffer t (schedule t n es) := by
  refine ⟨beyond h es,?_⟩
  induction es generalizing t μ n with
  | nil => trivial
  | cons e es ih =>
    cases e with
    | ask i =>
      have caller : active t μ (key n) := ⟨h.1.2.2,(solo h).1⟩
      rw [schedule,concatenate]
      exact ⟨notOnAQuestion h i,ih (h.answer caller i).2.2⟩
    | toggle i =>
      rw [schedule,concatenate]
      exact ⟨ofLive ⟨enabledMore (oldWithin h.1) (oldPair i).1,trivial⟩,ih (h.change i)⟩
    | replace m o =>
      rw [schedule,concatenate]
      obtain ⟨on,_,next⟩ := canReplace h m o
      exact ⟨ofLive on,ih next⟩

theorem noSwitch (h : stays n t μ) (es : List Event) :
    let L := schedule t n es
    handlesAll t μ es ∧
      ensures ⟨t,μ,∅,L⟩ (fun v => v = ⟨run t L,written t μ L,∅,[]⟩) := by
  obtain ⟨ok,plain⟩ := continueWith es h
  exact ⟨ok,(noOthers plain _).mpr rfl⟩

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
