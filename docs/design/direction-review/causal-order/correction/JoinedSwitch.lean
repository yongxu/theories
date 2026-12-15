import JoinedRun

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E W M U : Type u} {D : System S}

/-- Switching `L` onward to `replace` in the runtime system `joined` without a global `gate`
oracle: there exist a routed-message memory `(V, step, initial)` and an enable/disable rule
`permit` such that at every reachable state `((x, v, p), w)`, non-stuttering local moves
(`p ≠ q`) occur iff `want x ∧ L.step p q`. -/
def Switches (H : Presentation D E) (ctl dup : E → Prop) (push : E → W → W)
    (ask : E → W → Prop) (start : W) (route : E → Option M) (L : System U)
    (replace : U → U → Prop) (want : S → Prop) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (initial : V) (permit : V → U → Prop),
    let J := joined H ctl dup push ask start route ({ L with step := replace }) step initial permit
    ∀ x v p q w, J.Reach J.root ((x, v, p), w) → p ≠ q →
      (J.step ((x, v, p), w) ((x, v, q), w) ↔ want x ∧ L.step p q)

/-- Runtime switching in `joined` is equivalent to `CanResume` under the induced `gate`,
preserving the downstream receiver `(V, step, initial, permit)` in both directions. -/
theorem switches_iff {H : Presentation D E} {gate : S → E → Prop} {ctl dup : E → Prop}
    {push : E → W → W} {ask : E → W → Prop} {fits : S → W → Prop} {start : W}
    {route : E → Option M} {L : System U} {replace : U → U → Prop} {want : S → Prop}
    (read : Reader H gate ctl push ask fits)
    (free : ∀ x d, ¬ctl d → gate x d)
    (rep : RepeatsOn H dup push fits)
    (h0 : fits D.root start) :
    Switches H ctl dup push ask start route L replace want ↔
      CanResume H gate route L replace want := by
  constructor
  · rintro ⟨V, step, initial, permit, hsw⟩
    dsimp only at hsw
    refine ⟨V, step, initial, permit, ?_⟩
    dsimp only
    intro x v p q hr hne
    rcases (joined_reach_iff (route := route) (L := { L with step := replace })
      (step := step) (initial := initial) (permit := permit) read free rep h0).mp hr with ⟨w, hw⟩
    exact Iff.trans (linked_move hne) (Iff.trans (joined_move hne).symm (hsw x v p q w hw hne))
  · rintro ⟨V, step, initial, permit, hcan⟩
    dsimp only at hcan
    refine ⟨V, step, initial, permit, ?_⟩
    dsimp only
    intro x v p q w hw hne
    have hr := (joined_reach_iff (route := route) (L := { L with step := replace })
      (step := step) (initial := initial) (permit := permit) read free rep h0).mpr ⟨w, hw⟩
    exact Iff.trans (joined_move hne) (Iff.trans (linked_move hne).symm (hcan x v p q hr hne))

/-- Under a productive `L.root` and a reachable upstream state satisfying `want`, runtime
switching in `joined` is possible iff `want` is visible along `route` and `replace` preserves
non-stuttering transitions from `L`-reachable productive states. -/
theorem switch_test {H : Presentation D E} {gate : S → E → Prop} {ctl dup : E → Prop}
    {push : E → W → W} {ask : E → W → Prop} {fits : S → W → Prop} {start : W}
    {route : E → Option M} {L : System U} {replace : U → U → Prop} {want : S → Prop}
    (read : Reader H gate ctl push ask fits)
    (free : ∀ x d, ¬ctl d → gate x d)
    (rep : RepeatsOn H dup push fits)
    (h0 : fits D.root start)
    (prod : Productive L L.root)
    (happens : ∃ x, (gated H gate).Reach D.root x ∧ want x) :
    Switches H ctl dup push ask start route L replace want ↔
      Visible H gate route want ∧ Preserves L replace := by
  rw [switches_iff read free rep h0, resume_criterion prod happens, visible_iff]

end Intrinsic.Repair.Receipt
