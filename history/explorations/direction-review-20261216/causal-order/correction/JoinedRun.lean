import ResidualSwitch
import LiveStream

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E W M V U : Type u} {D : System S}

/-!
# Joined Execution of Streaming Controller and Downstream Receiver

Combines the live streaming controller `(push, ask, start)`, upstream presentation `H`,
routed downstream memory `(V, step, initial)`, and downstream action system `L` into a single
transition system `joined` with no global `gate` oracle at runtime. Fresh events update both
paths; each path may independently replay already seen events.
-/

/-- Joint transition system combining a live streaming controller, upstream presentation `H`,
routed receiver memory `V`, and downstream system `L`, without a runtime global `gate`. -/
def joined (H : Presentation D E) (ctl dup : E → Prop) (push : E → W → W)
    (ask : E → W → Prop) (start : W) (route : E → Option M) (L : System U)
    (step : M → V → V) (initial : V) (permit : V → U → Prop) :
    System ((S × V × U) × W) where
  root := ((D.root, initial, L.root), start)
  step := fun a b =>
    (∃ d, AddsOne H d a.1.1 b.1.1 ∧ (¬ctl d ∨ ask d a.2) ∧ b.2 = push d a.2 ∧
      b.1.2.1 = pushAt route step d a.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∨
    (∃ d, H.seen a.1.1 d ∧ b.1.1 = a.1.1 ∧ b.1.2.1 = pushAt route step d a.1.2.1 ∧
      b.1.2.2 = a.1.2.2 ∧ b.2 = a.2) ∨
    (∃ d, dup d ∧ H.seen a.1.1 d ∧ b.1 = a.1 ∧ b.2 = push d a.2) ∨
    (b.1.1 = a.1.1 ∧ b.1.2.1 = a.1.2.1 ∧ b.2 = a.2 ∧
      L.step a.1.2.2 b.1.2.2 ∧ permit a.1.2.1 a.1.2.2)

/-- Every reachable state of `joined` projects to a reachable state of `linked` under `gate`
while preserving the controller summary invariant `fits`. -/
theorem joined_sound {H : Presentation D E} {gate : S → E → Prop} {ctl dup : E → Prop}
    {push : E → W → W} {ask : E → W → Prop} {fits : S → W → Prop} {start : W}
    {route : E → Option M} {L : System U} {step : M → V → V} {initial : V}
    {permit : V → U → Prop}
    (read : Reader H gate ctl push ask fits)
    (free : ∀ x d, ¬ctl d → gate x d)
    (rep : RepeatsOn H dup push fits)
    (h0 : fits D.root start)
    {z : (S × V × U) × W}
    (hr : (joined H ctl dup push ask start route L step initial permit).Reach
      (joined H ctl dup push ask start route L step initial permit).root z) :
    (linked H gate route True L step initial permit).Reach
      (linked H gate route True L step initial permit).root z.1 ∧ fits z.1.1 z.2 := by
  induction hr with
  | refl =>
    exact ⟨Reach.refl (linked H gate route True L step initial permit).root, h0⟩
  | tail _ hstep ih =>
    rcases hstep with
      ⟨d, hadd, hperm, hpush, hv, hp⟩ |
      ⟨d, hseen, hx, hv, hp, hw⟩ |
      ⟨d, hdup, hseen, hz1, hw⟩ |
      ⟨hx, hv, hw, hLstep, hpermit⟩
    · have hgate := (read.permitted free ih.2 ⟨_, hadd⟩).mpr hperm
      refine ⟨Reach.tail ih.1 (Or.inl ⟨d, hadd, hgate, hv, hp⟩), ?_⟩
      rw [hpush]
      exact read.next _ _ ih.2 d _ hadd hgate
    · refine ⟨Reach.tail ih.1 (Or.inr (Or.inl ⟨d, trivial, hseen, hx, hv, hp⟩)), ?_⟩
      rw [hx, hw]
      exact ih.2
    · rw [hz1, hw]
      exact ⟨ih.1, rep _ _ ih.2 d hdup hseen⟩
    · refine ⟨Reach.tail ih.1 (Or.inr (Or.inr ⟨hx, hv, hLstep, hpermit⟩)), ?_⟩
      rw [hx, hw]
      exact ih.2

/-- Reachability in `linked` under `gate` coincides with the first projection of reachability
in `joined`. -/
theorem joined_reach_iff {H : Presentation D E} {gate : S → E → Prop} {ctl dup : E → Prop}
    {push : E → W → W} {ask : E → W → Prop} {fits : S → W → Prop} {start : W}
    {route : E → Option M} {L : System U} {step : M → V → V} {initial : V}
    {permit : V → U → Prop}
    (read : Reader H gate ctl push ask fits)
    (free : ∀ x d, ¬ctl d → gate x d)
    (rep : RepeatsOn H dup push fits)
    (h0 : fits D.root start)
    {z : S × V × U} :
    (linked H gate route True L step initial permit).Reach
        (linked H gate route True L step initial permit).root z ↔
      ∃ w, (joined H ctl dup push ask start route L step initial permit).Reach
        (joined H ctl dup push ask start route L step initial permit).root (z, w) := by
  constructor
  · intro hr
    induction hr with
    | refl =>
      exact ⟨start, Reach.refl (joined H ctl dup push ask start route L step initial permit).root⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, hw⟩
      rcases hstep with
        ⟨d, hadd, hgate, hv, hp⟩ |
        ⟨d, _, hseen, hx, hv, hp⟩ |
        ⟨hx, hv, hLstep, hpermit⟩
      · have hf := (joined_sound read free rep h0 hw).2
        have hperm := (read.permitted free hf ⟨_, hadd⟩).mp hgate
        exact ⟨push d w, Reach.tail hw (Or.inl ⟨d, hadd, hperm, rfl, hv, hp⟩)⟩
      · exact ⟨w, Reach.tail hw (Or.inr (Or.inl ⟨d, hseen, hx, hv, hp, rfl⟩))⟩
      · exact ⟨w, Reach.tail hw (Or.inr (Or.inr (Or.inr ⟨hx, hv, rfl, hLstep, hpermit⟩)))⟩
  · rintro ⟨_, hw⟩
    exact (joined_sound read free rep h0 hw).1

/-- A non-stuttering (`p ≠ q`) local move in `joined` occurs iff `L` steps from `p` to `q`
and `permit` enables local moves at memory `v` and state `p`. -/
theorem joined_move {H : Presentation D E} {ctl dup : E → Prop} {push : E → W → W}
    {ask : E → W → Prop} {start : W} {route : E → Option M} {L : System U}
    {step : M → V → V} {initial : V} {permit : V → U → Prop}
    {x : S} {v : V} {w : W} {p q : U} (hne : p ≠ q) :
    (joined H ctl dup push ask start route L step initial permit).step
        ((x, v, p), w) ((x, v, q), w) ↔
      L.step p q ∧ permit v p := by
  constructor
  · intro hjs
    rcases hjs with
      ⟨_, _, _, _, _, hEq⟩ |
      ⟨_, _, _, _, hEq, _⟩ |
      ⟨_, _, _, hEq, _⟩ |
      ⟨_, _, _, hstep, hperm⟩
    · exact False.elim (hne hEq.symm)
    · exact False.elim (hne hEq.symm)
    · exact False.elim (hne (congrArg (fun z : S × V × U => z.2.2) hEq).symm)
    · exact ⟨hstep, hperm⟩
  · rintro ⟨hstep, hperm⟩
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hstep, hperm⟩))

end Intrinsic.Repair.Receipt
