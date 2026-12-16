import ReplayOrbit
import LiveSources

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E V M : Type u} {D : System S} {B : Type}

/-- A finite replay burst at fixed physical state `x`: memory moves from `v` to `w` by replaying
finitely many messages routed from events already seen at `x`. -/
def Burst (H : Presentation D E) (route : E → Option M) (step : M → V → V)
    (x : S) (v w : V) : Prop :=
  ∃ ls : List M, (∀ m, m ∈ ls → ∃ d, H.seen x d ∧ route d = some m) ∧ Echoes step ls v w

/-- Zero-length replay burst at any physical state `x` and memory `v`. -/
theorem Burst.same (H : Presentation D E) (route : E → Option M) (step : M → V → V)
    (x : S) (v : V) : Burst H route step x v v := by
  refine ⟨[], ?_, Echoes.same v⟩
  intro _ hm
  cases hm

section

variable {H : Presentation D E} {supply : B → S → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

/-- Any finite replay burst of already seen events preserves reachability in `driven`. -/
theorem Burst.reach {x : S} {v w : V} (b : Burst H route step x v w)
    (h : (driven H supply route step init pick).Reach (D.root, init) (x, v)) :
    (driven H supply route step init pick).Reach (D.root, init) (x, w) := by
  rcases b with ⟨ls, hseen, hech⟩
  revert h
  induction hech with
  | same =>
    intro hv
    exact hv
  | add _ hm ih =>
    intro hv
    rcases hseen _ hm with ⟨d, hd, hrd⟩
    exact Reach.tail (ih hv) (Or.inr ⟨d, hd, rfl, by simp only [pushAt, hrd]⟩)

end

/-- Active physical progress step in the joint system: one non-optional physical step offered by
the selected source `pick z.2`, followed by an arbitrary finite replay burst of already seen
events at the new physical state. Endless replays without a physical step do not count as a pulse. -/
def pulse (H : Presentation D E) (K : Mandate S E) (supply : B → S → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B) : System (S × V) where
  root := (D.root, init)
  step z w := ∃ d, AddsOne H d z.1 w.1 ∧ supply (pick z.2) z.1 d ∧ ¬K.optional d ∧
    Burst H route step w.1 (pushAt route step d z.2) w.2

/-- Live reactive service directly on the joint `driven` execution, without assuming a pre-installed
gate: at every reachable `(state, memory)` pair, all available `K.free` events are supplied, every
supplied transition obeys `K.allow` (allowing non-unique actions), and service completes in finitely
many actual active physical `pulse` steps without waiting on optional arrivals, even with arbitrary
finite replay bursts of already seen messages between steps (while infinite pure replay without a
physical step does not count as progress). -/
structure Serves (H : Presentation D E) (K : Mandate S E) (supply : B → S → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B) : Prop where
  free : ∀ z, (driven H supply route step init pick).Reach (D.root, init) z →
    ∀ d, Available H d z.1 → K.free d → supply (pick z.2) z.1 d
  safe : ∀ z, (driven H supply route step init pick).Reach (D.root, init) z →
    ∀ d y, AddsOne H d z.1 y → supply (pick z.2) z.1 d → K.allow z.1 d y
  progress : ∀ z, (driven H supply route step init pick).Reach (D.root, init) z →
    Sure (pulse H K supply route step init pick) (fun w => ¬K.need w.1) z

section

variable {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

/-- Exact realization of a reactive target `goal` that admits all `K.free` events yields live
reactive service `Serves` for the joint `driven` execution. -/
theorem Executes.serves {goal : S → E → Prop} (ok : Executes H goal supply route step init pick)
    (hr : Reacts H K goal) (free : ∀ x d, K.free d → goal x d) :
    Serves H K supply route step init pick := by
  have lift : ∀ x, Sure (active H K goal) (fun y => ¬K.need y) x →
      ∀ v, (driven H supply route step init pick).Reach (D.root, init) (x, v) →
        Sure (pulse H K supply route step init pick) (fun w => ¬K.need w.1) (x, v) := by
    intro x hs
    induction hs with
    | hit hnot =>
      intro _ _
      exact Sure.hit hnot
    | more hstep _ ih =>
      intro v hv
      refine Sure.more ?_ ?_
      · rcases hstep with ⟨y, d, hadd, hgoal, hno⟩
        have hsup := (ok (_, v) hv d ⟨y, hadd⟩).mpr hgoal
        exact ⟨(y, pushAt route step d v), d, hadd, hsup, hno,
          Burst.same H route step y (pushAt route step d v)⟩
      · rintro ⟨y, w⟩ ⟨d, hadd, hsup, hno, hburst⟩
        have hgoal := (ok (_, v) hv d ⟨y, hadd⟩).mp hsup
        have hmid : (driven H supply route step init pick).Reach (D.root, init)
            (y, pushAt route step d v) :=
          Reach.tail hv (Or.inl ⟨d, hadd, hsup, rfl⟩)
        exact ih y ⟨d, hadd, hgoal, hno⟩ w (Burst.reach hburst hmid)
  exact
    { free := fun z hz d hav hfree => (ok z hz d hav).mpr (free z.1 d hfree)
      safe := by
        rintro ⟨x, v⟩ hz d y hadd hsup
        have hreach : (gated H goal).Reach D.root x := (ok.reach_iff x).mpr ⟨v, hz⟩
        have hgoal := (ok (x, v) hz d ⟨y, hadd⟩).mp hsup
        exact hr.safe x hreach d y hadd hgoal
      progress := by
        rintro ⟨x, v⟩ hv
        exact lift x (hr.progress x ((ok.reach_iff x).mpr ⟨v, hv⟩)) v hv }

end

end Intrinsic.Repair.Receipt
