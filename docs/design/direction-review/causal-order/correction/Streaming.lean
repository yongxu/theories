import ReactiveControl

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E V : Type u} {D : System S}

/-- Streaming reader tracking a gated presentation via an inductive summary relation `fits`.
`fits` is the proof certificate and may relate a state to multiple summaries; an executor only uses
an initial summary, `push`, and `ask` without extra inputs. Indexing `push`/`ask` by events gives
a stronger lower-bound benchmark; anonymous-signal instances are handled outside this file. -/
structure Reader (H : Presentation D E) (gate : S → E → Prop) (controlled : E → Prop)
    (push : E → V → V) (ask : E → V → Prop) (fits : S → V → Prop) : Prop where
  start : ∃ m, fits D.root m
  next : ∀ x m, fits x m → ∀ d y, AddsOne H d x y → gate x d → fits y (push d m)
  answers : ∀ x m, fits x m → ∀ d, controlled d → Available H d x → (gate x d ↔ ask d m)

/-- Duplicate-message tolerance: re-pushing an already seen event may change the internal summary,
as long as the resulting summary still satisfies `fits x`. Idempotence and order-independence are
not required. -/
def Repeats (H : Presentation D E) (push : E → V → V) (fits : S → V → Prop) : Prop :=
  ∀ x m, fits x m → ∀ d, H.seen x d → fits x (push d m)

variable {H : Presentation D E} {gate : S → E → Prop} {controlled : E → Prop}
  {push : E → V → V} {ask : E → V → Prop} {fits : S → V → Prop}

/-- Every state reachable under `gated H gate` admits some summary satisfying `fits`. -/
theorem Reader.at_reach (h : Reader H gate controlled push ask fits) {x : S}
    (hx : (gated H gate).Reach D.root x) : ∃ m, fits x m := by
  induction hx with
  | refl => exact h.start
  | tail _ hstep ih =>
    rcases ih with ⟨m, hm⟩
    rcases hstep with ⟨d, hadd, hgate⟩
    exact ⟨push d m, h.next _ m hm d _ hadd hgate⟩

/-- On any available event `d` at a summary `m` fitting `x`, `gate x d` agrees with
`¬controlled d ∨ ask d m`. -/
theorem Reader.permitted (h : Reader H gate controlled push ask fits)
    (free : ∀ x d, ¬controlled d → gate x d) {x : S} {m : V} (hf : fits x m)
    {d : E} (ha : Available H d x) :
    gate x d ↔ ¬controlled d ∨ ask d m := by
  by_cases hc : controlled d
  · constructor
    · intro hg
      exact Or.inr ((h.answers x m hf d hc ha).mp hg)
    · rintro (hnc | ha')
      · exact False.elim (hnc hc)
      · exact (h.answers x m hf d hc ha).mpr ha'
  · exact ⟨fun _ => Or.inl hc, fun _ => free x d hc⟩

/-- Joint execution of `H` and a streaming executor initialized at `initial`, advancing solely via
`push` and `ask`. -/
def monitored (H : Presentation D E) (controlled : E → Prop)
    (push : E → V → V) (ask : E → V → Prop) (initial : V) : System (S × V) where
  root := (D.root, initial)
  step := fun z z' => ∃ d, AddsOne H d z.1 z'.1 ∧
    (¬controlled d ∨ ask d z.2) ∧ z'.2 = push d z.2

/-- Every state reached by `monitored` projects to a `gated H gate`-reachable state whose summary
satisfies `fits`. -/
theorem Reader.of_execution (h : Reader H gate controlled push ask fits)
    (free : ∀ x d, ¬controlled d → gate x d) {m : V} (h0 : fits D.root m) {z : S × V}
    (hr : (monitored H controlled push ask m).Reach (D.root, m) z) :
    (gated H gate).Reach D.root z.1 ∧ fits z.1 z.2 := by
  induction hr with
  | refl => exact ⟨Reach.refl D.root, h0⟩
  | tail _ hstep ih =>
    rcases hstep with ⟨d, hadd, hperm, hpush⟩
    have hgate := (h.permitted free ih.2 ⟨_, hadd⟩).mpr hperm
    refine ⟨Reach.tail ih.1 ⟨d, hadd, hgate⟩, ?_⟩
    rw [hpush]
    exact h.next _ _ ih.2 d _ hadd hgate

/-- Starting from any initial summary fitting `D.root`, `monitored` realizes the exact set of
states reachable under `gated H gate`. -/
theorem Reader.executes (h : Reader H gate controlled push ask fits)
    (free : ∀ x d, ¬controlled d → gate x d) {m : V} (h0 : fits D.root m) (x : S) :
    (gated H gate).Reach D.root x ↔ ∃ n,
      (monitored H controlled push ask m).Reach (D.root, m) (x, n) := by
  constructor
  · intro hx
    induction hx with
    | refl => exact ⟨m, Reach.refl (D.root, m)⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      rcases hstep with ⟨d, hadd, hgate⟩
      have hf := (h.of_execution free h0 hn).2
      have hperm := (h.permitted free hf ⟨_, hadd⟩).mp hgate
      exact ⟨push d n, Reach.tail hn ⟨d, hadd, hperm, rfl⟩⟩
  · rintro ⟨_, hn⟩
    exact (h.of_execution free h0 hn).1

end Intrinsic.Repair
