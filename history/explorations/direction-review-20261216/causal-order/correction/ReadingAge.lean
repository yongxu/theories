import Paths
import ResponseTiming

/-!
# ReadingAge: Intrinsic Causal Reading Lag by Global Actual Event Count

Defines reading lag intrinsically as the length of a causal execution path `D.Path z x`
between the state `z` where a reading is taken and the current cut `x`, without introducing
any external linear clock or finiteness assumption on the global graph. Note that `aged` counts
the global number of actual events between `z` and `x` (including unrelated concurrent events)
and allows any physically feasible prefix cut `z` within `n` steps of `x`, rather than only
prefixes actually sampled along a designated execution path:
- `aged`: admissible readings at `(x, d)` within lag `n` global actual events (either at `x`
  itself or at any physically feasible earlier cut `z` where `d` was already available, not
  restricted to prefixes sampled along a designated execution path).
- `aged_total`, `aged_mono`, `aged_one`: totality, monotonicity in the lag bound, and exact
  coincidence with one-step `lagged` at lag `1`.
- `bare`: a reading whose notice set is empty (`fun _ => False`).
- `bare_by`: for any cut `x` and any non-causal channel `C`, there is a single lag bound `n`
  uniform across all actions `d` available at `x` such that every such `d` can read `bare (I.view d)`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- Admissible readings at `(x, d)` with global actual-event lag at most `n`: taken at any
physically feasible prefix cut `z` (either `x` itself or an earlier cut where `d` was already
available, not restricted to prefixes sampled along a designated execution path) connected to `x`
by a finite path of length at most `n`, counting all global actual events including unrelated
concurrent events. -/
def aged (I : Feed H) (C : E → E → Prop) (n : Nat) (x : S) (d : E)
    (o : Report.{u} × (Report.{u} → Prop)) : Prop :=
  ∃ z, (z = x ∨ Available H d z) ∧ (∃ p : D.Path z x, p.length ≤ n) ∧ observation I C z d = o

/-- Every `(x, d)` admits at least its current reading at any lag bound `n`. -/
theorem aged_total (I : Feed H) (C : E → E → Prop) (n : Nat) :
    ∀ x d, ∃ o, aged I C n x d o :=
  fun x d => ⟨observation I C x d, x, Or.inl rfl, ⟨Path.nil x, Nat.zero_le n⟩, rfl⟩

/-- Increasing the lag bound preserves all admissible readings. -/
theorem aged_mono {I : Feed H} {C : E → E → Prop} {i j : Nat} {x : S} {d : E}
    {o : Report.{u} × (Report.{u} → Prop)}
    (hij : i ≤ j) (h : aged I C i x d o) : aged I C j x d o := by
  rcases h with ⟨z, hz, ⟨p, hp⟩, hobs⟩
  exact ⟨z, hz, ⟨p, Nat.le_trans hp hij⟩, hobs⟩

/-- Lag bound `1` coincides exactly with one-step `lagged`. -/
theorem aged_one (I : Feed H) (C : E → E → Prop) : aged I C 1 = lagged I C := by
  funext x d o
  apply propext
  constructor
  · rintro ⟨z, hz, ⟨p, hp⟩, hobs⟩
    cases p with
    | nil _ =>
      exact Or.inl hobs
    | cons hstep tail =>
      cases tail with
      | nil _ =>
        rcases hz with rfl | hav
        · exact Or.inl hobs
        · exact Or.inr ⟨z, hstep, hav, hobs⟩
      | cons _ _ =>
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hp))
  · rintro (hobs | ⟨z, hstep, hav, hobs⟩)
    · exact ⟨x, Or.inl rfl, ⟨Path.nil x, Nat.zero_le 1⟩, hobs⟩
    · exact ⟨z, Or.inr hav, ⟨Path.cons hstep (Path.nil x), Nat.le_refl 1⟩, hobs⟩

/-- A bare reading carrying only the local report with an empty notice set. -/
def bare (p : Report.{u}) : Report.{u} × (Report.{u} → Prop) :=
  (p, fun _ => False)

/-- For any cut `x` and non-causal channel `C`, there is a single lag bound `n` common to all
actions `d` available at `x` under which every such `d` can read its bare report `bare (I.view d)`. -/
theorem bare_by (I : Feed H) (C : E → E → Prop)
    (parallel : ∀ {d e}, C d e → ¬H.net.prec d e) (x : S) :
    ∃ n, ∀ d, Available H d x → aged I C n x d (bare (I.view d)) := by
  rcases Reach.hasPath (H.laws.rooted x) with ⟨q⟩
  refine ⟨q.length, fun d hd => ?_⟩
  rcases just_before H d with ⟨z, hz, hadd⟩
  have hz_avail : Available H d z := ⟨H.origin d, hadd⟩
  have hrx : Ready H.net (H.seen x) d := let ⟨_, h⟩ := hd; AddsOne.ready h
  have hzx : D.Reach z x :=
    (H.reach_iff z x).mpr fun e he => hrx.2 e ((hz e).mp he)
  rcases Reach.hasPath hzx with ⟨p⟩
  rcases Reach.hasPath (H.laws.rooted z) with ⟨r⟩
  have hlen : r.length + p.length = q.length :=
    (Path.length_append r p).symm.trans (H.laws.paths_length_eq (r.append p) q)
  have hp : p.length ≤ q.length := by
    rw [← hlen]
    exact Nat.le_add_left _ _
  have hnot : notice C (record H I.view z) d = fun _ => False := by
    funext _
    apply propext
    constructor
    · rintro ⟨e, hed, hze, _⟩
      exact parallel hed ((hz e).mp hze)
    · exact False.elim
  have hobs : observation I C z d = bare (I.view d) :=
    congrArg (Prod.mk (I.view d)) hnot
  exact ⟨z, Or.inr hz_avail, ⟨p, hp⟩, hobs⟩

end Intrinsic.Repair
