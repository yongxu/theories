import ForcedResponse
import LiveStream
import OnlineControl

/-!
# ForcedBounds: Gate-Free Streaming Bounds on the Anchored Expansion Family

Eliminates any pre-given global `gate` table from the streaming memory bounds on `B.grow.model`:
- `obligations B` packages the aftercare mandate for `{first, second}`, `{fixup T}`, `wanted`, and
  `access B.grow.model (job T)`.
- `Meets B dup push ask initial` states local safety and local availability along finite prefixes
  `visits` of `repeatRun`, with no pre-given `gate`.
- `Background.meets_iff` shows `Meets` is equivalent to the existence of a `Reader` and `RepeatsOn`
  invariant for `operate B v` starting at `initial`.
- `Background.meets_bounds` derives the 4-state and (under `dup (.inr report)` and
  `dup (.inr review)`, i.e. `q, s` repeatable) 7-state lower bounds on internal memory states in `V`
  directly from `Meets`.
- `Background.meets_sharp` matches both bounds with `cyclic` (no duplicates) and `Expansion.replay`
  (all duplicates).

Scope: bounds apply to reachable runs from the designated `initial` summary along finite prefixes;
no claim is made outside that initial state or for progress under unbounded duplicate resends.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T V : Type u}

/-- Aftercare mandate for `{first, second}` and `{fixup T}` targeting `wanted` and downstream
access `access B.grow.model (job T)`. -/
abbrev obligations (B : Background T) :=
  aftercare B.grow.model (EitherAct (.inr first) (.inr second)) (fun d => d = fixup T)
    (wanted (.inr first) (.inr second) (disputed B.grow.model (.inr report) (.inr review)))
    (access B.grow.model (job T))

/-- Gate-free online streaming specification: along finite `visits` from `initial`, every permitted
single-event step is allowed by `obligations B`, and whenever `obligations B` needs service some
non-optional step is permitted. Does not assume a pre-given gate or progress under unbounded
resends. -/
def Meets (B : Background T) (dup : Node (Plus T) → Prop) (push : Node (Plus T) → V → V)
    (ask : Node (Plus T) → V → Prop) (initial : V) : Prop :=
  ∀ x m, visits B.grow.model (watched T) dup push ask initial x m →
    (∀ d y, AddsOne B.grow.model d x y →
      (¬watched T d ∨ ask d m) → (obligations B).allow x d y) ∧
    ((obligations B).need x →
      ∃ d y, AddsOne B.grow.model d x y ∧ ¬(obligations B).optional d ∧
        (¬watched T d ∨ ask d m))

/-- Under `Anchored B`, satisfying the gate-free specification `Meets` from `initial` is equivalent
to having a `Reader` and `RepeatsOn` invariant for `operate B v` starting at `initial`. -/
theorem Background.meets_iff (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}} (hv : Signals (immediate B.grow.model) update5 v)
    (dup : Node (Plus T) → Prop) (push : Node (Plus T) → V → V)
    (ask : Node (Plus T) → V → Prop) (initial : V) :
    Meets B dup push ask initial ↔
      ∃ fits, fits B.grow.world.root initial ∧
        Reader B.grow.model (operate B v) (watched T) push ask fits ∧
        RepeatsOn B.grow.model dup push fits := by
  constructor
  · intro hrun
    let localRun : LocalService B.grow.model (obligations B) push ask
        (visits B.grow.model (watched T) dup push ask initial) :=
      { start := ⟨initial, Reach.refl (B.grow.world.root, initial)⟩
        next := fun _ _ hm d _ hadd hperm => Reach.tail hm (Or.inl ⟨d, hadd, hperm, rfl⟩)
        safe := fun x m hm => (hrun x m hm).1
        move := fun x m hm => (hrun x m hm).2 }
    have control : ∀ e, watched T e ↔ ¬(obligations B).free e :=
      fun _ => ⟨fun h hn => hn h, Classical.byContradiction⟩
    have forced : ForcedService B.grow.model (obligations B) :=
      aftercare_forced (r := fixup T)
        (good := wanted (.inr first) (.inr second)
          (disputed B.grow.model (.inr report) (.inr review)))
        (fixed := access B.grow.model (job T))
        B.grow.exclusive (fun _ _ _ => wanted_unique)
    have hreader := forced.reader control (B.implements trim hv).2 localRun
    refine ⟨fun x m => visits B.grow.model (watched T) dup push ask initial x m ∧
        (gated B.grow.model (operate B v)).Reach B.grow.world.root x,
      ⟨Reach.refl (B.grow.world.root, initial), Reach.refl B.grow.world.root⟩, hreader, ?_⟩
    exact fun x m ⟨hvis, hx⟩ d hdup hseen =>
      ⟨visits_repeat B.grow.model (watched T) dup push ask initial x m hvis d hdup hseen, hx⟩
  · rintro ⟨fits, h0, hreader, hrep⟩ x m hvis
    rcases hreader.visit_sound (fun _ _ h => Or.inl h) hrep h0 hvis with ⟨hx, hfit⟩
    have hreact := (B.implements trim hv).2
    refine ⟨fun d y hadd hperm => ?_, fun hneed => ?_⟩
    · exact hreact.safe x hx d y hadd
        ((hreader.permitted (fun _ _ h => Or.inl h) hfit ⟨y, hadd⟩).mpr hperm)
    · rcases hreact.move hx hneed with ⟨d, y, hadd, hno, hgate⟩
      exact ⟨d, y, hadd, hno,
        (hreader.permitted (fun _ _ h => Or.inl h) hfit ⟨y, hadd⟩).mp hgate⟩

/-- Any gate-free online controller satisfying `Meets` on an anchored background requires at least 4
distinct internal memory states in `V`, and at least 7 when `report` and `review` (`q, s`) may be
duplicated. -/
theorem Background.meets_bounds (B : Background T) (trim : Anchored B)
    {dup : Node (Plus T) → Prop} {push : Node (Plus T) → V → V}
    {ask : Node (Plus T) → V → Prop} {initial : V}
    (run : Meets B dup push ask initial) :
    (∃ vs : List V, vs.length = 4 ∧ vs.Nodup) ∧
    (dup (.inr report) → dup (.inr review) → ∃ vs : List V, vs.length = 7 ∧ vs.Nodup) := by
  rcases signals_exist (immediate B.grow.model) update5.{u} with ⟨v, hv⟩
  rcases (B.meets_iff trim hv dup push ask initial).mp run with ⟨_, _, hreader, hrep⟩
  rcases B.bounds (B.implements trim hv) hreader with ⟨h4, h7⟩
  refine ⟨h4, fun hq hs => h7 ?_⟩
  rintro x m hfit d (rfl | rfl) hseen
  · exact hrep x m hfit (.inr report) hq hseen
  · exact hrep x m hfit (.inr review) hs hseen

/-- Matching upper bounds for `Meets`: `cyclic` realizes `Meets` without duplicates, and
`Expansion.replay` realizes `Meets` with arbitrary duplicate resends (from their initial states,
along finite prefixes). -/
theorem Background.meets_sharp (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}} (hv : Signals (immediate B.grow.model) update5 v) :
    (∃ m, Meets B (fun _ => False) (forward cyclic.{u} v) (answer cyclic.{u} v) m) ∧
    (∃ m, Meets B (fun _ => True) (forward Expansion.replay.{u} v)
      (answer Expansion.replay.{u} v) m) := by
  rcases B.sharp trim hv with ⟨hc, hr, hrep⟩
  rcases hc.start with ⟨mc, hmc⟩
  rcases hr.start with ⟨mr, hmr⟩
  exact
    ⟨⟨mc, (B.meets_iff trim hv (fun _ => False) (forward cyclic.{u} v) (answer cyclic.{u} v) mc).mpr
        ⟨Fits B cyclic.{u} v, hmc, hc, fun _ _ _ _ hf => False.elim hf⟩⟩,
     ⟨mr, (B.meets_iff trim hv (fun _ => True) (forward Expansion.replay.{u} v)
          (answer Expansion.replay.{u} v) mr).mpr
        ⟨Fits B Expansion.replay.{u} v, hmr, hr,
          fun x m hfit d _ hseen => hrep x m hfit d hseen⟩⟩⟩

end Intrinsic.Repair.Expansion
