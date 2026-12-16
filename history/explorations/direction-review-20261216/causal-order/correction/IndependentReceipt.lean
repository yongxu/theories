import RoutedStep

/-!
# IndependentReceipt: Independent Receipt-Reading Handover under Separate Replay

Models an independent receiver/reporter that maintains its own memory `U` driven solely by its own
message wire `wire : E → Option N`, while the original fixed-menu controller runs on `route : E → Option M`.
Controller replay (`control`) and receiver replay (`replay`) occur independently at the current
physical state `x`, and the receiver must read `goal x` from its own memory `u` (`reads`) rather
than probing physical availability directly.

Note: `ReadsOwn` is not automatically lifted to `ReportsBy` along `route`, because independent
receiver replay need not be simulable by the controller's own memory.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E M N U V B : Type} {D : System S}

/-- An independent receiver invariant `fits x v u` tracking a fixed-menu controller `(x, v)`
together with receiver memory `u` updated over `wire`, closed under joint causal steps (`move`),
independent controller replay (`control`), and independent receiver replay (`replay`), and reading
`goal x` purely from `u` (`reads`). -/
structure Reports (H : Presentation D E) (goal : S → Prop) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B)
    (wire : E → Option N) (update : N → U → U) (start : U)
    (say : U → Prop) (fits : S → V → U → Prop) : Prop where
  root : fits D.root init start
  move : ∀ x v u, fits x v u → ∀ d y, AddsOne H d x y → menu (pick v) d →
    fits y (pushAt route step d v) (pushAt wire update d u)
  control : ∀ x v u, fits x v u → ∀ d, H.seen x d → fits x (pushAt route step d v) u
  replay : ∀ x v u, fits x v u → ∀ d, H.seen x d → fits x v (pushAt wire update d u)
  reads : ∀ x v u, fits x v u → (say u ↔ goal x)

/-- Existence of an independent receiver over `wire` that reports `goal` alongside the controller. -/
def ReportsBy (H : Presentation D E) (goal : S → Prop) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B)
    (wire : E → Option N) : Prop :=
  ∃ (U : Type) (update : N → U → U) (start : U) (say : U → Prop) (fits : S → V → U → Prop),
    Reports H goal menu route step init pick wire update start say fits

/-- The controller itself can read `goal x` directly from its own reachable memory `v`. -/
def ReadsOwn (H : Presentation D E) (goal : S → Prop) (menu : B → E → Prop)
    (route : E → Option M) (step : M → V → V) (init : V) (pick : V → B) : Prop :=
  ∃ say : V → Prop, ∀ x v, Running H menu route step init pick x v → (say v ↔ goal x)

section

variable {H : Presentation D E} {goal : S → Prop} {menu : B → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {wire : E → Option N} {update : N → U → U} {start : U}
  {say : U → Prop} {fits : S → V → U → Prop}
  {x y : S} {v : V} {d : E}

/-- Every reachable controller state `(x, v)` is covered by some receiver memory `u`. -/
theorem Reports.covers
    (r : Reports H goal menu route step init pick wire update start say fits)
    (here : Running H menu route step init pick x v) : ∃ u, fits x v u := by
  have hcov : ∀ z, (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z →
      ∃ u, fits z.1 z.2 u := by
    intro z hz
    induction hz with
    | refl =>
      exact ⟨start, r.root⟩
    | tail _ hstep ih =>
      rcases ih with ⟨u, hu⟩
      rcases hstep with ⟨e, hadd, hmenu, hpush⟩ | ⟨e, hseen, hfst, hpush⟩
      · rw [hpush]
        exact ⟨pushAt wire update e u, r.move _ _ u hu e _ hadd hmenu⟩
      · rw [hfst, hpush]
        exact ⟨u, r.control _ _ u hu e hseen⟩
  exact hcov (x, v) here

/-- If a granted causal step `d` flips `goal` from false at `x` to true at `y`, then any
independent receiver reporting `goal` over `wire` must receive a `Novel` message on `wire` at `x`. -/
theorem ReportsBy.change
    (r : ReportsBy H goal menu route step init pick wire)
    (here : Running H menu route step init pick x v)
    (a : AddsOne H d x y) (grant : menu (pick v) d)
    (before : ¬goal x) (after : goal y) : Novel H wire x d := by
  rcases r with ⟨U, update, start, say, fits, hr⟩
  rcases hr.covers here with ⟨u, hu⟩
  have hy : fits y (pushAt route step d v) (pushAt wire update d u) :=
    hr.move x v u hu d y a grant
  have hsay : say (pushAt wire update d u) := (hr.reads _ _ _ hy).mpr after
  apply Classical.byContradiction
  intro hnn
  have hknown : Known H wire x d := known_of_not_novel hnn
  have hx : fits x v (pushAt wire update d u) := by
    cases hwd : wire d with
    | none =>
      simp only [pushAt, hwd]
      exact hu
    | some n =>
      simp only [pushAt, hwd]
      rcases hknown n hwd with ⟨e, he, hwe⟩
      have hrep := hr.replay x v u hu e he
      simp only [pushAt, hwe] at hrep
      exact hrep
  exact before ((hr.reads x v (pushAt wire update d u) hx).mp hsay)

/-- If a granted causal step `d` flips `goal` from false at `x` to true at `y`, then a controller
reading `goal` from its own memory must receive a `Novel` message on `route` at `x`. -/
theorem ReadsOwn.change
    (r : ReadsOwn H goal menu route step init pick)
    (here : Running H menu route step init pick x v)
    (a : AddsOne H d x y) (grant : menu (pick v) d)
    (before : ¬goal x) (after : goal y) : Novel H route x d := by
  rcases r with ⟨say, hsay⟩
  have hy : Running H menu route step init pick y (pushAt route step d v) :=
    Reach.tail here (Or.inl ⟨d, a, grant, rfl⟩)
  have hval : say (pushAt route step d v) := (hsay y (pushAt route step d v) hy).mpr after
  apply Classical.byContradiction
  intro hnn
  have hx : Running H menu route step init pick x (pushAt route step d v) :=
    (known_of_not_novel hnn).push here
  exact before ((hsay x (pushAt route step d v) hx).mp hval)

/-- Any predicate `say` on first-receipt lists along `wire` that matches `goal` on `Firsts`
yields an independent receiver `ReportsBy` when the controller executes `gate`. -/
theorem reports_of_firsts {gate : S → E → Prop}
    (ok : Executes H gate (fixedMenus menu) route step init pick)
    (say : List N → Prop)
    (answer : ∀ x ls, Firsts H gate wire x ls → (say ls ↔ goal x)) :
    ReportsBy H goal menu route step init pick wire := by
  rcases learned H gate wire with ⟨hobs, hrep⟩
  refine ⟨List N, learn, [], say,
    fun x v ls => Running H menu route step init pick x v ∧ Firsts H gate wire x ls, ?_⟩
  exact
    { root := ⟨Reach.refl (D.root, init), Firsts.start⟩
      move := fun x v ls ⟨hv, hls⟩ d y hadd hmenu =>
        ⟨Reach.tail hv (Or.inl ⟨d, hadd, hmenu, rfl⟩),
          hobs.next x ls hls d y hadd ((ok (x, v) hv d ⟨y, hadd⟩).mp hmenu)⟩
      control := fun x v ls ⟨hv, hls⟩ d hseen =>
        ⟨Reach.tail hv (Or.inr ⟨d, hseen, rfl, rfl⟩), hls⟩
      replay := fun x v ls ⟨hv, hls⟩ d hseen =>
        ⟨hv, hrep x ls hls d hseen⟩
      reads := fun x _ ls ⟨_, hls⟩ => answer x ls hls }

end

end Intrinsic.Repair.Receipt.Request
