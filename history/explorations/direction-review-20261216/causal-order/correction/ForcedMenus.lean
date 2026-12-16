import MenuCriterion
import ChoiceByReceipts
import ForcedResponse

/-!
# ForcedMenus: Bridging Live Service and Forced Target Realization

For general mandates `K` where multiple distinct actions may be allowed, intrinsic fixed-menu live
service `CanServe` is governed by memory-indexed viability (`can_serve_iff` in `MenuCriterion.lean`)
rather than a single pre-determined action gate.

Under `ForcedService H K` — which constrains only that whenever a non-free step has a safe
(`K.allow`) realization at a state, `K.need` holds there and every safe non-optional step at that
state must carry the same event (without assuming that such a step always exists) — no pre-given
target gate or a priori existence assumption of a correct action is needed:
- `Executes.reacts` projects any live service `Serves` that realizes a gate `goal` down to
  `Reacts H K goal`.
- `requiredGate H K` defines the canonically forced gate directly from `K.free` and `K.allow`.
- `serves_forced_iff` shows that, under `ForcedService H K`, live service `Serves` is equivalent
  to `Reacts H K (requiredGate H K)` together with `Executes H (requiredGate H K)`.
- `Serves.executes` bridges any live service `Serves` under `ForcedService H K` to `Executes` for
  any reactive gate `goal` admitting all `K.free` events.
- `forced_menu_iff` and `forced_finite_iff` specialize `CanServe H K menu route` under
  `ForcedService H K` (not for arbitrary `K`) to `Reacts H K (requiredGate H K)` plus counted- or
  first-receipt fiber matching from `ChoiceByReceipts`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E V M : Type u} {D : System S} {B : Type}

section

variable {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

/-- If a routed live controller both realizes `goal` (`Executes`) and provides live reactive
service (`Serves`), then `goal` itself satisfies `Reacts H K goal`. -/
theorem Executes.reacts {goal : S → E → Prop}
    (ok : Executes H goal supply route step init pick)
    (serv : Serves H K supply route step init pick) :
    Reacts H K goal := by
  have drop : ∀ z, Sure (pulse H K supply route step init pick) (fun w => ¬K.need w.1) z →
      (driven H supply route step init pick).Reach (D.root, init) z →
      Sure (active H K goal) (fun x => ¬K.need x) z.1 := by
    intro u hs
    suffices h : ∀ x v, (x, v) = u →
        (driven H supply route step init pick).Reach (D.root, init) (x, v) →
        Sure (active H K goal) (fun x => ¬K.need x) x by
      rcases u with ⟨x, v⟩
      exact h x v rfl
    induction hs with
    | hit hnot =>
      intro x _ heq _
      subst heq
      exact Sure.hit hnot
    | more hstep _ ih =>
      intro x v heq hz
      subst heq
      refine Sure.more ?_ ?_
      · rcases hstep with ⟨w, d, hadd, hsup, hno, _⟩
        have hgoal : goal x d := (ok (x, v) hz d ⟨w.1, hadd⟩).mp hsup
        exact ⟨w.1, d, hadd, hgoal, hno⟩
      · intro y hact
        rcases hact with ⟨d, hadd, hgoal, hno⟩
        have hsup : supply (pick v) x d := (ok (x, v) hz d ⟨y, hadd⟩).mpr hgoal
        have hp : (pulse H K supply route step init pick).step (x, v)
            (y, pushAt route step d v) :=
          ⟨d, hadd, hsup, hno, Burst.same H route step y (pushAt route step d v)⟩
        have hreach : (driven H supply route step init pick).Reach (D.root, init)
            (y, pushAt route step d v) :=
          Reach.tail hz (Or.inl ⟨d, hadd, hsup, rfl⟩)
        exact ih (y, pushAt route step d v) hp y (pushAt route step d v) rfl hreach
  exact
    { safe := by
        intro x hx d y hadd hgoal
        rcases (ok.reach_iff x).mp hx with ⟨v, hv⟩
        have hsup : supply (pick v) x d := (ok (x, v) hv d ⟨y, hadd⟩).mpr hgoal
        exact serv.safe (x, v) hv d y hadd hsup
      progress := by
        intro x hx
        rcases (ok.reach_iff x).mp hx with ⟨v, hv⟩
        exact drop (x, v) (serv.progress (x, v) hv) hv }

end

/-- Canonically forced gate derived directly from the mandate `K`: an event `d` at state `x` is
admitted iff it is `K.free` or every single-event transition along `d` from `x` obeys `K.allow`.
No pre-supplied correct action or a priori existence assumption is used. -/
def requiredGate (H : Presentation D E) (K : Mandate S E) (x : S) (d : E) : Prop :=
  K.free d ∨ ∀ y, AddsOne H d x y → K.allow x d y

section

variable {H : Presentation D E} {K : Mandate S E} {supply : B → S → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

/-- Any reachable `(state, memory)` pair still needing service under `Serves` admits a supplied
non-optional physical step. -/
private theorem Serves.move (serv : Serves H K supply route step init pick) {z : S × V}
    (hz : (driven H supply route step init pick).Reach (D.root, init) z) (hn : K.need z.1) :
    ∃ e w, AddsOne H e z.1 w ∧ ¬K.optional e ∧ supply (pick z.2) z.1 e := by
  cases serv.progress z hz with
  | hit hnot => exact False.elim (hnot hn)
  | more hstep _ =>
    rcases hstep with ⟨w, e, hadd, hsup, hno, _⟩
    exact ⟨e, w.1, hadd, hno, hsup⟩

/-- Under `ForcedService H K`, live reactive service `Serves` is equivalent to reactivity of
`requiredGate H K` together with exact routed realization `Executes H (requiredGate H K)`.
This equivalence relies on `ForcedService H K` and does not hold for arbitrary mandates `K`. -/
theorem serves_forced_iff (sole : ForcedService H K) :
    Serves H K supply route step init pick ↔
      Reacts H K (requiredGate H K) ∧
        Executes H (requiredGate H K) supply route step init pick := by
  constructor
  · intro serv
    have ok : Executes H (requiredGate H K) supply route step init pick := by
      intro z hz d hav
      constructor
      · intro hsup
        exact Or.inr fun y hadd => serv.safe z hz d y hadd hsup
      · intro hreq
        rcases hreq with hfree | hallow
        · exact serv.free z hz d hav hfree
        · by_cases hfree : K.free d
          · exact serv.free z hz d hav hfree
          · rcases hav with ⟨y, hadd⟩
            exact (sole.admit_iff_allow hadd hfree (serv.safe z hz) (serv.move hz)).mpr
              (hallow y hadd)
    exact ⟨ok.reacts serv, ok⟩
  · rintro ⟨hr, ok⟩
    exact ok.serves hr (fun _ _ h => Or.inl h)

/-- Under `ForcedService H K`, any live service `Serves` realizes every reactive gate `goal`
that admits all `K.free` events. -/
theorem Serves.executes {goal : S → E → Prop} (serv : Serves H K supply route step init pick)
    (sole : ForcedService H K) (hr : Reacts H K goal)
    (free : ∀ x d, K.free d → goal x d) :
    Executes H goal supply route step init pick := by
  have req := ((serves_forced_iff sole).mp serv).2
  have eqv : ∀ x, (gated H goal).Reach D.root x →
      ∀ d, Available H d x → (requiredGate H K x d ↔ goal x d) := by
    intro x hx d hav
    constructor
    · intro hreq
      rcases hreq with hfree | hallow
      · exact free x d hfree
      · by_cases hfree : K.free d
        · exact free x d hfree
        · rcases hav with ⟨y, hadd⟩
          exact (sole.admit_iff_allow hadd hfree (hr.safe x hx) (hr.move hx)).mpr
            (hallow y hadd)
    · intro hgoal
      exact Or.inr fun y hadd => hr.safe x hx d y hadd hgoal
  have reach : ∀ z, (driven H supply route step init pick).Reach (D.root, init) z →
      (gated H goal).Reach D.root z.1 := by
    intro z hz
    induction hz with
    | refl => exact Reach.refl D.root
    | tail hpre hstep ih =>
      rcases hstep with ⟨d, hadd, hsup, _⟩ | ⟨_, _, hx, _⟩
      · have hreq := (req _ hpre d ⟨_, hadd⟩).mp hsup
        have hgoal := (eqv _ ih d ⟨_, hadd⟩).mp hreq
        exact Reach.tail ih ⟨d, hadd, hgoal⟩
      · rw [hx]
        exact ih
  intro z hz d hav
  exact (req z hz d hav).trans (eqv z.1 (reach z hz) d hav)

end

section

variable {H : Presentation D E} {K : Mandate S E} {menu : B → E → Prop}
  {route : E → Option M}

/-- Under `ForcedService H K`, intrinsic fixed-menu live service splits into reactivity of
`requiredGate H K` and routed live selectability `CanSelect` for `requiredGate H K`. -/
private theorem can_serve_forced_iff_select (sole : ForcedService H K) :
    CanServe H K menu route ↔
      Reacts H K (requiredGate H K) ∧
        CanSelect H (requiredGate H K) (fixedMenus menu) route := by
  constructor
  · rintro ⟨W, push, start, choose, hserv⟩
    rcases (serves_forced_iff sole).mp hserv with ⟨hr, ok⟩
    exact ⟨hr, ⟨W, push, start, choose, ok⟩⟩
  · rintro ⟨hr, W, push, start, choose, ok⟩
    exact ⟨W, push, start, choose, (serves_forced_iff sole).mpr ⟨hr, ok⟩⟩

/-- Exact characterization of fixed-menu live service under `ForcedService H K` (not for arbitrary
mandates `K`): `CanServe H K menu route` holds iff `requiredGate H K` is reactive and every
counted-receipt fiber `(ls, n)` admits a menu matching `requiredGate H K`. No pre-supplied gate,
a priori existence of a correct action, finite-graph assumption, or computability claim is made. -/
theorem forced_menu_iff (sole : ForcedService H K) :
    CanServe H K menu route ↔
      Reacts H K (requiredGate H K) ∧
        (∀ (ls : List M) (n : Nat), ∃ b, ∀ x,
          Counted H (requiredGate H K) route x ls n →
          Matches H (requiredGate H K) (fixedMenus menu) x b) := by
  constructor
  · intro h
    rcases (can_serve_forced_iff_select sole).mp h with ⟨hr, hsel⟩
    exact ⟨hr, can_select_iff.mp hsel⟩
  · rintro ⟨hr, hfib⟩
    exact (can_serve_forced_iff_select sole).mpr ⟨hr, can_select_iff.mpr hfib⟩

/-- Specialization of `forced_menu_iff` to a finite menu family `B` under `ForcedService H K`
(not for arbitrary mandates `K`): the count bound `n` disappears and `Counted` simplifies to
first-receipt fibers `Firsts`. No pre-supplied gate, a priori existence of a correct action,
finite-graph assumption, or computability claim is made. -/
theorem forced_finite_iff (sole : ForcedService H K)
    (fin : FinitePred (fun _ : B => True)) :
    CanServe H K menu route ↔
      Reacts H K (requiredGate H K) ∧
        (∀ ls : List M, ∃ b, ∀ x,
          Firsts H (requiredGate H K) route x ls →
          Matches H (requiredGate H K) (fixedMenus menu) x b) := by
  constructor
  · intro h
    rcases (can_serve_forced_iff_select sole).mp h with ⟨hr, hsel⟩
    exact ⟨hr, (finite_select_iff fin).mp hsel⟩
  · rintro ⟨hr, hfib⟩
    exact (can_serve_forced_iff_select sole).mpr ⟨hr, (finite_select_iff fin).mpr hfib⟩

end

end Intrinsic.Repair.Receipt
