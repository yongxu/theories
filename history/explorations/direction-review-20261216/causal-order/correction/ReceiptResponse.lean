import PriorReplay
import MenuViability
import FirstResponse

/-!
# ReceiptResponse: Receipt-Driven Opening and First Recovery Response under Fixed Menus

Over an arbitrary executable fixed-menu mandate `K` (without assuming unique remedies,
a pre-given action table, or finite memory):
- `Novel` expresses that event `q` routes a message `m` not routed by any event already seen at `x`.
- `Serves.opens` shows that if a choice `d` was forbidden whenever available at `x`, yet is
  available at `y` and opened by `menu (pick w)` after a single step `AddsOne H q x y` and a
  finite replay burst `b`, then either `q` is an immediate causal predecessor of `d` (physically
  unlocking `d`), or `d` was already physically available at `x`, `q` carries a `Novel` receipt
  message relative to `x`, and `pick w` differs from `pick u` at every `driven`-reachable memory
  `u` at `x`.
- `Serves.first_response` specializes this to `recovery repair G`: when an external step `q`
  (`¬repair q`) flips `G` from holding at `x` to failing at `y`, after each finite replay burst `b`
  there exists some first `repair` step `d` opened at `pick w` satisfying the same causal-or-novel
  dichotomy, and after `d` plus any further finite replay burst `pulse`-progress to `G` holds.

Scope note: `Serves.first_response` guarantees the existence of some first `repair` step after each
finite replay burst `b`, and that choice may vary with `b`; it does not assert that all schedules
or replay bursts select the same action, nor does it assert bounded/zero delay or that `G` never
fails again.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V}
  {pick : V → B} {x y z : S} {v w : V} {q d : E}

/-- Event `q` routes a message `m` that no event already seen at `x` routes. -/
def Novel (H : Presentation D E) (route : E → Option M) (x : S) (q : E) : Prop :=
  ∃ m, route q = some m ∧ ∀ e, H.seen x e → route e ≠ some m

/-- If `q` is not `Novel` at `x`, then every message routed by `q` is already `Known` at `x`. -/
theorem known_of_not_novel (h : ¬ Novel H route x q) : Known H route x q := by
  intro m hm
  apply Classical.byContradiction
  intro hno
  exact h ⟨m, hm, fun e hseen he => hno ⟨e, hseen, he⟩⟩

/-- Under any live fixed-menu service `Serves` for `K`, if `d` is forbidden whenever physically
taken from `x`, yet after a single step `AddsOne H q x y` and a finite replay burst `b` the choice
`d` is available at `y` and offered by `menu (pick w)`, then either `q` immediately unlocks `d`
causally, or `d` was already available at `x`, `q` emits a `Novel` receipt message relative to `x`,
and the chosen menu `pick w` differs from `pick u` at every reachable memory `u` at `x`. -/
theorem Serves.opens {K : Mandate S E}
    (ok : Serves H K (fixedMenus menu) route step init pick)
    (hx : AtCut H (fixedMenus menu) route step init pick x v)
    (a : AddsOne H q x y)
    (b : Burst H route step y (pushAt route step q v) w)
    (after : Available H d y)
    (opened : menu (pick w) d)
    (forbid : ∀ z, AddsOne H d x z → ¬K.allow x d z) :
    (immediate H).input q d ∨
      (Available H d x ∧ Novel H route x q ∧
        ∀ u, AtCut H (fixedMenus menu) route step init pick x u → pick u ≠ pick w) := by
  by_cases hav : Available H d x
  · have hclosed : ∀ u, AtCut H (fixedMenus menu) route step init pick x u → ¬menu (pick u) d := by
      intro u hu hmenu
      rcases hav with ⟨z, hdz⟩
      exact forbid z hdz (ok.safe (x, u) hu d z hdz hmenu)
    have hdiff : ∀ u, AtCut H (fixedMenus menu) route step init pick x u → pick u ≠ pick w := by
      intro u hu heq
      apply hclosed u hu
      rw [heq]
      exact opened
    have hnov : Novel H route x q := by
      apply Classical.byContradiction
      intro hnn
      exact hclosed w ((known_of_not_novel hnn).shadow a hx b) opened
    exact Or.inr ⟨hav, hnov, hdiff⟩
  · exact Or.inl ((new_offer_iff a after).mp hav)

/-- Under live fixed-menu service for `recovery repair G`, when an external step `q` flips `G`
from holding at `x` to failing at `y`, after each finite replay burst `b` there exists some first
`repair` step `d` from `y` to `z` offered by `menu (pick w)` that is either immediately unlocked
by `q` or already available at `x` with a `Novel` receipt from `q` and a menu `pick w` distinct
from every menu reachable at `x`; moreover, after taking `d` and any finite replay burst at `z`,
`pulse`-progress to `G` holds.

The first action `d` may vary with the finite replay burst `b`; this theorem does not assert a
single schedule-independent action, any delay bound, or permanent non-recurrence of `¬G`. -/
theorem Serves.first_response {G : S → Prop} {repair : E → Prop}
    (ok : Serves H (recovery repair G) (fixedMenus menu) route step init pick)
    (hx : AtCut H (fixedMenus menu) route step init pick x v)
    (a : AddsOne H q x y) (env : ¬repair q) (before : G x) (bad : ¬G y)
    (b : Burst H route step y (pushAt route step q v) w) :
    ∃ d z, repair d ∧ AddsOne H d y z ∧ menu (pick w) d ∧
      ((immediate H).input q d ∨
        (Available H d x ∧ Novel H route x q ∧
          ∀ u, AtCut H (fixedMenus menu) route step init pick x u → pick u ≠ pick w)) ∧
      ∀ t, Burst H route step z (pushAt route step d w) t →
        Sure (pulse H (recovery repair G) (fixedMenus menu) route step init pick)
          (fun s => ¬(recovery repair G).need s.1) (z, t) := by
  have hmenuq : menu (pick v) q := ok.free (x, v) hx q ⟨y, a⟩ env
  have hy0 : AtCut H (fixedMenus menu) route step init pick y (pushAt route step q v) :=
    Reach.tail hx (Or.inl ⟨q, a, hmenuq, rfl⟩)
  have hyw : AtCut H (fixedMenus menu) route step init pick y w :=
    Burst.reach b hy0
  cases ok.progress (y, w) hyw with
  | hit hnot =>
    exact False.elim (hnot bad)
  | more hstep _ =>
    rcases hstep with ⟨⟨z, _⟩, d, hdz, hmenud, hno, _⟩
    have hd : repair d := Classical.byContradiction hno
    have hopens := ok.opens hx a b ⟨z, hdz⟩ hmenud (fun _ _ hallow => hallow hd before)
    have hz0 : AtCut H (fixedMenus menu) route step init pick z (pushAt route step d w) :=
      Reach.tail hyw (Or.inl ⟨d, hdz, hmenud, rfl⟩)
    exact ⟨d, z, hd, hdz, hmenud, hopens, fun t bt => ok.progress (z, t) (Burst.reach bt hz0)⟩

end Intrinsic.Repair.Receipt
