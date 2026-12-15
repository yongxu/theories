import RequestForcing

/-!
# RequestConflict: Conflict Under Live Request Service Requires a Novel Work Signal

Shows that under live fixed-menu service for a recovery mandate toward `Met H q k`:
- `all_after`, `compatible_of_old`, `compatible_of_fixed`, and `conflict_requires_signal`:
  if every required work event can be admitted from a reachable memory at the same physical
  state—in particular if all work events only emit messages already `Known` at `H.origin q`,
  or if the menu is fixed—then every state after `q` stays reachable and `Compatible H q k`
  holds; consequently, any conflict (`¬Compatible H q k`) requires some `Work H q k` event
  to emit a `Novel` receipt relative to `H.origin q`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

private theorem seen_of_prec {z : S} {d k : E}
    (hdk : H.net.prec d k) (hk : H.seen z k ∨ Available H k z) : H.seen z d := by
  rcases hk with hzk | havk
  · exact H.down z hdk hzk
  · exact ((H.next_iff z k).mp havk).1.2 d hdk

/-- If at every reachable state after `q`, each unseen `Work H q k` event is permitted by
some reachable memory at the same physical state, then every physical state having seen `q`
is reachable and `Compatible H q k` holds. -/
theorem all_after {q k : E}
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (permitOne : ∀ x, H.seen x q → ∀ v, Running H menu route step init pick x v →
      ∀ d, Work H q k d → ¬H.seen x d →
        ∃ u, Running H menu route step init pick x u ∧ menu (pick u) d) :
    (∀ x, H.seen x q → ∃ v, Running H menu route step init pick x v) ∧ Compatible H q k := by
  have freeQ : Unspent H (Work H q k) (H.origin q) :=
    fun _ hd hw => hw.2 hd
  have hrun : ∀ x, D.Reach (H.origin q) x →
      ∃ v, Running H menu route step init pick x v := by
    intro x hx
    induction hx with
    | refl =>
      exact free_history ok freeQ
    | @tail a b hpre hstep ih =>
      rcases ih with ⟨v, hv⟩
      rcases (H.step_iff a b).mp hstep with ⟨d, hnad, hseenb⟩
      have hadd : AddsOne H d a b := ⟨hstep, hnad, (hseenb d).mpr (Or.inr rfl)⟩
      by_cases hwork : Work H q k d
      · have haq : H.seen a q := (H.seen_iff_reach_origin a q).mpr hpre
        rcases permitOne a haq v hv d hwork hnad with ⟨u, hu, hmenu⟩
        exact ⟨pushAt route step d u, Reach.tail hu (Or.inl ⟨d, hadd, hmenu, rfl⟩)⟩
      · have hsup := ok.free (a, v) hv d ⟨b, hadd⟩ hwork
        exact ⟨pushAt route step d v, Reach.tail hv (Or.inl ⟨d, hadd, hsup, rfl⟩)⟩
  have hall : ∀ x, H.seen x q → ∃ v, Running H menu route step init pick x v :=
    fun x hxq => hrun x ((H.seen_iff_reach_origin x q).mp hxq)
  refine ⟨hall, fun x hxq => ?_⟩
  rcases hall x hxq with ⟨v, hv⟩
  rcases after_request ok hv hxq (fun _ => True) trivial
      (fun _ _ _ _ => trivial) with ⟨z, hxz, hk, _⟩
  rcases hk with hzk | ⟨w, hzw⟩
  · exact ⟨z, repairs_reach hxz, hzk⟩
  · exact ⟨w, Reach.tail (repairs_reach hxz) hzw.1, hzw.2.2⟩

/-- If every `Work H q k` event only emits messages already `Known` at `H.origin q`, then
live service for `due H q k` forces `Compatible H q k`. -/
theorem compatible_of_old {q k : E}
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (old : ∀ d, Work H q k d → Known H route (H.origin q) d) :
    Compatible H q k := by
  refine (all_after ok ?_).2
  intro x hxq v hv d hwork hnxd
  have hstable : ∀ e m, Work H q k e →
      Running H menu route step init pick x m →
      Running H menu route step init pick x (pushAt route step e m) := by
    intro e m he hm
    have hkx : Known H route x e := by
      intro msg hmsg
      rcases old e he msg hmsg with ⟨f, hqf, hrf⟩
      exact ⟨f, (H.reach_iff (H.origin q) x).mp ((H.seen_iff_reach_origin x q).mp hxq) f hqf, hrf⟩
    exact hkx.push hm
  rcases after_request ok hv hxq (fun m => Running H menu route step init pick x m) hv hstable with
    ⟨z, _, hk, hnew⟩
  rcases hnew d (seen_of_prec hwork.1 hk) with hxd | ⟨_, u, hu, hmenu⟩
  · exact False.elim (hnxd hxd)
  · exact ⟨u, hu, hmenu⟩

/-- If all memories pick equivalent menus, live service for `due H q k` forces
`Compatible H q k`. -/
theorem compatible_of_fixed {q k : E}
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (fixed : ∀ u v d, menu (pick u) d ↔ menu (pick v) d) :
    Compatible H q k := by
  have freeQ : Unspent H (Work H q k) (H.origin q) :=
    fun _ hd hw => hw.2 hd
  refine (all_after ok ?_).2
  intro x _ v hv d hwork _
  rcases (require_work ok freeQ hwork).2 with ⟨u, hmenu⟩
  exact ⟨v, hv, (fixed u v d).mp hmenu⟩

/-- Under live service for `due H q k`, avoiding a conflicting physical state after `q`
(`¬Compatible H q k`) requires some `Work H q k` event to emit a `Novel` receipt relative
to `H.origin q`. -/
theorem conflict_requires_signal {q k : E}
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (conflict : ¬Compatible H q k) :
    ∃ d, Work H q k d ∧ Novel H route (H.origin q) d := by
  apply Classical.byContradiction
  intro hno
  apply conflict
  exact compatible_of_old ok fun d hwork =>
    known_of_not_novel fun hnov => hno ⟨d, hwork, hnov⟩

end Intrinsic.Repair.Receipt.Request
