import RequestWork

/-!
# RequestForcing: Extracting Necessary Actions from Live Post-Request Runs

Without assuming a pre-installed gate that admits all `Work` events in advance, extracts the
actions actually forced by live fixed-menu service `Serves` for `recovery act (Met H q k)`:
- `free_history` and `free_silent`: any `Unspent` state is reached under live service via
  `ok.free`, keeping memory at `init` when all seen events are silent.
- `after_request`: from any reachable `(x, v)` where `q` has occurred, induction on the
  well-founded `Sure` progress witness (replacing each step's trailing replay burst with
  `Burst.same`) yields a finite `repairs H act` path to a state where `k` is seen or available,
  while tracking any `act`-stable memory invariant `P` on the memories that admit newly added
  actions.
- `require_work`: if `H.origin q` is `Unspent`, every `Work H q k` event must belong to `act`
  and be admitted by some menu of `menu`.
- `act_iff`: when every `act` event precedes `k` and `H.origin q` is `Unspent`, `act` coincides
  with `Work H q k`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

/-- Any state where no `act` event has occurred is reachable under live service via `ok.free`. -/
theorem free_history {act : E → Prop} {G : S → Prop}
    (ok : Serves H (recovery act G) (fixedMenus menu) route step init pick)
    {x : S} (idle : Unspent H act x) :
    ∃ v, Running H menu route step init pick x v := by
  have hreach : D.Reach D.root x := H.laws.rooted x
  revert idle
  induction hreach with
  | refl =>
    intro _
    exact ⟨init, Reach.refl (D.root, init)⟩
  | @tail a b _ hstep ih =>
    intro hidle
    rcases ih (fun d hd => hidle d ((H.reach_iff a b).mp (Reach.ofStep hstep) d hd)) with ⟨v, hv⟩
    rcases (H.step_iff a b).mp hstep with ⟨d, hnad, hbd⟩
    have hadd : AddsOne H d a b := ⟨hstep, hnad, (hbd d).mpr (Or.inr rfl)⟩
    have hsup : fixedMenus menu (pick v) a d :=
      ok.free (a, v) hv d ⟨b, hadd⟩ (hidle d hadd.2.2)
    exact ⟨pushAt route step d v, Reach.tail hv (Or.inl ⟨d, hadd, hsup, rfl⟩)⟩

/-- If an `Unspent` state has seen only silent events, live service reaches it with memory `init`. -/
theorem free_silent {act : E → Prop} {G : S → Prop}
    (ok : Serves H (recovery act G) (fixedMenus menu) route step init pick)
    {x : S} (idle : Unspent H act x) (off : ∀ d, H.seen x d → route d = none) :
    Running H menu route step init pick x init := by
  have hreach : D.Reach D.root x := H.laws.rooted x
  revert idle off
  induction hreach with
  | refl =>
    intro _ _
    exact Reach.refl (D.root, init)
  | @tail a b _ hstep ih =>
    intro hidle hoff
    have hv := ih
      (fun d hd => hidle d ((H.reach_iff a b).mp (Reach.ofStep hstep) d hd))
      (fun d hd => hoff d ((H.reach_iff a b).mp (Reach.ofStep hstep) d hd))
    rcases (H.step_iff a b).mp hstep with ⟨d, hnad, hbd⟩
    have hadd : AddsOne H d a b := ⟨hstep, hnad, (hbd d).mpr (Or.inr rfl)⟩
    have hsup : fixedMenus menu (pick init) a d :=
      ok.free (a, init) hv d ⟨b, hadd⟩ (hidle d hadd.2.2)
    have hpush : init = pushAt route step d init := by
      simp only [pushAt, hoff d hadd.2.2]
    exact Reach.tail hv (Or.inl ⟨d, hadd, hsup, hpush⟩)

/-- From any reachable `(x, v)` after `q`, live service forces a finite `repairs H act` run to a
state where `k` is seen or available; every newly seen event is in `act` and admitted at a memory
satisfying any `act`-stable invariant `P` holding at `v`. -/
theorem after_request {act : E → Prop} {q k : E}
    (ok : Serves H (recovery act (Met H q k)) (fixedMenus menu) route step init pick)
    {x : S} {v : V} (here : Running H menu route step init pick x v)
    (asked : H.seen x q)
    (P : V → Prop) (base : P v)
    (stable : ∀ e m, act e → P m → P (pushAt route step e m)) :
    ∃ z, (repairs H act).Reach x z ∧ (H.seen z k ∨ Available H k z) ∧
      ∀ d, H.seen z d → H.seen x d ∨ (act d ∧ ∃ u, P u ∧ menu (pick u) d) := by
  have go : ∀ w : S × V,
      Sure (pulse H (recovery act (Met H q k)) (fixedMenus menu) route step init pick)
        (fun t => ¬(recovery act (Met H q k)).need t.1) w →
      H.seen w.1 q → P w.2 →
      ∃ z, (repairs H act).Reach w.1 z ∧ (H.seen z k ∨ Available H k z) ∧
        ∀ d, H.seen z d → H.seen w.1 d ∨ (act d ∧ ∃ u, P u ∧ menu (pick u) d) := by
    intro w hs
    induction hs with
    | @hit s hdone =>
      intro hsq _
      have hmet : Met H q k s.1 := Classical.byContradiction hdone
      have hfin : H.seen s.1 k ∨ Available H k s.1 := by
        rcases hmet with hnq | hfin
        · exact False.elim (hnq hsq)
        · exact hfin
      exact ⟨s.1, Reach.refl s.1, hfin, fun _ hd => Or.inl hd⟩
    | @more s hstep _ ih =>
      intro hsq hps
      rcases hstep with ⟨t, e, hadd, hmenu, hno, _⟩
      have he : act e := Classical.byContradiction hno
      have hstep0 :
          (pulse H (recovery act (Met H q k)) (fixedMenus menu) route step init pick).step
            s (t.1, pushAt route step e s.2) :=
        ⟨e, hadd, hmenu, hno, Burst.same H route step t.1 (pushAt route step e s.2)⟩
      have htq : H.seen t.1 q := (hadd.seen q).mpr (Or.inl hsq)
      have hpt : P (pushAt route step e s.2) := stable e s.2 he hps
      rcases ih (t.1, pushAt route step e s.2) hstep0 htq hpt with ⟨z, htz, hfin, hnew⟩
      refine ⟨z, (show (repairs H act).Reach s.1 t.1 from Reach.ofStep ⟨e, hadd, he⟩).trans htz, hfin, fun d hzd => ?_⟩
      rcases hnew d hzd with htd | hact
      · rcases (hadd.seen d).mp htd with hsd | rfl
        · exact Or.inl hsd
        · exact Or.inr ⟨he, s.2, hps, hmenu⟩
      · exact Or.inr hact
  exact go (x, v) (ok.progress (x, v) here) asked base

/-- When `H.origin q` is unspent, every `Work H q k` event must belong to `act` and be offered by
some menu of `menu`. -/
theorem require_work {act : E → Prop} {q k : E}
    (ok : Serves H (recovery act (Met H q k)) (fixedMenus menu) route step init pick)
    (freeQ : Unspent H act (H.origin q)) {d : E} (duty : Work H q k d) :
    act d ∧ ∃ u, menu (pick u) d := by
  rcases duty with ⟨hdk, hnqd⟩
  rcases free_history ok freeQ with ⟨v, hv⟩
  rcases after_request ok hv (H.seen_origin_self q) (fun _ => True) trivial
      (fun _ _ _ _ => trivial) with ⟨z, _, hfin, hnew⟩
  have hzd : H.seen z d := by
    rcases hfin with hzk | havk
    · exact H.down z hdk hzk
    · exact ((H.next_iff z k).mp havk).1.2 d hdk
  rcases hnew d hzd with hqd | ⟨hd, u, _, hmu⟩
  · exact False.elim (hnqd hqd)
  · exact ⟨hd, u, hmu⟩

/-- If `H.origin q` is unspent and every `act` event strictly precedes `k`, then `act` coincides
with `Work H q k`. -/
theorem act_iff {act : E → Prop} {q k : E}
    (ok : Serves H (recovery act (Met H q k)) (fixedMenus menu) route step init pick)
    (freeQ : Unspent H act (H.origin q))
    (target : ∀ d, act d → H.net.prec d k) :
    ∀ d, act d ↔ Work H q k d := fun d =>
  ⟨fun hd => ⟨target d hd, fun hqd => freeQ d hqd hd⟩,
   fun duty => (require_work ok freeQ duty).1⟩

end Intrinsic.Repair.Receipt.Request
