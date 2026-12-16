import RepairPaths
import CausalMessages

/-!
# SharedInputs: Forced Common First Repair Input Across Multi-Step Reopenings

Removes single-repair and one-step completion assumptions: whenever multi-step
`repair` paths reopen the same downstream event `k` from `x` (`Reopened H repair k x`),
the causal past of `k` forces:
- a direct immediate repair input to `k` unseen at `x` (`Reopened.direct`);
- every strict causal predecessor of `k` to be either already seen at `x` or a `repair`
  event (`Reopened.predecessor`);
- a future state reachable in `D` where `k` occurs (`Reopened.extends_to`);
- a causally minimal repair predecessor `FirstInput H repair k r` (`Reopened.first`),
  which need not be an immediate input to `k`, yet is required by every state where `k`
  is seen or available (`FirstInput.needed`), is physically available at every unspent
  reopened state (`FirstInput.available`), and is already available before any step `p`
  absent at another unspent reopened state (`FirstInput.earlier`).
- Under `Exclusive H repair`, the repair predecessor of `k` is unique and coincides with
  both an immediate input and the first input (`Reopened.unique`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {act repair : E → Prop} {good : S → E → Prop} {d k r : E} {x y : S} {v : V}

private theorem unspent_not_seen
    (unused : Unspent H repair x) (hr : repair r) : ¬H.seen x r :=
  fun hxr => unused r hxr hr

/-- `r` is a causally minimal `repair` event in the strict causal past of `k`. -/
def FirstInput (H : Presentation D E) (repair : E → Prop) (k r : E) : Prop :=
  repair r ∧ H.net.prec r k ∧ ∀ p, H.net.prec p r → ¬repair p

/-- Any reopening of `k` via `repair` steps uses an immediate `repair` input to `k`
that has not yet occurred at `x`. -/
theorem Reopened.direct (h : Reopened H repair k x) :
    ∃ r, repair r ∧ (immediate H).input r k ∧ ¬H.seen x r := by
  rcases h with ⟨hshut, y, hxy, hy⟩
  revert hy
  induction hxy with
  | refl =>
    intro hx
    exact False.elim (hshut hx)
  | @tail a b hxa hab ih =>
    intro hb
    by_cases ha : H.seen a k ∨ Available H k a
    · exact ih ha
    · rcases hab with ⟨q, hadd, hq⟩
      have havk : Available H k b := by
        rcases hb with hbk | havk
        · rcases (hadd.seen k).mp hbk with hak | rfl
          · exact False.elim (ha (Or.inl hak))
          · exact False.elim (ha (Or.inr ⟨b, hadd⟩))
        · exact havk
      have himm : (immediate H).input q k :=
        (new_offer_iff hadd havk).mp (fun hav => ha (Or.inr hav))
      have hnxq : ¬H.seen x q := fun hxq =>
        hadd.2.1 ((H.reach_iff x a).mp (repairs_reach hxa) q hxq)
      exact ⟨q, hq, himm, hnxq⟩

/-- Every strict causal predecessor of a reopened event `k` is either already seen at `x`
or itself a `repair` event. -/
theorem Reopened.predecessor (h : Reopened H repair k x) {p : E}
    (pr : H.net.prec p k) : H.seen x p ∨ repair p := by
  rcases h with ⟨_, y, hxy, hy⟩
  have hyp : H.seen y p := by
    rcases hy with hyk | havk
    · exact H.down y pr hyk
    · exact ((H.next_iff y k).mp havk).1.2 p pr
  exact repairs_new hxy hyp

/-- Every reopened state `x` has a future state in `D` where `k` has occurred. -/
theorem Reopened.extends_to (h : Reopened H repair k x) :
    ∃ z, D.Reach x z ∧ H.seen z k := by
  rcases h with ⟨_, y, hxy, hy⟩
  rcases hy with hyk | havk
  · exact ⟨y, repairs_reach hxy, hyk⟩
  · rcases ((H.next_iff y k).mp havk).2 with ⟨z, hyz, hzk⟩
    exact ⟨z, (repairs_reach hxy).trans hyz, hzk⟩

/-- Every reopening of `k` has a causally minimal `repair` predecessor of `k`. -/
theorem Reopened.first (h : Reopened H repair k x) :
    ∃ r, FirstInput H repair k r := by
  rcases h.direct with ⟨r₀, hr₀, himm, _⟩
  refine (prec_wf H).induction
    (C := fun e => repair e → H.net.prec e k → ∃ r, FirstInput H repair k r)
    r₀ ?_ hr₀ himm.1
  intro e ih he hek
  by_cases hprev : ∃ p, H.net.prec p e ∧ repair p
  · rcases hprev with ⟨p, hpe, hp⟩
    exact ih p hpe hp (H.net.precTrans hpe hek)
  · exact ⟨e, he, hek, fun p hpe hp => hprev ⟨p, hpe, hp⟩⟩

/-- Any state where `k` is seen or available must already have seen any `FirstInput` for `k`. -/
theorem FirstInput.needed (f : FirstInput H repair k r) {t : S}
    (can : H.seen t k ∨ Available H k t) : H.seen t r := by
  rcases can with htk | havk
  · exact H.down t f.2.1 htk
  · exact ((H.next_iff t k).mp havk).1.2 r f.2.1

/-- Any `FirstInput` for `k` is physically available at every unspent reopened state for `k`. -/
theorem FirstInput.available (f : FirstInput H repair k r)
    (h : Reopened H repair k x) (unused : Unspent H repair x) :
    Available H r x := by
  rcases h.extends_to with ⟨z, hxz, hzk⟩
  refine (H.next_iff x r).mpr ⟨⟨unspent_not_seen unused f.1, fun p hpr => ?_⟩,
    z, hxz, H.down z f.2.1 hzk⟩
  exact (h.predecessor (H.net.precTrans hpr f.2.1)).resolve_right (f.2.2 p hpr)

/-- If a step `p` leads from `j` to an unspent reopened state `x` while `p` is absent at
another unspent reopened state `y`, then any `FirstInput` for `k` is already available at `j`. -/
theorem FirstInput.earlier (f : FirstInput H repair k r)
    (here : Reopened H repair k x) (there : Reopened H repair k y)
    (ux : Unspent H repair x) (uy : Unspent H repair y)
    {j : S} {p : E} (arr : AddsOne H p j x) (absent : ¬H.seen y p) :
    Available H r j :=
  available_before arr (f.available here ux) (f.available there uy) absent

/-- Under `Exclusive H repair`, a reopened event `k` has a unique `repair` predecessor,
which is both an immediate input to `k` and a `FirstInput` for `k`. -/
theorem Reopened.unique (h : Reopened H repair k x) (ex : Exclusive H repair) :
    ∃ r, repair r ∧ (immediate H).input r k ∧ FirstInput H repair k r ∧
      ∀ d, repair d → H.net.prec d k → d = r := by
  rcases h.direct with ⟨r₀, hr₀, himm, _⟩
  have huniq : ∀ d, repair d → H.net.prec d k → d = r₀ := fun d hd hdk =>
    ex (H.origin k) d r₀ hd hr₀
      ((H.seen_origin_iff k d).mpr (Or.inr hdk))
      ((H.seen_origin_iff k r₀).mpr (Or.inr himm.1))
  refine ⟨r₀, hr₀, himm, ⟨hr₀, himm.1, fun p hpr hp => ?_⟩, huniq⟩
  rw [huniq p hp (H.net.precTrans hpr himm.1)] at hpr
  exact H.net.precIrrefl r₀ hpr

end Intrinsic.Repair.Receipt
