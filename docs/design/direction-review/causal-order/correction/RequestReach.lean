import RequestFilter
import RequestTrace
import RequestSchedule

/-!
# RequestReach: Reachability and Future Completion for Closed Post-Request States

Simulates a live `pulse` execution trace `p` from `(H.origin q, v)` against any post-`q` physical
state `X` that is `ClosedAt` under the marks `Mark H q k (TraceCuts p) route pre` and cut order
`Earlier H (TraceCuts p)`:
- `reach_closed`: keeping steps in `X` via `Projects.keep` and replaying non-`X` steps whose
  receipts are already known via `Projects.skip` (preserving each step's real memory and replay
  burst without pre-installing any controller or schedule), reaches `X` under live fixed-menu
  service.
- `future_closed`: combines `reach_closed` with `after_request` to obtain a physical future state
  from `X` where `k` has occurred.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {B : Type}
  {H : Presentation D E} {q k : E} {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

private theorem reach_aux
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {cuts : S → Prop} (g : Guide H q k cuts) {pre X : S}
    (closed : ClosedAt H q k (Mark H q k cuts route pre) (Earlier H cuts) X) :
    ∀ {i z : S × V}
      (tail : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path i z),
      (∀ x, TraceCuts tail x → cuts x) →
      (H.seen z.1 k ∨ Available H k z.1) →
      ∀ {y : S}, Projects H menu route step init pick X i y →
      ∃ v, Running H menu route step init pick X v
  | i, _, .nil _, _, target, _, h =>
    h.finish ok fun e he _ => by
      rcases target with hik | havk
      · exact H.down i.1 he.1 hik
      · exact ((H.next_iff i.1 k).mp havk).1.2 e he.1
  | i, _, .cons (z := j) hstep rest, sub, target, _, h => by
    by_cases hdone : ∀ e, Work H q k e → H.seen X e → H.seen i.1 e
    · exact h.finish ok hdone
    · have hmiss : ∃ e, Work H q k e ∧ H.seen X e ∧ ¬H.seen i.1 e :=
        Classical.byContradiction fun hno =>
          hdone fun e he hXe => Classical.byContradiction fun hnie => hno ⟨e, he, hXe, hnie⟩
      rcases hmiss with ⟨e, hew, hXe, hnie⟩
      have ci : cuts i.1 := sub i.1 (TraceCuts.head (.cons hstep rest))
      have sub' : ∀ x, TraceCuts rest x → cuts x := fun x hx => sub x (TraceCuts.cons hx)
      rcases hstep with ⟨d, hadd, hmenu, hno, hburst⟩
      have hdw : Work H q k d := Classical.byContradiction hno
      by_cases hXd : H.seen X d
      · rcases h.keep (j := j) hadd hmenu hburst hXd with ⟨w, hw⟩
        exact reach_aux ok g closed rest sub' target hw
      · have hed : e ≠ d := fun hEq => hXd (hEq ▸ hXe)
        have hnje : ¬H.seen j.1 e := fun hje => ((hadd.seen e).mp hje).elim hnie hed
        have cj : cuts j.1 := sub' j.1 (TraceCuts.head rest)
        have hde : Earlier H cuts d e := ⟨j.1, cj, hadd.2.2, hnje⟩
        have hnmark : ¬Mark H q k cuts route pre d := fun hmark =>
          hXd (closed e hew hXe d ⟨hmark, Or.inr hde⟩)
        have hold : Known H route i.1 d :=
          known_of_not_novel fun hnov => hnmark ((g.novel hdw ci cj hadd).mpr hnov)
        exact reach_aux ok g closed rest sub' target (h.skip (j := j) hadd hburst hXd hold)

/-- Any post-`q` state `X` closed under the marks and cut order of a live `pulse` path `p` from
`(H.origin q, v)` to a state where `k` is seen or available is reachable under live service. -/
theorem reach_closed
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {v : V} (here : Running H menu route step init pick (H.origin q) v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path (H.origin q, v) z)
    (target : H.seen z.1 k ∨ Available H k z.1)
    {pre X : S} (asked : H.seen X q)
    (closed : ClosedAt H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p)) X) :
    ∃ v, Running H menu route step init pick X v :=
  reach_aux ok (trace_guide p target) closed p (fun _ hx => hx) target
    { within := (H.seen_iff_reach_origin X q).mp asked
      past := Reach.refl (H.origin q)
      here := here
      known := fun d hd _ hm => ⟨d, hd, hm⟩
      both := fun _ hd _ => hd }

/-- Any post-`q` state `X` closed under the marks and cut order of a live `pulse` path `p` from
`(H.origin q, v)` to a state where `k` is seen or available still admits a physical future state
where `k` has occurred. -/
theorem future_closed
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {v : V} (here : Running H menu route step init pick (H.origin q) v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path (H.origin q, v) z)
    (target : H.seen z.1 k ∨ Available H k z.1)
    {pre X : S} (asked : H.seen X q)
    (closed : ClosedAt H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p)) X) :
    ∃ t, D.Reach X t ∧ H.seen t k := by
  rcases reach_closed ok here p target asked closed with ⟨u, hu⟩
  rcases after_request ok hu asked (fun _ => True) trivial (fun _ _ _ _ => trivial) with
    ⟨w, hXw, hfin, _⟩
  rcases hfin with hwk | havk
  · exact ⟨w, repairs_reach hXw, hwk⟩
  · rcases havk with ⟨t, ht⟩
    exact ⟨t, Reach.tail (repairs_reach hXw) ht.1, ht.2.2⟩

end Intrinsic.Repair.Receipt.Request
