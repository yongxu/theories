import RequestSchedule
import RequestTrace
import RequestRelay
import RequestForcing

/-!
# RequestSignal: Necessary Relay Signal for Non-Ordered Live Request Service

Extracts a marked relay event from any live fixed-menu service for `due H q k` whenever
`Work H q k` is not already `Ordered H q k`:
- `base_run`: reaches `pre` and `H.origin q` along `AddsOne H q pre (H.origin q)` via
  `free_history` and `ok.free`.
- `relay_on_trace`: along any active `pulse`-path from `(H.origin q, pushAt route step q v)` to
  a state where `k` is seen or available, exhibits a marked `Relay H q k f` that either equals
  `q` or precedes every non-`q`-ordered `Work H q k` event along `TraceCuts p`.
- `signal_necessary`: concludes that non-ordered live service requires some `Relay H q k f`
  emitting a routed message.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {q k : E} {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B} {pre : S}

private theorem quiet_before
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (a : AddsOne H q pre (H.origin q)) :
    QuietAt H (due H q k) menu route step init pick pre := by
  intro m hm d hav hno hmenu
  rcases hav with ⟨y, hadd⟩
  exact ok.safe (pre, m) hm d y hadd hmenu (Classical.byContradiction hno) (Or.inl a.2.1)

private theorem missingOutside_of_not_ordered (nonord : ¬Ordered H q k) :
    MissingOutside H q k (H.origin q) := by
  apply Classical.byContradiction
  intro hno
  apply nonord
  intro d hd
  apply Classical.byContradiction
  intro hnqd
  refine hno ⟨d, hd.1, hd.2, ?_⟩
  rintro (rfl | hqd)
  · exact hd.2 (H.seen_origin_self q)
  · exact hnqd hqd

private theorem prec_of_inside_new (a : AddsOne H q pre (H.origin q))
    {x : S} (hin : Inside H pre q x) {u : E}
    (hxu : H.seen x u) (hnqu : ¬H.seen (H.origin q) u) : H.net.prec q u := by
  rcases hin.2 u hxu with hpre | hcone
  · exact False.elim (hnqu ((a.seen u).mpr (Or.inl hpre)))
  · rcases hcone with rfl | hqu
    · exact False.elim (hnqu (H.seen_origin_self q))
    · exact hqu

/-- Live service for `due H q k` reaches `pre` and advances across `AddsOne H q pre (H.origin q)`
to `(H.origin q, pushAt route step q v)`. -/
theorem base_run
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (a : AddsOne H q pre (H.origin q)) :
    ∃ v, Running H menu route step init pick pre v ∧
      Running H menu route step init pick (H.origin q) (pushAt route step q v) := by
  rcases free_history ok (fun d hpd hwd => hwd.2 ((a.seen d).mpr (Or.inl hpd))) with ⟨v, hv⟩
  have hsup : fixedMenus menu (pick v) pre q :=
    ok.free (pre, v) hv q ⟨H.origin q, a⟩ fun hqw => hqw.2 (H.seen_origin_self q)
  exact ⟨v, hv, Reach.tail hv (Or.inl ⟨q, a, hsup, rfl⟩)⟩

/-- When `Work H q k` is not `Ordered H q k`, every active `pulse`-path from
`(H.origin q, pushAt route step q v)` to a state with `k` seen or available visits a marked
`Relay H q k f` that either equals `q` or precedes every non-`q`-ordered work event along the
trace. -/
theorem relay_on_trace
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (a : AddsOne H q pre (H.origin q)) {v : V}
    (here : Running H menu route step init pick pre v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path
      (H.origin q, pushAt route step q v) z)
    (target : H.seen z.1 k ∨ Available H k z.1) (nonord : ¬Ordered H q k) :
    ∃ f, Relay H q k f ∧ Mark H q k (TraceCuts p) route pre f ∧
      ∀ d, Work H q k d → ¬H.net.prec q d → (f = q ∨ Earlier H (TraceCuts p) f d) := by
  have htouch : Touches p (fun s => Inside H pre q s.1 ∧ MarkedBy H route pre q s.1) :=
    (quiet_before ok a).opening here a
      (Burst.same H route step (H.origin q) (pushAt route step q v))
      (missingOutside_of_not_ordered nonord) p target
  rcases TraceCuts.witness (P := fun x => Inside H pre q x ∧ MarkedBy H route pre q x) htouch with
    ⟨x, hcx, hinside, hmarked⟩
  rcases hmarked with ⟨e, hxe, _, hnov⟩
  rcases hnov with ⟨m, hre, hfresh⟩
  by_cases hmq : route q = some m
  · exact ⟨q, Or.inl rfl, Or.inl ⟨rfl, m, hmq, hfresh⟩, fun _ _ _ => Or.inl rfl⟩
  · have hnewMsg : ∀ c, H.seen (H.origin q) c → route c ≠ some m := by
      intro c hqc
      rcases (a.seen c).mp hqc with hprec | rfl
      · exact hfresh c hprec
      · exact hmq
    have g : Guide H q k (TraceCuts p) := trace_guide p target
    rcases g.first_sender hcx ⟨e, hxe, hre⟩ hnewMsg pre with ⟨f, wf, hxf, _, hmark⟩
    exact ⟨f,
      Or.inr ⟨wf, prec_of_inside_new a hinside hxf wf.2,
        fun u wu => prec_of_inside_new a hinside (H.down x wu.1 hxf) wu.2⟩,
      hmark,
      fun d wd hnqd =>
        Or.inr ⟨x, hcx, hxf, fun hxd => hnqd (prec_of_inside_new a hinside hxd wd.2)⟩⟩

/-- Live fixed-menu service for a non-ordered `due H q k` requires some `Relay H q k f` that emits
a routed message. -/
theorem signal_necessary
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (nonord : ¬Ordered H q k) :
    ∃ f, Relay H q k f ∧ ∃ m, route f = some m := by
  rcases just_before H q with ⟨x, _, a⟩
  rcases base_run ok a with ⟨v, hpre, horig⟩
  rcases obtain_trace ok horig with ⟨z, ⟨p⟩, htarget⟩
  rcases relay_on_trace ok a hpre p htarget nonord with ⟨f, hrelay, hmark, _⟩
  exact ⟨f, hrelay, (trace_guide p htarget).signal hmark⟩

end Intrinsic.Repair.Receipt.Request
