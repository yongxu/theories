import RequestCriterion
import RequestFrontier

/-!
# RequestLast: Reaching a Pre-Completion State Where a Frontier Event Occurs Last

Shows that along any live `pulse` trace for `due H q k` reaching a state where `k` is seen or
available, every `Frontier` event `d` (either `q` when `Work H q k` is empty, or a required work
event with no strictly later work in physical precedence or marked trace order) can actually occur
as the final step into the trace endpoint `z.1`, under the same controller and memory dynamics:
- `trace_last`: exhibits a reachable `(x, u)` stepping by `AddsOne H d x z.1` with `menu (pick u) d`,
  `¬Reached H q k x`, and `Reached H q k z.1`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E M V B : Type} {D : System S} {H : Presentation D E} {q k : E}
  {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

private theorem seen_final_iff
    {v : V} {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path (H.origin q, v) z)
    (target : H.seen z.1 k ∨ Available H k z.1) (e : E) :
    H.seen z.1 e ↔ H.seen (H.origin q) e ∨ Work H q k e := by
  have g : Guide H q k (TraceCuts p) := trace_guide p target
  have cz : TraceCuts p z.1 := TraceCuts.last p
  constructor
  · exact g.extra cz
  · rintro (hqe | hew)
    · exact (H.reach_iff (H.origin q) z.1).mp (g.initial cz) e hqe
    · rcases target with hzk | havk
      · exact H.down z.1 hew.1 hzk
      · exact ((H.next_iff z.1 k).mp havk).1.2 e hew.1

private theorem step_of_progress
    {s : S × V}
    (hs : Sure (pulse H (due H q k) (fixedMenus menu) route step init pick)
      (fun w => ¬(due H q k).need w.1) s)
    (hneed : ¬Met H q k s.1) :
    ∃ e, Work H q k e ∧ ¬H.seen s.1 e ∧ menu (pick s.2) e := by
  cases hs with
  | hit hdone =>
    exact False.elim (hneed (Classical.byContradiction hdone))
  | more hstep _ =>
    rcases hstep with ⟨_, e, headd, hmenu, hno, _⟩
    exact ⟨e, Classical.byContradiction hno, headd.2.1, hmenu⟩

/-- Any `Frontier` event `d` of a live `pulse` trace `p` reaching `k` (seen or available) occurs
as the final single-event step into `z.1` from a reachable pre-completion state `(x, u)` under the
same live controller, with `d` admitted by `menu (pick u)`. -/
theorem trace_last
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {pre : S} (a : AddsOne H q pre (H.origin q)) {v : V}
    (before : Running H menu route step init pick pre v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path
      (H.origin q, pushAt route step q v) z)
    (target : H.seen z.1 k ∨ Available H k z.1) {d : E}
    (last : Frontier H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p)) d) :
    ∃ x u, Running H menu route step init pick x u ∧ AddsOne H d x z.1 ∧
      menu (pick u) d ∧ ¬Reached H q k x ∧ Reached H q k z.1 := by
  have hzq : H.seen z.1 q := (seen_final_iff p target q).mpr (Or.inl (H.seen_origin_self q))
  have hreachZ : Reached H q k z.1 := ⟨hzq, target⟩
  have hsup : fixedMenus menu (pick v) pre q :=
    ok.free (pre, v) before q ⟨H.origin q, a⟩ fun hqw => hqw.2 (H.seen_origin_self q)
  rcases last with ⟨hdq, hno⟩ | ⟨hdw, hmax⟩
  · rw [hdq]
    have hz_eq : z.1 = H.origin q := H.ext fun e => by
      constructor
      · intro hze
        exact ((seen_final_iff p target e).mp hze).resolve_right fun hew => hno ⟨e, hew⟩
      · intro hqe
        exact (seen_final_iff p target e).mpr (Or.inl hqe)
    have hadd : AddsOne H q pre z.1 := by
      rw [hz_eq]
      exact a
    exact ⟨pre, v, before, hadd, hsup, fun hreach => a.2.1 hreach.1, hreachZ⟩
  · have hdown : Down H.net (fun e => H.seen z.1 e ∧ e ≠ d) := by
      intro e₁ e₂ h12 h2
      refine ⟨H.down z.1 h12 h2.1, ?_⟩
      intro h1d
      rcases (seen_final_iff p target e₂).mp h2.1 with hq2 | hw2
      · exact hdw.2 (H.down (H.origin q) (h1d ▸ h12) hq2)
      · exact (hmax e₂ hw2).1 (h1d ▸ h12)
    rcases H.realize z.1 (fun e => H.seen z.1 e ∧ e ≠ d) (fun _ h => h.1) hdown with ⟨x, hx⟩
    have hzd : H.seen z.1 d := (seen_final_iff p target d).mpr (Or.inr hdw)
    have hnxd : ¬H.seen x d := fun hxd => ((hx d).mp hxd).2 rfl
    have hstep : D.step x z.1 := by
      refine (H.step_iff x z.1).mpr ⟨d, hnxd, fun e => ?_⟩
      constructor
      · intro hze
        by_cases hed : e = d
        · exact Or.inr hed
        · exact Or.inl ((hx e).mpr ⟨hze, hed⟩)
      · rintro (hxe | hed)
        · exact ((hx e).mp hxe).1
        · exact hed.symm ▸ hzd
    have hadd : AddsOne H d x z.1 := ⟨hstep, hnxd, hzd⟩
    have hqd : q ≠ d := by
      intro h
      rw [← h] at hdw
      exact hdw.2 (H.seen_origin_self q)
    have hxq : H.seen x q := (hx q).mpr ⟨hzq, hqd⟩
    have hnreachX : ¬Reached H q k x := fun hreach => available_work hdw ⟨z.1, hadd⟩ hreach.2
    have hclosed :
        ClosedAt H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p)) x := by
      intro e hew _ f hwait
      have hzf : H.seen z.1 f := by
        rcases hwait.1 with ⟨hfq, _⟩ | ⟨hfw, _⟩
        · rw [hfq]
          exact hzq
        · exact (seen_final_iff p target f).mpr (Or.inr hfw)
      refine (hx f).mpr ⟨hzf, ?_⟩
      intro hfd
      rcases hwait.2 with hfq | hfe
      · exact hqd (hfq.symm.trans hfd)
      · exact (hmax e hew).2 ⟨hfd ▸ hwait.1, hfd ▸ hfe⟩
    have here : Running H menu route step init pick (H.origin q) (pushAt route step q v) :=
      Reach.tail before (Or.inl ⟨q, a, hsup, rfl⟩)
    rcases reach_closed ok here p target hxq hclosed with ⟨u, hu⟩
    have hneed : ¬Met H q k x := by
      rintro (hnxq | hk)
      · exact hnxq hxq
      · exact hnreachX ⟨hxq, hk⟩
    rcases step_of_progress (ok.progress (x, u) hu) hneed with ⟨e, hew, hnxe, hmenue⟩
    have hed : e = d :=
      ((hadd.seen e).mp ((seen_final_iff p target e).mpr (Or.inr hew))).resolve_left hnxe
    exact ⟨x, u, hu, hadd, hed ▸ hmenue, hnreachX, hreachZ⟩

end Intrinsic.Repair.Receipt.Request
