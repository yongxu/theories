import RequestCriterion

/-!
# RequestOutcomes: Physical Cut Preservation Under Schedule Pruning

Shows that replacing a live fixed-menu controller with its extracted `Schedule` controller
(`release` and `retain mark route` via `learn`) never reaches a physical cut that the original
controller could not already reach. This bounds the reachable physical cuts (and hence preserves
every state invariant of the original controller), without claiming that original execution order
or joint paths are preserved.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E M : Type} {D : System S}

section

variable {V B : Type} {H : Presentation D E} {q k : E}
  {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

/-- Every physical state reachable under the `ScheduleGate` extracted from a live `pulse` trace
`p` is already reachable under the original fixed-menu controller. -/
theorem cut_subset
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {pre : S} (a : AddsOne H q pre (H.origin q)) {v : V}
    (before : Running H menu route step init pick pre v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path
      (H.origin q, pushAt route step q v) z)
    (target : H.seen z.1 k ∨ Available H k z.1) {x : S}
    (now : (gated H (ScheduleGate H q k (Mark H q k (TraceCuts p) route pre)
      (Earlier H (TraceCuts p)))).Reach D.root x) :
    ∃ u, Running H menu route step init pick x u := by
  rcases trace_schedule ok a before p target with ⟨hsch, _⟩
  rcases hsch.invariant now with ⟨hclosed, hpost⟩
  by_cases hxq : H.seen x q
  · have hsup : fixedMenus menu (pick v) pre q :=
      ok.free (pre, v) before q ⟨H.origin q, a⟩ fun hqw => hqw.2 (H.seen_origin_self q)
    have here : Running H menu route step init pick (H.origin q) (pushAt route step q v) :=
      Reach.tail before (Or.inl ⟨q, a, hsup, rfl⟩)
    exact reach_closed ok here p target hxq hclosed
  · exact free_history ok fun d hxd hdw => hxq (hpost d hdw hxd)

/-- Pruning unmarked senders (`retain mark route`) and rewriting the menu to `release` yields a
linear-on-`Work` `Schedule` controller serving `due H q k` whose reachable physical cuts form a
subset of those reachable by the original controller. -/
theorem prune_subset
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick) :
    ∃ mark lt, Schedule H q k mark lt ∧ Colors mark route ∧
      (∀ a b, Work H q k a → Work H q k b → a ≠ b → lt a b ∨ lt b a) ∧
      Serves H (due H q k) (fixedMenus (release H q k mark lt route))
        (retain mark route) learn [] id ∧
      ∀ x ls, Running H (release H q k mark lt route) (retain mark route) learn [] id x ls →
        ∃ u, Running H menu route step init pick x u := by
  rcases just_before H q with ⟨pre, _, a⟩
  rcases base_run ok a with ⟨v, hpre, horig⟩
  rcases obtain_trace ok horig with ⟨z, ⟨p⟩, htarget⟩
  rcases trace_schedule ok a hpre p htarget with ⟨hsch, hcol⟩
  refine ⟨Mark H q k (TraceCuts p) route pre, Earlier H (TraceCuts p), hsch, hcol,
    fun _ _ ha hb hne => (trace_guide p htarget).linear ha hb hne,
    hsch.program hcol, fun x ls hrun => ?_⟩
  exact cut_subset ok a hpre p htarget
    (((hcol.executes H q k (Earlier H (TraceCuts p))).reach_iff x).mpr ⟨ls, hrun⟩)

/-- Any state property `P` holding on all physical cuts reachable by the original controller
continues to hold on all physical cuts reachable by the pruned `release` / `retain` controller. -/
theorem keep_invariant
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    (P : S → Prop)
    (old : ∀ x u, Running H menu route step init pick x u → P x) :
    ∃ mark lt, Schedule H q k mark lt ∧ Colors mark route ∧
      Serves H (due H q k) (fixedMenus (release H q k mark lt route))
        (retain mark route) learn [] id ∧
      ∀ x ls, Running H (release H q k mark lt route) (retain mark route) learn [] id x ls →
        P x := by
  rcases prune_subset ok with ⟨mark, lt, hsch, hcol, _, hserves, hsub⟩
  refine ⟨mark, lt, hsch, hcol, hserves, fun x ls hrun => ?_⟩
  rcases hsub x ls hrun with ⟨u, hu⟩
  exact old x u hu

end

end Intrinsic.Repair.Receipt.Request
