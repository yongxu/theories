import RequestProgram
import RequestSignal
import RequestReach

/-!
# RequestCriterion: Exact Schedule Characterization of Fixed-Menu Request Feasibility

Closes the equivalence between live fixed-menu online service for `due H q k` and the existence
of a colored `Schedule`:
- `trace_schedule`: turns any live `pulse` trace from `(H.origin q, pushAt route step q v)` to a
  state with `k` seen or available into a `Schedule` and distinct `Colors` on `Mark` and `Earlier`.
- `extract`: extracts a linear-on-`Work` `Schedule` and `Colors` from any live fixed-menu service
  for `due H q k`.
- `feasible_iff`: characterizes `Feasible H q k T M` by the existence of a `Schedule` whose marked
  events lie in `T` and admit distinct `Colors` in `M`.
- `prune`: given live service, exhibits a `Schedule` and `Colors` on `route` whose rewritten menu
  `release` and silenced routing `retain mark route` still serve `due H q k` (via first-receipt
  memory `learn`); this is a feasibility witness obtained by silencing unmarked senders and
  replacing the menu, not a claim that the original controller's paths, fixed routing, or learning
  sources are preserved.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

variable {S E M : Type} {D : System S}

section

variable {V B : Type} {H : Presentation D E} {q k : E}
  {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

/-- Any live `pulse`-path from `(H.origin q, pushAt route step q v)` to a state where `k` is seen
or available induces a `Schedule` and distinct `Colors` on `Mark` and `Earlier` along `TraceCuts p`. -/
theorem trace_schedule
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {pre : S} (a : AddsOne H q pre (H.origin q)) {v : V}
    (before : Running H menu route step init pick pre v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path
      (H.origin q, pushAt route step q v) z)
    (target : H.seen z.1 k ∨ Available H k z.1) :
    Schedule H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p)) ∧
      Colors (Mark H q k (TraceCuts p) route pre) route := by
  have hsup : fixedMenus menu (pick v) pre q :=
    ok.free (pre, v) before q ⟨H.origin q, a⟩ fun hqw => hqw.2 (H.seen_origin_self q)
  have here : Running H menu route step init pick (H.origin q) (pushAt route step q v) :=
    Reach.tail before (Or.inl ⟨q, a, hsup, rfl⟩)
  have g : Guide H q k (TraceCuts p) := trace_guide p target
  refine ⟨?_, ?_⟩
  · exact
      { source := fun _ hd => by
          rcases hd with ⟨hdq, _⟩ | ⟨wd, _⟩
          · exact Or.inl hdq
          · exact Or.inr wd
        irrefl := Earlier.irrefl H (TraceCuts p)
        trans := fun h l => g.trans h l
        extendsPast := fun wd we h => g.extendsPast wd we h
        awake := fun d wd => by
          by_cases hqd : H.net.prec q d
          · exact Or.inl hqd
          · have nonord : ¬Ordered H q k := fun hord => hqd (hord d wd)
            rcases relay_on_trace ok a before p target nonord with ⟨f, _, hmark, hprec⟩
            exact Or.inr ⟨f, hmark, hprec d wd hqd⟩
        safe := fun _ hxq hclosed => future_closed ok here p target hxq hclosed }
  · exact
      { emits := fun _ md => g.signal md
        distinct := fun md me rd re => g.injective md me rd re }

/-- Every live fixed-menu controller serving `due H q k` yields a `Schedule` with distinct `Colors`
on `route` whose order is linear on `Work H q k`. -/
theorem extract
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick) :
    ∃ mark lt, Schedule H q k mark lt ∧ Colors mark route ∧
      (∀ a b, Work H q k a → Work H q k b → a ≠ b → lt a b ∨ lt b a) := by
  rcases just_before H q with ⟨pre, _, a⟩
  rcases base_run ok a with ⟨v, hpre, horig⟩
  rcases obtain_trace ok horig with ⟨z, ⟨p⟩, htarget⟩
  rcases trace_schedule ok a hpre p htarget with ⟨hsch, hcol⟩
  exact ⟨Mark H q k (TraceCuts p) route pre, Earlier H (TraceCuts p), hsch, hcol,
    fun _ _ ha hb hne => (trace_guide p htarget).linear ha hb hne⟩

/-- Silencing unmarked senders (`retain mark route`) and rewriting the menu to `release` yields a
live fixed-menu controller serving `due H q k` via first-receipt memory `learn`. This witnesses
feasibility after rewriting the routing and menu rather than preserving the original controller's
paths, fixed routing, or learning sources. -/
theorem prune
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick) :
    ∃ mark lt, Schedule H q k mark lt ∧ Colors mark route ∧
      Serves H (due H q k) (fixedMenus (release H q k mark lt route))
        (retain mark route) learn [] id := by
  rcases extract ok with ⟨mark, lt, hsch, hcol, _⟩
  exact ⟨mark, lt, hsch, hcol, hsch.program hcol⟩

end

/-- `Feasible H q k T M` holds iff there is a `Schedule` whose marked events lie in `T` and carry
distinct `Colors` in `M`. -/
theorem feasible_iff {H : Presentation D E} {q k : E} {T : E → Prop} :
    Feasible H q k T M ↔
      ∃ (mark : E → Prop) (lt : E → E → Prop) (code : E → Option M),
        Schedule H q k mark lt ∧ (∀ d, mark d → T d) ∧ Colors mark code := by
  constructor
  · rintro ⟨_, _, _, route, _, _, _, hwire, hok⟩
    rcases extract hok with ⟨mark, lt, hsch, hcol, _⟩
    refine ⟨mark, lt, route, hsch, fun d hmd => ?_, hcol⟩
    rcases hcol.emits d hmd with ⟨m, hrm⟩
    exact hwire d m hrm
  · rintro ⟨mark, lt, code, hsch, hsub, hcol⟩
    exact hsch.feasible hsub hcol

end Intrinsic.Repair.Receipt.Request
