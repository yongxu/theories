import RequestLast
import IndependentReceipt

/-!
# RequestEvidence: Frontier Coloring and Self-Reading Marks Along a Recovery Trace

Combines `trace_last` with receipt-change necessity (`ReportsBy.change`, `ReadsOwn.change`) along
a live `pulse`-path `p` from `(H.origin q, pushAt route step q v)` to a state where `k` is seen or
available:
- `novel_of_sub`, `novel_before_step`, and `novel_ne_seen`: contravariance of `Novel` under
  seen-event inclusion, descent across a single-event step `AddsOne`, and code separation from
  already-seen events.
- `report_colors`: any independent receiver `ReportsBy` for `Reached H q k` over `wire` assigns
  distinct `Colors` on `wire` to the scheduled `Frontier` of `p`.
- `own_marks`: if the controller itself `ReadsOwn` `Reached H q k`, then every physical `Peak`
  is already in `Mark H q k (TraceCuts p) route pre`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

section

variable {S E M : Type} {D : System S}

/-- Novelty is contravariant in the seen-event set: if every event seen at `x` is already seen
at `y`, then any event `Novel` at `y` remains `Novel` at `x`. -/
theorem novel_of_sub {H : Presentation D E} {code : E → Option M} {x y : S} {d : E}
    (hsub : ∀ e, H.seen x e → H.seen y e) (hnov : Novel H code y d) :
    Novel H code x d := by
  rcases hnov with ⟨m, hm, hfresh⟩
  exact ⟨m, hm, fun e hxe => hfresh e (hsub e hxe)⟩

/-- Across a single-event step `AddsOne H d x y`, any state `t` whose seen events are contained
in `y` and that has not yet seen `d` inherits novelty of `d` from `x`. -/
theorem novel_before_step {H : Presentation D E} {code : E → Option M} {x y t : S} {d : E}
    (a : AddsOne H d x y) (hnov : Novel H code x d)
    (hsub : ∀ e, H.seen t e → H.seen y e) (hntd : ¬H.seen t d) :
    Novel H code t d := by
  refine novel_of_sub (fun e hte => ?_) hnov
  rcases (a.seen e).mp (hsub e hte) with hxe | rfl
  · exact hxe
  · exact False.elim (hntd hte)

/-- An event `Novel` at `x` cannot emit the same code as an event already seen at `x`. -/
theorem novel_ne_seen {H : Presentation D E} {code : E → Option M} {x : S} {d e : E} {m : M}
    (hnov : Novel H code x d) (hxe : H.seen x e)
    (hd : code d = some m) (he : code e = some m) : False := by
  rcases hnov with ⟨m', hm', hfresh⟩
  exact hfresh e hxe (he.trans (hd.symm.trans hm'))

end

section

variable {S E B M V N : Type} {D : System S}
  {H : Presentation D E} {q k : E}
  {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

/-- Any independent receiver reporting `Reached H q k` over `wire` assigns distinct `Colors` on
`wire` to every scheduled `Frontier` witness along `TraceCuts p`. -/
theorem report_colors
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {pre : S} (a : AddsOne H q pre (H.origin q)) {v : V}
    (before : Running H menu route step init pick pre v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path
      (H.origin q, pushAt route step q v) z)
    (target : H.seen z.1 k ∨ Available H k z.1)
    {wire : E → Option N}
    (observer : ReportsBy H (Reached H q k) menu route step init pick wire) :
    Colors (Frontier H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p))) wire := by
  refine
    { emits := fun d hfd => ?_
      distinct := ?_ }
  · rcases trace_last ok a before p target hfd with ⟨x, u, hrun, ax, hmenu, hnr, hr⟩
    rcases observer.change hrun ax hmenu hnr hr with ⟨n, hn, _⟩
    exact ⟨n, hn⟩
  · intro d e n hfd hfe hwd hwe
    apply Classical.byContradiction
    intro hne
    rcases trace_last ok a before p target hfd with ⟨x, u, hrun, ax, hmenu, hnr, hr⟩
    have hnov : Novel H wire x d := observer.change hrun ax hmenu hnr hr
    have hze : H.seen z.1 e := by
      rcases hfe with ⟨rfl, _⟩ | ⟨hew, _⟩
      · exact hr.contains (Or.inl rfl)
      · exact hr.contains (Or.inr hew)
    have hxe : H.seen x e := ((ax.seen e).mp hze).resolve_right (fun h => hne h.symm)
    exact novel_ne_seen hnov hxe hwd hwe

/-- If the controller reads `Reached H q k` from its own reachable memory, then every physical
`Peak` witness is already marked along `TraceCuts p`. -/
theorem own_marks
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {pre : S} (a : AddsOne H q pre (H.origin q)) {v : V}
    (before : Running H menu route step init pick pre v)
    {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path
      (H.origin q, pushAt route step q v) z)
    (target : H.seen z.1 k ∨ Available H k z.1)
    (obs : ReadsOwn H (Reached H q k) menu route step init pick) :
    ∀ d, Peak H q k d → Mark H q k (TraceCuts p) route pre d := by
  intro d hpd
  apply Classical.byContradiction
  intro hnm
  have hfd : Frontier H q k (Mark H q k (TraceCuts p) route pre) (Earlier H (TraceCuts p)) d :=
    hpd.frontier_of_unmarked hnm (Earlier H (TraceCuts p))
  rcases trace_last ok a before p target hfd with ⟨x, u, hrun, ax, hmenu, hnr, hr⟩
  have hnov : Novel H route x d := obs.change hrun ax hmenu hnr hr
  have g : Guide H q k (TraceCuts p) := trace_guide p target
  have hqz : ∀ e, H.seen (H.origin q) e → H.seen z.1 e :=
    (H.reach_iff (H.origin q) z.1).mp (g.initial (TraceCuts.last p))
  apply hnm
  rcases hpd with ⟨rfl, _⟩ | ⟨hdw, _⟩
  · refine Or.inl ⟨rfl, novel_before_step ax hnov (fun e hpe => ?_) a.2.1⟩
    exact hqz e ((a.seen e).mpr (Or.inl hpe))
  · refine Or.inr ⟨hdw, fun t hct hntd => novel_before_step ax hnov (fun e hte => ?_) hntd⟩
    rcases g.extra hct hte with hqe | hew
    · exact hqz e hqe
    · exact hr.contains (Or.inr hew)

end

end Intrinsic.Repair.Receipt.Request
