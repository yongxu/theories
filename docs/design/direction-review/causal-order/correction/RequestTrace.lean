import RequestGuide
import AccessBoundary

/-!
# RequestTrace: Extracting a Causal Guide from Live Request Service

Connects live fixed-menu `Serves` for `due H q k` to the `Guide` interface:
- `TraceCuts p x`: physical state `x` is visited along the finite joint path `p`.
- `TraceCuts.head`, `TraceCuts.last`, `TraceCuts.cons`, `TraceCuts.witness`: basic endpoint,
  step, and witness lemmas for `TraceCuts`.
- `trace_guide`: any finite `pulse`-path for `due H q k` from `(H.origin q, v)` ending with `k`
  seen or available yields `Guide H q k (TraceCuts p)`.
- `obtain_trace`: live service for `due H q k` from a reachable `(H.origin q, v)` yields a
  nonempty finite `pulse`-path to a state where `k` is seen or available.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Request

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {B : Type}

/-- Physical state `x` occurs as the first component of some state visited along `p`. -/
def TraceCuts {R : System (S × V)} {i z : S × V} (p : R.Path i z) (x : S) : Prop :=
  Touches p (fun t => t.1 = x)

variable {H : Presentation D E} {q k : E} {menu : B → E → Prop} {route : E → Option M}
  {step : M → V → V} {init : V} {pick : V → B}

/-- The initial physical state of `p` belongs to `TraceCuts p`. -/
theorem TraceCuts.head {R : System (S × V)} {i z : S × V} (p : R.Path i z) :
    TraceCuts p i.1 := by
  cases p with
  | nil _ => exact rfl
  | cons _ _ => exact Or.inl rfl

/-- The final physical state of `p` belongs to `TraceCuts p`. -/
theorem TraceCuts.last {R : System (S × V)} {i z : S × V} (p : R.Path i z) :
    TraceCuts p z.1 := by
  induction p with
  | nil _ => exact rfl
  | cons _ _ ih => exact Or.inr ih

/-- Any physical state visited by `p` is also visited by `.cons h p`. -/
theorem TraceCuts.cons {R : System (S × V)} {i t z : S × V}
    {h : R.step i t} {p : R.Path t z} {x : S} (hx : TraceCuts p x) :
    TraceCuts (.cons h p) x :=
  Or.inr hx

/-- A predicate on physical states touched along `p` holds at some state in `TraceCuts p`. -/
theorem TraceCuts.witness {R : System (S × V)} {i z : S × V} {p : R.Path i z} {P : S → Prop}
    (hit : Touches p (fun t => P t.1)) : ∃ x, TraceCuts p x ∧ P x := by
  induction p with
  | nil x => exact ⟨x.1, rfl, hit⟩
  | cons _ _ ih =>
    rcases hit with hi | htail
    · exact ⟨_, Or.inl rfl, hi⟩
    · rcases ih htail with ⟨x, hx, hPx⟩
      exact ⟨x, Or.inr hx, hPx⟩

private theorem pulse_step_repairs {s t : S × V}
    (h : (pulse H (due H q k) (fixedMenus menu) route step init pick).step s t) :
    (repairs H (Work H q k)).step s.1 t.1 := by
  rcases h with ⟨e, hadd, _, hno, _⟩
  exact ⟨e, hadd, Classical.byContradiction hno⟩

private theorem pulse_cut_repairs {i z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path i z)
    {x : S} (hx : TraceCuts p x) :
    (repairs H (Work H q k)).Reach i.1 x := by
  induction p with
  | nil _ =>
    cases hx
    exact Reach.refl _
  | cons h _ ih =>
    rcases hx with rfl | htail
    · exact Reach.refl _
    · exact (Reach.ofStep (pulse_step_repairs h)).trans (ih htail)

private theorem pulse_cuts_comparable {i z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path i z)
    {x y : S} (hx : TraceCuts p x) (hy : TraceCuts p y) :
    D.Reach x y ∨ D.Reach y x := by
  induction p with
  | nil _ =>
    cases hx
    cases hy
    exact Or.inl (Reach.refl _)
  | cons h tail ih =>
    rcases hx with rfl | hxt
    · exact Or.inl (repairs_reach (pulse_cut_repairs (.cons h tail) hy))
    · rcases hy with rfl | hyt
      · exact Or.inr (repairs_reach (pulse_cut_repairs (.cons h tail) (Or.inr hxt)))
      · exact ih hxt hyt

private theorem pulse_crosses {i z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path i z)
    {d : E} (hni : ¬H.seen i.1 d) (hzd : H.seen z.1 d) :
    ∃ x y, TraceCuts p x ∧ TraceCuts p y ∧ AddsOne H d x y := by
  induction p with
  | nil _ =>
    exact False.elim (hni hzd)
  | cons h tail ih =>
    have ⟨e, hadd, _, _, _⟩ := h
    by_cases hde : d = e
    · exact ⟨_, _, Or.inl rfl, Or.inr (TraceCuts.head tail), hde.symm ▸ hadd⟩
    · rcases ih (fun htd => ((hadd.seen d).mp htd).elim hni hde) hzd with
        ⟨x, y, hx, hy, hxy⟩
      exact ⟨x, y, Or.inr hx, Or.inr hy, hxy⟩

/-- Any finite `pulse`-path for `due H q k` from `(H.origin q, v)` ending with `k` seen or
available induces a `Guide H q k` on its visited physical states `TraceCuts p`. -/
theorem trace_guide {v : V} {z : S × V}
    (p : (pulse H (due H q k) (fixedMenus menu) route step init pick).Path (H.origin q, v) z)
    (target : H.seen z.1 k ∨ Available H k z.1) :
    Guide H q k (TraceCuts p) where
  first := TraceCuts.head p
  comparable := fun hx hy => pulse_cuts_comparable p hx hy
  initial := fun hx => repairs_reach (pulse_cut_repairs p hx)
  extra := fun hx hxd => repairs_new (pulse_cut_repairs p hx) hxd
  crosses := fun {d} hd => by
    have hzd : H.seen z.1 d := by
      rcases target with hzk | havk
      · exact H.down z.1 hd.1 hzk
      · exact ((H.next_iff z.1 k).mp havk).1.2 d hd.1
    exact pulse_crosses p hd.2 hzd

/-- Under live fixed-menu service for `due H q k`, any reachable state at `H.origin q` admits a
finite `pulse`-path to a state where `k` is seen or available. -/
theorem obtain_trace
    (ok : Serves H (due H q k) (fixedMenus menu) route step init pick)
    {v : V} (here : Running H menu route step init pick (H.origin q) v) :
    ∃ z, Nonempty ((pulse H (due H q k) (fixedMenus menu) route step init pick).Path
        (H.origin q, v) z) ∧ (H.seen z.1 k ∨ Available H k z.1) := by
  rcases (ok.progress (H.origin q, v) here).reaches with ⟨z, hdone, hreach⟩
  rcases hreach.hasPath with ⟨p⟩
  have hmet : Met H q k z.1 := Classical.byContradiction hdone
  have hzq : H.seen z.1 q :=
    (H.seen_iff_reach_origin z.1 q).mpr (repairs_reach (pulse_cut_repairs p (TraceCuts.last p)))
  exact ⟨z, ⟨p⟩, hmet.resolve_left (fun h => h hzq)⟩

end Intrinsic.Repair.Receipt.Request
