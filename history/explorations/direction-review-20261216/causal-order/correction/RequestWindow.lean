import RepairExecution
import Identity
import Availability

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Local admission rule `b` with event `q` muted. -/
def Mute (b : E → Prop) (q : E) (e : E) : Prop :=
  b e ∧ e ≠ q

/-- Exact single-event occurrence: `D.step x y` freshly adding `e`. -/
def AddsOne (H : Presentation D E) (e : E) (x y : S) : Prop :=
  D.step x y ∧ ¬H.seen x e ∧ H.seen y e

/-- Event `q` can occur immediately from `y` in one physical step. -/
def Available (H : Presentation D E) (q : E) (y : S) : Prop :=
  D.Next H.seen y q

/-- Along every `b`-permitted path with `q` muted, once `q` is causally ready it remains available. -/
def Offered (H : Presentation D E) (b : E → Prop) (q : E) : Prop :=
  ∀ y, Supported H D.root (Mute b q) y → Ready H.net (H.seen y) q → Available H q y

variable {H : Presentation D E} {q e : E} {x y z t w : S} {b : E → Prop}

/-- A single-event step `AddsOne H e x y` adds exactly `e` to the seen event set. -/
theorem AddsOne.seen (h : AddsOne H e x y) (f : E) : H.seen y f ↔ H.seen x f ∨ f = e :=
  H.seen_step_iff h.1 h.2.1 h.2.2 f

/-- An event that occurs in one step from `x` is causally ready at `x`. -/
theorem AddsOne.ready (h : AddsOne H e x y) : Ready H.net (H.seen x) e := by
  refine ⟨h.2.1, fun f hfe => ?_⟩
  rcases (h.seen f).mp (H.down y hfe h.2.2) with hxf | rfl
  · exact hxf
  · exact False.elim (H.net.precIrrefl _ hfe)

/-- Once `q` is causally ready at `x`, immediate availability coincides with compatibility with `H.origin q`. -/
theorem available_iff (hr : Ready H.net (H.seen x) q) :
    Available H q x ↔ D.Bounded x (H.origin q) := by
  rw [Available, H.next_iff x q]
  constructor
  · rintro ⟨_, w, hxw, hwq⟩
    exact ⟨w, hxw, (H.seen_iff_reach_origin w q).mp hwq⟩
  · rintro ⟨w, hxw, hqw⟩
    exact ⟨hr, w, hxw, (H.seen_iff_reach_origin w q).mpr hqw⟩

/-- Every event `q` has a state realizing precisely its strict causal past, stepping in one step to `H.origin q`. -/
theorem just_before (H : Presentation D E) (q : E) :
    ∃ x, (∀ e, H.seen x e ↔ H.net.prec e q) ∧ AddsOne H q x (H.origin q) := by
  have hsub : ∀ e, H.net.prec e q → H.seen (H.origin q) e := fun e heq =>
    (H.seen_origin_iff q e).mpr (Or.inr heq)
  have hdown : Down H.net (fun e => H.net.prec e q) := by
    intro _ _ hpq hq
    exact H.net.precTrans hpq hq
  rcases H.realize (H.origin q) (fun e => H.net.prec e q) hsub hdown with ⟨x, hx⟩
  have hnxq : ¬ H.seen x q := fun hxq =>
    H.net.precIrrefl q ((hx q).mp hxq)
  have hstep : D.step x (H.origin q) := by
    refine (H.step_iff x (H.origin q)).mpr ⟨q, hnxq, fun f => ?_⟩
    rw [H.seen_origin_iff q f, hx f]
    exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
  exact ⟨x, hx, hstep, hnxq, H.seen_origin_self q⟩

/-- If `q` is causally ready at `x` yet unavailable there, `q` can never occur in any future of `x`. -/
theorem no_later (hr : Ready H.net (H.seen x) q) (hn : ¬ Available H q x)
    (hxy : D.Reach x y) : ¬ H.seen y q := fun hyq =>
  hn ((available_iff hr).mpr ⟨y, hxy, (H.seen_iff_reach_origin y q).mp hyq⟩)

/-- A `b`-restricted run from `x` to `y` replays between states obtained by adding `q` at both ends. -/
theorem replay (hx : AddsOne H q x z) (hy : AddsOne H q y t)
    (run : (restrict H b).Reach x y) : (restrict H b).Reach z t := by
  rcases (reach_iff H x b y).mp run with ⟨hxy, hallow⟩
  have hxy' : ∀ f, H.seen x f → H.seen y f := (H.reach_iff x y).mp hxy
  have hzt : D.Reach z t := by
    refine (H.reach_iff z t).mpr fun f hzf => ?_
    rcases (hx.seen f).mp hzf with hxf | rfl
    · exact (hy.seen f).mpr (Or.inl (hxy' f hxf))
    · exact hy.2.2
  refine (reach_iff H z b t).mpr ⟨hzt, fun f htf hnzf => ?_⟩
  have hnx : ¬ H.seen x f := fun hxf => hnzf ((hx.seen f).mpr (Or.inl hxf))
  have hyf : H.seen y f := by
    rcases (hy.seen f).mp htf with hyf | rfl
    · exact hyf
    · exact False.elim (hnzf hx.2.2)
  exact hallow f hyf hnx

/-- A single `e`-step from `x` to `y` replays to a single `e`-step after adding `q` at both ends. -/
theorem replay_step (hx : AddsOne H q x z) (hy : AddsOne H q y t)
    (he : AddsOne H e x y) : AddsOne H e z t := by
  have hne : e ≠ q := fun hEq => hy.2.1 (hEq ▸ he.2.2)
  have hnze : ¬ H.seen z e := fun hze =>
    ((hx.seen e).mp hze).elim he.2.1 hne
  have hte : H.seen t e := (hy.seen e).mpr (Or.inl he.2.2)
  have hstep : D.step z t := by
    refine (H.step_iff z t).mpr ⟨e, hnze, fun f => ?_⟩
    rw [hy.seen f, he.seen f, hx.seen f]
    constructor
    · rintro ((hxf | rfl) | rfl)
      · exact Or.inl (Or.inl hxf)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl)
    · rintro ((hxf | rfl) | rfl)
      · exact Or.inl (Or.inl hxf)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl)
  exact ⟨hstep, hnze, hte⟩

/-- Given `q`- and `e`-steps from the same state, `q` remains available after the `e`-step iff `e` remains available after the `q`-step. -/
theorem square_iff (hq : AddsOne H q x z) (he : AddsOne H e x y) :
    Available H q y ↔ Available H e z :=
  ⟨fun ⟨t, ht⟩ => ⟨t, replay_step hq ht he⟩,
   fun ⟨t, ht⟩ => ⟨t, replay_step he ht hq⟩⟩

/-- If taking `e` from `x` excludes `q`, then taking `q` from `x` permanently excludes `e` in every future. -/
theorem excludes (hq : AddsOne H q x z) (he : AddsOne H e x y) (hne : e ≠ q)
    (hn : ¬ Available H q y) (hzw : D.Reach z w) : ¬ H.seen w e := by
  have hrz : Ready H.net (H.seen z) e :=
    ⟨fun hze => ((hq.seen e).mp hze).elim he.2.1 hne,
     fun f hfe => (hq.seen f).mpr (Or.inl (he.ready.2 f hfe))⟩
  have hnz : ¬ Available H e z := fun haz => hn ((square_iff hq he).mpr haz)
  exact no_later hrz hnz hzw

end Intrinsic.Repair
