import RequestWindow
import RepairTarget

/-!
# Reopen: Live Revision Requests Without Mode Notification

Models a local admission rule `b` that normally drives execution toward a default target `g`
while keeping a revision request event `q` optionally exercisable without any preset time or
mode switch:

- `Pending H q b y`: state `y` is reachable from `D.root` under `Mute b q` (before `q` is asked).
- `CanAsk H q b y`: from `y`, some finite `Mute b q`-run makes `q` immediately available.
- `Right H q b`: every pending state retains `CanAsk` (the option to ask `q` is never lost,
  though an adversarial scheduler is not forced to offer it).
- `Answers H q b after goal`: once `q` occurs from any pending state, the same rule `b` wins
  for `after` and `goal`.
- `Responsive` requires at least one realizable opportunity to ask `q` (`CanAsk H q b D.root`);
  `Revisable` additionally requires `Right H q b`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S}

/-- State `y` is reachable from `D.root` under `Mute b q`, so `q` has not yet been exercised. -/
def Pending (H : Presentation D E) (q : E) (b : E → Prop) (y : S) : Prop :=
  Supported H D.root (Mute b q) y

/-- From `y`, there exists a finite `Mute b q`-continuation after which `q` is available. -/
def CanAsk (H : Presentation D E) (q : E) (b : E → Prop) (y : S) : Prop :=
  ∃ x, (restrict H (Mute b q)).Reach y x ∧ Available H q x

/-- Every pending history retains a valid finite continuation that makes `q` available. -/
def Right (H : Presentation D E) (q : E) (b : E → Prop) : Prop :=
  ∀ y, Pending H q b y → CanAsk H q b y

/-- Exercising `q` from any pending state leads to a winning state for `after` and `goal`
under the same local rule `b`. -/
def Answers (H : Presentation D E) (q : E) (b : E → Prop) (after goal : S → Prop) : Prop :=
  ∀ y z, Pending H q b y → AddsOne H q y z → Wins H z after goal b

section

variable {H : Presentation D E} {q : E} {b : E → Prop} {x y z : S} {after goal : S → Prop}

/-- A pending state has not yet seen `q`. -/
theorem Pending.no (p : Pending H q b y) : ¬H.seen y q :=
  fun hyq => (p.2 q hyq (H.empty q)).2 rfl

/-- The root state is always pending before `q`. -/
theorem pending_root (H : Presentation D E) (q : E) (b : E → Prop) : Pending H q b D.root :=
  ⟨Reach.refl D.root, fun e h _ => False.elim (H.empty e h)⟩

/-- From a pending state `y`, `q` can still be asked iff `b` permits all strict causal
predecessors of `q` and `y` remains compatible with `H.origin q`. -/
theorem canAsk_iff (p : Pending H q b y) :
    CanAsk H q b y ↔ (∀ e, H.net.prec e q → b e) ∧ D.Bounded y (H.origin q) := by
  constructor
  · rintro ⟨x, hyx, z, hxz⟩
    have hrx : (restrict H (Mute b q)).Reach D.root x :=
      ((reach_iff H D.root (Mute b q) y).mpr p).trans hyx
    have hx : Supported H D.root (Mute b q) x :=
      (reach_iff H D.root (Mute b q) x).mp hrx
    refine ⟨fun e heq => (hx.2 e ((AddsOne.ready (H := H) (e := q) hxz).2 e heq) (H.empty e)).1, ?_⟩
    exact ⟨z, Reach.tail ((reach_iff H y (Mute b q) x).mp hyx).1 hxz.1,
      (H.seen_iff_reach_origin z q).mp hxz.2.2⟩
  · rintro ⟨hprec, u, hyu, hqu⟩
    rcases just_before H q with ⟨t, ht, htq⟩
    have htu : D.Reach t u := (Reach.ofStep htq.1).trans hqu
    rcases H.laws.joins ⟨u, hyu, htu⟩ with ⟨x, hjoin⟩
    have hx : ∀ e, H.seen x e ↔ H.seen y e ∨ H.seen t e := (H.join_iff y t x).mp hjoin
    have hyx : (restrict H (Mute b q)).Reach y x := by
      refine (reach_iff H y (Mute b q) x).mpr ⟨hjoin.1, fun e hxe hnye => ?_⟩
      have hte : H.seen t e := ((hx e).mp hxe).resolve_left hnye
      have heq : H.net.prec e q := (ht e).mp hte
      exact ⟨hprec e heq, fun hEq => H.net.precIrrefl q (hEq ▸ heq)⟩
    have hready : Ready H.net (H.seen x) q := by
      refine ⟨fun hxq => ?_, fun e heq => (hx e).mpr (Or.inr ((ht e).mpr heq))⟩
      rcases (hx q).mp hxq with hyq | htq'
      · exact p.no hyq
      · exact H.net.precIrrefl q ((ht q).mp htq')
    exact ⟨x, hyx, (available_iff hready).mpr ⟨u, hjoin.2.2 u hyu htu, hqu⟩⟩

/-- Exact characterization of keeping the revision right alive across all pending states. -/
theorem right_iff (H : Presentation D E) (q : E) (b : E → Prop) :
    Right H q b ↔ (∀ e, H.net.prec e q → b e) ∧ (∀ y, Pending H q b y → D.Bounded y (H.origin q)) := by
  constructor
  · intro hr
    exact ⟨((canAsk_iff (pending_root H q b)).mp (hr D.root (pending_root H q b))).1,
      fun y hy => ((canAsk_iff hy).mp (hr y hy)).2⟩
  · rintro ⟨hprec, hbdd⟩ y hy
    exact (canAsk_iff hy).mpr ⟨hprec, hbdd y hy⟩

/-- Keeping the revision right alive implies `q` is available whenever it becomes ready
along a pending history. -/
theorem Right.offered (hr : Right H q b) : Offered H b q :=
  fun y hy hready => (available_iff hready).mpr ((canAsk_iff hy).mp (hr y hy)).2

/-- Winning under a local rule `b` is preserved along any `restrict H b`-reachable continuation. -/
theorem Wins.along (h : Wins H x after goal b) (r : (restrict H b).Reach x y) :
    Wins H y after goal b :=
  ⟨fun z hyz => h.1 z (r.trans hyz),
    Sure.along (fun hdone hstep => Lasts.along hdone (Reach.ofStep hstep)) h.2 r⟩

/-- Any state reached by exercising `q` from a pending state is `b`-reachable from `H.origin q`. -/
theorem post_reach (p : Pending H q b y) (a : AddsOne H q y z) :
    (restrict H b).Reach (H.origin q) z := by
  refine (reach_iff H (H.origin q) b z).mpr ⟨(H.seen_iff_reach_origin z q).mp a.2.2, ?_⟩
  intro e hze hnq
  rcases (a.seen e).mp hze with hye | rfl
  · exact (p.2 e hye (H.empty e)).1
  · exact False.elim (hnq (H.seen_origin_self _))

/-- When `b` permits every strict causal predecessor of `q`, answering every pending request `q`
is equivalent to winning from `H.origin q`. -/
theorem first_request_iff (hp : ∀ e, H.net.prec e q → b e) :
    Answers H q b after goal ↔ Wins H (H.origin q) after goal b := by
  constructor
  · intro hans
    rcases just_before H q with ⟨t, ht, htq⟩
    have hpt : Pending H q b t := by
      refine ⟨H.laws.rooted t, fun e hte _ => ?_⟩
      have heq : H.net.prec e q := (ht e).mp hte
      exact ⟨hp e heq, fun hEq => H.net.precIrrefl q (hEq ▸ heq)⟩
    exact hans t (H.origin q) hpt htq
  · intro hwin y z hy ha
    exact hwin.along (post_reach hy ha)

end

/-- One fixed local rule `b` that permits `q`, wins for the default target `g` when `q` is muted,
has at least one realizable opportunity to ask `q` from the root, and wins for `r` whenever `q`
is asked from a pending state. -/
structure Responsive (H : Presentation D E) (q : E) (g r : S) (before after : S → Prop)
    (b : E → Prop) : Prop where
  grant : b q
  normal : Wins H D.root before (D.Reach g) (Mute b q)
  possible : CanAsk H q b D.root
  answer : Answers H q b after (D.Reach r)

/-- A responsive local rule that additionally preserves the right to ask `q` after every
pending history. -/
def Revisable (H : Presentation D E) (q : E) (g r : S) (before after : S → Prop)
    (b : E → Prop) : Prop :=
  Responsive H q g r before after b ∧ Right H q b

end

end Intrinsic.Repair
