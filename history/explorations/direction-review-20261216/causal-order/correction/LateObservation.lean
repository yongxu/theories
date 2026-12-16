import WithdrawAndRestore

/-!
# LateObservation: Removing Instantaneous Visibility of Independent Arrivals

This module removes the assumption that a local-feedback rule observes independent arrivals
synchronously at the exact decision step, for arbitrary causal presentations, arbitrary targets,
and without requiring `Exclusive`:
- `ToleratesLag` requires a single rule over `observation I C` to decide `target x d` correctly
  at every offered `(x, d)` whether it reads the current record at `x` or the record from any
  one-step predecessor `z` where `d` was already available (no deferral, no lag flag).
- `shared_no_prior` shows that `shared H` never links a strict causal predecessor to a successor.
- `stable_during_offer` proves that any lag-tolerant rule forces `target` to stay constant along
  any reachable segment `D.Reach x y` on which `d` remains available at both endpoints.
- `one_late_iff` shows that under any non-causal channel `C` (`C d e → ¬H.net.prec d e`),
  one-step lag tolerance collapses to reading `I.view d` alone (the empty-notice specialization).
- `late_dispute_impossible` concludes that on any `OpenPair`, no lag-tolerant rule can track
  `wanted a b (disputed H q s)`, without assuming `Exclusive` or restricting `C`.
  Note that this does not rule out mechanisms that allow waiting, explicit message ordering,
  or physical confirmation.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- A local-feedback rule tolerates one-step observation lag for `(act, target)` if, at every
offered `(x, d)`, reading either the current record at `x` or the record at any one-step
predecessor `z` where `d` was already available yields the exact truth value `target x d`. -/
def ToleratesLag {H : Presentation D E} (I : Feed H) (C : E → E → Prop)
    (act : E → Prop) (target : S → E → Prop) : Prop :=
  ∃ rule : (Report.{u} × (Report.{u} → Prop)) → Prop, ∀ x d, Offer H act x d →
    ∀ z, Available H d z → (z = x ∨ D.step z x) →
    (rule (observation I C z d) ↔ target x d)

/-- Sharing an immediate causal predecessor precludes strict causal precedence. -/
theorem shared_no_prior (H : Presentation D E) {d e : E} (h : shared H d e) :
    ¬ H.net.prec d e := by
  rcases h with ⟨p, hpd, hpe⟩
  exact hpe.2 d hpd.1

variable {H : Presentation D E}

/-- Availability of `d` persists at every intermediate state along a reachable segment whose
endpoints both keep `d` available. -/
private theorem available_between {x y z : S} {d : E}
    (hx : Available H d x) (hy : Available H d y)
    (hxz : D.Reach x z) (hzy : D.Reach z y) : Available H d z := by
  have hrx : Ready H.net (H.seen x) d := let ⟨_, h⟩ := hx; AddsOne.ready h
  have hry : Ready H.net (H.seen y) d := let ⟨_, h⟩ := hy; AddsOne.ready h
  have hrz : Ready H.net (H.seen z) d :=
    ⟨fun hzd => hry.1 ((H.reach_iff z y).mp hzy d hzd),
     fun f hfd => (H.reach_iff x z).mp hxz f (hrx.2 f hfd)⟩
  rcases (available_iff hry).mp hy with ⟨w, hyw, hdw⟩
  exact (available_iff hrz).mpr ⟨w, hzy.trans hyw, hdw⟩

/-- Any lag-tolerant rule forces `target` to remain invariant along any reachable path `x →* y`
whose endpoints both offer `d`. -/
theorem stable_during_offer {I : Feed H} {C : E → E → Prop} {act : E → Prop}
    {target : S → E → Prop} (htol : ToleratesLag I C act target)
    {x y : S} {d : E} (hd : act d) (hx : Available H d x) (hy : Available H d y)
    (hxy : D.Reach x y) : target x d ↔ target y d := by
  rcases htol with ⟨rule, hrule⟩
  revert hy
  induction hxy with
  | refl =>
    intro _
    exact Iff.rfl
  | @tail u v hxu huv ih =>
    intro hv
    have hu : Available H d u := available_between hx hv hxu (Reach.ofStep huv)
    have hstep : target u d ↔ target v d :=
      (hrule u d ⟨hd, hu⟩ u hu (Or.inl rfl)).symm.trans
        (hrule v d ⟨hd, hv⟩ u hu (Or.inr huv))
    exact (ih hu).trans hstep

/-- When `C` never exposes strict causal predecessors, tolerating one-step lag is equivalent to
deciding `target` from `I.view d` alone without using the visible notice set. -/
theorem one_late_iff (I : Feed H) (C : E → E → Prop) (act : E → Prop) (target : S → E → Prop)
    (parallel : ∀ {d e}, C d e → ¬H.net.prec d e) :
    ToleratesLag I C act target ↔
      ∃ read : Report.{u} → Prop, ∀ x d, Offer H act x d → (read (I.view d) ↔ target x d) := by
  constructor
  · intro htol
    rcases htol with ⟨rule, hrule⟩
    refine ⟨fun r => rule (r, fun _ => False), fun x d hox => ?_⟩
    rcases just_before H d with ⟨x₀, hx₀, hadd₀⟩
    have hx₀_avail : Available H d x₀ := ⟨H.origin d, hadd₀⟩
    have hrx : Ready H.net (H.seen x) d := let ⟨_, h⟩ := hox.2; AddsOne.ready h
    have hreach : D.Reach x₀ x :=
      (H.reach_iff x₀ x).mpr fun e he => hrx.2 e ((hx₀ e).mp he)
    have hstab : target x₀ d ↔ target x d :=
      stable_during_offer ⟨rule, hrule⟩ hox.1 hx₀_avail hox.2 hreach
    have hnot : notice C (record H I.view x₀) d = fun _ => False := by
      funext _
      apply propext
      constructor
      · rintro ⟨e, hed, hx₀e, _⟩
        exact parallel hed ((hx₀ e).mp hx₀e)
      · exact False.elim
    have hobs : observation I C x₀ d = (I.view d, fun _ => False) :=
      congrArg (Prod.mk (I.view d)) hnot
    have hdec : rule (observation I C x₀ d) ↔ target x₀ d :=
      hrule x₀ d ⟨hox.1, hx₀_avail⟩ x₀ hx₀_avail (Or.inl rfl)
    rw [hobs] at hdec
    exact hdec.trans hstab
  · rintro ⟨read, hread⟩
    exact ⟨fun o => read o.1, fun x d hox _ _ _ => hread x d hox⟩

/-- Across any `OpenPair`, no one-step lag-tolerant rule can track `wanted a b (disputed H q s)`,
without requiring `Exclusive` or any assumption on `C`. This does not exclude protocols that
permit waiting, explicit message ordering, or physical confirmation. -/
theorem late_dispute_impossible (I : Feed H) (C : E → E → Prop) {a b q s : E}
    (ne : a ≠ b) (o : OpenPair H a b q s) :
    ¬ ToleratesLag I C (EitherAct a b) (wanted a b (disputed H q s)) := by
  intro htol
  rcases o.intervals with ⟨x, y, _, _, hfwd, _⟩
  have hstab : wanted a b (disputed H q s) x a ↔ wanted a b (disputed H q s) y a :=
    stable_during_offer htol (Or.inl rfl) hfwd.start.1 hfwd.middle.1 (Reach.ofStep hfwd.first.1)
  have hnx : ¬ disputed H q s x := fun h => hfwd.first.2.1 h.1
  have hy : disputed H q s y := ⟨hfwd.first.2.2, hfwd.second.2.1⟩
  rcases hstab.mp (Or.inl ⟨rfl, hnx⟩) with ⟨_, hny⟩ | ⟨hab, _⟩
  · exact hny hy
  · exact ne hab

end Intrinsic.Repair
