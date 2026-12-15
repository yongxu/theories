import Reopen

/-!
# RightToCorrect: Minimal Local Permissions for Responsive and Revisable Repair

This module characterizes when a single fixed local permission rule `b` supports
normal completion toward `g`, permits raising an unannounced correction request `q`
(even when `q` is not exogenously `free`), and under the same rule steers execution
after `q` toward a revised target `r`:

- `Outcomes H q g r` collects the three milestone configurations `g`, `H.origin q`,
  and `r`. Joint compatibility is not a definitional premise of `Outcomes` (nor is `q`
  required to be in `g`), whereas under `Revisable` all three configurations must be able
  to coexist.
- `Checks H q g r before after b` records the side conditions (`¬ H.seen g q` and
  `Clear` for both normal and post-request phases), while `Retains H q b` captures
  that every pending `Mute b q`-supported state remains compatible with `H.origin q`.
- `responsive_iff` and `revisable_iff` reduce `Responsive` and `Revisable` to support
  of `Outcomes` together with `Checks` (and `Retains`).
- `PairPermit L free q g r` is the pointwise least local permission for `Responsive`,
  yielding the exact local realizability criteria `local_responsive_iff` and
  `local_revisable_iff`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- The three milestone configurations whose events must be supported from `D.root`:
the normal target `g`, the request origin `H.origin q`, and the revised target `r`. -/
def Outcomes (H : Presentation D E) (q : E) (g r : S) (w : S) : Prop :=
  w = g ∨ w = H.origin q ∨ w = r

/-- Operational side conditions for `Responsive`: `q` is absent from `g`, normal execution
with `q` muted is `Clear` for `g`, and post-request execution from `H.origin q` is `Clear` for `r`. -/
def Checks (H : Presentation D E) (q : E) (g r : S) (before after : S → Prop)
    (b : E → Prop) : Prop :=
  ¬ H.seen g q ∧ Clear H D.root g before (Mute b q) ∧ Clear H (H.origin q) r after b

/-- Every pending state before `q` remains compatible with `H.origin q`, preserving the
ability to raise `q` at any point. -/
def Retains (H : Presentation D E) (q : E) (b : E → Prop) : Prop :=
  ∀ y, Pending H q b y → D.Bounded y (H.origin q)

variable {H : Presentation D E} {q : E} {g r : S} {before after : S → Prop} {free b c : E → Prop}

/-- Exact characterization of `Responsive`: `b` supports every configuration in `Outcomes`
from `D.root` and satisfies `Checks`. -/
theorem responsive_iff (H : Presentation D E) (q : E) (g r : S) (before after : S → Prop)
    (b : E → Prop) :
    Responsive H q g r before after b ↔
      (∀ w, Outcomes H q g r w → Supported H D.root b w) ∧ Checks H q g r before after b := by
  constructor
  · intro h
    rcases (win_target_iff H D.root g before (Mute b q)).mp h.normal with ⟨hgallow, hclearG⟩
    have hngq : ¬ H.seen g q := fun hgq => (hgallow q hgq (H.empty q)).2 rfl
    have hsupG : Supported H D.root b g :=
      ⟨H.laws.rooted g, fun e hge hne => (hgallow e hge hne).1⟩
    have hp : ∀ e, H.net.prec e q → b e :=
      ((canAsk_iff (pending_root H q b)).mp h.possible).1
    have hsupQ : Supported H D.root b (H.origin q) := by
      refine ⟨H.laws.rooted (H.origin q), fun e he _ => ?_⟩
      rcases (H.seen_origin_iff q e).mp he with rfl | hprec
      · exact h.grant
      · exact hp e hprec
    rcases (win_target_iff H (H.origin q) r after b).mp
        ((first_request_iff hp).mp h.answer) with ⟨hrallow, hclearR⟩
    have hsupR : Supported H D.root b r := by
      refine ⟨H.laws.rooted r, fun e hre hnre => ?_⟩
      by_cases hqe : H.seen (H.origin q) e
      · exact hsupQ.2 e hqe hnre
      · exact hrallow e hre hqe
    refine ⟨fun w hw => ?_, hngq, hclearG, hclearR⟩
    rcases hw with rfl | rfl | rfl
    · exact hsupG
    · exact hsupQ
    · exact hsupR
  · rintro ⟨hsup, hngq, hclearG, hclearR⟩
    have hsupG : Supported H D.root b g := hsup g (Or.inl rfl)
    have hsupQ : Supported H D.root b (H.origin q) := hsup (H.origin q) (Or.inr (Or.inl rfl))
    have hsupR : Supported H D.root b r := hsup r (Or.inr (Or.inr rfl))
    have hp : ∀ e, H.net.prec e q → b e := fun e hprec =>
      hsupQ.2 e ((H.seen_origin_iff q e).mpr (Or.inr hprec)) (H.empty e)
    refine
      { grant := hsupQ.2 q (H.seen_origin_self q) (H.empty q)
        normal := ?_
        possible := ?_
        answer := ?_ }
    · refine (win_target_iff H D.root g before (Mute b q)).mpr ⟨?_, hclearG⟩
      intro d hgd hnd
      exact ⟨hsupG.2 d hgd hnd, fun hEq => hngq (hEq ▸ hgd)⟩
    · exact (canAsk_iff (pending_root H q b)).mpr
        ⟨hp, ⟨H.origin q, H.laws.rooted (H.origin q), Reach.refl (H.origin q)⟩⟩
    · refine (first_request_iff hp).mpr ?_
      refine (win_target_iff H (H.origin q) r after b).mpr ⟨?_, hclearR⟩
      intro d hrd _
      exact hsupR.2 d hrd (H.empty d)

/-- `Revisable` is `Responsive` together with retaining compatibility with `H.origin q`
along every pending state. -/
theorem revisable_iff (H : Presentation D E) (q : E) (g r : S) (before after : S → Prop)
    (b : E → Prop) :
    Revisable H q g r before after b ↔ Responsive H q g r before after b ∧ Retains H q b := by
  constructor
  · rintro ⟨hresp, hright⟩
    exact ⟨hresp, ((right_iff H q b).mp hright).2⟩
  · rintro ⟨hresp, hret⟩
    have hp : ∀ e, H.net.prec e q → b e :=
      ((canAsk_iff (pending_root H q b)).mp hresp.possible).1
    exact ⟨hresp, (right_iff H q b).mpr ⟨hp, hret⟩⟩

/-- `Checks` is preserved when shrinking the permitted event set. -/
theorem Checks.shrink (hc : Checks H q g r before after b) (hle : ∀ e, c e → b e) :
    Checks H q g r before after c :=
  ⟨hc.1, hc.2.1.shrink (fun e h => ⟨hle e h.1, h.2⟩), hc.2.2.shrink hle⟩

/-- `Retains` is preserved when shrinking the permitted event set. -/
theorem Retains.shrink (hr : Retains H q b) (hle : ∀ e, c e → b e) : Retains H q c :=
  fun y hy => hr y (Supported.mono (fun e h => ⟨hle e h.1, h.2⟩) hy)

variable {L : Channel H}

/-- Pointwise minimal local permission supporting the three milestone configurations
`g`, `H.origin q`, and `r` from `D.root`. -/
def PairPermit (L : Channel H) (free : E → Prop) (q : E) (g r : S) : E → Prop :=
  Forced L D.root free (Outcomes H q g r)

/-- `PairPermit` is locally realizable over `L`. -/
theorem pair_local (L : Channel H) (free : E → Prop) (q : E) (g r : S) :
    L.can free (PairPermit L free q g r) :=
  forced_local L D.root free (Outcomes H q g r)

/-- Any local `Responsive` permission rule must contain `PairPermit`. -/
theorem pair_le (loc : L.can free b) (win : Responsive H q g r before after b) :
    ∀ e, PairPermit L free q g r e → b e :=
  forced_le loc ((responsive_iff H q g r before after b).mp win).1

/-- Whenever `PairPermit` satisfies `Checks`, it is itself `Responsive`. -/
theorem pair_responsive (hc : Checks H q g r before after (PairPermit L free q g r)) :
    Responsive H q g r before after (PairPermit L free q g r) :=
  (responsive_iff H q g r before after (PairPermit L free q g r)).mpr
    ⟨supported_forced L D.root free (Outcomes H q g r) (fun w _ => H.laws.rooted w), hc⟩

/-- Exact local realizability of `Responsive`: some local rule works iff `PairPermit` satisfies `Checks`. -/
theorem local_responsive_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (before after : S → Prop) :
    (∃ b, L.can free b ∧ Responsive H q g r before after b) ↔
      Checks H q g r before after (PairPermit L free q g r) := by
  constructor
  · rintro ⟨b, hloc, hwin⟩
    exact Checks.shrink ((responsive_iff H q g r before after b).mp hwin).2 (pair_le hloc hwin)
  · intro hc
    exact ⟨PairPermit L free q g r, pair_local L free q g r, pair_responsive hc⟩

/-- Exact local realizability of `Revisable`: some local rule works iff `PairPermit` satisfies
both `Checks` and `Retains`. -/
theorem local_revisable_iff (L : Channel H) (free : E → Prop) (q : E) (g r : S)
    (before after : S → Prop) :
    (∃ b, L.can free b ∧ Revisable H q g r before after b) ↔
      Checks H q g r before after (PairPermit L free q g r) ∧ Retains H q (PairPermit L free q g r) := by
  constructor
  · rintro ⟨b, hloc, hrev⟩
    rcases (revisable_iff H q g r before after b).mp hrev with ⟨hwin, hret⟩
    have hle : ∀ e, PairPermit L free q g r e → b e := pair_le hloc hwin
    exact ⟨Checks.shrink ((responsive_iff H q g r before after b).mp hwin).2 hle,
      Retains.shrink hret hle⟩
  · rintro ⟨hc, hret⟩
    exact ⟨PairPermit L free q g r, pair_local L free q g r,
      (revisable_iff H q g r before after (PairPermit L free q g r)).mpr ⟨pair_responsive hc, hret⟩⟩

end Intrinsic.Repair
