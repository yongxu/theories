import Prevention

/-!
# LossOfRight: Locating Real Cancellation Steps Along a Muted Run

Derives where the right to raise a revision request `q` is actually lost along a `Mute b q`-run,
without introducing any global clock or unique cutoff moment:

- `Closes H q b z w e`: from a pending state `z` where `q` is still askable, taking a single
  `Mute b q`-permitted event `e` to `w` permanently eliminates `q` from all futures of `w`, while
  any future of `z` that sees `q` excludes `e`.
- `Closes.no` and `Closes.now`: `q` is no longer askable at `w`, and if `q` is already causally
  ready at `z`, taking `q` from `z` permanently excludes `e`.
- `first_loss`: along any `Mute b q`-run from a live pending state `x` to a state `y` where `q`
  can no longer be asked, there is a genuine closing step `Closes H q b z w e` on the run.
- `right_iff_no_loss`: when `q` is askable from `D.root`, `Right H q b` holds iff no closing step
  exists.
- `prevention_cost`: under a `Responsive` rule that `Prevents` a `risk` state `t` below `g` yet
  outside the past of `H.origin q`, `t` permanently excludes `q` and lies after an actual closing
  step along a `Mute b q`-run.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S}

/-- A single `Mute b q`-permitted step `z → w` adding `e` from a pending, still-live state `z`
that permanently removes `q` from every future of `w` and is mutually exclusive with `q` above `z`. -/
structure Closes (H : Presentation D E) (q : E) (b : E → Prop) (z w : S) (e : E) : Prop where
  pending : Pending H q b z
  take : AddsOne H e z w
  allow : Mute b q e
  live : CanAsk H q b z
  gone : ∀ u, D.Reach w u → ¬ H.seen u q
  reverse : ∀ u, D.Reach z u → H.seen u q → ¬ H.seen u e

section

variable {H : Presentation D E} {q e : E} {b : E → Prop} {x y z w g r t : S} {before after risk : S → Prop}

private theorem pending_along (px : Pending H q b x)
    (run : (restrict H (Mute b q)).Reach x y) : Pending H q b y :=
  (reach_iff H D.root (Mute b q) y).mp (((reach_iff H D.root (Mute b q) x).mpr px).trans run)

private theorem Closes.step (c : Closes H q b z w e) : (restrict H (Mute b q)).step z w := by
  refine ⟨c.take.1, fun f hwf hnzf => ?_⟩
  rcases (c.take.seen f).mp hwf with hzf | rfl
  · exact False.elim (hnzf hzf)
  · exact c.allow

/-- After a closing step `z → w`, the revision request `q` can no longer be asked from `w`. -/
theorem Closes.no (c : Closes H q b z w e) : ¬ CanAsk H q b w := by
  rintro ⟨x, hwx, u, hxu, _, huq⟩
  exact c.gone u (Reach.tail ((reach_iff H w (Mute b q) x).mp hwx).1 hxu) huq

/-- Whenever `q` is already causally ready at `z`, exercising `q` at `z` is immediately possible
and permanently excludes the closing event `e`. -/
theorem Closes.now (c : Closes H q b z w e) (hr : Ready H.net (H.seen z) q) :
    ∃ u, AddsOne H q z u ∧ ∀ v, D.Reach u v → ¬H.seen v e := by
  rcases (available_iff hr).mpr ((canAsk_iff c.pending).mp c.live).2 with ⟨u, hzu⟩
  exact ⟨u, hzu, fun v huv =>
    c.reverse v ((Reach.ofStep hzu.1).trans huv) ((H.reach_iff u v).mp huv q hzu.2.2)⟩

/-- Along any `Mute b q`-run from a live pending state `x` to a state `y` where `CanAsk` fails,
there is an actual closing step `z → w` on the run. -/
theorem first_loss (px : Pending H q b x) (live : CanAsk H q b x)
    (run : (restrict H (Mute b q)).Reach x y) (lost : ¬ CanAsk H q b y) :
    ∃ z w e, (restrict H (Mute b q)).Reach x z ∧ Closes H q b z w e ∧
      (restrict H (Mute b q)).Reach w y := by
  revert lost
  induction run with
  | refl =>
    intro lost
    exact False.elim (lost live)
  | @tail z w hxz hzw ih =>
    intro lost
    by_cases hlive : CanAsk H q b z
    · rcases (H.step_iff z w).mp hzw.1 with ⟨e, hnze, hwe⟩
      have hwe_self : H.seen w e := (hwe e).mpr (Or.inr rfl)
      have htake : AddsOne H e z w := ⟨hzw.1, hnze, hwe_self⟩
      have hallow : Mute b q e := hzw.2 e hwe_self hnze
      have hpz : Pending H q b z := pending_along px hxz
      have hpw : Pending H q b w := pending_along hpz (Reach.ofStep hzw)
      have hprec : ∀ f, H.net.prec f q → b f := ((canAsk_iff hpz).mp hlive).1
      have hgone : ∀ u, D.Reach w u → ¬ H.seen u q := fun u hwu huq =>
        lost ((canAsk_iff hpw).mpr ⟨hprec, u, hwu, (H.seen_iff_reach_origin u q).mp huq⟩)
      have hrev : ∀ u, D.Reach z u → H.seen u q → ¬ H.seen u e := by
        intro u hzu huq hue
        have hwu : D.Reach w u := by
          refine (H.reach_iff w u).mpr fun f hwf => ?_
          rcases (hwe f).mp hwf with hzf | rfl
          · exact (H.reach_iff z u).mp hzu f hzf
          · exact hue
        exact hgone u hwu huq
      exact ⟨z, w, e, hxz,
        { pending := hpz
          take := htake
          allow := hallow
          live := hlive
          gone := hgone
          reverse := hrev },
        Reach.refl w⟩
    · rcases ih hlive with ⟨z', w', e, hxz', hc, hw'z⟩
      exact ⟨z', w', e, hxz', hc, Reach.tail hw'z hzw⟩

/-- Assuming `q` is initially askable from `D.root`, retaining the right to ask `q` across all
pending histories is equivalent to the absence of any closing step. -/
theorem right_iff_no_loss (live : CanAsk H q b D.root) :
    Right H q b ↔ ¬ ∃ z w e, Closes H q b z w e := by
  constructor
  · rintro hr ⟨z, w, e, c⟩
    exact c.no (hr w (pending_along c.pending (Reach.ofStep c.step)))
  · intro hno y hy
    apply Classical.byContradiction
    intro hlost
    rcases first_loss (pending_root H q b) live
        ((reach_iff H D.root (Mute b q) y).mpr hy) hlost with ⟨z, w, e, _, hc, _⟩
    exact hno ⟨z, w, e, hc⟩

/-- Under a `Responsive` rule that prevents `risk`, any `risk` state `t` below `g` but outside the
past of `H.origin q` permanently excludes `q` and lies after an actual closing step on a
`Mute b q`-run. -/
theorem prevention_cost (h : Responsive H q g r before after b) (a : Prevents H q b risk)
    (ht : risk t) (hg : D.Reach t g) (hnt : ¬D.Reach t (H.origin q)) :
    (∀ u, D.Reach t u → ¬H.seen u q) ∧
    ∃ z w e, Closes H q b z w e ∧ (restrict H (Mute b q)).Reach w t := by
  rcases (responsive_iff H q g r before after b).mp h with ⟨hsup, hngq, _, _⟩
  have hsupG : Supported H D.root b g := hsup g (Or.inl rfl)
  have hsupQ : Supported H D.root b (H.origin q) := hsup (H.origin q) (Or.inr (Or.inl rfl))
  have hsupT : Supported H D.root b t :=
    ⟨H.laws.rooted t, fun d htd hnd => hsupG.2 d ((H.reach_iff t g).mp hg d htd) hnd⟩
  have hpt : Pending H q b t :=
    ⟨H.laws.rooted t, fun d htd hnd =>
      ⟨hsupT.2 d htd hnd, fun hEq => hngq ((H.reach_iff t g).mp hg q (hEq ▸ htd))⟩⟩
  have hgone : ∀ u, D.Reach t u → ¬ H.seen u q := fun u htu huq =>
    hnt (((prevents_iff hsupQ).mp a) t ht ⟨u, htu, (H.seen_iff_reach_origin u q).mp huq⟩ hsupT)
  have hlost : ¬ CanAsk H q b t := by
    intro hcan
    rcases ((canAsk_iff hpt).mp hcan).2 with ⟨u, htu, hqu⟩
    exact hgone u htu ((H.seen_iff_reach_origin u q).mpr hqu)
  rcases first_loss (pending_root H q b) h.possible
      ((reach_iff H D.root (Mute b q) t).mpr hpt) hlost with ⟨z, w, e, _, hc, hwt⟩
  exact ⟨hgone, z, w, e, hc, hwt⟩

end

end

end Intrinsic.Repair
