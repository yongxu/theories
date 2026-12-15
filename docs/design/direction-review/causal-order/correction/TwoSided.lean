import LossFork

/-!
# TwoSided: Shared Repair Availability and Gating Across Both Branches of a Fork

Under reactive `dueFor H a b q s r k` control with mutually exclusive `{a, b}`, `BeforeRepair`, and
any reachable `Loss`, the same repair event `r` must serve both bad branches of a `Fork` (`h` on
the `a`-branch and `w` on the `b`-branch) as an immediate causal input to `k`:
- `Shared` packages the `Fork`, `(immediate H).input r k`, closed `access H k` plus `r`-admission
  and `k`-reopening at both `h` and `w`, prior physical availability of `r` at `i`, `z`, and `y`,
  withheld `r`-permission (`¬gate _ r`) at `i`, `z`, and `y`, and causal non-precedence of `a`,
  `b`, and `s` before `r`.
- `Fork.shared` constructs `Shared` from `Fork`, `Reacts`, `Exclusive`, `BeforeRepair`, and `Loss`.
- `Shared.early_iff` characterizes physical availability of `r` at the pre-`q` states `x`, `j`, and
  `v` precisely by `¬H.net.prec q r`.
- `Shared.late_iff` characterizes physical availability of `r` at the terminal state `t` precisely
  by joint continuation compatibility `D.Bounded t (H.origin r)`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E} {a b q s r k : E} {gate : S → E → Prop}
variable {x y z j h i w v t : S}

/-- Two-sided shared-remedy witness over a `Fork`: the same repair `r` is an immediate causal input
to `k`, is admitted and reopens `k` at both bad outcomes `h` and `w`, is already physically
available yet withheld (`¬gate _ r`) at `i`, `z`, and `y`, and has none of `a`, `b`, `s` as strict
causal predecessors. -/
structure Shared (H : Presentation D E) (gate : S → E → Prop) (a b q s r k : E)
    (x y z j h i w v t : S) : Prop where
  fork : Fork H gate a b q s r x y z j h i w v t
  direct : (immediate H).input r k
  left : ¬access H k h a ∧ gate h r ∧ ∃ p, AddsOne H r h p ∧ Available H k p
  right : ¬access H k w b ∧ gate w r ∧ ∃ p, AddsOne H r w p ∧ Available H k p
  early : Available H r i ∧ Available H r z ∧ Available H r y
  hold : ¬gate i r ∧ ¬gate z r ∧ ¬gate y r
  prior : ¬H.net.prec a r ∧ ¬H.net.prec b r ∧ ¬H.net.prec s r

/-- From a `Fork`, reactive `dueFor H a b q s r k`, mutually exclusive `{a, b}`, `BeforeRepair`,
and any reachable `Loss`, derive the full two-sided `Shared` witness. -/
theorem Fork.shared (f : Fork H gate a b q s r x y z j h i w v t)
    (run : Reacts H (dueFor H a b q s r k) gate)
    (ex : Exclusive H (EitherAct a b)) (before : BeforeRepair H a b q s r)
    (loss : Loss H gate a b q s k) : Shared H gate a b q s r k x y z j h i w v t := by
  have hdir : (immediate H).input r k := loss.direct run ex before
  have hshut_h : ¬access H k h a := access_blocked f.leftFresh hdir.1
  have hshut_w : ¬access H k w b := access_blocked f.rightFresh hdir.1
  rcases run.reopen ex f.left (Or.inl rfl) f.alternative.2.2 f.leftBad
      (fun _ fix => bad_stays before f.leftBad fix) hshut_h with
    ⟨_, hghr, ph, hadd_h, havk_h⟩
  rcases run.reopen ex f.race.firstOutcome (Or.inr rfl) f.race.possible.2.2 f.rightBad
      (fun _ fix => bad_stays before f.rightBad fix) hshut_w with
    ⟨_, hgwr, pw, hadd_w, havk_w⟩
  have hav_h : Available H r h := ⟨ph, hadd_h⟩
  have hav_w : Available H r w := ⟨pw, hadd_w⟩
  have hav_i : Available H r i := available_before f.race.late hav_w hav_h f.leftNo.2
  have hav_z : Available H r z := available_before f.race.possible hav_w hav_h f.leftNo.1
  have hav_y : Available H r y := available_before f.turn.forward.second hav_z hav_h f.leftNo.2
  have hi_reach : (gated H gate).Reach D.root i :=
    Reach.tail f.race.reached ⟨b, f.race.actFirst, f.race.pass.1⟩
  have hz_reach : (gated H gate).Reach D.root z :=
    Reach.tail f.race.reached ⟨s, f.race.review, f.race.pass.2.1⟩
  have hset_i : Settled H (EitherAct a b) (wanted a b (disputed H q s)) (access H k) i := by
    intro d hd hid
    have hdb : d = b := ex i d b hd (Or.inr rfl) hid f.race.actFirst.2.2
    exact Or.inl (Or.inr ⟨hdb,
      (f.race.actFirst.seen q).mpr (Or.inl f.turn.forward.first.2.2), f.race.late.2.1⟩)
  have hhold_i : ¬gate i r := by
    intro hgir
    rcases hav_i with ⟨p, hadd⟩
    exact (run.safe i hi_reach r p hadd hgir).2 rfl hset_i
  have hhold_z : ¬gate z r := by
    intro hgzr
    rcases hav_z with ⟨p, hadd⟩
    exact (run.safe z hz_reach r p hadd hgzr).2 rfl fun d hd hzd =>
      False.elim (Offer.empty ex ⟨Or.inl rfl, f.turn.forward.finish.1⟩ d hzd hd)
  have hhold_y : ¬gate y r := by
    intro hgyr
    rcases hav_y with ⟨p, hadd⟩
    exact (run.safe y f.race.reached r p hadd hgyr).2 rfl fun d hd hyd =>
      False.elim (Offer.empty ex ⟨Or.inl rfl, f.turn.forward.middle.1⟩ d hyd hd)
  have hprior : ¬H.net.prec a r ∧ ¬H.net.prec b r ∧ ¬H.net.prec s r :=
    ⟨fun hpa => f.race.irreversible w (Reach.refl w) (((H.next_iff w r).mp hav_w).1.2 a hpa),
     fun hpb => f.leftNo.1 (((H.next_iff h r).mp hav_h).1.2 b hpb),
     fun hps => f.leftNo.2 (((H.next_iff h r).mp hav_h).1.2 s hps)⟩
  exact
    { fork := f
      direct := hdir
      left := ⟨hshut_h, hghr, ph, hadd_h, havk_h⟩
      right := ⟨hshut_w, hgwr, pw, hadd_w, havk_w⟩
      early := ⟨hav_i, hav_z, hav_y⟩
      hold := ⟨hhold_i, hhold_z, hhold_y⟩
      prior := hprior }

private theorem available_before_q {m n : S}
    (step : AddsOne H q m n) (after : Available H r n) :
    Available H r m ↔ ¬H.net.prec q r :=
  ⟨fun hav hqr => step.2.1 (((H.next_iff m r).mp hav).1.2 q hqr),
   fun hnqr => Classical.byContradiction fun hna =>
     hnqr ((new_offer_iff step after).mp hna).1⟩

/-- On the pre-`q` side of a `Shared` witness (`x`, `j`, and `v`), physical availability of `r` is
controlled precisely by whether `q` strictly precedes `r` in `H.net`. -/
theorem Shared.early_iff (u : Shared H gate a b q s r k x y z j h i w v t) :
    (Available H r x ↔ ¬H.net.prec q r) ∧ (Available H r j ↔ ¬H.net.prec q r) ∧
      (Available H r v ↔ ¬H.net.prec q r) := by
  rcases u.left.2.2 with ⟨ph, hadd_h, _⟩
  exact
    ⟨available_before_q u.fork.turn.forward.first u.early.2.2,
     available_before_q u.fork.first ⟨ph, hadd_h⟩,
     available_before_q u.fork.turn.backward.second u.early.2.1⟩

/-- At the terminal state `t` of a `Shared` witness, `r` is already causally ready, so its physical
availability coincides with joint continuation compatibility `D.Bounded t (H.origin r)`. -/
theorem Shared.late_iff (u : Shared H gate a b q s r k x y z j h i w v t) :
    Available H r t ↔ D.Bounded t (H.origin r) := by
  rcases u.left.2.2 with ⟨ph, hadd_h, _⟩
  have hntr : ¬H.seen t r := fun htr =>
    ((u.fork.race.different.seen r).mp htr).elim
      (fun hzr => u.fork.rightFresh ((u.fork.race.possible.seen r).mpr (Or.inl hzr)))
      (fun hra => u.fork.leftFresh (hra ▸ u.fork.alternative.2.2))
  have hready : Ready H.net (H.seen t) r :=
    ⟨hntr, fun e her => (u.fork.last.seen e).mpr (Or.inl (hadd_h.ready.2 e her))⟩
  exact available_iff hready

end Intrinsic.Repair.Receipt
