import SharedRemedy

/-!
# LossFork: Reachable Uncovered Loss and Two-Branch Fork Without Reserve Supply

Characterizes when a reactive `dueFor H a b q s r k` controller incurs an uncovered bad commitment
(`Loss`) and constructs a two-branch `Fork` from `Reacts`, `OpenPair`, and `BeforeRepair` alone—
without `readyR`, `Reserve`, or any extra distinctness assumption on `k`:
- `Loss`: some reachable gated state (not restricted to a chosen window) has a committed action in
  `{a, b}` that is currently unwanted under `disputed H q s` and currently lacks `access H k`.
- `bad_stays`: under `BeforeRepair H a b q s r` (specifically `q ≠ r` and `s ≠ r`), an `r`-step
  preserves `disputed H q s` and therefore preserves `¬wanted`.
- `Loss.direct`: any reachable `Loss` under reactive `dueFor`, exclusive `{a, b}`, and
  `BeforeRepair` forces `(immediate H).input r k` via `Reacts.reopen` and `bad_stays`.
- `Fork` and `fork_of_reacts`: under reactive `dueFor`, pass-through of non-`{a, b, r}` events,
  exclusive `{a, b}`, `a ≠ b`, `OpenPair`, separation of `{a, b}` from `r`, and `BeforeRepair`,
  extracts both `r`-unspent bad committed outcomes (`h` on the `a`-branch and `w` on the `b`-branch)
  together with the underlying `Turn` and `Race`; does not assert `r`-availability or `gate _ r`.
- `Fork.loss_iff`: in the presence of a `Fork`, reactive `dueFor`, exclusive `{a, b}`, and
  `BeforeRepair`, `Loss H gate a b q s k` holds iff `H.net.prec r k`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E} {a b q s r k : E} {gate : S → E → Prop}

/-- Reachability of some gated state where a committed action `d ∈ {a, b}` is currently unwanted
under `disputed H q s` and currently lacks `access H k`. Scope: existential over all reachable
gated states, not confined to a particular window or branch. -/
def Loss (H : Presentation D E) (gate : S → E → Prop) (a b q s k : E) : Prop :=
  ∃ x d, (gated H gate).Reach D.root x ∧ EitherAct a b d ∧ H.seen x d ∧
    ¬wanted a b (disputed H q s) x d ∧ ¬access H k x d

/-- Under `BeforeRepair H a b q s r`, taking an `r`-step cannot change whether `q` or `s` has been
seen, so an unwanted action `d` remains unwanted after `r`. Scope: uses only `q ≠ r` and `s ≠ r`
from `BeforeRepair`; does not assume `r` is available or admitted. -/
theorem bad_stays {x y : S} {d : E} (before : BeforeRepair H a b q s r)
    (bad : ¬wanted a b (disputed H q s) x d) (fix : AddsOne H r x y) :
    ¬wanted a b (disputed H q s) y d := by
  have hdisp : disputed H q s y ↔ disputed H q s x :=
    ⟨fun ⟨hyq, hnys⟩ => ⟨((fix.seen q).mp hyq).resolve_right before.2.2.1,
        fun hxs => hnys ((fix.seen s).mpr (Or.inl hxs))⟩,
     fun ⟨hxq, hnxs⟩ => ⟨(fix.seen q).mpr (Or.inl hxq),
        fun hys => hnxs (((fix.seen s).mp hys).resolve_right before.2.2.2.2.1)⟩⟩
  rintro (⟨hda, hnd⟩ | ⟨hdb, hd⟩)
  · exact bad (Or.inl ⟨hda, fun hdx => hnd (hdisp.mpr hdx)⟩)
  · exact bad (Or.inr ⟨hdb, hdisp.mp hd⟩)

/-- Any reachable `Loss` under a reactive `dueFor H a b q s r k` controller with mutually exclusive
`{a, b}` and `BeforeRepair H a b q s r` forces `r` to be an immediate causal input to `k`.
Scope: requires neither `readyR`/`Reserve` nor any distinctness assumption on `k`. -/
theorem Loss.direct (loss : Loss H gate a b q s k)
    (run : Reacts H (dueFor H a b q s r k) gate)
    (ex : Exclusive H (EitherAct a b)) (before : BeforeRepair H a b q s r) :
    (immediate H).input r k := by
  rcases loss with ⟨x, d, reach, hd, seen, bad, shut⟩
  exact (run.reopen ex reach hd seen bad (fun _ fix => bad_stays before bad fix) shut).1

/-- Two-branch witness bundling `Turn`, `Race`, the commuting `a`-branch `x →(a) j →(q) h →(s) t`,
and `r`-unspent unwanted committed states `h` (for `a`) and `w` (for `b`). Scope: captures causal
and gated reachability of both bad branches without assuming `r`-availability or `Reserve`. -/
structure Fork (H : Presentation D E) (gate : S → E → Prop) (a b q s r : E)
    (x y z j h i w v t : S) : Prop where
  turn : Turn H gate a b q s x y v z
  race : Race H gate a b s y z i w t
  choose : AddsOne H a x j
  alternative : AddsOne H a y h
  first : AddsOne H q j h
  last : AddsOne H s h t
  pass : gate j q ∧ gate h s
  left : (gated H gate).Reach D.root h
  leftBad : ¬wanted a b (disputed H q s) h a
  rightBad : ¬wanted a b (disputed H q s) w b
  leftFresh : ¬H.seen h r
  rightFresh : ¬H.seen w r
  leftNo : ¬H.seen h b ∧ ¬H.seen h s

/-- Any reactive `dueFor H a b q s r k` controller admitting all events outside `{a, b, r}` over an
`OpenPair` with mutually exclusive `a ≠ b`, `{a, b}` disjoint from `r`, and `BeforeRepair` realizes
a `Fork`. Scope: does not assume `readyR`, `Reserve`, or any causal relation involving `k`. -/
theorem fork_of_reacts
    (run : Reacts H (dueFor H a b q s r k) gate)
    (free : ∀ l d, ¬(EitherAct a b d ∨ d = r) → gate l d)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (sep : ∀ e, EitherAct a b e → e ≠ r)
    (before : BeforeRepair H a b q s r) :
    ∃ x y z j h i w v t, Fork H gate a b q s r x y z j h i w v t := by
  rcases run.turn_race free ex ne o sep ((o.unspent_iff r).mpr before) with
    ⟨x, y, v, z, i, w, t, hturn, hrace, hunspent⟩
  rcases hturn.forward.start.1 with ⟨j, hchoose⟩
  have hchoose : AddsOne H a x j := hchoose
  rcases hturn.forward.middle.1 with ⟨h, halt⟩
  have halt : AddsOne H a y h := halt
  have hfirst : AddsOne H q j h := replay_step hchoose halt hturn.forward.first
  have hlast : AddsOne H s h t := replay_step halt hrace.different hturn.forward.second
  have hnwr : ¬H.seen w r := fun hwr => hunspent r hwr rfl
  have hnzr : ¬H.seen z r := fun hzr => hnwr ((hrace.possible.seen r).mpr (Or.inl hzr))
  have hnyr : ¬H.seen y r := fun hyr => hnzr ((hturn.forward.second.seen r).mpr (Or.inl hyr))
  have hnhr : ¬H.seen h r := fun hhr =>
    ((halt.seen r).mp hhr).elim hnyr (fun hra => sep a (Or.inl rfl) hra.symm)
  have hnq : ¬EitherAct a b q :=
    Offer.empty ex ⟨Or.inl rfl, hturn.forward.middle.1⟩ q hturn.forward.first.2.2
  have hns : ¬EitherAct a b s :=
    Offer.empty ex ⟨Or.inl rfl, hturn.forward.finish.1⟩ s hturn.forward.second.2.2
  have hgjq : gate j q := free j q (fun hq => hq.elim hnq before.2.2.1)
  have hghs : gate h s := free h s (fun hs => hs.elim hns before.2.2.2.2.1)
  have hj_reach : (gated H gate).Reach D.root j :=
    Reach.tail hturn.initial ⟨a, hchoose, hturn.original.1⟩
  have hh_reach : (gated H gate).Reach D.root h :=
    Reach.tail hj_reach ⟨q, hfirst, hgjq⟩
  have hleftBad : ¬wanted a b (disputed H q s) h a := by
    rintro (⟨_, hnd⟩ | ⟨hab, _⟩)
    · exact hnd ⟨hfirst.2.2, hlast.2.1⟩
    · exact ne hab
  have hrightBad : ¬wanted a b (disputed H q s) w b := by
    rintro (⟨hba, _⟩ | ⟨_, hdw⟩)
    · exact ne hba.symm
    · exact hdw.2 hrace.late.2.2
  exact ⟨x, y, z, j, h, i, w, v, t,
    { turn := hturn
      race := hrace
      choose := hchoose
      alternative := halt
      first := hfirst
      last := hlast
      pass := ⟨hgjq, hghs⟩
      left := hh_reach
      leftBad := hleftBad
      rightBad := hrightBad
      leftFresh := hnhr
      rightFresh := hnwr
      leftNo := ⟨fun hhb => ne (ex h a b (Or.inl rfl) (Or.inr rfl) halt.2.2 hhb), hlast.2.1⟩ }⟩

variable {x y z j h i w v t : S}

/-- Given a `Fork`, a reactive `dueFor H a b q s r k` controller, mutually exclusive `{a, b}`, and
`BeforeRepair H a b q s r`, an uncovered bad commitment (`Loss`) occurs iff `r` strictly precedes
`k` in `H.net`. Scope: forward direction uses `Loss.direct`; reverse direction witnesses `Loss` at
`w` with `b` via `access_blocked`, without extra distinctness on `k` or `Reserve` assumptions. -/
theorem Fork.loss_iff
    (f : Fork H gate a b q s r x y z j h i w v t)
    (run : Reacts H (dueFor H a b q s r k) gate)
    (ex : Exclusive H (EitherAct a b)) (before : BeforeRepair H a b q s r) :
    Loss H gate a b q s k ↔ H.net.prec r k :=
  ⟨fun loss => (loss.direct run ex before).1,
   fun paid => ⟨w, b, f.race.firstOutcome, Or.inr rfl, f.race.possible.2.2, f.rightBad,
     access_blocked f.rightFresh paid⟩⟩

end Intrinsic.Repair.Receipt
