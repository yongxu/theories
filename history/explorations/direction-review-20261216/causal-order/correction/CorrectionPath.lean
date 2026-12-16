import CommittedTurn
import AfterCommitment

/-!
# CorrectionPath: End-to-End Premature Commitment and Post-Hoc Recovery Under One Joint Controller

This module stitches together `CommittedTurn` and `AfterCommitment` under a single anonymous
local-feedback controller (`Joint`) and a single event history:
- `Corrected` witnesses a full reachable path through a `Turn` and irreversible `Race` where
  prematurely committing `b` before review `s` arrives yields an unfixed state `w` (`¬fixed w b`),
  followed by a first admitted `repair` step `AddsOne H d w j` (`gate w d`) and a finite
  `remedies H repair gate` path from `j` to a reachable state `t` where `b` and `s` remain seen,
  `a` remains permanently excluded (`¬H.seen t a`), `b` is no longer wanted, and the external
  predicate `fixed t b` now holds, triggered either by an immediate causal link from `s` to `d`
  or by `s` delivering a `Fresh` signal along `C` to an already-available yet closed `d` at `i`.
- `Joint.corrected` establishes `Corrected` from `Joint.turn_race` and `Joint.restore`.
- `corrected_iff` reduces the joint existence of a controller and its end-to-end `Corrected`
  witness to `Viable` for `aftercare` under `observation I C` via `feedback_viable_iff`, without
  assuming that a viable controller exists.

Scope and limits:
- This proves only that the externally supplied predicate `fixed _ b` transitions from false at the
  actual premature-commitment outcome `w` to true at the reachable post-recovery state `t`.
- It does not claim that values/criteria arise automatically or are self-correcting, that the
  earlier commitment `b` is erased (indeed `H.seen t b` and `¬H.seen t a` persist), that recovery
  is permanent across arbitrary later arrivals, or that local storage/memory is finite.
- Neither the external `fixed` predicate nor post-hoc event roles (`a`, `b`, `q`, `s`, `repair`)
  are leaked to the anonymous feedback reader (`observation I C`).
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

/-- End-to-end witness along one gated history under a single `gate`: a `Turn` and irreversible
`Race` lead to an unfixed premature-commitment outcome `w` (`¬fixed w b`), from which a first
admitted `repair` step `d` (`w → j`) and a finite `remedies` path (`j →* t`) reach a gated state
`t` with `b` and `s` seen, `a` still excluded, `b` unwanted, and `fixed t b` holding, triggered
either by an immediate causal edge `s → d` or by a `Fresh` signal from `s` to `d` at `i`. -/
def Corrected (I : Feed H) (C : E → E → Prop) (a b q s : E) (repair : E → Prop)
    (fixed gate : S → E → Prop) : Prop :=
  ∃ x y v z i w u d j t, Turn H gate a b q s x y v z ∧ Race H gate a b s y z i w u ∧
    ¬fixed w b ∧ repair d ∧ AddsOne H d w j ∧ gate w d ∧ (remedies H repair gate).Reach j t ∧
    (gated H gate).Reach D.root t ∧ H.seen t b ∧ H.seen t s ∧ ¬H.seen t a ∧
    ¬wanted a b (disputed H q s) t b ∧ fixed t b ∧
    ((immediate H).input s d ∨ (Available H d i ∧ ¬gate i d ∧ Fresh I C i d s))

variable {I : Feed H} {C : E → E → Prop} {a b q s : E} {repair : E → Prop}
  {fixed gate : S → E → Prop}

/-- Under a single `Joint` controller governing `{a, b}` and a disjoint `repair` class, any
repair-unspent `OpenPair` witness where unspent states seeing both `b` and `s` remain unfixed
produces a complete `Corrected` path along one gated history. -/
theorem Joint.corrected
    (run : Joint I C (EitherAct a b) repair (wanted a b (disputed H q s)) fixed gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (separate : ∀ e, EitherAct a b e → ¬repair e)
    (clear : ∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H repair l)
    (unpaid : ∀ l, Unspent H repair l → H.seen l b → H.seen l s → ¬fixed l b) :
    Corrected I C a b q s repair fixed gate := by
  rcases run.turn_race ex ne o separate clear with ⟨x, y, v, z, i, w, u, turn, race, hunspent⟩
  have hi : (gated H gate).Reach D.root i :=
    Reach.tail race.reached ⟨b, race.actFirst, race.pass.1⟩
  have hib : H.seen i b := race.actFirst.2.2
  have hiq : H.seen i q := (race.actFirst.seen q).mpr (Or.inl turn.forward.first.2.2)
  have hnis : ¬H.seen i s := race.late.2.1
  have hwb : H.seen w b := (race.late.seen b).mpr (Or.inl hib)
  have hws : H.seen w s := race.late.2.2
  have hnfw : ¬fixed w b := unpaid w hunspent hwb hws
  have hbefore : Settled H (EitherAct a b) (wanted a b (disputed H q s)) fixed i := by
    intro c hc hic
    have hcb : c = b := ex i c b hc (Or.inr rfl) hic hib
    subst hcb
    exact Or.inl (Or.inr ⟨rfl, hiq, hnis⟩)
  have hbad : ¬Settled H (EitherAct a b) (wanted a b (disputed H q s)) fixed w := by
    intro hset
    rcases hset b (Or.inr rfl) hwb with hwanted | hfix
    · rcases hwanted with ⟨hba, _⟩ | ⟨_, hdw⟩
      · exact ne hba.symm
      · exact hdw.2 hws
    · exact hnfw hfix
  rcases run.restore ex hi (Or.inr rfl) hib race.late race.pass.2.2.1 hbefore hbad with
    ⟨d, j, t, hd, hdw, hgw, hrem, htset, hcause⟩
  have hremReach := remedies_reach hrem
  have hgt : (gated H gate).Reach D.root t :=
    (Reach.tail race.firstOutcome ⟨d, hdw, hgw⟩).trans hremReach.1
  have hwt : D.Reach w t := (Reach.ofStep hdw.1).trans hremReach.2
  have htb : H.seen t b := (H.reach_iff w t).mp hwt b hwb
  have hts : H.seen t s := (H.reach_iff w t).mp hwt s hws
  have hnta : ¬H.seen t a := race.irreversible t hwt
  have hnw : ¬wanted a b (disputed H q s) t b := by
    rintro (⟨hba, _⟩ | ⟨_, hdt⟩)
    · exact ne hba.symm
    · exact hdt.2 hts
  have htfix : fixed t b := (htset b (Or.inr rfl) htb).resolve_left hnw
  exact ⟨x, y, v, z, i, w, u, d, j, t, turn, race, hnfw, hd, hdw, hgw, hrem, hgt, htb, hts, hnta,
    hnw, htfix, hcause⟩

/-- Without assuming that a controller exists, there exists a `Joint` local-feedback controller
exhibiting an end-to-end `Corrected` path iff `aftercare` is `Viable` under `observation I C`. -/
theorem corrected_iff (I : Feed H) (C : E → E → Prop)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (separate : ∀ e, EitherAct a b e → ¬repair e)
    (clear : ∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H repair l)
    (unpaid : ∀ l, Unspent H repair l → H.seen l b → H.seen l s → ¬fixed l b) :
    (∃ gate, Joint I C (EitherAct a b) repair (wanted a b (disputed H q s)) fixed gate ∧
      Corrected I C a b q s repair fixed gate) ↔
    ∃ Z lt, Viable H (aftercare H (EitherAct a b) repair (wanted a b (disputed H q s)) fixed)
      (observation I C) Z lt := by
  constructor
  · rintro ⟨gate, hrun, _⟩
    exact (feedback_viable_iff I C
      (aftercare H (EitherAct a b) repair (wanted a b (disputed H q s)) fixed)).mp
      ⟨gate, hrun.1, hrun.2⟩
  · intro hv
    rcases (feedback_viable_iff I C
      (aftercare H (EitherAct a b) repair (wanted a b (disputed H q s)) fixed)).mpr hv with
      ⟨gate, hfb, hreact⟩
    have hrun : Joint I C (EitherAct a b) repair (wanted a b (disputed H q s)) fixed gate :=
      ⟨hfb, hreact⟩
    exact ⟨gate, hrun, hrun.corrected ex ne o separate clear unpaid⟩

end Intrinsic.Repair
