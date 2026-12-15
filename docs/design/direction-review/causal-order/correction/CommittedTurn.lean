import Aftercare
import ReviewRace

/-!
# CommittedTurn: Premature Commitment and Review Race Under an Aftercare Controller

Without assuming the stronger `Follows` condition that every non-choice event is free, and without
depending on a specific `Feed`/`Joint` reading of `gate`, any reactive controller for `aftercare`
that admits all events outside `{a, b} ∪ repair` still realizes a full `Turn` and irreversible
`Race` over any `OpenPair` witnessed by a repair-unspent state `l` where `a, b` are jointly
available and both `q, s` have occurred:
- `Reacts.turn_race` uses `OpenPair.below` to build the diamond `x →(q) y →(s) z` and
  `x →(s) v →(q) z` below `l`, propagates `Unspent H repair` downward via `H.reach_iff`,
  establishes `Turn` via `reach_of_no_act`, `free`, and `aftercare_at_offer`, and lifts it via
  `Turn.race` to an irreversible `Race` whose premature-commitment outcome `w` remains
  `Unspent H repair`.
- `Joint.turn_race` specializes `Reacts.turn_race` to a `Joint` controller.
- Repair events are not assumed to be causal successors of commitments; they may already be
  physically available before any choice is taken.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}

private theorem unspent_below {repair : E → Prop} {u v : S}
    (huv : D.Reach u v) (hv : Unspent H repair v) : Unspent H repair u :=
  fun d hud => hv d ((H.reach_iff u v).mp huv d hud)

private theorem joint_first {a b : E} {alarm : S → Prop}
    {repair : E → Prop} {fixed gate : S → E → Prop} {x : S}
    (run : Reacts H (aftercare H (EitherAct a b) repair (wanted a b alarm) fixed) gate)
    (free : ∀ x d, ¬(EitherAct a b d ∨ repair d) → gate x d)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (h : Available H a x) (noFix : Unspent H repair x) :
    gate x a ↔ ¬alarm x := by
  have hiff : gate x a ↔ wanted a b alarm x a :=
    aftercare_at_offer run free ex (fun _ _ _ => wanted_unique) ⟨Or.inl rfl, h⟩ noFix
  rw [hiff]
  constructor
  · rintro (⟨_, hna⟩ | ⟨hab, _⟩)
    · exact hna
    · exact False.elim (ne hab)
  · intro hna
    exact Or.inl ⟨rfl, hna⟩

private theorem joint_second {a b : E} {alarm : S → Prop}
    {repair : E → Prop} {fixed gate : S → E → Prop} {x : S}
    (run : Reacts H (aftercare H (EitherAct a b) repair (wanted a b alarm) fixed) gate)
    (free : ∀ x d, ¬(EitherAct a b d ∨ repair d) → gate x d)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (h : Available H b x) (noFix : Unspent H repair x) :
    gate x b ↔ alarm x := by
  have hiff : gate x b ↔ wanted a b alarm x b :=
    aftercare_at_offer run free ex (fun _ _ _ => wanted_unique) ⟨Or.inr rfl, h⟩ noFix
  rw [hiff]
  constructor
  · rintro (⟨hba, _⟩ | ⟨_, ha⟩)
    · exact False.elim (ne hba.symm)
    · exact ha
  · intro ha
    exact Or.inr ⟨rfl, ha⟩

/-- Any reactive controller for `aftercare` governing `{a, b}` and a disjoint `repair` class that
admits all events outside `{a, b} ∪ repair` produces, for any `OpenPair` witnessed by a
repair-unspent state `l`, both a `Turn` and an irreversible `Race` whose premature-commitment
outcome `w` still has `Unspent H repair w`, independently of any specific `Feed` reading. -/
theorem Reacts.turn_race {a b q s : E} {repair : E → Prop} {fixed gate : S → E → Prop}
    (run : Reacts H (aftercare H (EitherAct a b) repair (wanted a b (disputed H q s)) fixed) gate)
    (free : ∀ x d, ¬(EitherAct a b d ∨ repair d) → gate x d)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (separate : ∀ e, EitherAct a b e → ¬repair e)
    (clear : ∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H repair l) :
    ∃ x y v z i w u, Turn H gate a b q s x y v z ∧ Race H gate a b s y z i w u ∧
      Unspent H repair w := by
  rcases clear with ⟨l, hbl, hlq, hls, hnoFixL⟩
  rcases o.below l hbl hlq hls with ⟨x, y, v, z, hfwd, hbwd, hzl⟩
  have hnoFixZ : Unspent H repair z := unspent_below hzl hnoFixL
  have hnoFixY : Unspent H repair y := unspent_below (Reach.ofStep hfwd.second.1) hnoFixZ
  have hnoFixV : Unspent H repair v := unspent_below (Reach.ofStep hbwd.second.1) hnoFixZ
  have hnoFixX : Unspent H repair x := unspent_below (Reach.ofStep hfwd.first.1) hnoFixY
  have hox : Offer H (EitherAct a b) x a := ⟨Or.inl rfl, hfwd.start.1⟩
  have hoz : Offer H (EitherAct a b) z a := ⟨Or.inl rfl, hfwd.finish.1⟩
  have hnq : ¬EitherAct a b q := Offer.empty ex hoz q hbwd.second.2.2
  have hns : ¬EitherAct a b s := Offer.empty ex hoz s hfwd.second.2.2
  have hnrq : ¬repair q := hnoFixL q hlq
  have hnrs : ¬repair s := hnoFixL s hls
  have hnx : ¬disputed H q s x := fun h => hfwd.first.2.1 h.1
  have hy : disputed H q s y := ⟨hfwd.first.2.2, hfwd.second.2.1⟩
  have hnz : ¬disputed H q s z := fun h => h.2 hfwd.second.2.2
  have hnv : ¬disputed H q s v := fun h => h.2 hbwd.first.2.2
  have hturn : Turn H gate a b q s x y v z :=
    { forward := hfwd
      backward := hbwd
      initial := reach_of_no_act (act := fun d => EitherAct a b d ∨ repair d) free
        (fun d hxd hd => hd.elim (Offer.empty ex hox d hxd) (hnoFixX d hxd))
      path := ⟨free x q (fun h => h.elim hnq hnrq), free y s (fun h => h.elim hns hnrs),
        free x s (fun h => h.elim hns hnrs), free v q (fun h => h.elim hnq hnrq)⟩
      original := ⟨(joint_first run free ex ne hfwd.start.1 hnoFixX).mpr hnx,
        fun h => hnx ((joint_second run free ex ne hfwd.start.2 hnoFixX).mp h)⟩
      changed := ⟨fun h => (joint_first run free ex ne hfwd.middle.1 hnoFixY).mp h hy,
        (joint_second run free ex ne hfwd.middle.2 hnoFixY).mpr hy⟩
      restored := ⟨(joint_first run free ex ne hfwd.finish.1 hnoFixZ).mpr hnz,
        fun h => hnz ((joint_second run free ex ne hfwd.finish.2 hnoFixZ).mp h)⟩
      other := ⟨(joint_first run free ex ne hbwd.middle.1 hnoFixV).mpr hnv,
        fun h => hnv ((joint_second run free ex ne hbwd.middle.2 hnoFixV).mp h)⟩ }
  rcases hturn.race ex ne (fun i => free i s (fun h => h.elim hns hnrs)) with ⟨i, w, u, hrace⟩
  have hnoFixW : Unspent H repair w := by
    intro d hwd
    rcases (hrace.possible.seen d).mp hwd with hzd | rfl
    · exact hnoFixZ d hzd
    · exact separate _ (Or.inr rfl)
  exact ⟨x, y, v, z, i, w, u, hturn, hrace, hnoFixW⟩

/-- Under a single `Joint` controller governing both `{a, b}` and a disjoint `repair` class, any
`OpenPair` witnessed by a repair-unspent state `l` produces both a `Turn` and an irreversible
`Race` whose premature-commitment outcome `w` still has `Unspent H repair w`. -/
theorem Joint.turn_race {I : Feed H} {C : E → E → Prop} {a b q s : E} {repair : E → Prop}
    {fixed gate : S → E → Prop}
    (run : Joint I C (EitherAct a b) repair (wanted a b (disputed H q s)) fixed gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (separate : ∀ e, EitherAct a b e → ¬repair e)
    (clear : ∃ l, Both H a b l ∧ H.seen l q ∧ H.seen l s ∧ Unspent H repair l) :
    ∃ x y v z i w u, Turn H gate a b q s x y v z ∧ Race H gate a b s y z i w u ∧
      Unspent H repair w :=
  run.2.turn_race (fun x d h => run.free x d (fun p => h (Or.inl p)) (fun p => h (Or.inr p)))
    ex ne o separate clear

end Intrinsic.Repair
