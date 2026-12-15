import Aftercare
import ReviewRace

/-!
# CommittedTurn: Premature Commitment and Review Race Under a Joint Controller

Without assuming the stronger `Follows` condition that every non-choice event is free, a single
`Joint` controller governing both mutually exclusive initial choices `{a, b}` and a separate
post-hoc `repair` class still realizes a full `Turn` and irreversible `Race` over any `OpenPair`
witnessed by a repair-unspent state `l` where `a, b` are jointly available and both `q, s` have
occurred:
- `Joint.turn_race` uses `OpenPair.below` to build the diamond `x →(q) y →(s) z` and
  `x →(s) v →(q) z` below `l`, propagates `Unspent H repair` downward via `H.reach_iff`,
  establishes `Turn` via `Joint.free`, `Joint.clean`, and `Joint.at_offer`, and lifts it via
  `Turn.race` to an irreversible `Race` whose premature-commitment outcome `w` remains
  `Unspent H repair`.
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

private theorem joint_first {I : Feed H} {C : E → E → Prop} {a b : E} {alarm : S → Prop}
    {repair : E → Prop} {fixed gate : S → E → Prop} {x : S}
    (run : Joint I C (EitherAct a b) repair (wanted a b alarm) fixed gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (h : Available H a x) (noFix : Unspent H repair x) :
    gate x a ↔ ¬alarm x := by
  have hiff : gate x a ↔ wanted a b alarm x a :=
    run.at_offer ex (fun _ _ _ => wanted_unique) ⟨Or.inl rfl, h⟩ noFix
  rw [hiff]
  constructor
  · rintro (⟨_, hna⟩ | ⟨hab, _⟩)
    · exact hna
    · exact False.elim (ne hab)
  · intro hna
    exact Or.inl ⟨rfl, hna⟩

private theorem joint_second {I : Feed H} {C : E → E → Prop} {a b : E} {alarm : S → Prop}
    {repair : E → Prop} {fixed gate : S → E → Prop} {x : S}
    (run : Joint I C (EitherAct a b) repair (wanted a b alarm) fixed gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (h : Available H b x) (noFix : Unspent H repair x) :
    gate x b ↔ alarm x := by
  have hiff : gate x b ↔ wanted a b alarm x b :=
    run.at_offer ex (fun _ _ _ => wanted_unique) ⟨Or.inr rfl, h⟩ noFix
  rw [hiff]
  constructor
  · rintro (⟨hba, _⟩ | ⟨_, ha⟩)
    · exact False.elim (ne hba.symm)
    · exact ha
  · intro ha
    exact Or.inr ⟨rfl, ha⟩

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
      initial := run.clean (Offer.empty ex hox) hnoFixX
      path := ⟨run.free x q hnq hnrq, run.free y s hns hnrs,
        run.free x s hns hnrs, run.free v q hnq hnrq⟩
      original := ⟨(joint_first run ex ne hfwd.start.1 hnoFixX).mpr hnx,
        fun h => hnx ((joint_second run ex ne hfwd.start.2 hnoFixX).mp h)⟩
      changed := ⟨fun h => (joint_first run ex ne hfwd.middle.1 hnoFixY).mp h hy,
        (joint_second run ex ne hfwd.middle.2 hnoFixY).mpr hy⟩
      restored := ⟨(joint_first run ex ne hfwd.finish.1 hnoFixZ).mpr hnz,
        fun h => hnz ((joint_second run ex ne hfwd.finish.2 hnoFixZ).mp h)⟩
      other := ⟨(joint_first run ex ne hbwd.middle.1 hnoFixV).mpr hnv,
        fun h => hnv ((joint_second run ex ne hbwd.middle.2 hnoFixV).mp h)⟩ }
  rcases hturn.race ex ne (fun i => run.free i s hns hnrs) with ⟨i, w, u, hrace⟩
  have hnoFixW : Unspent H repair w := by
    intro d hwd
    rcases (hrace.possible.seen d).mp hwd with hzd | rfl
    · exact hnoFixZ d hzd
    · exact separate _ (Or.inr rfl)
  exact ⟨x, y, v, z, i, w, u, hturn, hrace, hnoFixW⟩

end Intrinsic.Repair
