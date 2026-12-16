import WithdrawAndRestore

/-!
# SharedChoice: Withdrawal, Restoration, and Exclusive Choice over a Shared Record Channel

Under the given record-sharing mechanism `shared H` (events sharing an immediate causal
predecessor), the target predicate `disputed H q s` and the admission obligation are external
choices. When `SharedInputs H a b q s` holds—so the non-commitment events directly sharing a
predecessor with `a` or `b` are exactly `q` and `s`—a local-feedback machine with actual signal
assignment `v` over `shared H` can follow `disputed H q s` iff `v` separates `a` from `b` and `q`
from `s` (`values_suffice`, `values_necessary`). Specializing to `I.view` yields
`shared_choice_iff` and `intrinsic_turn_iff`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Geometric channel condition: the non-commitment events directly sharing an immediate causal
predecessor with either candidate action `a` or `b` are exactly `q` and `s`. -/
def SharedInputs (H : Presentation D E) (a b q s : E) : Prop :=
  ∀ d, EitherAct a b d → ∀ c, ¬EitherAct a b c → (shared H c d ↔ c = q ∨ c = s)

/-- Gate driven by a signal assignment `v` and local readout `read` over `shared H`, leaving all
events outside `{a, b}` free. -/
def bySignals {V : Type u} (H : Presentation D E) (a b : E) (v : E → V)
    (read : V → (V → Prop) → Prop) (x : S) (d : E) : Prop :=
  ¬EitherAct a b d ∨ read (v d) (notice (shared H) (record H v x) d)

/-- Local readout selecting `A` when `Q` is not observed without `R`, and `B` when `Q` is
observed without `R`. -/
def chooseBy {V : Type u} (A B Q R own : V) (n : V → Prop) : Prop :=
  (own = A ∧ ¬(n Q ∧ ¬n R)) ∨ (own = B ∧ (n Q ∧ ¬n R))

variable {H : Presentation D E} {a b q s : E} {I : Feed H}

/-- Under `SharedInputs`, the signals visible along `shared H` at an offered candidate action
under any assignment `v` are precisely those of the seen events among `q` and `s`. -/
theorem notice_values_iff {V : Type u} (v : E → V) (ex : Exclusive H (EitherAct a b))
    (board : SharedInputs H a b q s) {x : S} {d : E} (ox : Offer H (EitherAct a b) x d)
    (t : V) :
    notice (shared H) (record H v x) d t ↔
      (H.seen x q ∧ v q = t) ∨ (H.seen x s ∧ v s = t) := by
  constructor
  · rintro ⟨c, hcd, hxc, hct⟩
    have hnc : ¬EitherAct a b c := Offer.empty ex ox c hxc
    rcases (board d ox.1 c hnc).mp hcd with rfl | rfl
    · exact Or.inl ⟨hxc, hct⟩
    · exact Or.inr ⟨hxc, hct⟩
  · rintro (⟨hxq, hqt⟩ | ⟨hxs, hst⟩)
    · have hnq : ¬EitherAct a b q := Offer.empty ex ox q hxq
      exact ⟨q, (board d ox.1 q hnq).mpr (Or.inl rfl), hxq, hqt⟩
    · have hns : ¬EitherAct a b s := Offer.empty ex ox s hxs
      exact ⟨s, (board d ox.1 s hns).mpr (Or.inr rfl), hxs, hst⟩

theorem notice_shared_iff (I : Feed H) (ex : Exclusive H (EitherAct a b))
    (board : SharedInputs H a b q s) {x : S} {d : E} (ox : Offer H (EitherAct a b) x d)
    (t : Report.{u}) :
    notice (shared H) (record H I.view x) d t ↔
      (H.seen x q ∧ I.view q = t) ∨ (H.seen x s ∧ I.view s = t) :=
  notice_values_iff I.view ex board ox t

/-- Any signal machine `v` over `I` that separates `a` from `b` and `q` from `s` follows
`disputed H q s` over `shared H` via `chooseBy`. -/
theorem values_suffice {V : Type u} {up : (V → Prop) → V} {v : E → V} (hv : Signals I up v)
    (ex : Exclusive H (EitherAct a b)) (board : SharedInputs H a b q s)
    (hab : v a ≠ v b) (hqs : v q ≠ v s) :
    Follows I (shared H) a b (disputed H q s) (bySignals H a b v (chooseBy (v a) (v b) (v q) (v s))) := by
  have hiff : ∀ x d, Offer H (EitherAct a b) x d →
      (bySignals H a b v (chooseBy (v a) (v b) (v q) (v s)) x d ↔
        wanted a b (disputed H q s) x d) := by
    intro x d ox
    have hq : notice (shared H) (record H v x) d (v q) ↔ H.seen x q := by
      rw [notice_values_iff v ex board ox (v q)]
      simp [Ne.symm hqs]
    have hs : notice (shared H) (record H v x) d (v s) ↔ H.seen x s := by
      rw [notice_values_iff v ex board ox (v s)]
      simp [hqs]
    have ha : v d = v a ↔ d = a := by
      rcases ox.1 with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun h => False.elim (hab h.symm), fun h => False.elim (hab (congrArg v h.symm))⟩
    have hb : v d = v b ↔ d = b := by
      rcases ox.1 with rfl | rfl
      · exact ⟨fun h => False.elim (hab h), fun h => False.elim (hab (congrArg v h))⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
    have hdisp : (notice (shared H) (record H v x) d (v q) ∧
        ¬notice (shared H) (record H v x) d (v s)) ↔ disputed H q s x := by
      rw [hq, hs]
      rfl
    unfold bySignals chooseBy wanted
    rw [ha, hb, hdisp]
    exact ⟨fun h => h.resolve_left (fun hn => hn ox.1), fun h => Or.inr h⟩
  refine ⟨⟨V, up, chooseBy (v a) (v b) (v q) (v s), v, hv, fun _ _ => Iff.rfl⟩,
    (choice_iff ex (fun _ _ h => Or.inl h)).mpr ⟨?_, ?_⟩⟩
  · intro x d ox hg
    exact (hiff x d ox).mp hg
  · rintro x ⟨d, ox, hw⟩
    exact ⟨d, ox, (hiff x d ox).mpr hw⟩

/-- Any gate of the form `bySignals H a b v read` that follows `disputed H q s` across an
`OpenPair` forces `v` to separate `a` from `b` and `q` from `s`. -/
theorem values_necessary {V : Type u} {v : E → V} {read : V → (V → Prop) → Prop}
    (run : Follows I (shared H) a b (disputed H q s) (bySignals H a b v read))
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s)
    (board : SharedInputs H a b q s) :
    v a ≠ v b ∧ v q ≠ v s := by
  rcases run.turn ex ne o with ⟨x, y, _, z, turn⟩
  constructor
  · intro hab
    have oxa : Offer H (EitherAct a b) x a := ⟨Or.inl rfl, turn.forward.start.1⟩
    have oxb : Offer H (EitherAct a b) x b := ⟨Or.inr rfl, turn.forward.start.2⟩
    have hnot : notice (shared H) (record H v x) a =
        notice (shared H) (record H v x) b := by
      funext t
      apply propext
      exact (notice_values_iff v ex board oxa t).trans
        (notice_values_iff v ex board oxb t).symm
    have ha : read (v a) (notice (shared H) (record H v x) a) :=
      Or.resolve_left turn.original.1 (fun h => h (Or.inl rfl))
    rw [hab, hnot] at ha
    exact turn.original.2 (Or.inr ha)
  · intro hqs
    have oya : Offer H (EitherAct a b) y a := ⟨Or.inl rfl, turn.forward.middle.1⟩
    have oza : Offer H (EitherAct a b) z a := ⟨Or.inl rfl, turn.forward.finish.1⟩
    have hnot : notice (shared H) (record H v y) a =
        notice (shared H) (record H v z) a := by
      funext t
      apply propext
      rw [notice_values_iff v ex board oya t, notice_values_iff v ex board oza t]
      constructor
      · rintro (⟨_, hqt⟩ | ⟨hys, _⟩)
        · exact Or.inl ⟨turn.backward.second.2.2, hqt⟩
        · exact False.elim (turn.forward.second.2.1 hys)
      · rintro (⟨_, hqt⟩ | ⟨_, hst⟩)
        · exact Or.inl ⟨turn.forward.first.2.2, hqt⟩
        · exact Or.inl ⟨turn.forward.first.2.2, hqs.trans hst⟩
    have hza : read (v a) (notice (shared H) (record H v z) a) :=
      Or.resolve_left turn.restored.1 (fun h => h (Or.inl rfl))
    rw [← hnot] at hza
    exact turn.changed.1 (Or.inr hza)

/-- Given the record-sharing mechanism `shared H` and external target `disputed H q s`, an
anonymous local-feedback controller exists iff `I` distinguishes `a` from `b` and `q` from `s`. -/
theorem shared_choice_iff (I : Feed H) (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (o : OpenPair H a b q s) (board : SharedInputs H a b q s) :
    (∃ gate, Follows I (shared H) a b (disputed H q s) gate) ↔
      I.view a ≠ I.view b ∧ I.view q ≠ I.view s := by
  constructor
  · rintro ⟨gate, run⟩
    rcases run.1 with ⟨_, _, read, v, hv, hgate⟩
    have heq : gate = bySignals H a b v read := by
      funext x d
      exact propext (hgate x d)
    subst heq
    rcases values_necessary run ex ne o board with ⟨hab, hqs⟩
    exact ⟨fun h => hab (hv.same h), fun h => hqs (hv.same h)⟩
  · rintro ⟨hab, hqs⟩
    exact ⟨_, values_suffice I.view_signals ex board hab hqs⟩

/-- Specialization to the intrinsic feed `immediate H`: a controller over `shared H` that
realizes an actual admit-revoke-restore `Turn` exists iff `immediate H` distinguishes `a` from `b`
and `q` from `s`. -/
theorem intrinsic_turn_iff (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (o : OpenPair H a b q s) (board : SharedInputs H a b q s) :
    (∃ gate, Follows (immediate H) (shared H) a b (disputed H q s) gate ∧
        ∃ x y v z, Turn H gate a b q s x y v z) ↔
      (immediate H).view a ≠ (immediate H).view b ∧ (immediate H).view q ≠ (immediate H).view s := by
  constructor
  · rintro ⟨gate, run, _⟩
    exact (shared_choice_iff (immediate H) ex ne o board).mp ⟨gate, run⟩
  · intro h
    rcases (shared_choice_iff (immediate H) ex ne o board).mpr h with ⟨gate, run⟩
    exact ⟨gate, run, run.turn ex ne o⟩

end Intrinsic.Repair
