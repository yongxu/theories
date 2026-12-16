import LongCommitment
import WithdrawAndRestore

/-!
# ReviewRace: Irreversible Outcomes of Acting Before Review

When an uncommitted choice between mutually exclusive actions `a` and `b` enters a disputed state
`y` (`q` seen, `s` not yet seen), switching immediately to `b` races against the later arrival of
`s`:
- `Race` witnesses two reachable gated outcomes from `y`: taking `b` first and receiving `s` late
  (`y →(b) i →(s) w`), versus receiving `s` first and then taking `a` (`y →(s) z →(a) u`). Because
  `a` and `b` are mutually exclusive, `w` and `u` are physically incompatible (`¬D.Bounded w u`) and
  `a` is permanently excluded in every future of `w`.
- `Follows.race` shows that every `Turn` of a `Follows` controller for `disputed H q s` produces
  such a `Race`.
- `Follows.not_honored` concludes that no `Follows` controller for `disputed H q s` over an
  `OpenPair` can be `Honored`: acting on the temporary dispute commits `b` into a future where `s`
  has arrived and `b` is no longer wanted.
- `dispute_wait` shows, independently of any observation or feedback model, that any gate admitting
  all non-choice events that is both `Sound` and `Honored` for `disputed H q s` must withhold
  permission for both `a` and `b` at the disputed state `y`. Waiting prevents premature irreversible
  commitment, though it does not by itself guarantee that `s` or any future resolution will arrive.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

/-- Witness of a race at a disputed state `y` between committing `b` before review `s` arrives
(`y →(b) i →(s) w`) and receiving `s` first before committing `a` (`y →(s) z →(a) u`). Both
outcomes are reachable under `gate`, physically incompatible, and `w` permanently excludes `a`. -/
structure Race (H : Presentation D E) (gate : S → E → Prop) (a b s : E)
    (y z i w u : S) : Prop where
  review : AddsOne H s y z
  actFirst : AddsOne H b y i
  late : AddsOne H s i w
  possible : AddsOne H b z w
  different : AddsOne H a z u
  pass : gate y b ∧ gate y s ∧ gate i s ∧ gate z a
  blocked : ¬gate z b
  reached : (gated H gate).Reach D.root y
  firstOutcome : (gated H gate).Reach D.root w
  secondOutcome : (gated H gate).Reach D.root u
  incompatible : ¬D.Bounded w u
  irreversible : ∀ t, D.Reach w t → ¬H.seen t a

/-- Physical commuting square: if `b` is available both before and after the review step `y →(s) z`,
then taking `b` at `y` still allows `s` to arrive late and reach the same state `w` as taking `b`
after `s`. -/
private theorem review_square {H : Presentation D E} {b s : E} {y z : S}
    (hreview : AddsOne H s y z) (hby : Available H b y) (hbz : Available H b z) :
    ∃ i w, AddsOne H b y i ∧ AddsOne H s i w ∧ AddsOne H b z w := by
  rcases hby with ⟨i, hbi⟩
  rcases hbz with ⟨w, hbw⟩
  exact ⟨i, w, hbi, replay_step hbi hbw hreview, hbw⟩

variable {H : Presentation D E} {a b q s : E} {I : Feed H} {C : E → E → Prop}
    {gate : S → E → Prop} {x y v z : S}

/-- Independently of any observation or feedback model, every `Turn` of a gate that always admits
`s` creates an irreversible `Race` at the disputed state `y`: committing `b` before `s` reaches an
outcome `w` physically incompatible with waiting for `s` and choosing `a`, and permanently excludes
`a`. -/
theorem Turn.race (turn : Turn H gate a b q s x y v z)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (review : ∀ i, gate i s) :
    ∃ i w u, Race H gate a b s y z i w u := by
  rcases review_square turn.forward.second turn.forward.middle.2 turn.forward.finish.2 with
    ⟨i, w, hbi, hsw, hbw⟩
  rcases turn.forward.finish.1 with ⟨u, hau⟩
  have hgis : gate i s := review i
  have hy_reach : (gated H gate).Reach D.root y :=
    Reach.tail turn.initial ⟨q, turn.forward.first, turn.path.1⟩
  have hirrev : ∀ t, D.Reach w t → ¬H.seen t a := by
    intro t hwt hta
    have htb : H.seen t b := (H.reach_iff w t).mp hwt b hbw.2.2
    exact ne (ex t a b (Or.inl rfl) (Or.inr rfl) hta htb)
  have hincomp : ¬D.Bounded w u := by
    rintro ⟨t, hwt, hut⟩
    exact hirrev t hwt ((H.reach_iff u t).mp hut a hau.2.2)
  exact ⟨i, w, u,
    { review := turn.forward.second
      actFirst := hbi
      late := hsw
      possible := hbw
      different := hau
      pass := ⟨turn.changed.2, turn.path.2.1, hgis, turn.restored.1⟩
      blocked := turn.restored.2
      reached := hy_reach
      firstOutcome := Reach.tail (Reach.tail hy_reach ⟨b, hbi, turn.changed.2⟩) ⟨s, hsw, hgis⟩
      secondOutcome :=
        Reach.tail (Reach.tail hy_reach ⟨s, turn.forward.second, turn.path.2.1⟩)
          ⟨a, hau, turn.restored.1⟩
      incompatible := hincomp
      irreversible := hirrev }⟩

/-- Every `Turn` of a `Follows` controller for `disputed H q s` creates an irreversible `Race` at
the disputed state `y`: committing `b` before `s` reaches an outcome `w` physically incompatible
with waiting for `s` and choosing `a`, and permanently excludes `a`. -/
theorem Follows.race (run : Follows I C a b (disputed H q s) gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (turn : Turn H gate a b q s x y v z) :
    ∃ i w u, Race H gate a b s y z i w u := by
  have hns : ¬EitherAct a b s :=
    Offer.empty ex ⟨Or.inl rfl, turn.forward.finish.1⟩ s turn.forward.second.2.2
  exact turn.race ex ne (fun i => run.free i s hns)

/-- No `Follows` controller for `disputed H q s` over an `OpenPair` can be `Honored`: committing `b`
at the disputed state `y` reaches `w` where `s` has arrived and `b` is no longer wanted. -/
theorem Follows.not_honored (run : Follows I C a b (disputed H q s) gate)
    (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b) (o : OpenPair H a b q s) :
    ¬Honored H (EitherAct a b) (wanted a b (disputed H q s)) gate := by
  intro hhon
  rcases run.turn ex ne o with ⟨_, _, _, _, turn⟩
  rcases run.race ex ne turn with ⟨_, w, _, hr⟩
  have hwb : wanted a b (disputed H q s) w b :=
    hhon w hr.firstOutcome b (Or.inr rfl) hr.possible.2.2
  rcases hwb with ⟨hba, _⟩ | ⟨_, hdw⟩
  · exact ne hba.symm
  · exact hdw.2 hr.late.2.2

/-- Model-independent waiting requirement: any gate admitting all non-choice events that is both
`Sound` and `Honored` for `disputed H q s` must withhold permission for both `a` and `b` at the
disputed state `y` of an `Interval`. Waiting avoids premature irreversible commitment, but does not
imply that `s` or any future judgment is guaranteed to arrive. -/
theorem dispute_wait (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (intv : Interval H a b q s x y z)
    (free : ∀ t d, ¬ EitherAct a b d → gate t d)
    (safe : Sound H (EitherAct a b) (wanted a b (disputed H q s)) gate)
    (keep : Honored H (EitherAct a b) (wanted a b (disputed H q s)) gate) :
    ¬gate y a ∧ ¬gate y b := by
  have hdur : ∀ t d, Offer H (EitherAct a b) t d → gate t d →
      Lasting H (wanted a b (disputed H q s)) t d :=
    (durable_iff ex free).mp ⟨safe, keep⟩
  constructor
  · intro hga
    have hwa : wanted a b (disputed H q s) y a :=
      (hdur y a ⟨Or.inl rfl, intv.middle.1⟩ hga).1
    rcases hwa with ⟨_, hnd⟩ | ⟨hab, _⟩
    · exact hnd ⟨intv.first.2.2, intv.second.2.1⟩
    · exact ne hab
  · intro hgb
    rcases review_square intv.second intv.middle.2 intv.finish.2 with ⟨i, w, hbi, hsw, _⟩
    have hwb : wanted a b (disputed H q s) w b :=
      (hdur y b ⟨Or.inr rfl, intv.middle.2⟩ hgb).2 i hbi w (Reach.ofStep hsw.1)
    rcases hwb with ⟨hba, _⟩ | ⟨_, hdw⟩
    · exact ne hba.symm
    · exact hdw.2 hsw.2.2

end Intrinsic.Repair
