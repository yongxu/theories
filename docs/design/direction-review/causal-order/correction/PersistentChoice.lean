import SharedChoice
import LongCommitment

/-!
# PersistentChoice: Exact Admissible Choices Under Lasting Commitment

When a choice between two mutually exclusive actions `a` and `b` must remain honored
(`Honored`) in every future continuation, any sound local-feedback rule over `shared H`
is bounded by `secure I (shared H) (EitherAct a b) (wanted a b (disputed H q s))`.
Over an `OpenPair H a b q s` with `SharedInputs H a b q s`, `persistent_choice_iff`
characterizes exactly which offered actions `secure` can admit: it admits `(x, d)`
if and only if `I` distinguishes `a` from `b` and `q` from `s`, `d = a`, and `s` has
already occurred at `x`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}
    {a b q s d : E} {x : S} {I : Feed H}

/-- Before `q` and `s` arrive along an `OpenPair` interval, committing to `a` is not lasting:
`q` can still arrive afterward without `s`, turning `disputed H q s` true. -/
private theorem not_lasting_start {x₀ y₀ z₀ : S} (ne : a ≠ b)
    (hfwd : Interval H a b q s x₀ y₀ z₀) :
    ¬Lasting H (wanted a b (disputed H q s)) x₀ a := by
  intro hlast
  rcases hfwd.start.1 with ⟨i, hi⟩
  have hXi : AddsOne H a x₀ i := hi
  rcases hfwd.middle.1 with ⟨w, hw⟩
  have hYw : AddsOne H a y₀ w := hw
  have hiw : AddsOne H q i w := replay_step hXi hYw hfwd.first
  have hnws : ¬H.seen w s := by
    intro hws
    rcases (hYw.seen s).mp hws with hys | hsa
    · exact hfwd.second.2.1 hys
    · rcases hfwd.finish.1 with ⟨_, _, hnza, _⟩
      rw [← hsa] at hnza
      exact hnza hfwd.second.2.2
  rcases hlast.2 i hXi w (Reach.ofStep hiw.1) with ⟨_, hnd⟩ | ⟨hab, _⟩
  · exact hnd ⟨hiw.2.2, hnws⟩
  · exact ne hab

/-- After `q` arrives without `s`, committing to `b` is not lasting:
`s` can still arrive afterward, falsifying `disputed H q s`. -/
private theorem not_lasting_middle {x₀ y₀ z₀ : S} (ne : a ≠ b)
    (hfwd : Interval H a b q s x₀ y₀ z₀) :
    ¬Lasting H (wanted a b (disputed H q s)) y₀ b := by
  intro hlast
  rcases hfwd.middle.2 with ⟨j, hj⟩
  have hYj : AddsOne H b y₀ j := hj
  rcases hfwd.finish.2 with ⟨k, hk⟩
  have hZk : AddsOne H b z₀ k := hk
  have hjk : AddsOne H s j k := replay_step hYj hZk hfwd.second
  rcases hlast.2 j hYj k (Reach.ofStep hjk.1) with ⟨hba, _⟩ | ⟨_, hdk⟩
  · exact ne hba.symm
  · exact hdk.2 hjk.2.2

/-- Every state `x` has a witness state `u` from the `OpenPair` diamond where both `a` and `b`
are available, `q` and `s` have the same presence as at `x`, and any lasting choice at `u`
must be `a` with `s` already seen. -/
private theorem openPair_witness (ne : a ≠ b) (o : OpenPair H a b q s) (x : S) :
    ∃ u, Both H a b u ∧ (H.seen u q ↔ H.seen x q) ∧ (H.seen u s ↔ H.seen x s) ∧
      ∀ c, Lasting H (wanted a b (disputed H q s)) u c → c = a ∧ H.seen u s := by
  rcases o.intervals with ⟨x₀, y₀, v₀, z₀, hfwd, hbwd⟩
  by_cases hxq : H.seen x q <;> by_cases hxs : H.seen x s
  · refine ⟨z₀, hfwd.finish, ⟨fun _ => hxq, fun _ => hbwd.second.2.2⟩,
      ⟨fun _ => hxs, fun _ => hfwd.second.2.2⟩, fun c hc => ?_⟩
    rcases hc.1 with ⟨hca, _⟩ | ⟨_, hd⟩
    · exact ⟨hca, hfwd.second.2.2⟩
    · exact False.elim (hd.2 hfwd.second.2.2)
  · refine ⟨y₀, hfwd.middle, ⟨fun _ => hxq, fun _ => hfwd.first.2.2⟩,
      ⟨fun h => False.elim (hfwd.second.2.1 h), fun h => False.elim (hxs h)⟩, fun c hc => ?_⟩
    rcases hc.1 with ⟨_, hnd⟩ | ⟨hcb, _⟩
    · exact False.elim (hnd ⟨hfwd.first.2.2, hfwd.second.2.1⟩)
    · rw [hcb] at hc
      exact False.elim (not_lasting_middle ne hfwd hc)
  · refine ⟨v₀, hbwd.middle,
      ⟨fun h => False.elim (hbwd.second.2.1 h), fun h => False.elim (hxq h)⟩,
      ⟨fun _ => hxs, fun _ => hbwd.first.2.2⟩, fun c hc => ?_⟩
    rcases hc.1 with ⟨hca, _⟩ | ⟨_, hd⟩
    · exact ⟨hca, hbwd.first.2.2⟩
    · exact False.elim (hd.2 hbwd.first.2.2)
  · refine ⟨x₀, hfwd.start,
      ⟨fun h => False.elim (hfwd.first.2.1 h), fun h => False.elim (hxq h)⟩,
      ⟨fun h => False.elim (hbwd.first.2.1 h), fun h => False.elim (hxs h)⟩, fun c hc => ?_⟩
    rcases hc.1 with ⟨hca, _⟩ | ⟨_, hd⟩
    · rw [hca] at hc
      exact False.elim (not_lasting_start ne hfwd hc)
    · exact False.elim (hfwd.first.2.1 hd.1)

private theorem offer_of_both {u : S} {c : E} (hu : Both H a b u) (hc : EitherAct a b c) :
    Offer H (EitherAct a b) u c := by
  rcases hc with rfl | rfl
  · exact ⟨Or.inl rfl, hu.1⟩
  · exact ⟨Or.inr rfl, hu.2⟩

/-- Any two offers with the same presence of `q` and `s` receive the same `shared H` notice,
even if the candidate actions differ. -/
private theorem notice_eq_of_qs_iff (I : Feed H) (ex : Exclusive H (EitherAct a b))
    (board : SharedInputs H a b q s) {x y : S} {d f : E}
    (ox : Offer H (EitherAct a b) x d) (oy : Offer H (EitherAct a b) y f)
    (hq : H.seen x q ↔ H.seen y q) (hs : H.seen x s ↔ H.seen y s) :
    notice (shared H) (record H I.view x) d = notice (shared H) (record H I.view y) f := by
  funext t
  apply propext
  rw [notice_shared_iff I ex board ox t, notice_shared_iff I ex board oy t, hq, hs]

/-- If `I.view q = I.view s`, any offer at a state seeing `q` has the same `shared H` notice
as any offer at a state seeing `s`. -/
private theorem notice_eq_of_merged_qs (I : Feed H) (ex : Exclusive H (EitherAct a b))
    (board : SharedInputs H a b q s) {y x : S} {f d : E}
    (oy : Offer H (EitherAct a b) y f) (ox : Offer H (EitherAct a b) x d)
    (hyq : H.seen y q) (hxs : H.seen x s) (hqs : I.view q = I.view s) :
    notice (shared H) (record H I.view y) f = notice (shared H) (record H I.view x) d := by
  funext t
  apply propext
  rw [notice_shared_iff I ex board oy t, notice_shared_iff I ex board ox t]
  constructor
  · rintro (⟨_, hqt⟩ | ⟨_, hst⟩)
    · exact Or.inr ⟨hxs, hqs.symm.trans hqt⟩
    · exact Or.inr ⟨hxs, hst⟩
  · rintro (⟨_, hqt⟩ | ⟨_, hst⟩)
    · exact Or.inl ⟨hyq, hqt⟩
    · exact Or.inl ⟨hyq, hqs.trans hst⟩

/-- Once `s` has occurred at `y`, choosing `a` is lasting across all physical continuations. -/
private theorem lasting_of_seen_s {y : S} (hys : H.seen y s) :
    Lasting H (wanted a b (disputed H q s)) y a := by
  refine ⟨Or.inl ⟨rfl, fun hd => hd.2 hys⟩, fun w hadd z hwz => ?_⟩
  have hzs : H.seen z s :=
    (H.reach_iff y z).mp ((Reach.ofStep hadd.1).trans hwz) s hys
  exact Or.inl ⟨rfl, fun hd => hd.2 hzs⟩

/-- Exact characterization of what `secure` can admit at an offered choice `(x, d)` under
`shared H`, `OpenPair H a b q s`, and `SharedInputs H a b q s`. -/
theorem persistent_choice_iff (I : Feed H) (ex : Exclusive H (EitherAct a b)) (ne : a ≠ b)
    (o : OpenPair H a b q s) (board : SharedInputs H a b q s)
    (offer : Offer H (EitherAct a b) x d) :
    secure I (shared H) (EitherAct a b) (wanted a b (disputed H q s)) x d ↔
      (I.view a ≠ I.view b ∧ I.view q ≠ I.view s) ∧ d = a ∧ H.seen x s := by
  constructor
  · intro hsec
    have hall : ∀ y f, Offer H (EitherAct a b) y f →
        observation I (shared H) y f = observation I (shared H) x d →
        Lasting H (wanted a b (disputed H q s)) y f :=
      hsec.resolve_left fun hna => hna offer.1
    rcases openPair_witness ne o x with ⟨u, hub, huq, hus, hlast_u⟩
    have oud : Offer H (EitherAct a b) u d := offer_of_both hub offer.1
    have hobs_ud : observation I (shared H) u d = observation I (shared H) x d :=
      congrArg (Prod.mk (I.view d)) (notice_eq_of_qs_iff I ex board oud offer huq hus)
    rcases hlast_u d (hall u d oud hobs_ud) with ⟨hda, hus'⟩
    have hxs : H.seen x s := hus.mp hus'
    have hab : I.view a ≠ I.view b := by
      intro hview
      have oub : Offer H (EitherAct a b) u b := ⟨Or.inr rfl, hub.2⟩
      have hnot := notice_eq_of_qs_iff I ex board oub offer huq hus
      have hobs_ub : observation I (shared H) u b = observation I (shared H) x d := by
        unfold observation
        rw [hnot, hda, hview]
      exact ne (hlast_u b (hall u b oub hobs_ub)).1.symm
    have hqs : I.view q ≠ I.view s := by
      intro hview
      rcases o.intervals with ⟨_, y₀, _, _, hfwd, _⟩
      have oya : Offer H (EitherAct a b) y₀ a := ⟨Or.inl rfl, hfwd.middle.1⟩
      have hnot := notice_eq_of_merged_qs I ex board oya offer hfwd.first.2.2 hxs hview
      have hobs_ya : observation I (shared H) y₀ a = observation I (shared H) x d := by
        unfold observation
        rw [hnot, hda]
      rcases (hall y₀ a oya hobs_ya).1 with ⟨_, hnd⟩ | ⟨heq, _⟩
      · exact hnd ⟨hfwd.first.2.2, hfwd.second.2.1⟩
      · exact ne heq
    exact ⟨⟨hab, hqs⟩, hda, hxs⟩
  · rintro ⟨⟨hab, hqs⟩, hda, hxs⟩
    refine Or.inr fun y f oy hobs => ?_
    have hview : I.view f = I.view d := congrArg Prod.fst hobs
    rw [hda] at hview
    have hfa : f = a := by
      rcases oy.1 with rfl | rfl
      · rfl
      · exact False.elim (hab hview.symm)
    have hys : H.seen y s := by
      have hnot : notice (shared H) (record H I.view y) f =
          notice (shared H) (record H I.view x) d := congrArg Prod.snd hobs
      have hmem : notice (shared H) (record H I.view y) f (I.view s) := by
        rw [hnot]
        exact (notice_shared_iff I ex board offer (I.view s)).mpr (Or.inr ⟨hxs, rfl⟩)
      rcases (notice_shared_iff I ex board oy (I.view s)).mp hmem with ⟨_, hqeq⟩ | ⟨h, _⟩
      · exact False.elim (hqs hqeq)
      · exact h
    rw [hfa]
    exact lasting_of_seen_s hys

end Intrinsic.Repair
