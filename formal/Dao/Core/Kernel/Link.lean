import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Fixpoint

set_option autoImplicit false
set_option genInjectivity false

/-!
# What holds here either arose here or was carried here

A fact holds at some places and not at others. Say what each place reads from, and suppose the fact
never holds at a place without either arising there or holding at something that place reads from. What
follows from this alone, for any fact, any places and any reading?

A place here may be a part at a moment, a word in a vocabulary, a line in a proof. The fact may be
that a part is present, or that two histories differ. Nothing below knows which.

**Main theorem.** `tracedIff`: the fact is accounted for in this way everywhere exactly when, wherever it
holds, it can be traced as far as one likes: however far one looks back, it arose fewer links back than
that, or came all that way.

**Main theorem.** `endsIffNoRound`: if only finitely many places are reached by looking back, looking
back comes to an end exactly when nothing on the way is read, by however many links, from itself.
Where it comes to an end, everything that holds arose somewhere (`originOfEnds`), and whatever each
place inherits from all it reads from is inherited everywhere (`carried`).

**Main theorem.** `lateOrRound`: if the places reached fall into finitely many kinds, then whatever
holds arose fewer links back than there are kinds, or a way back from it passes one kind twice within
as many links as there are kinds.

There may be no origin at all. The fact can hold at two places, each accounted for only by the other, and
arise at neither (`circle`). What has no origin is held up by something that has none, perhaps itself
(`heldUp`).

Both halves are the kernel's own. Where looking back ends is the smallest region that contains whatever
reads only from it (`endsIffLeast`). Among the places where the fact holds, those with no origin are the
ones in the largest region where nothing arises, closed under looking back to places where it holds
(`noOriginIff`): the one operator, `BestSound`, turned to look back instead of ahead.

**Assumes.** That the fact is accounted for (`Accounted`), where a theorem says so, and what each
theorem adds: that looking back ends, or that the places or kinds reached are finitely many. What is
read from what, and what counts as arising, are given, and they can be given badly: with everything
read from everything, or with everything arising where it is, the theorems hold and say nothing.

**Does not show.** Where links come from, or that a link is used: a place may read from another and
take nothing from it. That all a place needs arose: an origin is found by following one support at a
time, and where a fact needs several things together, `carried` is the one to use. The mathematics is
well-founded induction, its dual, and the pigeonhole principle, and no novelty is claimed. The library
already has the duality in `noOriginIff` for processes (`Fixpoint.gfpStepViability`) and for formulas
(`ModalFixpoint.notMuReachIffNuAvoid`).
-/

namespace Dao.Core.Kernel.Link

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint

universe u v

variable {E : Type u}

/-! ## 1. Looking back -/

/-- Wherever it holds, it arises there or holds at something read from. -/
def Accounted (Reads : E → E → Prop) (Holds Arises : E → Prop) : Prop :=
  PostFixed (fun K e => Arises e ∨ Diamond Reads K e) Holds

/-- A way of `n` links back from `e` to `s`, along which it holds everywhere. `Unfolding.Trace` is the
kernel's word for a course of steps ahead; this one looks back, counts, and keeps the fact in hand. -/
inductive Way (Reads : E → E → Prop) (Holds : E → Prop) : Nat → E → E → Prop
  | here {e : E} : Holds e → Way Reads Holds 0 e e
  | back {n : Nat} {e d s : E} : Holds e → Reads e d → Way Reads Holds n d s →
      Way Reads Holds (n + 1) e s

variable {Reads : E → E → Prop} {Holds Arises : E → Prop}

theorem Way.first : ∀ {n e s}, Way Reads Holds n e s → Holds e
  | _, _, _, .here h => h
  | _, _, _, .back h _ _ => h

theorem Way.last : ∀ {n e s}, Way Reads Holds n e s → Holds s
  | _, _, _, .here h => h
  | _, _, _, .back _ _ w => w.last

theorem Way.none {n : Nat} {e s : E} (w : Way Reads Holds n e s) (z : n = 0) : s = e := by
  cases w with
  | here _ => rfl
  | back _ _ _ => exact Nat.noConfusion z

theorem Way.step {n m : Nat} {e s : E} (w : Way Reads Holds n e s) (z : n = m + 1) :
    ∃ d, Reads e d ∧ Way Reads Holds m d s := by
  cases w with
  | here _ => exact Nat.noConfusion z
  | back _ r w => exact ⟨_, r, Nat.succ.inj z ▸ w⟩

theorem Way.join {m : Nat} {d s : E} (b : Way Reads Holds m d s) :
    ∀ {n e}, Way Reads Holds n e d → Way Reads Holds (n + m) e s
  | _, _, .here _ => by rw [Nat.zero_add]; exact b
  | _, _, .back h r w => by rw [Nat.succ_add]; exact .back h r (b.join w)

/-- **Traced back.** It is accounted for wherever it holds exactly when, from every such place and however
far one looks back, it arose within that many links or came all that way. -/
theorem tracedIff : Accounted Reads Holds Arises ↔ ∀ n e, Holds e →
    (∃ k s, k < n ∧ Way Reads Holds k e s ∧ Arises s) ∨ ∃ s, Way Reads Holds n e s := by
  constructor
  · intro next n
    induction n with
    | zero => exact fun e h => .inr ⟨e, .here h⟩
    | succ n ih =>
      intro e h
      match next e h with
      | .inl a => exact .inl ⟨0, e, Nat.succ_pos n, .here h, a⟩
      | .inr ⟨d, r, hd⟩ => match ih d hd with
        | .inl ⟨k, s, lt, w, a⟩ => exact .inl ⟨k + 1, s, Nat.succ_lt_succ lt, .back h r w, a⟩
        | .inr ⟨s, w⟩ => exact .inr ⟨s, .back h r w⟩
  · intro all e h
    match all 1 e h with
    | .inl ⟨k, s, lt, w, a⟩ => exact .inl (w.none (Nat.le_zero.mp (Nat.le_of_lt_succ lt)) ▸ a)
    | .inr ⟨s, w⟩ => have ⟨d, r, w⟩ := w.step rfl; exact .inr ⟨d, r, w.first⟩

/-- Some way back leads to a place where it arose. -/
def Origin (Reads : E → E → Prop) (Holds Arises : E → Prop) (e : E) : Prop :=
  ∃ k s, Way Reads Holds k e s ∧ Arises s

/-- **What has no origin.** It has none exactly when it lies in the largest region where nothing arises,
closed under looking back to places where it holds. -/
theorem noOriginIff {e : E} (h : Holds e) : ¬ Origin Reads Holds Arises e ↔
    BestSound (fun e d => Reads e d ∧ Holds d) (fun e => ¬ Arises e) e := by
  constructor
  · intro no
    exact ⟨fun e => Holds e ∧ ¬ Origin Reads Holds Arises e, fun e ⟨h, no⟩ =>
      ⟨fun a => no ⟨0, e, .here h, a⟩, fun d ⟨r, hd⟩ =>
        ⟨hd, fun ⟨k, s, w, a⟩ => no ⟨k + 1, s, .back h r w, a⟩⟩⟩, h, no⟩
  · intro ⟨J, keep, start⟩ ⟨k, s, w, a⟩
    clear h
    induction w with
    | here _ => exact (keep _ start).1 a
    | back _ r w ih => exact ih ((keep _ start).2 _ ⟨r, w.first⟩) a

/-- **What has no origin is held up by what has none.** If the fact is accounted for, a place where it
holds without an origin reads from a place, perhaps itself, where it holds without an origin. -/
theorem heldUp (next : Accounted Reads Holds Arises) :
    PostFixed (Diamond Reads) (fun e => Holds e ∧ ¬ Origin Reads Holds Arises e) :=
  fun e ⟨h, no⟩ => match next e h with
    | .inl a => absurd ⟨0, e, .here h, a⟩ no
    | .inr ⟨d, r, hd⟩ => ⟨d, r, hd, fun ⟨k, s, w, a⟩ => no ⟨k + 1, s, .back h r w, a⟩⟩

/-- It can hold at two places, each accounted for only by the other, and have arisen at neither. -/
theorem circle : Accounted (fun e d : Bool => d = !e) (fun _ => True) (fun _ => False) ∧
    ∀ e, ¬ Origin (fun e d : Bool => d = !e) (fun _ => True) (fun _ => False) e :=
  ⟨fun _ _ => .inr ⟨_, rfl, trivial⟩, fun _ ⟨_, _, _, a⟩ => a⟩

/-- Forget the length and the fact, and a way back is what the kernel calls the closure of a relation. -/
theorem closureIffWay {e s : E} :
    relClosure Reads e s ↔ ∃ n, Way Reads (fun _ => True) n e s := by
  constructor
  · exact fun c => c (fun d => ∃ n, Way Reads (fun _ => True) n e d)
      (fun d ⟨n, w⟩ d' r => ⟨n + 1, Way.join (.back trivial r (.here trivial)) w⟩)
      ⟨0, .here trivial⟩
  · intro ⟨n, w⟩
    induction w with
    | here _ => exact relClosureRefl _ _
    | back _ r _ ih => exact relClosureTrans (relClosureStep r) ih

/-! ## 2. Where looking back comes to an end -/

/-- Looking back from `e` comes to an end, whichever way one goes. -/
abbrev Ends (Reads : E → E → Prop) (e : E) : Prop := Acc (fun d e => Reads e d) e

/-- **Carried everywhere.** Where looking back comes to an end, whatever each place inherits once all
it reads from have it, holds. Only the places reached by looking back need to inherit; one that reads
from nothing must have it of itself. -/
theorem carried {K : E → Prop} {e : E} (ends : Ends Reads e) :
    (∀ d, relClosure Reads e d → Box Reads K d → K d) → K e := by
  induction ends with
  | intro e _ ih =>
    exact fun law => law e (relClosureRefl _ e) fun d r =>
      ih d r fun c way => law c (relClosureTrans (relClosureStep r) way)

/-- Where looking back comes to an end, it does so from everything reached on the way. -/
theorem Ends.back {e d : E} (ends : Ends Reads e) (way : relClosure Reads e d) : Ends Reads d :=
  way _ (fun _ a _ r => a.inv r) ends

/-- **Where it comes to an end, everything that holds arose somewhere.** -/
theorem originOfEnds (next : Accounted Reads Holds Arises) {e : E} (ends : Ends Reads e) :
    Holds e → Origin Reads Holds Arises e :=
  carried (K := fun e => Holds e → Origin Reads Holds Arises e) ends fun d _ before h =>
    match next d h with
    | .inl a => ⟨0, d, .here h, a⟩
    | .inr ⟨c, r, hc⟩ => have ⟨k, s, w, a⟩ := before c r hc; ⟨k + 1, s, .back h r w, a⟩

/-- That looking back comes to an end is the smallest solution of "so it is for all it reads from". -/
theorem endsIffLeast {e : E} : Ends Reads e ↔ Lfp (Box Reads) e :=
  ⟨fun ends _ least => carried ends fun d _ => least d, fun l => l _ fun _ h => .intro _ h⟩

/-- **Each link uses something up.** If every link leads to less of some amount, looking back comes to an
end. -/
theorem endsOfFalls (left : E → Nat) (less : ∀ {e d}, Reads e d → left d < left e) (e : E) :
    Ends Reads e := by
  suffices h : ∀ n e, left e < n → Ends Reads e from h _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ lt => absurd lt (Nat.not_lt_zero _)
  | succ n ih =>
    exact fun e lt => .intro _ fun d r => ih d (Nat.lt_of_lt_of_le (less r) (Nat.le_of_lt_succ lt))

/-- If no way back from `e` is longer than `n` links, looking back from `e` comes to an end. -/
theorem endsOfShort : ∀ (n : Nat) (e : E),
    (∀ k s, Way Reads (fun _ => True) k e s → k ≤ n) → Ends Reads e
  | 0, _, short => .intro _ fun d r =>
      absurd (short 1 d (.back trivial r (.here trivial))) (Nat.not_succ_le_zero 0)
  | n + 1, _, short => .intro _ fun d r => endsOfShort n d fun k s w =>
      Nat.le_of_succ_le_succ (short (k + 1) s (.back trivial r w))

/-! ## 3. Among finitely many kinds -/

theorem Way.trail : ∀ {n e s}, Way Reads Holds n e s → ∃ f : Nat → E, ∀ p q, p + q ≤ n →
    Way Reads Holds p e (f p) ∧ Way Reads Holds q (f p) (f (p + q))
  | _, e, _, .here h => ⟨fun _ => e, fun p q le => by
      have z := Nat.le_zero.mp le
      cases Nat.eq_zero_of_add_eq_zero_right z
      cases (Nat.zero_add q).symm.trans z
      exact ⟨.here h, .here h⟩⟩
  | _, e, _, .back (d := d) h r w => by
      obtain ⟨f, hf⟩ := w.trail
      have f0 : f 0 = d := (hf 0 0 (Nat.zero_le _)).1.none rfl
      refine ⟨fun | 0 => e | k + 1 => f k, fun p q le => ?_⟩
      cases p with
      | zero =>
        cases q with
        | zero => exact ⟨.here h, .here h⟩
        | succ q =>
          rw [Nat.zero_add] at le ⊢
          have b := (hf 0 q (by rw [Nat.zero_add]; exact Nat.le_of_succ_le_succ le)).2
          rw [Nat.zero_add, f0] at b
          exact ⟨.here h, .back h r b⟩
      | succ p =>
        rw [Nat.succ_add] at le ⊢
        have ⟨a, b⟩ := hf p q (Nat.le_of_succ_le_succ le)
        exact ⟨.back h r a, b⟩

/-- **A long way comes round.** If some way back from `e` has at least as many links as there are kinds,
then a way back from `e` passes one kind twice within that many links. -/
theorem Way.round {K : Type v} (kind : E → K) {all : List K} {n : Nat} {e s : E}
    (cover : ∀ k d, Way Reads Holds k e d → kind d ∈ all) (w : Way Reads Holds n e s)
    (long : all.length ≤ n) :
    ∃ p q d d', p + (q + 1) ≤ all.length ∧ Way Reads Holds p e d ∧ Way Reads Holds (q + 1) d d' ∧
      kind d = kind d' := by
  obtain ⟨f, hf⟩ := w.trail
  obtain ⟨i, j, lt, le, same⟩ := revisitsWithin all (fun k => kind (f k)) fun k hk =>
    cover k _ (hf k 0 (Nat.le_trans hk long)).1
  obtain ⟨q, rfl⟩ := gapOfLt lt
  have ⟨a, b⟩ := hf i (q + 1) (Nat.le_trans le long)
  exact ⟨i, q, f i, f (i + (q + 1)), le, a, b, same⟩

/-- **It arose lately, or it comes round.** -/
theorem lateOrRound (next : Accounted Reads Holds Arises) {K : Type v} (kind : E → K) {all : List K}
    {e : E} (cover : ∀ k d, Way Reads Holds k e d → kind d ∈ all) (h : Holds e) :
    (∃ k s, k < all.length ∧ Way Reads Holds k e s ∧ Arises s) ∨
      ∃ p q d d', p + (q + 1) ≤ all.length ∧ Way Reads Holds p e d ∧
        Way Reads Holds (q + 1) d d' ∧ kind d = kind d' :=
  (tracedIff.mp next all.length e h).imp id fun ⟨_, w⟩ => w.round kind cover (Nat.le_refl _)

/-- Where looking back comes to an end, nothing is read from itself, by however many links. -/
theorem Ends.noRound {e : E} (ends : Ends Reads e) :
    ∀ n, ¬ Way Reads (fun _ => True) (n + 1) e e := by
  induction ends with
  | intro e _ ih =>
    intro n w
    have ⟨d, r, w⟩ := w.step rfl
    exact ih d r n (Way.join (.back trivial r (.here trivial)) w)

/-- **Among finitely many places, looking back comes to an end exactly when nothing comes round.** Only
the places reached from `e` need to be finitely many. -/
theorem endsIffNoRound {e : E} {all : List E}
    (cover : ∀ k d, Way Reads (fun _ => True) k e d → d ∈ all) :
    Ends Reads e ↔ ¬ ∃ k d n, Way Reads (fun _ => True) k e d ∧ Way Reads (fun _ => True) (n + 1) d d := by
  constructor
  · intro ends ⟨k, d, n, w, r⟩
    exact (ends.back (closureIffWay.mpr ⟨k, w⟩)).noRound n r
  · intro no
    refine endsOfShort all.length e fun k s w => ?_
    cases Nat.lt_or_ge all.length k with
    | inr le => exact le
    | inl lt =>
      have ⟨p, q, d, _, _, a, r, same⟩ := w.round id cover (Nat.le_of_lt lt)
      cases same
      exact absurd ⟨p, d, q, a, r⟩ no

end Dao.Core.Kernel.Link
