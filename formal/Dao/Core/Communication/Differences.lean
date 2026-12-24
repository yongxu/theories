import Dao.Core.Communication.LocalDependence
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.Link
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Unfolding
import Dao.Core.Structure.DynamicWriteGraph

set_option autoImplicit false
set_option genInjectivity false

/-!
# Where a difference comes from, what makes it last, and who can still act on it

Take things that show something, call them places, and draw which places each of them reads from.
Compare any two histories of what they show. A difference between them is a fact that holds at some
places at some moments, so `Dao.Core.Kernel.Link` applies: it arises exactly where the drawing leaves
it unexplained, which is at the beginning, or where a place differs though all it reads from showed the
same just before.

**Main theorem.** `comesFrom`: for any two histories and any drawing, a difference came along links,
differing all along, from a place where the drawing leaves it unexplained. There may be several such
sources, and what counts as one depends on what one draws.

**Main theorem.** `heldOrFed`: draw a border round finitely many places. A difference inside it has,
within as many steps as there are places inside, either come round a loop inside, or come in from
outside, or arisen there unexplained.

**Main theorem.** `settledBy`: suppose that what is shown next is settled by the drawing: by what each
place reads and, at the places an act touches, by the act (`Follows`). Then what a place shows after `n`
steps is settled by what was shown at the beginning exactly `n` links before it, and by the acts that had
just the links they needed to reach it. None of the places at the beginning can be left out: for each
there is a system drawn that way where a change there alone shows (`effectIff`).

**Main theorem.** `cutIff`: a cut (`Observation.AirGapCut`) parts one place from a set of others, so that
no links, however many in a row, lead from them to it. Such a cut exists in the drawing exactly when, in
every system drawn that way, the place shows what it would have shown whatever is done at the others.
That a cut suffices is plain induction and takes nothing from `Link` (`cutKeeps`); it asks only the places
behind the cut to keep to the drawing, and the others may also have begun differently. That nothing less
will do rests on `actShows`. Among finitely many places one can tell whether there is a cut, or else a
system drawn that way that lets through what is done (`cutOrShown`). The same as it would have been is not
the same as unchanged.

**Main theorem.** `alikeUntilReached`: let whoever acts go only by what they see. While every way from a
place that began differently to a place they see has more links than steps have been taken, the two courses
have looked the same to them. So if one of two such courses is safe and the other is not, the record does
not tell them apart, which is what `FiniteLog.splitPassesBad` asks for (`splitUntilReached`). The two
courses, and that one is safe and the other not, are given.

**Main theorem.** `lastsIff`: among finitely many places, some system drawn in a given way has one place
differ at every moment, under the same acts, if and only if some place feeds itself, by one or more
links. If none does, then after as many steps as there are places, what is shown depends only on that
many last acts (`forgets`).

**Main theorem.** `inTimeIff`: fix the drawing, the places someone sees, the places where it shows whether
something is kept, and a number of steps. Whoever acts may remember all that was seen. Some system drawn
that way, with something to be kept, has two beginnings, alike except at `j`, that acting on what is seen
serves and no single course of acts does, if and only if, for some moment within those steps, a way leads
from `j` to a place seen, an act done no earlier than that seeing has a way to what is to be kept,
arriving at that moment, and a way from `j` arrives there at the same moment. `mustBeInTime` is the half
that holds of any system in which what is done from the one beginning can also be done from the other.

**Main theorem.** `followsIff`: where the state is just what the places show and any combination can occur,
the system decides what a drawing must have. Those that fit are the ones with every link along which one
place, changed alone, can make a difference, and with every place where an act can. This rests on
`LocalDependence.oneChangeIff`, not on `Link`. Where places cannot be changed one at a time, two drawings
can fit that have no link in common (`eitherAccounts`).

**Assumes.** Each place reads from finitely many. In a theorem that goes from a difference back to where
it came from, one can tell whether two things shown are the same; where a theorem needs it, it is also
settled which places lie inside a border, which places acts touch, and whether two places are the same.
`comesFrom` and `heldOrFed` ask nothing of the histories, so they cover chance, and their drawing may
change with the moment. The others ask for `Follows`, which leaves no room for chance, and for one
drawing: a link that is open only sometimes is drawn as always there, and a slower link as several. Of
these, `cutKeeps` asks it only of the places behind the cut; elsewhere anything may happen. To
stay as it is counts as reading from itself, so `lastsIff` does not tell what is kept up from what is
merely left alone. Finitely many places are needed there (`lastsFromAfar`). In `inTimeIff` every act can
always be done, an act may answer what is seen at the same step, and what is asked may differ from moment
to moment; the system built asks at one moment only. A coarse drawing, where every place reads from every
place, makes the theorems true and nearly empty.

**Does not show.** That a difference arrives because a way is there: ways can cancel. `effectIff`,
`lastsIff` and `inTimeIff` say what some system drawn that way does, and what none does without the ways,
not what a given one does. For one given system, `SignalOrigin.bothIff` says when going by the body's own
past states serves two situations, whether by one common course or because the two come apart in time, and
`ComingBack.tracedBack` follows signed ways against one fixed state. Nor is it shown how a link, a place
that sees, or a thing worth keeping comes to be. The parts are known in some form (noninterference,
finite memory without feedback, delays in control), and no novelty is claimed.

**Not yet joined.** `cutKeeps` and `alikeUntilReached` each repeat the induction of
`Unfolding.runsRelated`, which does not serve them as it stands: its relation may not change with the
step, and its runs have no last step. The fuller law, with both, is `related_until` in
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/LevelsRelated.lean`;
that file also lists like results for levels that must balance. If the kernel's law is replaced by that
one, both follow from it.
-/

namespace Dao.Core.Communication.Differences

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Link
open Dao.Core.Kernel.Arithmetic (beqSelf)
open Dao.Core.Kernel.FiniteLog (PrefixSplit streamPrefix streamPrefixEqOfAgree)
open Dao.Core.Kernel.Observation (AirGapCut WriteClosure WriteGraph)
open Dao.Core.Communication.LocalDependence
open Dao.Core.Dissipation.Deadlines (firstOfDecided)
open Dao.Core.Structure.DynamicWriteGraph (notWriteClosureIffNonemptyAirGapCut)

universe u v w x

variable {I : Type u} {V : I → Type v} {S : Type w} {A : Type x}

/-! ## 1. Where a difference comes from -/

/-- Each moment reads from the one before it. What is read may change with the moment. -/
def InTime {I : Type v} (From : Nat → I → I → Prop) (e d : Nat × I) : Prop :=
  e.1 = d.1 + 1 ∧ From d.1 e.2 d.2

/-- Looking back in time comes to an end, at the first moment if not before. -/
theorem timeEnds {I : Type v} {From : Nat → I → I → Prop} (e : Nat × I) : Ends (InTime From) e :=
  endsOfFalls Prod.fst (fun r => by rw [r.1]; exact Nat.lt_succ_self _) e

/-- A way back through time takes one moment a link. -/
theorem momentsOf {I : Type v} {From : Nat → I → I → Prop} {Holds : Nat × I → Prop} {n : Nat}
    {e d : Nat × I} (w : Way (InTime From) Holds n e d) : e.1 = d.1 + n := by
  induction w with
  | here _ => rfl
  | back _ r _ ih => rw [r.1, ih]; rfl

/-- If what is read does not change with the moment, a way through time is a way through places. -/
theorem placesOf {I : Type v} {From : I → I → Prop} {Holds : Nat × I → Prop} {n : Nat}
    {e d : Nat × I} (w : Way (InTime fun _ => From) Holds n e d) :
    Way From (fun _ => True) n e.2 d.2 := by
  induction w with
  | here _ => exact .here trivial
  | back _ r _ ih => exact .back trivial r.2 ih

/-- At this moment this place shows different things in the two histories. -/
def Apart (x y : Nat → ∀ i, V i) (e : Nat × I) : Prop := x e.1 e.2 ≠ y e.1 e.2

/-- The drawing does not say why the histories should differ here: it is the beginning, or everything
read from showed the same just before. -/
def Unexplained (src : Nat → I → List I) (x y : Nat → ∀ i, V i) (e : Nat × I) : Prop :=
  e.1 = 0 ∨ ∃ t, e.1 = t + 1 ∧ ∀ j, j ∈ src t e.2 → x t j = y t j

/-- One moment back, to a place read from. The drawing may change from moment to moment. -/
abbrev Back (src : Nat → I → List I) : Nat × I → Nat × I → Prop := InTime fun t i j => j ∈ src t i

theorem someDiffers [∀ i, DecidableEq (V i)] {s t : ∀ i, V i} : ∀ l : List I,
    (∀ j, j ∈ l → s j = t j) ∨ ∃ j, j ∈ l ∧ s j ≠ t j
  | [] => .inl fun _ h => nomatch h
  | j :: l => match decEq (s j) (t j) with
    | isFalse d => .inr ⟨j, .head _, d⟩
    | isTrue e => match someDiffers l with
      | .inr ⟨k, h, d⟩ => .inr ⟨k, .tail _ h, d⟩
      | .inl h => .inl fun k hk => by cases hk with | head => exact e | tail _ m => exact h k m

/-- Every difference is left unexplained by the drawing or was at a place read from just before, whatever
the histories and whatever is drawn. -/
theorem apartAccounted [∀ i, DecidableEq (V i)] (src : Nat → I → List I) (x y : Nat → ∀ i, V i) :
    Accounted (Back src) (Apart x y) (Unexplained src x y) := by
  rintro ⟨t, i⟩ d
  cases t with
  | zero => exact .inl (.inl rfl)
  | succ t => match someDiffers (s := x t) (t := y t) (src t i) with
    | .inl same => exact .inl (.inr ⟨t, rfl, same⟩)
    | .inr ⟨j, hj, dj⟩ => exact .inr ⟨(t, j), ⟨rfl, hj⟩, dj⟩

/-- **Where a difference comes from.** For any two histories and any drawing: along links, differing
all along, from a place and a moment that the drawing leaves unexplained. -/
theorem comesFrom [∀ i, DecidableEq (V i)] (src : Nat → I → List I) {x y : Nat → ∀ i, V i} {n : Nat}
    {i : I} (d : x n i ≠ y n i) :
    ∃ m t j, n = t + m ∧ Way (Back src) (Apart x y) m (n, i) (t, j) ∧ Unexplained src x y (t, j) :=
  have ⟨m, ⟨t, j⟩, w, a⟩ := originOfEnds (apartAccounted src x y) (timeEnds (n, i)) d
  ⟨m, t, j, momentsOf w, w, a⟩

/-- **Held inside, or fed.** Draw a border round finitely many places. A difference inside has, within
as many steps as there are places inside, come round a loop inside, or come in from outside, or arisen
inside unexplained. What lies outside may be endless and need obey no law. -/
theorem heldOrFed [∀ i, DecidableEq (V i)] (src : Nat → I → List I) {x y : Nat → ∀ i, V i}
    {J : I → Prop} (dec : ∀ i, J i ∨ ¬ J i) {all : List I} (cover : ∀ i, J i → i ∈ all) {n : Nat}
    {i : I} (hi : J i) (d : x n i ≠ y n i) :
    (∃ m t j, m < all.length ∧ n = t + m ∧
      Way (Back src) (fun e => J e.2 ∧ Apart x y e) m (n, i) (t, j) ∧
      (Unexplained src x y (t, j) ∨
        ∃ t' j', t = t' + 1 ∧ j' ∈ src t' j ∧ ¬ J j' ∧ x t' j' ≠ y t' j')) ∨
    ∃ p q t j, p + (q + 1) ≤ all.length ∧ n = t + (q + 1) + p ∧
      Way (Back src) (fun e => J e.2 ∧ Apart x y e) p (n, i) (t + (q + 1), j) ∧
      Way (Back src) (fun e => J e.2 ∧ Apart x y e) (q + 1) (t + (q + 1), j) (t, j) := by
  have next : Accounted (Back src) (fun e => J e.2 ∧ Apart x y e) (fun e => Unexplained src x y e ∨
      ∃ t' j', e.1 = t' + 1 ∧ j' ∈ src t' e.2 ∧ ¬ J j' ∧ x t' j' ≠ y t' j') := fun e ⟨_, d⟩ =>
    match apartAccounted src x y e d with
    | .inl a => .inl (.inl a)
    | .inr ⟨c, r, dc⟩ => match dec c.2 with
      | .inl j => .inr ⟨c, r, j, dc⟩
      | .inr o => .inl (.inr ⟨c.1, c.2, r.1, r.2, o, dc⟩)
  cases lateOrRound next (fun e => e.2) (fun _ _ w => cover _ w.last.1) (e := (n, i)) ⟨hi, d⟩ with
  | inl h =>
    obtain ⟨m, ⟨t, j⟩, lt, w, a⟩ := h
    exact .inl ⟨m, t, j, lt, momentsOf w, w, a⟩
  | inr h =>
    obtain ⟨p, q, ⟨s, j⟩, ⟨t, j'⟩, le, w, r, same⟩ := h
    cases (show j = j' from same)
    have e : n = s + p := momentsOf w
    cases (show s = t + (q + 1) from momentsOf r)
    exact .inr ⟨p, q, t, j, le, e, w, r⟩

/-! ## 2. When the drawing tells the whole of what is shown -/

/-- `j` lies `n` links before `i`. -/
def Before (src : I → List I) (n : Nat) (j i : I) : Prop :=
  Way (fun i j => j ∈ src i) (fun _ => True) n i j

/-- Two states show the same at every place in `J`. -/
def Alike (see : ∀ i, S → V i) (J : I → Prop) (s t : S) : Prop := ∀ j, J j → see j s = see j t

/-- What is shown follows the drawing. What a place shows next is settled by what the places it reads from
show now and, if it is one of those that acts touch, by the act. The state may hold more than the places
show, but that has no say in what they show next. -/
def Follows (P : Process S A) (see : ∀ i, S → V i) (src : I → List I) (Touched : I → Prop) : Prop :=
  ∀ i {s t a b s' t'}, P.step s a s' → P.step t b t' → Alike see (fun j => j ∈ src i) s t →
    (Touched i → a = b) → see i s' = see i t'

/-- For `n` steps the states follow the acts. -/
def Runs (P : Process S A) (a : Nat → A) (x : Nat → S) (n : Nat) : Prop :=
  ∀ k, k < n → P.step (x k) (a k) (x (k + 1))

theorem Runs.first {P : Process S A} {a : Nat → A} {x : Nat → S} {n k : Nat} (h : Runs P a x n)
    (le : k ≤ n) : Runs P a x k := fun l lt => h l (Nat.lt_of_lt_of_le lt le)

/-- At this moment this place shows different things in the two courses of states. -/
abbrev Differs (see : ∀ i, S → V i) (x y : Nat → S) : Nat × I → Prop :=
  Apart (fun k i => see i (x k)) fun k i => see i (y k)

section
variable {P : Process S A} {see : ∀ i, S → V i} {src : I → List I} {Touched : I → Prop}
  {a b : Nat → A} {x y : Nat → S}

/-- **What settles what a place shows.** After `n` steps it is settled by what was shown at the beginning
`n` links before it, and by the acts that had just the links they needed to reach it. Nothing has to be
decided, and the places may be endless. -/
theorem settledBy (link : Follows P see src Touched) : ∀ {n : Nat} {i : I}, Runs P a x n → Runs P b y n →
    (∀ j, Before src n j i → see j (x 0) = see j (y 0)) →
    (∀ t m d, t + 1 + m = n → Touched d → Before src m d i → a t = b t) → see i (x n) = see i (y n)
  | 0, i, _, _, start, _ => start i (.here trivial)
  | n + 1, i, hx, hy, start, acts =>
    link i (hx n (Nat.lt_succ_self n)) (hy n (Nat.lt_succ_self n))
      (fun _ hj => settledBy link (hx.first (Nat.le_succ n)) (hy.first (Nat.le_succ n))
        (fun k w => start k (.back trivial hj w))
        fun t m d e touched w => acts t (m + 1) d (congrArg Nat.succ e) touched (.back trivial hj w))
      fun touched => acts n 0 i rfl touched (.here trivial)

/-- **Until a difference has had time to arrive, the two look alike.** Whoever acts sees only the places in
`C`, and does the same while these have looked the same. If every way from a place where the two courses
began differently to a place in `C` has more than `n` links, then through step `n` nothing in `C` has
looked different, and so before step `n` nothing different has been done. -/
theorem alikeUntilReached (link : Follows P see src Touched) {C : I → Prop} {n : Nat}
    (hx : Runs P a x n) (hy : Runs P b y n)
    (chooses : ∀ k, k < n → (∀ m, m ≤ k → Alike see C (x m) (y m)) → a k = b k)
    (far : ∀ k j c, k ≤ n → C c → Before src k j c → see j (x 0) = see j (y 0)) :
    ∀ k, k ≤ n → Alike see C (x k) (y k) :=
  have upTo : ∀ k, k ≤ n → ∀ m, m ≤ k → Alike see C (x m) (y m) := fun k => by
    induction k with
    | zero =>
      intro _ m le c hc
      cases Nat.eq_zero_of_le_zero le
      exact far 0 c c (Nat.zero_le n) hc (.here trivial)
    | succ k ih =>
      intro le m lm
      have past := ih (Nat.le_of_succ_le le)
      cases Nat.eq_or_lt_of_le lm with
      | inr lt => exact past m (Nat.le_of_lt_succ lt)
      | inl e =>
        subst e
        intro c hc
        refine settledBy link (hx.first le) (hy.first le) (fun j w => far (k + 1) j c le hc w) ?_
        intro t l d e _ _
        have tk : t ≤ k := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right (t + 1) l) (Nat.le_of_eq e))
        exact chooses t (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le tk) le)
          fun m hm => past m (Nat.le_trans hm tk)
  fun k le => upTo k le k (Nat.le_refl k)

/-- So if one of two such courses is safe and the other is not, what has been seen by step `n` is the same in
both (`PrefixSplit`): `FiniteLog.splitPassesBad` then says that a warning that is never false stays silent
on some course that is not safe. -/
theorem splitUntilReached {Q : Type} (link : Follows P see src Touched) {C : I → Prop} {n : Nat}
    (hx : Runs P a x n) (hy : Runs P b y n)
    (chooses : ∀ k, k < n → (∀ m, m ≤ k → Alike see C (x m) (y m)) → a k = b k)
    (far : ∀ k j c, k ≤ n → C c → Before src k j c → see j (x 0) = see j (y 0))
    {obs : S → Q} (reads : ∀ s t, Alike see C s t → obs s = obs t)
    {D Safe : (Nat → S) → Prop} (dx : D x) (dy : D y) (safe : Safe x) (bad : ¬ Safe y) :
    PrefixSplit (fun T z => streamPrefix T fun k => obs (z k)) D Safe n :=
  ⟨x, y, dx, dy, streamPrefixEqOfAgree fun k le =>
    reads _ _ (alikeUntilReached link hx hy chooses far k le), safe, bad⟩

/-- One step behind a cut. What feeds the places behind it lies behind it, or is the place itself, so
places that show the same there go on showing the same, whatever is done and whatever happens elsewhere.
Only the places behind the cut have to follow the drawing. -/
theorem cutStep {G : WriteGraph I} {W : I → Prop} {i : I} (cut : AirGapCut G W i)
    (drawn : ∀ k j, j ∈ src k → j = k ∨ G.edge j k)
    (law : ∀ k, cut.shielded k → ∀ {s t a b s' t'}, P.step s a s' → P.step t b t' →
      Alike see (fun j => j ∈ src k) s t → see k s' = see k t')
    {s t s' t' : S} {a b : A} (hs : P.step s a s') (ht : P.step t b t')
    (h : Alike see cut.shielded s t) : Alike see cut.shielded s' t' :=
  fun k hk => law k hk hs ht fun j hj =>
    (drawn k j hj).elim (fun e => h j (e ▸ hk)) fun e => h j (cut.backwardClosed k hk j e)

/-- **Behind a cut nothing gets through**, in however many steps: what shows there is what would have
shown without anything done or changed on the other side. The other side may follow no law at all.
`SpineBus.airGapCutShieldsWriteClosureInterventions` is the case where each place reads only itself and
the other course does nothing; there it is a premise that one intervention leaves the places out of its
scope as they are. -/
theorem cutKeeps {G : WriteGraph I} {W : I → Prop} {i : I} (cut : AirGapCut G W i)
    (drawn : ∀ k j, j ∈ src k → j = k ∨ G.edge j k)
    (law : ∀ k, cut.shielded k → ∀ {s t a b s' t'}, P.step s a s' → P.step t b t' →
      Alike see (fun j => j ∈ src k) s t → see k s' = see k t') : ∀ {n : Nat},
    Runs P a x n → Runs P b y n → Alike see cut.shielded (x 0) (y 0) →
    Alike see cut.shielded (x n) (y n)
  | 0, _, _, h => h
  | n + 1, hx, hy, h =>
    cutStep cut drawn law (hx n (Nat.lt_succ_self n)) (hy n (Nat.lt_succ_self n))
      (cutKeeps cut drawn law (hx.first (Nat.le_succ n)) (hy.first (Nat.le_succ n)) h)

/-- **Without a loop, only the last acts show.** If no place feeds itself, by however many links, then
once there have been as many steps as there are places, two histories whose last acts, as many as there
are places, were the same show the same everywhere, however they began. -/
theorem forgets (link : Follows P see src Touched) {all : List I} (cover : ∀ i, i ∈ all)
    (none : ∀ i q, ¬ Before src (q + 1) i i) {n : Nat} (hx : Runs P a x n) (hy : Runs P b y n)
    (long : all.length ≤ n) (acts : ∀ k, k < n → n ≤ k + all.length → a k = b k) (i : I) :
    see i (x n) = see i (y n) := by
  have short : ∀ {m j}, Before src m j i → m < all.length := fun {m j} w =>
    match Nat.lt_or_ge m all.length with
    | .inl lt => lt
    | .inr le => by
      obtain ⟨_, q, d, _, _, _, r, rfl⟩ := w.round id (fun _ d _ => cover d) le
      exact absurd r (none d q)
  refine settledBy link hx hy (fun _ w => absurd (short w) (Nat.not_lt_of_le long)) ?_
  intro t m d e _ w
  refine acts t ?_ ?_
  · rw [← e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_add_right _ m)
  · rw [← e, Nat.add_right_comm]; exact Nat.add_le_add_left (short w) t

variable [∀ i, DecidableEq (V i)]

/-- **From the beginning, or from what was done.** Differing all along, a difference came by links from
one at the beginning, or from one at a place that acts touch, just after a step where the acts differed. -/
theorem fromStartOrAct [DecidablePred Touched] (link : Follows P see src Touched) {n : Nat}
    (hx : Runs P a x n) (hy : Runs P b y n) {i : I} (d : see i (x n) ≠ see i (y n)) :
    (∃ j, Way (Back fun _ => src) (Differs see x y) n (n, i) (0, j)) ∨
      ∃ m t j, t + 1 + m = n ∧ Way (Back fun _ => src) (Differs see x y) m (n, i) (t + 1, j) ∧
        Touched j ∧ a t ≠ b t := by
  obtain ⟨m, t, j, e, w, un⟩ := comesFrom (fun _ => src) (x := fun k i => see i (x k))
    (y := fun k i => see i (y k)) d
  cases un with
  | inl z =>
    cases (show t = 0 from z)
    rw [Nat.zero_add] at e; subst e
    exact .inl ⟨j, w⟩
  | inr h =>
    obtain ⟨t', et, same⟩ := h
    cases (show t = t' + 1 from et)
    have lt : t' < n := by
      rw [e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t') (Nat.le_add_right _ _)
    have no : ¬ (Touched j → a t' = b t') := fun h => w.last (link j (hx t' lt) (hy t' lt) same h)
    refine .inr ⟨m, t', j, e.symm, w, ?_, fun h => no fun _ => h⟩
    cases (inferInstance : Decidable (Touched j)) with
    | isTrue h => exact h
    | isFalse h => exact absurd (fun q => absurd q h) no

/-- With finitely many places, a difference that has lasted, under the same acts, through as many steps as
there are places shows a place that feeds itself. -/
theorem lastingNeedsLoop (link : Follows P see src Touched) {all : List I} (cover : ∀ i, i ∈ all)
    {n : Nat} (hx : Runs P a x n) (hy : Runs P b y n) (long : all.length ≤ n)
    (acts : ∀ k, k < n → n ≤ k + all.length → a k = b k) {i : I} (d : see i (x n) ≠ see i (y n)) :
    ∃ j q, Before src (q + 1) j j := by
  cases heldOrFed (fun _ => src) (x := fun k i => see i (x k)) (y := fun k i => see i (y k))
    (J := fun _ => True) (fun _ => .inl trivial) (fun i _ => cover i) trivial d with
  | inr h => obtain ⟨_, q, _, j, _, _, _, r⟩ := h; exact ⟨j, q, placesOf r⟩
  | inl h =>
    obtain ⟨m, t, j, lt, e, w, un⟩ := h
    match un with
    | .inr ⟨_, _, _, _, out, _⟩ => exact absurd trivial out
    | .inl (.inl z) =>
      cases (show t = 0 from z)
      rw [Nat.zero_add] at e
      exact absurd (Nat.lt_of_lt_of_le (e ▸ lt) long) (Nat.lt_irrefl _)
    | .inl (.inr ⟨t', et, same⟩) =>
      cases (show t = t' + 1 from et)
      have late : n ≤ t' + all.length := by
        rw [e, Nat.add_right_comm]; exact Nat.add_le_add_left lt t'
      have lt : t' < n := by
        rw [e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self t') (Nat.le_add_right _ _)
      exact absurd (link j (hx t' lt) (hy t' lt) same fun _ => acts t' lt late) w.last.2

end

/-! ## 3. One system for every drawing

Each place passes on two marks. One is there from the beginning; the other is put in by acts, at the
places they touch. -/

private theorem anyAlike {s t : I → Bool} : ∀ l : List I, (∀ j, j ∈ l → s j = t j) → l.any s = l.any t
  | [], _ => rfl
  | j :: l, h => by
      show (s j || l.any s) = (t j || l.any t)
      rw [h j (.head _), anyAlike l (fun k hk => h k (.tail _ hk))]

private theorem anyOf {s : I → Bool} {j : I} (e : s j = true) : ∀ l : List I, j ∈ l → l.any s = true
  | _, .head l => by show (s j || l.any s) = true; rw [e]; rfl
  | _, .tail k (as := l) h => by show (s k || l.any s) = true; rw [anyOf e l h]; cases s k <;> rfl

private theorem noneOf {s : I → Bool} (e : ∀ j, s j = false) : ∀ l : List I, l.any s = false
  | [] => rfl
  | j :: l => by show (s j || l.any s) = false; rw [e j, noneOf e l]; rfl

/-- What the places show next: the marks of all they read from, and the act where it touches. -/
def passOn (src : I → List I) (T : I → Bool) (a : Bool) (s : I → Bool × Bool) (i : I) : Bool × Bool :=
  ((src i).any fun j => (s j).1, (T i && a) || (src i).any fun j => (s j).2)

def marks (src : I → List I) (T : I → Bool) : Process (I → Bool × Bool) Bool :=
  ⟨fun s a t => ∀ i, t i = passOn src T a s i⟩

/-- The history of the marks from a beginning, under a course of acts. -/
def marked (src : I → List I) (T : I → Bool) (a : Nat → Bool) (s : I → Bool × Bool) :
    Nat → I → Bool × Bool
  | 0 => s
  | n + 1 => passOn src T (a n) (marked src T a s n)

section
variable {src : I → List I} {T : I → Bool} {a : Nat → Bool} {x y : Nat → I → Bool × Bool} {n : Nat}

private theorem markedRuns {s : I → Bool × Bool} : Runs (marks src T) a (marked src T a s) n :=
  fun _ _ _ => rfl

private theorem marksLinked : Follows (marks src T) (V := fun _ => Bool × Bool) (fun i s => s i) src
    (fun i => T i = true) := by
  intro i s t a b s' t' hs ht h same
  have e₁ := anyAlike (s := fun j => (s j).1) (t := fun j => (t j).1) (src i)
    fun j hj => congrArg Prod.fst (h j hj)
  have e₂ := anyAlike (s := fun j => (s j).2) (t := fun j => (t j).2) (src i)
    fun j hj => congrArg Prod.snd (h j hj)
  have e₃ : (T i && a) = (T i && b) := by
    cases e : T i with
    | false => rfl
    | true => rw [same e]
  show s' i = t' i
  rw [hs i, ht i]; unfold passOn; rw [e₁, e₂, e₃]

private theorem marksQuiet : Follows (marks src fun _ => false) (V := fun _ => Bool × Bool) (fun i s => s i) src
    (fun _ => False) :=
  fun i _ _ _ _ _ _ hs ht h _ => marksLinked i hs ht h fun e => Bool.noConfusion e

private theorem firstOn (go : Runs (marks src T) a x n) {j : I} (on : (x 0 j).1 = true) :
    ∀ {k i}, k ≤ n → Before src k j i → (x k i).1 = true
  | _, _, _, .here _ => on
  | _, i, le, .back _ e r => by
    rw [go _ le i]
    exact anyOf (s := fun j => (x _ j).1) (firstOn go on (Nat.le_of_succ_le le) r) (src i) e

private theorem firstOff (go : Runs (marks src T) a x n) (off : ∀ i, (x 0 i).1 = false) :
    ∀ {k}, k ≤ n → ∀ i, (x k i).1 = false
  | 0, _, i => off i
  | k + 1, le, i => by
    rw [go k le i]
    exact noneOf (s := fun j => (x k j).1) (firstOff go off (Nat.le_of_succ_le le)) (src i)

private theorem secondSame (hx : Runs (marks src T) a x n) (hy : Runs (marks src T) a y n)
    (same : ∀ i, (x 0 i).2 = (y 0 i).2) : ∀ {k}, k ≤ n → ∀ i, (x k i).2 = (y k i).2
  | 0, _, i => same i
  | k + 1, le, i => by
    rw [hx k le i, hy k le i]
    show ((T i && a k) || (src i).any fun j => (x k j).2) =
      ((T i && a k) || (src i).any fun j => (y k j).2)
    rw [anyAlike (s := fun j => (x k j).2) (t := fun j => (y k j).2) (src i)
      fun j _ => secondSame hx hy same (Nat.le_of_succ_le le) j]

private theorem secondOn (go : Runs (marks src T) a x n) {k : Nat} {d : I} (on : (x k d).2 = true) :
    ∀ {m i}, k + m ≤ n → Before src m d i → (x (k + m) i).2 = true
  | _, _, _, .here _ => on
  | m + 1, i, le, .back _ e r => by
    show (x (k + m + 1) i).2 = true
    rw [go (k + m) le i]
    show ((T i && a (k + m)) || (src i).any fun j => (x (k + m) j).2) = true
    rw [anyOf (s := fun j => (x _ j).2) (secondOn go on (Nat.le_of_succ_le le) r) (src i) e]
    cases (T i && a (k + m)) <;> rfl

private theorem secondOff (go : Runs (marks src T) (fun _ => false) x n) (off : ∀ i, (x 0 i).2 = false) :
    ∀ {k}, k ≤ n → ∀ i, (x k i).2 = false
  | 0, _, i => off i
  | k + 1, le, i => by
    rw [go k le i]
    show ((T i && false) || (src i).any fun j => (x k j).2) = false
    rw [noneOf (s := fun j => (x k j).2) (secondOff go off (Nat.le_of_succ_le le)) (src i)]
    cases T i <;> rfl

end

/-- **What can reach what, and when.** `j` lies `n` links before `i` exactly when, in some system drawn
that way, a change at `j` alone shows at `i` after `n` steps. -/
theorem effectIff [DecidableEq I] {src : I → List I} {n : Nat} {i j : I} : Before src n j i ↔
    ∃ (S : Type u) (W : I → Type) (_ : ∀ i, DecidableEq (W i)) (P : Process S Bool)
      (see : ∀ i, S → W i) (a : Nat → Bool) (x y : Nat → S), Follows P see src (fun _ => False) ∧
      Runs P a x n ∧ Runs P a y n ∧ (∀ k, k ≠ j → see k (x 0) = see k (y 0)) ∧
      see i (x n) ≠ see i (y n) := by
  constructor
  · intro w
    refine ⟨I → Bool × Bool, fun _ => Bool × Bool, fun _ => inferInstance, marks src fun _ => false,
      fun i s => s i, fun _ => false, marked src _ _ fun i => (decide (i = j), false),
      marked src _ _ fun _ => (false, false), marksQuiet, markedRuns, markedRuns, fun k ne => ?_,
      fun e => ?_⟩
    · show (decide (k = j), false) = (false, false)
      rw [decide_eq_false ne]
    · have on : (marked src (fun _ => false) (fun _ => false)
        (fun i => (decide (i = j), false)) 0 j).1 = true := decide_eq_true rfl
      have e := congrArg Prod.fst e
      rw [firstOn markedRuns on (Nat.le_refl n) w,
        firstOff markedRuns (fun _ => rfl) (Nat.le_refl n)] at e
      exact Bool.noConfusion e
  · rintro ⟨S, W, _, P, see, a, x, y, link, hx, hy, only, d⟩
    have : DecidablePred fun _ : I => False := fun _ => isFalse id
    cases fromStartOrAct link hx hy d with
    | inr h => obtain ⟨_, _, _, _, _, no, _⟩ := h; exact no.elim
    | inl h =>
      obtain ⟨k, w⟩ := h
      cases decEq k j with
      | isTrue e => exact e ▸ placesOf w
      | isFalse ne => exact absurd (only k ne) w.last

/-- **What is done gets through wherever links lead.** If `k` lies `m` links before `i`, then in some system
drawn that way, where acts touch only `k`, two courses that begin in the same state, and part only in the
first thing done, show different things at `i`, `m` steps after it. -/
theorem actShows [DecidableEq I] {src : I → List I} {m : Nat} {k i : I} (w : Before src m k i) :
    ∃ (S : Type u) (V : I → Type) (P : Process S Bool) (see : ∀ i, S → V i) (a b : Nat → Bool)
      (x y : Nat → S), Follows P see src (fun j => j = k) ∧ Runs P a x (1 + m) ∧ Runs P b y (1 + m) ∧
      x 0 = y 0 ∧ (∀ l, 0 < l → a l = b l) ∧ see i (x (1 + m)) ≠ see i (y (1 + m)) := by
  let T : I → Bool := fun j => decide (j = k)
  let x := marked src T (fun l => Nat.beq l 0) fun _ => (false, false)
  let y := marked src T (fun _ => false) fun _ => (false, false)
  have hx : Runs (marks src T) (fun l => Nat.beq l 0) x (1 + m) := markedRuns
  have hy : Runs (marks src T) (fun _ => false) y (1 + m) := markedRuns
  refine ⟨I → Bool × Bool, fun _ => Bool × Bool, marks src T, fun i s => s i, _, _, x, y,
    fun j _ _ _ _ _ _ hs ht h act => marksLinked j hs ht h fun e => act (of_decide_eq_true e),
    hx, hy, rfl, fun l lt => match l, lt with | _ + 1, _ => rfl, fun e => ?_⟩
  have on : (x 1 k).2 = true := by
    show ((decide (k = k) && true) || (src k).any fun _ => false) = true
    rw [decide_eq_true (rfl : k = k)]; rfl
  have e := congrArg Prod.snd e
  rw [secondOn hx on (Nat.le_refl _) w, secondOff hy (fun _ => rfl) (Nat.le_refl _)] at e
  exact Bool.noConfusion e

/-- If what is written at `W` can reach `i`, looking back from `i` comes to a place in `W`. -/
private theorem backOfClosure {G : WriteGraph I} {W : I → Prop} {src : I → List I} {i : I}
    (listed : ∀ k j, G.edge j k → j ∈ src k) : WriteClosure G W i → ∃ m k, W k ∧ Before src m k i
  | .inl w => ⟨0, i, w, .here trivial⟩
  | .inr ⟨k, w, r⟩ => have ⟨n, b⟩ := wayOfReach (fun e => listed _ _ e) r; ⟨n + 1, k, w, b⟩

/-- **What a cut in the drawing says, exactly.** Let the graph have the links of the drawing; that a place
reads from itself may be left out. A cut between the places in `W` and `i` exists exactly when, in every
system drawn that way where acts touch only the places in `W`, what is done makes no difference at `i`:
two courses from the same state show the same there after any number of steps. That a cut suffices is
plain induction, and `cutKeeps` says more: `W` may also begin differently, and follow no law. That
nothing less does rests on `actShows`. -/
theorem cutIff [DecidableEq I] {G : WriteGraph I} {W : I → Prop} {src : I → List I} {i : I}
    (drawn : ∀ k j, j ∈ src k → j = k ∨ G.edge j k) (listed : ∀ k j, G.edge j k → j ∈ src k) :
    Nonempty (AirGapCut G W i) ↔ ∀ (S : Type u) (V : I → Type) (P : Process S Bool)
      (see : ∀ i, S → V i) (a b : Nat → Bool) (x y : Nat → S) (n : Nat), Follows P see src W →
      Runs P a x n → Runs P b y n → x 0 = y 0 → see i (x n) = see i (y n) := by
  constructor
  · rintro ⟨cut⟩ S V P see a b x y n link hx hy same
    exact cutKeeps cut drawn (fun k hk _ _ _ _ _ _ hs ht h =>
      link k hs ht h fun w => (cut.policyDisjoint k w hk).elim) hx hy (fun _ _ => by rw [same]) i cut.anchorIn
  · intro h
    refine (notWriteClosureIffNonemptyAirGapCut G W i).mp fun reach => ?_
    obtain ⟨m, k, w, r⟩ := backOfClosure listed reach
    obtain ⟨S, V, P, see, a, b, x, y, link, hx, hy, same, _, d⟩ := actShows r
    exact d (h S V P see a b x y _ (fun i _ _ _ _ _ _ hs ht l act => link i hs ht l fun e => act (e ▸ w))
      hx hy same)

/-- **A cut, or a system that lets it through.** Let every link of the graph be in the drawing, let finitely
many places lie back from `i`, and let it be settled which places are in `W`. Then one can point to a cut,
or to a system drawn that way that lets through what is done at `W`. If the drawing has no links beyond the
graph's, except from a place to itself, there are never both (`cutIff`). -/
theorem cutOrShown [DecidableEq I] {G : WriteGraph I} {W : I → Prop} {src : I → List I} {i : I}
    (listed : ∀ k j, G.edge j k → j ∈ src k) (told : ∀ k, W k ∨ ¬ W k) {all : List I}
    (cover : ∀ m k, Before src m k i → k ∈ all) :
    Nonempty (AirGapCut G W i) ∨ ∃ (S : Type u) (V : I → Type) (P : Process S Bool)
      (see : ∀ i, S → V i) (a b : Nat → Bool) (x y : Nat → S) (n : Nat), Follows P see src W ∧
      Runs P a x n ∧ Runs P b y n ∧ x 0 = y 0 ∧ see i (x n) ≠ see i (y n) :=
  match Way.tell told cover with
  | .inr no => .inl ((notWriteClosureIffNonemptyAirGapCut G W i).mp fun reach =>
    have ⟨m, k, w, r⟩ := backOfClosure listed reach; no m k w r)
  | .inl ⟨m, _, w, r⟩ =>
    have ⟨S, V, P, see, a, b, x, y, link, hx, hy, same, _, d⟩ := actShows r
    .inr ⟨S, V, P, see, a, b, x, y, 1 + m,
      fun i _ _ _ _ _ _ hs ht l act => link i hs ht l fun e => act (e ▸ w), hx, hy, same, d⟩

private theorem loopWays {src : I → List I} : ∀ (n : Nat) {i : I}, (∃ q, Before src (q + 1) i i) →
    ∃ j, Before src n j i
  | 0, i, _ => ⟨i, .here trivial⟩
  | n + 1, _, ⟨_, r⟩ =>
    have ⟨_, e, r⟩ := r.step rfl
    have ⟨j, w⟩ := loopWays n ⟨_, Way.join (.back trivial e (.here trivial)) r⟩
    ⟨j, .back trivial e w⟩

/-- **Exactly loops can hold a difference for ever.** Among finitely many places, some place feeds
itself, by however many links, if and only if in some system drawn that way two histories under the
same acts differ at one place at every moment. -/
theorem lastsIff {src : I → List I} {all : List I} (cover : ∀ i, i ∈ all) :
    (∃ i q, Before src (q + 1) i i) ↔
      ∃ (S : Type u) (W : I → Type) (_ : ∀ i, DecidableEq (W i)) (P : Process S Bool)
        (see : ∀ i, S → W i) (a : Nat → Bool) (x y : Nat → S) (i : I),
        Follows P see src (fun _ => False) ∧
        ∀ n, Runs P a x n ∧ Runs P a y n ∧ see i (x n) ≠ see i (y n) := by
  constructor
  · rintro ⟨i, loop⟩
    refine ⟨I → Bool × Bool, fun _ => Bool × Bool, fun _ => inferInstance, marks src fun _ => false,
      fun i s => s i, fun _ => false, marked src _ _ fun _ => (true, false),
      marked src _ _ fun _ => (false, false), i, marksQuiet, fun n =>
      ⟨markedRuns, markedRuns, fun e => ?_⟩⟩
    have ⟨j, w⟩ := loopWays n loop
    have e := congrArg Prod.fst e
    rw [firstOn markedRuns (j := j) rfl (Nat.le_refl n) w,
      firstOff markedRuns (fun _ => rfl) (Nat.le_refl n)] at e
    exact Bool.noConfusion e
  · rintro ⟨S, W, _, P, see, a, x, y, i, link, h⟩
    obtain ⟨hx, hy, d⟩ := h all.length
    exact lastingNeedsLoop link cover hx hy (Nat.le_refl _) (fun _ _ _ => rfl) d

/-- A line without end, each place reading from the one after it. -/
theorem lineAhead : ∀ {q j i : Nat}, Before (fun i => [i + 1]) q j i ↔ j = i + q
  | 0, _, _ => ⟨fun w => w.none rfl, fun e => e ▸ .here trivial⟩
  | q + 1, j, i => by
    have shift : i + 1 + q = i + (q + 1) := Nat.succ_add i q
    constructor
    · intro w
      obtain ⟨d, e, w⟩ := w.step rfl
      cases e with
      | head => exact (lineAhead.mp w).trans shift
      | tail _ h => exact nomatch h
    · exact fun e => .back trivial (.head _) (lineAhead.mpr (e.trans shift.symm))

/-- **Without end, a difference can last with no loop.** No place feeds itself, and still one place
differs at every moment: news of the beginning goes on arriving from farther and farther away. -/
theorem lastsFromAfar : (∀ j q, ¬ Before (fun i => [i + 1]) (q + 1) j j) ∧
    ∀ n, marked (fun i => [i + 1]) (fun _ => false) (fun _ => false) (fun _ => (true, false)) n 0 ≠
      marked (fun i => [i + 1]) (fun _ => false) (fun _ => false) (fun _ => (false, false)) n 0 := by
  refine ⟨fun j q w => ?_, fun n e => ?_⟩
  · exact Nat.lt_irrefl j (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos q))
      (Nat.le_of_eq (lineAhead.mp w).symm))
  · have e := congrArg Prod.fst e
    rw [firstOn markedRuns (j := 0 + n) rfl (Nat.le_refl n) (lineAhead.mpr rfl),
      firstOff markedRuns (fun _ => rfl) (Nat.le_refl n)] at e
    exact Bool.noConfusion e

/-! ## 4. Seeing, acting, and what is to be kept -/

/-- For some moment `k' + 1 + m`, no later than `n`: something in `D` bears on what is to be kept at that
moment; something in `D` has been seen at step `k`; and an act at step `k'`, not before `k`, reaches what
is to be kept at that same moment. `C` are the places seen, `K` those that show whether it is kept. -/
def InTimeFor (src : I → List I) (Touched : I → Prop) (C K : List I) (D : I → Prop) (n : Nat) : Prop :=
  ∃ k k' m, k ≤ k' ∧ k' + 1 + m ≤ n ∧
    (∃ j g, D j ∧ g ∈ K ∧ Before src (k' + 1 + m) j g) ∧
    (∃ j c, D j ∧ c ∈ C ∧ Before src k j c) ∧
    ∃ d g, Touched d ∧ g ∈ K ∧ Before src m d g

theorem runFrom {P : Process S A} (total : ∀ s a, ∃ s', P.step s a s') (a : Nat → A) (s : S) :
    ∀ n, ∃ x, x 0 = s ∧ Runs P a x n
  | 0 => ⟨fun _ => s, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨x, x0, go⟩ := runFrom total a s n
    obtain ⟨s', step⟩ := total (x n) (a n)
    refine ⟨fun k => if k ≤ n then x k else s', ?_, fun k hk => ?_⟩
    · show (if 0 ≤ n then x 0 else s') = s
      rw [if_pos (Nat.zero_le n)]; exact x0
    · have le := Nat.le_of_lt_succ hk
      show P.step (if k ≤ n then x k else s') (a k) (if k + 1 ≤ n then x (k + 1) else s')
      rw [if_pos le]
      cases Nat.lt_or_ge k n with
      | inl lt => rw [if_pos (show k + 1 ≤ n from lt)]; exact go k lt
      | inr ge => cases Nat.le_antisymm le ge; rw [if_neg (Nat.not_succ_le_self _)]; exact step

/-- **What it takes to act in time.** Whoever acts sees the places in `C` and may remember all of it.
What is to be kept, `G`, may differ from moment to moment and shows at the places in `K`. It is kept from
two beginnings for `n` steps, by `a` from the first and by `b` from the second. Suppose the acts `a` can
also be done from the second, giving `z`. Then either they keep it from there as well, or, for some moment: something that differed at the beginning bore
on what was to be kept at that moment; something that differed at the beginning, perhaps something else,
was seen; and an act done no earlier than the seeing reached what was to be kept, perhaps at another of
the places in `K`, by that same moment. With more than two beginnings, compare each with the first. -/
theorem mustBeInTime [∀ i, DecidableEq (V i)] {P : Process S A} {see : ∀ i, S → V i}
    {src : I → List I} {Touched : I → Prop} [DecidablePred Touched]
    (link : Follows P see src Touched) {C K : List I} {G : Nat → S → Prop}
    (shows : ∀ t s s', Alike see (fun j => j ∈ K) s s' → G t s → G t s')
    {a b : Nat → A} {x y z : Nat → S} {n : Nat} (hx : Runs P a x n) (hy : Runs P b y n)
    (hz : Runs P a z n) (z0 : z 0 = y 0)
    (chooses : ∀ k, k < n → (∀ m, m ≤ k → Alike see (fun j => j ∈ C) (x m) (y m)) → a k = b k)
    (gx : ∀ t, t ≤ n → G t (x t)) (gy : ∀ t, t ≤ n → G t (y t)) : (∀ t, t ≤ n → G t (z t)) ∨
      InTimeFor src Touched C K (fun j => see j (x 0) ≠ see j (y 0)) n := by
  have off := fun (h : Nat → S) t =>
    someDiffers (s := fun i => see i (h t)) (t := fun i => see i (z t)) K
  have look := firstOfDecided (P := fun t => t ≤ n → G t (z t)) (Q := fun t => t ≤ n ∧
      (∃ g, g ∈ K ∧ see g (x t) ≠ see g (z t)) ∧ ∃ g, g ∈ K ∧ see g (y t) ≠ see g (z t)) (fun t =>
    match Nat.lt_or_ge n t with
    | .inl lt => .inl fun le => absurd (Nat.lt_of_lt_of_le lt le) (Nat.lt_irrefl _)
    | .inr le => match off x t with
      | .inl e => .inl fun _ => shows t _ _ e (gx t le)
      | .inr d => match off y t with
        | .inl e => .inl fun _ => shows t _ _ e (gy t le)
        | .inr d' => .inr ⟨le, d, d'⟩) n
  cases look with
  | inl ok => exact .inl fun t le => ok t le le
  | inr h =>
    obtain ⟨t, le, ⟨_, ⟨g, hg, d⟩, ⟨g', hg', d'⟩⟩, _⟩ := h
    -- the same acts, so what bears on `g` was there at the beginning
    have bears : ∃ j, Before src t j g ∧ see j (x 0) ≠ see j (y 0) := by
      cases fromStartOrAct link (hx.first le) (hz.first le) d with
      | inl h => obtain ⟨j, w⟩ := h; exact ⟨j, placesOf w, z0 ▸ w.last⟩
      | inr h => obtain ⟨_, _, _, _, _, _, ne⟩ := h; exact absurd rfl ne
    -- the same beginning, so what tells `y` from `z` was done
    cases fromStartOrAct link (hy.first le) (hz.first le) d' with
    | inl h => obtain ⟨j, w⟩ := h; exact absurd (show see j (y 0) = see j (z 0) by rw [z0]) w.last
    | inr h =>
      obtain ⟨m, k', e, et, way, touched, ne⟩ := h
      have lt : k' < n := Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self k') (Nat.le_add_right _ m)) (et ▸ le)
      -- and it was done because of something seen by then
      cases firstOfDecided (fun k =>
        someDiffers (s := fun i => see i (x k)) (t := fun i => see i (y k)) C) k' with
      | inl h => exact absurd (chooses k' lt h).symm ne
      | inr h =>
        obtain ⟨k, hk, ⟨c, hc, dc⟩, before⟩ := h
        have hkn := Nat.le_trans hk (Nat.le_of_lt lt)
        have seen : ∃ j, Before src k j c ∧ see j (x 0) ≠ see j (y 0) := by
          cases fromStartOrAct link (hx.first hkn) (hy.first hkn) dc with
          | inl h => obtain ⟨j, w⟩ := h; exact ⟨j, placesOf w, w.last⟩
          | inr h =>
            obtain ⟨m₁, l, _, el, _, _, ne⟩ := h
            have ll : l < k := by
              rw [← el]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self l) (Nat.le_add_right _ _)
            exact absurd (chooses l (Nat.lt_of_lt_of_le ll hkn) fun m lm =>
              before m (Nat.lt_of_le_of_lt lm ll)) ne
        subst et
        obtain ⟨j, wj, dj⟩ := seen
        obtain ⟨j', wj', dj'⟩ := bears
        exact .inr ⟨k, k', m, hk, le, ⟨j', g, dj', hg, wj'⟩, ⟨j, c, dj, hc, wj⟩, e, g', touched, hg',
          placesOf way⟩

/-- **Who can still act in time, from the drawing alone.** Some system drawn in the given way, in which
every act can always be done, has two beginnings, alike except at `j`, that are served by acting on what
is seen in `C` and by no single course of acts, if and only if there is a moment by which all three meet:
a way from `j` has reached a place in `C`, an act no earlier than that has a way to a place in `K`
arriving at that moment, and a way from `j` arrives at a place in `K` at the same moment. In the system
built, what was seen at step `k` is acted on at step `k'`, so whoever acts may have to remember it. -/
theorem inTimeIff [DecidableEq I] {src : I → List I} {T : I → Bool} {C K : List I} {j : I} {n : Nat} :
    InTimeFor src (fun i => T i = true) C K (fun i => i = j) n ↔
      ∃ (S : Type u) (W : I → Type) (_ : ∀ i, DecidableEq (W i)) (P : Process S Bool)
        (see : ∀ i, S → W i) (G : Nat → S → Prop) (a b : Nat → Bool) (x y : Nat → S),
        Follows P see src (fun i => T i = true) ∧ (∀ s a, ∃ s', P.step s a s') ∧
        (∀ t s s', Alike see (fun j => j ∈ K) s s' → G t s → G t s') ∧
        (∀ i, i ≠ j → see i (x 0) = see i (y 0)) ∧ Runs P a x n ∧ Runs P b y n ∧
        (∀ k, k < n → (∀ m, m ≤ k → Alike see (fun j => j ∈ C) (x m) (y m)) → a k = b k) ∧
        (∀ t, t ≤ n → G t (x t)) ∧ (∀ t, t ≤ n → G t (y t)) ∧
        ¬ ∃ (c : Nat → Bool) (x' y' : Nat → S), x' 0 = x 0 ∧ y' 0 = y 0 ∧ Runs P c x' n ∧
          Runs P c y' n ∧ ∀ t, t ≤ n → G t (x' t) ∧ G t (y' t) := by
  constructor
  · rintro ⟨k, k', m, le, len, ⟨j₂, g', e₂, hg', wg'⟩, ⟨j₁, c, e₁, hc, wc⟩, d, g, hd, hg, wg⟩
    cases e₁; cases e₂
    -- the one act that counts is at `k'`, and what is asked is that the two marks agree when it arrives
    let x := marked src T (fun k => Nat.beq k k') fun i => (decide (i = j), false)
    let y := marked src T (fun _ => false) fun _ => (false, false)
    have hx : Runs (marks src T) (fun k => Nat.beq k k') x n := markedRuns
    have hy : Runs (marks src T) (fun _ => false) y n := markedRuns
    have lk : k ≤ n := Nat.le_trans le (Nat.le_trans (Nat.le_succ k')
      (Nat.le_trans (Nat.le_add_right _ m) len))
    have xj : (x 0 j).1 = true := decide_eq_true rfl
    have xd : (x (k' + 1) d).2 = true := by
      show ((T d && Nat.beq k' k') || (src d).any fun j => (x k' j).2) = true
      rw [hd, beqSelf]; rfl
    refine ⟨I → Bool × Bool, fun _ => Bool × Bool, fun _ => inferInstance, marks src T, fun i s => s i,
      fun t s => t = k' + 1 + m → (s g).2 = (s g').1, fun k => Nat.beq k k', fun _ => false, x, y,
      marksLinked, fun s a => ⟨_, fun _ => rfl⟩, ?_, ?_, hx, hy, ?_, ?_, ?_, ?_⟩
    · intro t s s' h G e
      have a₁ : s g = s' g := h g hg
      have a₂ : s g' = s' g' := h g' hg'
      rw [← a₁, ← a₂]; exact G e
    · intro i ne
      show (decide (i = j), false) = (false, false)
      rw [decide_eq_false ne]
    · intro l _ h
      show Nat.beq l k' = false
      cases e : Nat.beq l k' with
      | false => rfl
      | true =>
        cases Nat.eq_of_beq_eq_true e
        have same := congrArg Prod.fst (h k le c hc)
        rw [firstOn hx xj lk wc, firstOff hy (fun _ => rfl) lk] at same
        exact same
    · rintro _ _ rfl
      rw [secondOn hx xd len wg, firstOn hx xj len wg']
    · rintro _ _ rfl
      rw [secondOff hy (fun _ => rfl) len, firstOff hy (fun _ => rfl) len]
    · rintro ⟨c, x', y', x0, y0, gox, goy, ok⟩
      have one := (ok _ len).1 rfl
      have two := (ok _ len).2 rfl
      rw [firstOn gox (by rw [x0]; exact xj) len wg'] at one
      rw [firstOff goy (by rw [y0]; exact fun _ => rfl) len,
        ← secondSame gox goy (by rw [x0, y0]; exact fun _ => rfl) len, one] at two
      exact Bool.noConfusion two
  · rintro ⟨S, W, _, P, see, G, a, b, x, y, link, total, shows, only, hx, hy, ch, gx, gy, no⟩
    have back : ∀ i, see i (x 0) ≠ see i (y 0) → i = j := fun i d => match decEq i j with
      | isTrue e => e
      | isFalse ne => absurd (only i ne) d
    -- let the second beginning follow the acts of the first
    obtain ⟨z, z0, hz⟩ := runFrom total a (y 0) n
    obtain ⟨k, k', m, le, len, ⟨j₂, g', d₂, h₂⟩, ⟨j₁, c, d₁, h₁⟩, act⟩ :=
      (mustBeInTime link shows hx hy hz z0 ch gx gy).resolve_left fun gz =>
        no ⟨a, x, z, rfl, z0, hx, hz, fun t le => ⟨gx t le, gz t le⟩⟩
    exact ⟨k, k', m, le, len, ⟨j₂, g', back _ d₂, h₂⟩, ⟨j₁, c, back _ d₁, h₁⟩, act⟩

/-! ## 5. Which drawings fit -/

/-- `j` alone can make a difference to `f`: changing it and nothing else can change the outcome. -/
def Turns {V : Type v} {X : Type w} (f : (I → V) → X) (j : I) : Prop :=
  ∃ s t, (∀ i, i ≠ j → s i = t i) ∧ f s ≠ f t

/-- If finitely many places settle `f` at all, then the places in `J` settle it exactly when `J` includes
every place that alone makes a difference to it. This is `LocalDependence.oneChangeIff` with a message
that shows a place if it is in `J`. -/
theorem settlesIff {V : Type v} {X : Type w} [DecidableEq I] [DecidableEq X] {f : (I → V) → X}
    (finite : ∃ l : List I, ∀ s t, (∀ i, i ∈ l → s i = t i) → f s = f t)
    {J : I → Prop} [DecidablePred J] :
    (∀ s t, (∀ j, J j → s j = t j) → f s = f t) ↔ ∀ j, Turns f j → J j := by
  constructor
  · intro h j ⟨s, t, off, d⟩
    cases (inferInstance : Decidable (J j)) with
    | isTrue i => exact i
    | isFalse o => exact absurd (h s t fun i hi => off i fun e => o (e ▸ hi)) d
  · intro h s t on
    let shown : ∀ _ : I, V → Option V := fun i v => if J i then some v else none
    refine (((oneChangeIff (F := fun s (_ : Unit) => f s) (target := fun _ => f s) shown
      fun _ => finite).mpr ?_ s t fun i => ?_).mp (fun _ => rfl) ()).symm
    · intro i x y off eq ok _
      refine Eq.trans ?_ (ok ())
      cases decEq (f y) (f x) with
      | isTrue e => exact e
      | isFalse d =>
        have hi := h i ⟨y, x, fun k hk => (off k hk).symm, d⟩
        obtain ⟨_, use⟩ := finite
        refine use _ _ fun k _ => ?_
        cases decEq k i with
        | isFalse n => exact (off k n).symm
        | isTrue e =>
          subst e
          have eq : (if J k then some (x k) else none) = (if J k then some (y k) else none) := eq
          rw [if_pos hi, if_pos hi] at eq
          exact (Option.some.inj eq).symm
    · show (if J i then some (s i) else none) = (if J i then some (t i) else none)
      cases (inferInstance : Decidable (J i)) with
      | isTrue j => rw [if_pos j, if_pos j, on i j]
      | isFalse n => rw [if_neg n, if_neg n]

/-- **Which drawings fit.** Let every combination of what places show be a state, and let each place read
from finitely many. The drawings that tell the whole are exactly those with every link along which one
place, changed alone, makes a difference, and with every place where an act does. -/
theorem followsIff {V : Type v} [DecidableEq I] [DecidableEq V] (next : A → (I → V) → I → V)
    (finite : ∀ a i, ∃ l : List I, ∀ s t, (∀ j, j ∈ l → s j = t j) → next a s i = next a t i)
    {src : I → List I} {Touched : I → Prop} [DecidablePred Touched] :
    Follows ⟨fun s a t => ∀ i, t i = next a s i⟩ (V := fun _ => V) (fun i s => s i) src Touched ↔
      (∀ i a j, Turns (fun s => next a s i) j → j ∈ src i) ∧
        ∀ i, (∃ a b s, next a s i ≠ next b s i) → Touched i := by
  have mem : ∀ i, DecidablePred fun j => j ∈ src i := fun i j => Dao.Core.Kernel.FiniteResponse.decideMember j _
  constructor
  · intro link
    refine ⟨fun i a => (settlesIff (J := fun j => j ∈ src i) (finite a i)).mp fun s t h => ?_,
      fun i ⟨a, b, s, d⟩ => ?_⟩
    · exact link i (s := s) (t := t) (a := a) (b := a) (s' := next a s) (t' := next a t)
        (fun _ => rfl) (fun _ => rfl) h fun _ => rfl
    · cases (inferInstance : Decidable (Touched i)) with
      | isTrue h => exact h
      | isFalse h => exact absurd (link i (s := s) (t := s) (a := a) (b := b) (s' := next a s)
          (t' := next b s) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) fun q => absurd q h) d
  · intro ⟨links, acts⟩ i s t a b s' t' hs ht like same
    show s' i = t' i
    rw [hs i, ht i, (settlesIff (J := fun j => j ∈ src i) (finite a i)).mpr (links i a) s t like]
    cases decEq (next a t i) (next b t i) with
    | isTrue e => exact e
    | isFalse d => rw [same (acts i ⟨a, b, t, d⟩)]

/-- **Where places cannot be changed one at a time, there may be no smallest drawing.** One example: a
single value shown at two places. Reading from either tells the whole, and reading from neither does not. -/
theorem eitherAccounts : ∃ (P : Process Bool Unit) (see : Bool → Bool → Bool),
    (∀ b, Follows P (V := fun _ => Bool) see (fun _ => [b]) fun _ => False) ∧
    ¬ Follows P (V := fun _ => Bool) see (fun _ => []) fun _ => False :=
  ⟨⟨fun s _ t => t = s⟩, fun _ s => s,
    fun b _ _ _ _ _ _ _ hs ht h _ => by cases hs; cases ht; exact h b (.head _),
    fun h => Bool.noConfusion (h true (s := true) (t := false) (a := ()) (b := ()) rfl rfl
      (fun _ hj => nomatch hj) fun _ => rfl)⟩

end Dao.Core.Communication.Differences
