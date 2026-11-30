import Becoming.HeldPossible
import Becoming.KeepingWidening
import Becoming.Sampling
import Becoming.Typicality

/-!
# When renewal opens the possible

A course keeps widening exactly when it retains its admissions and kinds arise outside
every finite list arbitrarily late. The forward implication uses decidable activity and
kind equality, finite active covers, and realization of each possible kind. The reverse
uses finite covers of the possible at each step and admission of the kinds that arise.
For a widening held possible, `Reaching.not_reach_of_grows` separates the states.
When an exact census returns within one bound, `Listed.ceasing_of_returning` gives
recurring ceasing.

If equal cumulative records carry later admissions back, counting the record as a
level in `Web.withRecord` makes its stock unbounded. Under the first law,
`Flow.from_rest_or_open_of_carrier_values` then gives arbitrarily late net gifts
from the rest or an open boundary for each duplicate-free family containing it.
A reciprocal swap clocks `RaisedRule` while both exchanging levels stay constant.
Counting its record makes one formation give more than it takes at every step.
-/

namespace Becoming

open Generative

variable {F K : Type}

/-- After every step a formation arises with a kind outside any given finite list. -/
def KindsAriseOutside (p : F → Nat → Prop) (kind : F → K) : Prop :=
  ∀ (ks : List K) (N : Nat), ∃ t a, N ≤ t ∧ kind a ∉ ks ∧ ComesToBe (p a) t

/-- Each possible kind occurs somewhere among the active formations of this course. -/
def RealizesKinds (Q : Nat → K → Prop) (p : F → Nat → Prop) (kind : F → K) : Prop :=
  ∀ n k, Q n k → ∃ s a, p a s ∧ kind a = k

/-- The kind of each arising formation belongs to the possible at some step. -/
def AdmitsArisings (Q : Nat → K → Prop) (p : F → Nat → Prop) (kind : F → K) : Prop :=
  ∀ t a, ComesToBe (p a) t → ∃ s, Q s (kind a)

/-- A retaining and endlessly opening reading of kinds of decidable equality opens,
after any step N, a kind absent at N and outside any prescribed finite list. -/
theorem Reaching.KeepsWidening.opens_outside [DecidableEq K] {Q : Nat → K → Prop}
    (keeps : Reaching.KeepsWidening Q) (ks : List K) (N : Nat) :
    ∃ d k, Q (N + d) k ∧ ¬ Q N k ∧ k ∉ ks := by
  let newAt := fun d k => Q (N + d) k ∧ ¬ Q N k
  have opens : Reaching.KeepsWidening newAt := by
    refine ⟨fun d e k h => ⟨Nat.add_assoc N d e ▸ keeps.1 (N + d) e k h.1, h.2⟩, ?_⟩
    intro d
    obtain ⟨e, k, after, absent⟩ := keeps.2 (N + d)
    exact ⟨e, k, ⟨Nat.add_assoc N d e ▸ after, fun before => absent (keeps.1 N d k before)⟩,
      fun atD => absent atD.1⟩
  obtain ⟨xs, d, len, distinct, holds⟩ := opens.gathers (ks.length + 1)
  cases @search _ (fun k => k ∈ ks) (fun k => decideMem k ks) xs with
  | inl found =>
    obtain ⟨k, mem, outside⟩ := found
    exact ⟨d, k, (holds k mem).1, (holds k mem).2, outside⟩
  | inr all => exact absurd (len ▸ length_le_of_sub distinct all) (Nat.not_succ_le_self _)

/-- Where each snapshot fits in a finite list, no possibility is lost and each arising
kind is possible somewhere, one arising outside each finite list suffices for keeping widening. -/
theorem Reaching.keepsWidening_of_arising_outside {Q : Nat → K → Prop} {p : F → Nat → Prop}
    {kind : F → K} (fresh : ∀ ks : List K, ∃ t a, kind a ∉ ks ∧ ComesToBe (p a) t)
    (finite : ∀ n, ∃ ks : List K, ∀ k, Q n k → k ∈ ks)
    (retain : ∀ n d k, Q n k → Q (n + d) k)
    (admits : AdmitsArisings Q p kind) : Reaching.KeepsWidening Q := by
  refine ⟨retain, ?_⟩
  intro n
  obtain ⟨ks, covers⟩ := finite n
  obtain ⟨t, a, outside, arose⟩ := fresh ks
  obtain ⟨s, hit⟩ := admits t a arose
  exact ⟨s, kind a, Nat.add_comm s n ▸ retain s n _ hit, fun was => outside (covers _ was)⟩

/-- If a formation of a kind satisfying E occurs outside every finite list, one of
those kinds arises after any given N. Decided activity and finite covers at each
time let us exclude every kind that has occurred through N and locate an arising. -/
theorem arising_outside_of_visits {p : F → Nat → Prop} [∀ a t, Decidable (p a t)]
    {l : Nat → List F} {kind : F → K} {E : K → Prop}
    (cover : ∀ t a, p a t → a ∈ l t)
    (visits : ∀ ks : List K, ∃ s a, p a s ∧ kind a ∉ ks ∧ E (kind a))
    (ks : List K) (N : Nat) : ∃ t a, N ≤ t ∧ kind a ∉ ks ∧ ComesToBe (p a) t ∧ E (kind a) := by
  let history := (Undecided.upto (N + 1)).flatMap (fun s => (l s).map kind)
  obtain ⟨s, a, active, outside, property⟩ := visits (ks ++ history)
  have absent (u : Nat) (byN : u ≤ N) : ¬ p a u := fun hit =>
    outside (mem_append_of_right ks (ListTests.mem_flatMap_iff.mpr
      ⟨u, Undecided.mem_upto (Nat.lt_succ_of_le byN), mem_map_of (cover u a hit)⟩))
  have past : N ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge (fun le => absent s le active))
  obtain ⟨t, late, _, arose⟩ := arises_within past (absent N (Nat.le_refl N)) active
  exact ⟨t, a, late, fun inside => outside (mem_append_of_left history inside), arose, property⟩

/-- Suppose each snapshot of the possible and each active population has a finite cover,
activity and kind equality are decidable, each possible kind occurs and each arising kind
is possible somewhere. Then the possible keeps widening exactly when it loses nothing
and formations arise arbitrarily late outside each finite list of kinds. Realization,
activity decisions, kind equality decisions and finite active covers give the forward implication.
Finite snapshot covers and admission of arisings give the reverse implication. -/
theorem Reaching.keepsWidening_iff_kindsAriseOutside [DecidableEq K] {Q : Nat → K → Prop}
    {p : F → Nat → Prop} [∀ a t, Decidable (p a t)] {l : Nat → List F} {kind : F → K}
    (cover : ∀ t a, p a t → a ∈ l t) (finite : ∀ n, ∃ ks : List K, ∀ k, Q n k → k ∈ ks)
    (realizes : RealizesKinds Q p kind) (admits : AdmitsArisings Q p kind) :
    Reaching.KeepsWidening Q ↔
      (∀ n d k, Q n k → Q (n + d) k) ∧ KindsAriseOutside p kind := by
  refine ⟨fun keeps => ⟨keeps.1, ?_⟩, fun ⟨retain, fresh⟩ =>
    keepsWidening_of_arising_outside (fun ks => match fresh ks 0 with
      | ⟨t, a, _, outside, arose⟩ => ⟨t, a, outside, arose⟩) finite retain admits⟩
  intro ks N
  have visits (forbidden : List K) : ∃ s a, p a s ∧ kind a ∉ forbidden ∧ True := by
    obtain ⟨d, k, hit, _, outside⟩ := keeps.opens_outside forbidden 0
    obtain ⟨s, a, active, rfl⟩ := realizes _ _ hit
    exact ⟨s, a, active, outside, trivial⟩
  obtain ⟨t, a, late, outside, arose, _⟩ := arising_outside_of_visits (kind := kind) (E := fun _ => True) cover visits ks N
  exact ⟨t, a, late, outside, arose⟩

variable {S A : Type} {P : Process S A} {Same : S → S → Prop} {adm : S → K → Prop}

/-- If the held possible keeps widening and each possible kind actually occurs, then
outside any finite list a formation arises after any N whose kind is newly possible
relative to N. Its later possibility lies at a state unreachable from N with the part
held. Decided activity locates the arising. A duplicate-free census returning within a fixed
bound is used to deduce recurring ceasing. These conclusions can have different witness steps. -/
theorem Run.renewal_of_held_opening [DecidableEq K] (r : Run P) {p : F → Nat → Prop}
    [∀ a t, Decidable (p a t)] {l : Nat → List F} (listed : Listed p l) {B : Nat}
    (returns : ∀ N, ∃ t, N ≤ t ∧ (l t).length ≤ B) {kind : F → K}
    (realizes : RealizesKinds (fun n => Reaching.PossibleHeld P Same adm (r.state n)) p kind)
    (keeps : Reaching.KeepsWidening (fun n => Reaching.PossibleHeld P Same adm (r.state n))) :
    (∀ (ks : List K) (N : Nat), ∃ t a d, N ≤ t ∧ kind a ∉ ks ∧ ComesToBe (p a) t ∧
      Reaching.PossibleHeld P Same adm (r.state (N + d)) (kind a) ∧
      (¬ Reaching.PossibleHeld P Same adm (r.state N) (kind a)) ∧
      ¬ Reach (Reaching.heldMoves P Same) (r.state N) (r.state (N + d))) ∧
    (∀ N, ∃ t a, N ≤ t ∧ CeasesToBe (p a) t) := by
  refine (fun fresh => And.intro fresh (listed.ceasing_of_returning returns (fun N => ?_))) ?_
  · obtain ⟨t, a, _, late, _, arose, _⟩ := fresh ([] : List K) N
    exact ⟨t, a, late, arose⟩
  · intro ks N
    let Q := fun n => Reaching.PossibleHeld P Same adm (r.state n)
    have visits (forbidden : List K) : ∃ s a, p a s ∧ kind a ∉ forbidden ∧
        ∃ d, Q (N + d) (kind a) ∧ ¬ Q N (kind a) := by
      obtain ⟨d, k, after, before, outside⟩ := keeps.opens_outside forbidden N
      obtain ⟨s, a, active, rfl⟩ := realizes (N + d) k after
      exact ⟨s, a, active, outside, d, after, before⟩
    obtain ⟨t, a, late, outside, arose, d, after, before⟩ :=
      arising_outside_of_visits (kind := kind) (E := fun k => ∃ d, Q (N + d) k ∧ ¬ Q N k)
        (fun t a => ((listed t).2 a).mp) visits ks N
    exact ⟨t, a, d, late, outside, arose, after, before, Reaching.not_reach_of_grows ⟨after, before⟩⟩

end Becoming

/-! ## Reading the active kinds -/

namespace Becoming
namespace KindProfiles

/-- If equal presence bits on a fixed list of kinds carry every later possibility back
to the earlier step of a tail, the chain cannot keep widening. -/
theorem not_keepsWidening_of_kind_profile {K X : Type} (kinds : List K)
    (present : Nat → K → Bool) {Q : Nat → X → Prop} {T : Nat}
    (reads : ∀ s t, T ≤ s → s ≤ t → kinds.map (present s) = kinds.map (present t) →
      ∀ x, Q t x → Q s x) : ¬ Reaching.KeepsWidening Q := by
  intro keeps
  let profiles := Typicality.courses kinds.length
  let read := fun t => kinds.map (present t)
  obtain ⟨steps, _, _, len, _, distinct⟩ :=
    distinct_carrier_values_of_opening (Q := Q) (read := read) (T := T)
      (fun s t _ le x hit => by
        obtain ⟨d, rfl⟩ := Nat.le.dest le
        exact keeps.1 s d x hit)
      (fun s _ => by
        obtain ⟨d, x, hit, absent⟩ := keeps.2 s
        exact ⟨s + d, Nat.le_add_right s d, x, hit, absent⟩)
      reads (profiles.length + 1)
  have short : (steps.map read).length ≤ profiles.length :=
    length_le_of_sub distinct fun _ mem => by
      obtain ⟨t, _, rfl⟩ := preimage_of_mem_map mem
      exact Typicality.mem_courses_iff.mpr (length_map _ _)
  exact Nat.not_succ_le_self profiles.length
    (Nat.le_trans (Nat.le_of_eq ((length_map read steps).trans len).symm) short)

/-- If a widening chain can be read back across equal sets of active kinds, a
formation of a kind outside any given list arises arbitrarily late. Activity and
kind equality are decided, and each step has a list containing exactly the active
formations, in arbitrary order and with any multiplicities. -/
theorem arising_outside_of_kind_profile {F K X : Type} [DecidableEq K]
    {p : F → Nat → Prop} [∀ a t, Decidable (p a t)] (l : Nat → List F) (kind : F → K)
    (listing : ∀ t a, p a t ↔ a ∈ l t) {Q : Nat → X → Prop}
    (reads : ∀ s t, s ≤ t → (∀ k, k ∈ (l s).map kind ↔ k ∈ (l t).map kind) →
      ∀ x, Q t x → Q s x)
    (keeps : Reaching.KeepsWidening Q) : KindsAriseOutside p kind := by
  let active t := (l t).map kind
  have visits (ks : List K) : ∃ t a, p a t ∧ kind a ∉ ks ∧ True := by
    let bits t := ks.map (fun k => (active t).contains k)
    let rest t := (active t).filter (fun k => !(ks.contains k))
    let read t := (bits t, rest t)
    let profiles := (Typicality.courses ks.length).map (fun b => (b, ([] : List K)))
    have bits_at {f g : K → Bool} {k : K} :
        ∀ {l : List K}, l.map f = l.map g → k ∈ l → f k = g k := by
      intro l eq mem
      induction mem with
      | head => exact (List.cons.inj eq).1
      | tail _ _ ih => exact ih (List.cons.inj eq).2
    have same s t (eq : read s = read t) (k : K) : k ∈ active s ↔ k ∈ active t := by
      cases decideMem k ks with
      | isTrue inside =>
        have bit := bits_at (congrArg Prod.fst eq : bits s = bits t) inside
        exact ⟨fun h => ListTests.contains_true_iff.mp
            (bit.symm.trans (ListTests.contains_true_iff.mpr h)),
          fun h => ListTests.contains_true_iff.mp
            (bit.trans (ListTests.contains_true_iff.mpr h))⟩
      | isFalse outside =>
        have atStep (u : Nat) : k ∈ rest u ↔ k ∈ active u :=
          ⟨fun h => (ListTests.mem_filter_iff.mp h).1,
           fun h => ListTests.mem_filter_iff.mpr
             ⟨h, ListTests.not_true_iff.mpr (ListTests.contains_false_iff.mpr outside)⟩⟩
        have residual : rest s = rest t := congrArg Prod.snd eq
        exact ⟨fun h => (atStep t).mp (residual ▸ (atStep s).mpr h),
          fun h => (atStep s).mp (residual.symm ▸ (atStep t).mpr h)⟩
    obtain ⟨steps, _, _, len, _, distinct⟩ :=
      distinct_carrier_values_of_opening (Q := Q) (T := 0) (read := read)
        (fun s t _ le x h => match le_dest le with
          | ⟨d, eq⟩ => eq ▸ keeps.1 s d x h)
        (fun s _ => match keeps.2 s with
          | ⟨d, x, yes, no⟩ => ⟨s + d, Nat.le_add_right s d, x, yes, no⟩)
        (fun s t _ le eq => reads s t le (same s t eq)) (profiles.length + 1)
    cases @search _ (fun k => k ∈ ks) (fun k => decideMem k ks) (steps.flatMap active) with
    | inl found =>
      obtain ⟨k, mem, outside⟩ := found
      obtain ⟨t, inSteps, hit⟩ := ListTests.mem_flatMap_iff.mp mem
      obtain ⟨a, ma, rfl⟩ := preimage_of_mem_map hit
      exact ⟨t, a, (listing t a).mpr ma, outside, trivial⟩
    | inr all =>
      have short : (steps.map read).length ≤ profiles.length :=
        length_le_of_sub distinct fun _ mem => by
          obtain ⟨t, inSteps, rfl⟩ := preimage_of_mem_map mem
          have empty : rest t = [] := by
            cases h : rest t with
            | nil => rfl
            | cons k tail =>
              have head : k ∈ rest t := h.symm ▸ List.Mem.head _
              obtain ⟨hit, outside⟩ := ListTests.mem_filter_iff.mp head
              exact False.elim (ListTests.contains_false_iff.mp (ListTests.not_true_iff.mp outside)
                (all k (ListTests.mem_flatMap_iff.mpr ⟨t, inSteps, hit⟩)))
          exact ListTests.mem_map_iff.mpr ⟨bits t, Typicality.mem_courses_iff.mpr (length_map _ _),
            congrArg (fun l => (bits t, l)) empty.symm⟩
      exact False.elim (Nat.not_succ_le_self profiles.length
        (Nat.le_trans (Nat.le_of_eq ((length_map read steps).trans len).symm) short))
  intro ks N
  obtain ⟨t, a, later, outside, arose, _⟩ := arising_outside_of_visits
    (E := fun _ => True) (fun t a => (listing t a).mp) visits ks N
  exact ⟨t, a, later, outside, arose⟩

namespace Alternating

/-- At time n the only active formation is the Boolean kind at that time. -/
def world : World := World.of Bool Flow.still
  ⟨fun _ _ => 0, fun n b => b = Oscillating.flip n, fun _ _ _ => False,
   fun _ _ _ => 0, fun _ _ _ => False⟩

/-- Holding the active kind means that it is the same at both ends of the move. -/
def Same (s t : Nat) : Prop := Oscillating.flip t = Oscillating.flip s

/-- On the climb, with the active kind held, precisely the numbers through n are possible
at step n, since the sole forward move changes the kind. -/
theorem held_iff (n x : Nat) :
    Reaching.PossibleHeld Climb.process Same Climb.adm n x ↔ x ≤ n := by
  constructor
  · intro ⟨_, ⟨_, trace⟩, hit⟩
    cases trace with
    | nil => exact hit
    | cons held _ =>
      obtain ⟨step, same⟩ := held
      change _ = n + 1 at step
      cases step
      exact False.elim (ListTests.not_ne_self (Oscillating.flip n) same)
  · exact fun le => ⟨n, Reach.refl _ _, le⟩

/-- The climb's possible at a moment, holding its alternating Boolean value. -/
abbrev possibleAt (n : Nat) :=
  Reaching.PossibleHeld Climb.process Same Climb.adm (Climb.course.state n)

/-- For every naming of the two alternating formations by naturals, the climb admits
every arising name and its finite snapshots keep widening. Some possible number is
never realized, and no arising escapes the list of the two names. At moments zero
and two the active names agree, while one is possible only at the latter. -/
theorem two_formations_miss_possible_kinds (kind : Bool → Nat) :
    world.CountedWithin 1 ∧ world.ArisingRecurs ∧ world.CeasingRecurs ∧
    (∀ n, ∃ ks : List Nat, ∀ x, possibleAt n x → x ∈ ks) ∧
    Reaching.KeepsWidening possibleAt ∧
    AdmitsArisings possibleAt (fun b n => world.web.active n b) kind ∧
    (¬ RealizesKinds possibleAt (fun b n => world.web.active n b) kind) ∧
    (¬ KindsAriseOutside (fun b n => world.web.active n b) kind) ∧
    [kind (Oscillating.flip 0)] = [kind (Oscillating.flip 2)] ∧
    possibleAt 2 1 ∧ ¬ possibleAt 0 1 := by
  have counted : world.CountedWithin 1 := by
    refine ⟨fun t => [Oscillating.flip t], fun t => ⟨⟨(fun h => nomatch h), trivial⟩, ?_⟩,
      fun _ => Nat.le_refl 1⟩
    intro b
    change b = Oscillating.flip t ↔ b ∈ [Oscillating.flip t]
    exact ListTests.mem_singleton_iff.symm
  have arises : world.ArisingRecurs := fun n =>
    ⟨n, Oscillating.flip (n + 1), Nat.le_refl n, ListTests.not_ne_self _, rfl⟩
  letI : ∀ t x, Decidable (world.web.active t x) := fun t x => @decEq Bool _ x (Oscillating.flip t)
  let names := [kind false, kind true]
  have named (b : Bool) : kind b ∈ names := by
    cases b
    exact (.head _)
    exact (.tail _ (.head _))
  refine ⟨counted, arises, counted.arising_iff_ceasing.mp arises,
    fun n => ⟨downFrom n, fun x h => mem_downFrom ((held_iff _ x).mp h)⟩, ?_,
    fun _ b _ => ⟨kind b, (held_iff _ _).mpr (Nat.le_refl _)⟩, ?_, ?_, rfl,
    (held_iff _ _).mpr (Nat.le_succ 1),
    fun h => Nat.not_succ_le_zero 0 ((held_iff _ _).mp h)⟩
  · exact ⟨fun n d x h => (held_iff _ x).mpr
        (Nat.le_trans ((held_iff _ x).mp h) (Nat.le_add_right n d)),
      fun n => ⟨1, n + 1, (held_iff _ _).mpr (Nat.le_refl _),
        fun h => Nat.not_succ_le_self n ((held_iff _ _).mp h)⟩⟩
  · intro realizes
    obtain ⟨_, b, _, eq⟩ := realizes (beyond names) (beyond names) ((held_iff _ _).mpr (Nat.le_refl _))
    exact beyond_not_mem names (Eq.subst (motive := fun x => x ∈ names) eq (named b))
  · intro fresh
    obtain ⟨_, b, _, outside, _⟩ := fresh names 0
    exact outside (named b)

end Alternating
end KindProfiles
end Becoming

/-! ## Inclusion of the classes within which courses keep widening -/

namespace Becoming.Reaching

variable {X : Type} {Q R : Nat → X → Prop}

/-- Every class of formations within which R keeps widening is also one within which Q
keeps widening. The classes use the same names throughout both courses. -/
def IncludesWideningClasses (Q R : Nat → X → Prop) : Prop :=
  ∀ U : X → Prop, KeepsWidening (fun n x => R n x ∧ U x) →
    KeepsWidening (fun n x => Q n x ∧ U x)

/-- On courses reading the same type of formations, inclusion of their widening classes
is reflexive and transitive. -/
theorem wideningClasses_preorder :
    (∀ Q : Nat → X → Prop, IncludesWideningClasses Q Q) ∧
    (∀ Q R S : Nat → X → Prop, IncludesWideningClasses Q R → IncludesWideningClasses R S →
      IncludesWideningClasses Q S) :=
  ⟨fun _ _ h => h, fun _ _ _ qr rs U h => qr U (rs U h)⟩

/-- Suppose the first course loses nothing, each of its snapshots lies within some
snapshot of the second, and everything the second ever holds appears in the first.
Then each class within which the second keeps widening also widens on the first. -/
theorem includesWideningClasses_of_snapshots (carries : ∀ n d x, Q n x → Q (n + d) x)
    (snapshots : ∀ n, ∃ m, ∀ x, Q n x → R m x)
    (appears : ∀ t x, R t x → ∃ j, Q j x) : IncludesWideningClasses Q R := by
  intro U keeps
  refine ⟨fun n d x held => ⟨carries n d x held.1, held.2⟩, ?_⟩
  intro n
  obtain ⟨m, covers⟩ := snapshots n
  obtain ⟨d, x, ⟨later, member⟩, earlier⟩ := keeps.2 m
  obtain ⟨j, present⟩ := appears (m + d) x later
  have future : Q (n + j) x := Nat.add_comm j n ▸ carries j n x present
  exact ⟨j, x, ⟨future, member⟩, fun held => earlier ⟨covers x held.1, held.2⟩⟩

/-- If Q keeps widening and all R holds after N was there at N, R has no widening class
and Q has at least the class of all formations. Hence the inclusion is strict. -/
theorem includesWideningClasses_over_stopped {N : Nat} (keeps : KeepsWidening Q)
    (stops : ∀ d x, R (N + d) x → R N x) :
    IncludesWideningClasses Q R ∧ ¬ IncludesWideningClasses R Q := by
  have stopped (U : X → Prop) : ¬ KeepsWidening (fun n x => R n x ∧ U x) := by
    intro opens
    obtain ⟨d, x, held, absent⟩ := opens.2 N
    exact absent ⟨stops d x held.1, held.2⟩
  refine ⟨fun U opens => (stopped U opens).elim, ?_⟩
  intro back
  apply stopped (fun _ => True)
  apply back
  refine ⟨fun n d x held => ⟨keeps.1 n d x held.1, trivial⟩, ?_⟩
  intro n
  obtain ⟨d, x, held, absent⟩ := keeps.2 n
  exact ⟨d, x, ⟨held, trivial⟩, fun earlier => absent earlier.1⟩

end Becoming.Reaching

namespace Becoming.WiderNow.Full

/-- The stationary course admitting all numbers strictly widens the climb's range at
matching offsets. The climb has strictly more widening classes on the same admissions. -/
theorem wideningClasses_reverse_range :
    (course none).RangeWidens adm (course (some 0)) ∧
    Reaching.IncludesWideningClasses (fun n => adm ((course (some 0)).state n))
      (fun n => adm ((course none).state n)) ∧
    ¬ Reaching.IncludesWideningClasses (fun n => adm ((course none).state n))
      (fun n => adm ((course (some 0)).state n)) :=
  ⟨⟨fun _ _ _ => trivial, 0, 1, trivial, Nat.not_succ_le_self 0⟩,
   Reaching.includesWideningClasses_over_stopped (N := 0) not_silent.1
     (fun _ _ _ => trivial)⟩

end Becoming.WiderNow.Full

/-! # Five courses testing the premises for renewal to open the possible -/

namespace Becoming.OpeningCases

inductive Course where
  | losing | allPossible | silent | oneKind | accumulating

/-- The held reading respectively sees today's name, all names, zero, or the names through today. -/
def reading : Course → Nat → Nat → Prop
  | .losing, t, k => k = t
  | .allPossible, _, _ => True
  | .silent, _, k => k = 0
  | .oneKind, t, k | .accumulating, t, k => k ≤ t

/-- In the accumulating course every earlier formation persists. In the others it lasts one step. -/
def active : Course → Nat → Nat → Prop
  | .accumulating, a, t => a ≤ t
  | .losing, a, t | .allPossible, a, t | .silent, a, t | .oneKind, a, t => a = t

def census : Course → Nat → List Nat
  | .accumulating, t => downFrom t
  | .losing, t | .allPossible, t | .silent, t | .oneKind, t => [t]

def kind : Course → Nat → Nat
  | .oneKind, _ => 0
  | .losing, a | .allPossible, a | .silent, a | .accumulating, a => a

instance active_decided (c : Course) (a t : Nat) : Decidable (active c a t) := by
  cases c <;> first | exact Nat.decEq a t | exact Nat.decLe a t

/-- On the successor course, holding its state fixed makes each of the five readings exactly
the held possible. No further hypotheses. -/
theorem held_iff (c : Course) (n k : Nat) :
    Reaching.PossibleHeld Climb.process Eq (reading c) (Climb.course.state n) k ↔ reading c n k :=
  ⟨fun ⟨s, reach, yes⟩ =>
    have same : Climb.course.state n = s := reach.same_of_heldMoves ⟨Eq.refl, Eq.symm, Eq.trans⟩
    Eq.subst (motive := fun t => reading c t k) same.symm yes,
   fun yes => ⟨n, Reach.refl _ _, yes⟩⟩

/-- On the losing course fresh kinds arise, but retention fails, so both sides of the
equivalence fail. The all-possible and silent readings retain admissions and have fresh
arisings without widening. The one-kind reading widens without fresh kinds. In accretion
the possible widens and fresh kinds arise without ceasing. Each case checks the other
premises of the implication it tests. -/
theorem five_cases (c : Course) :
    Listed (active c) (census c) ∧
    (c ≠ .accumulating → ∀ t, (census c t).length ≤ 1) ∧
    (c ≠ .losing → ∀ n d k, reading c n k → reading c (n + d) k) ∧
    (c ≠ .allPossible → ∀ n, ∃ ks : List Nat, ∀ k, reading c n k → k ∈ ks) ∧
    (c ≠ .oneKind → RealizesKinds (reading c) (active c) (kind c)) ∧
    (c ≠ .silent → AdmitsArisings (reading c) (active c) (kind c)) ∧
    (match c with
     | .oneKind => Reaching.KeepsWidening (reading c) ∧ ¬ KindsAriseOutside (active c) (kind c)
     | .accumulating => Reaching.KeepsWidening (reading c) ∧ KindsAriseOutside (active c) (kind c) ∧
         ∀ t a, ¬ CeasesToBe (active c a) t
     | .losing | .allPossible | .silent =>
         KindsAriseOutside (active c) (kind c) ∧ ¬ Reaching.KeepsWidening (reading c)) := by
  have rises : Reaching.KeepsWidening (fun n (k : Nat) => k ≤ n) :=
    ⟨fun n d _ yes => Nat.le_trans yes (Nat.le_add_right n d),
     fun n => ⟨1, n + 1, Nat.le_refl _, Nat.not_succ_le_self n⟩⟩
  have escapes (ks : List Nat) (N : Nat) :
      ∃ t, N ≤ t ∧ t + 1 ∉ ks :=
    ⟨N + beyond ks, Nat.le_add_right _ _, fun mem =>
      Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_add_left _ _)) (lt_beyond mem)⟩
  have freshSingle : KindsAriseOutside (fun a t : Nat => a = t) id :=
    fun ks N => match escapes ks N with
      | ⟨t, later, outside⟩ => ⟨t, t + 1, later, outside, Nat.succ_ne_self _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases c <;> first
      | exact Procession.census
      | exact fun t => ⟨distinct_downFrom t, fun _ => ⟨mem_downFrom, le_of_mem_downFrom⟩⟩
  · intro other t
    cases c <;> first | exact Nat.le_refl 1 | exact absurd rfl other
  · intro other n d k yes
    cases c <;> first
      | exact absurd rfl other
      | exact yes
      | exact Nat.le_trans yes (Nat.le_add_right _ _)
  · intro other n
    cases c <;> first
      | exact absurd rfl other
      | exact ⟨[n], fun _ eq => ListTests.mem_singleton_iff.mpr eq⟩
      | exact ⟨[0], fun _ eq => ListTests.mem_singleton_iff.mpr eq⟩
      | exact ⟨downFrom n, fun _ le => mem_downFrom le⟩
  · intro other n k yes
    cases c <;> first
      | exact absurd rfl other
      | exact ⟨k, k, rfl, rfl⟩
      | exact ⟨k, k, Nat.le_refl _, rfl⟩
  · intro other t a arises
    cases c <;> first
      | exact absurd rfl other
      | exact ⟨a, rfl⟩
      | exact ⟨0, trivial⟩
      | exact ⟨a, Nat.le_refl _⟩
      | exact ⟨0, Nat.zero_le _⟩
  · cases c with
    | losing => exact ⟨freshSingle, fun keeps => Nat.noConfusion (show (0 : Nat) = 1 from keeps.1 0 1 0 rfl)⟩
    | allPossible => exact ⟨freshSingle, fun keeps =>
        match keeps.2 0 with | ⟨_, _, _, absent⟩ => absent trivial⟩
    | silent => exact ⟨freshSingle, fun keeps =>
        match keeps.2 0 with | ⟨_, _, same, absent⟩ => absent same⟩
    | oneKind => exact ⟨rises, fun fresh =>
        match fresh [0] 0 with | ⟨_, _, _, out, _⟩ => out (.head _)⟩
    | accumulating => exact ⟨rises, fun ks N => match escapes ks N with
        | ⟨t, later, outside⟩ => ⟨t, t + 1, later, outside, Nat.not_succ_le_self _, Nat.le_refl _⟩,
        fun _ _ ceases => ceases.2 (Nat.le_succ_of_le ceases.1)⟩

/-- With every natural name always active, each growing finite prefix is realized,
and every arising kind is admitted. No finite list even covers the active names at
a single time, and no name arises. This witnesses the finite-cover premise. -/
theorem always_active :
    Reaching.KeepsWidening (reading .accumulating) ∧
    RealizesKinds (reading .accumulating) (fun _ _ : Nat => True) id ∧
    (∀ n, ∃ ks : List Nat, ∀ k, reading .accumulating n k → k ∈ ks) ∧
    AdmitsArisings (reading .accumulating) (fun _ _ : Nat => True) id ∧
    (∀ t : Nat, ¬ ∃ xs : List Nat, ∀ a, (fun _ _ : Nat => True) a t → a ∈ xs) ∧
    ∀ a t : Nat, ¬ ComesToBe ((fun _ _ : Nat => True) a) t :=
  ⟨(five_cases .accumulating).2.2.2.2.2.2.1,
   fun _ k _ => ⟨0, k, trivial, rfl⟩,
   fun n => ⟨downFrom n, fun _ le => mem_downFrom le⟩,
   fun _ _ arises => (arises.1 trivial).elim,
   fun _ ⟨xs, cover⟩ => beyond_not_mem xs (cover _ trivial),
   fun _ _ arises => arises.1 trivial⟩

end Becoming.OpeningCases

/-! ## Counting the record as a level -/

namespace Becoming

/-- Suppose admissions persist on the tail from T, every snapshot is later exceeded, and
equal cumulative records carry later admissions back. Count that record as the new level
of `W.withRecord L ρ`. The record exceeds every bound and rises at arbitrarily late steps.
For any gainless flow on these levels and any duplicate-free finite family containing the
record, a net gift from the rest or failure of boundary closure occurs arbitrarily late.
The family can contain any other conditions, whose levels may fall as well as rise. -/
theorem Flow.counted_record_of_opening {F C X : Type} (W : Web F C) (L : Flow F C)
    (ρ : Nat → F → Nat) {T : Nat} {Q : Nat → X → Prop}
    (retain : ∀ s t, T ≤ s → s ≤ t → ∀ x, Q s x → Q t x)
    (opens : ∀ s, T ≤ s → ∃ t, s ≤ t ∧ ∃ x, Q t x ∧ ¬ Q s x)
    (reads : ∀ s t, T ≤ s → s ≤ t → L.recorded ρ s = L.recorded ρ t →
      ∀ x, Q t x → Q s x) :
    (∀ K M, ∃ t, M ≤ t ∧ K < L.recorded ρ t) ∧
    (∀ M, ∃ t, M ≤ t ∧ L.recorded ρ t < L.recorded ρ (t + 1)) ∧
    ∀ (G : Flow F (Option C)) (cs : List (Option C)), none ∈ cs → Distinct cs →
      G.Gainless → ∀ M, ∃ t, M ≤ t ∧
        ((G.withImbalance (W.withRecord L ρ)).NetGiver cs t none ∨ ¬ G.ClosedAt cs t) := by
  let counted := W.withRecord L ρ
  have values (cs : List (Option C)) (member : none ∈ cs) :
      UnboundedCarrierValues (counted.config cs) :=
    .of_distinct_steps (distinct_carrier_values_of_opening retain opens
      (fun s t tail later same => reads s t tail later (counted.level_of_config same member)))
  have singleton := values [none] (.head [])
  exact ⟨Web.stock_unbounded_of_carrier_values singleton, Web.stock_rises_of_carrier_values singleton,
    fun _ cs member distinct gainless =>
      Flow.from_rest_or_open_of_carrier_values (values cs member) gainless distinct⟩

/-- Suppose admissions persist and keep opening on a tail, and equal cumulative records
carry later admissions back. If a duplicate-free finite family containing the record
balances and stays closed from some time on, arbitrarily late a participating formation
gives it more than it takes. These steps witness failure of the first law. -/
theorem Flow.closed_counted_record_breaks_first_law {F C X : Type} (W : Web F C) (L : Flow F C)
    (ρ : Nat → F → Nat) {T : Nat} {Q : Nat → X → Prop}
    (retain : ∀ s t, T ≤ s → s ≤ t → ∀ x, Q s x → Q t x)
    (opens : ∀ s, T ≤ s → ∃ t, s ≤ t ∧ ∃ x, Q t x ∧ ¬ Q s x)
    (reads : ∀ s t, T ≤ s → s ≤ t → L.recorded ρ s = L.recorded ρ t →
      ∀ x, Q t x → Q s x)
    (G : Flow F (Option C)) {cs : List (Option C)} (member : none ∈ cs) (distinct : Distinct cs)
    {S : Nat} (balances : ∀ t, S ≤ t → G.BalancesOn (W.withRecord L ρ) cs t)
    (closed : ∀ t, S ≤ t → G.ClosedAt cs t) :
    (∀ M, ∃ t, M ≤ t ∧ G.ClosedAt cs t ∧ ∃ f, G.NetGiver cs t f) ∧ ¬ G.Gainless := by
  let counted := W.withRecord L ρ
  have unbounded := (counted_record_of_opening W L ρ retain opens reads).1
  have gives (M : Nat) : ∃ t, M ≤ t ∧ G.ClosedAt cs t ∧ ∃ f, G.NetGiver cs t f := by
    obtain ⟨u, later, above⟩ := unbounded (counted.stock cs (M + S)) (M + S)
    have higher : counted.stock cs (M + S) < counted.stock cs u :=
      Nat.lt_of_lt_of_le above (le_total_of_mem (q := counted.level u) member)
    obtain ⟨t, from_, _, rise⟩ := rises_between (q := counted.stock cs) later higher
    have past := Nat.le_trans (Nat.le_add_left S M) from_
    exact ⟨t, Nat.le_trans (Nat.le_add_right M S) from_, closed t past,
      (rise_given (L := G) rise).resolve_left (balances t past).rest_not_netGiver⟩
  exact ⟨gives, fun law => match gives 0 with
    | ⟨t, _, inside, f, present, over⟩ => Nat.not_le_of_gt over (law cs t distinct inside f present)⟩

end Becoming

/-! ## A reciprocal exchange clocks the raised rule -/

namespace Becoming.RecordedExchange

open Generative

/-- The two exchanging sides. The ambient condition `none` is outside the family. -/
def sides : List (Option Bool) := [some false, some true]

/-- The two sides simultaneously send one unit each to the other. -/
def swap : Exchange (Option Bool) :=
  ⟨sides, fun f => Passing.at_ (f.getD false),
    fun f => Passing.at_ (!(f.getD false))⟩

/-- The course with constant level one, own-condition need one, and a reciprocal swap
at every step. The record is uncounted in these levels. -/
def world : World :=
  ⟨Option Bool, ⟨fun _ => ⟨fun _ => 1, fun _ => True, fun f c => f = c,
    fun _ _ => 1, fun f c => f = c⟩, fun _ => swap, fun _ => trivial⟩⟩

/-- Clock the stock raised rule by cumulative uptake from c. Uptake zero keeps the
rule; uptake one raises it. The queried position stays zero along this run. -/
def clockedCourse (w : World) (c : w.Relatum) (one : ∀ t, w.flow.taken t c ≤ 1) :
    Run RaisedRule.process where
  state t := RaisedRule.course.state (w.flow.recorded (fun s f => w.flow.take s f c) t)
  act _ := ()
  step t := by
    let count := w.flow.recorded (fun s f => w.flow.take s f c)
    have next : count (t + 1) = count t + w.flow.taken t c :=
      w.flow.recorded_succ _ t
    cases Nat.eq_zero_or_pos (w.flow.taken t c) with
    | inl zero => exact Or.inr ⟨next.trans (congrArg (count t + ·) zero), Nat.zero_le _⟩
    | inr pos => exact Or.inl ⟨next.trans (congrArg (count t + ·) (Nat.le_antisymm (one t) pos)), rfl⟩

/-- The record writes each participating formation's uptake from the first side. -/
def writes (t : Nat) (f : Option Bool) : Nat :=
  world.flow.take t f (some false)

/-- The recorded amount in the swapping world. -/
def recordAt (t : Nat) : Nat := world.flow.recorded writes t

/-- RaisedRule run at the exchange clock, along which the position is zero. -/
def course : Run RaisedRule.process := clockedCourse world (some false) (fun _ => Nat.le_refl 1)

/-- The held possible of RaisedRule at the actual exchange clock. -/
def possibleAt (t : Nat) : Nat → Prop :=
  Reaching.PossibleHeld RaisedRule.process RaisedRule.Same RaisedRule.adm (course.state t)

/-- On the swapping course the queries possible with the rule held are exactly the
indices through cumulative first-side uptake: RaisedRule.held_iff at that clock. -/
theorem possible_iff (t x : Nat) : possibleAt t x ↔ x ≤ recordAt t :=
  RaisedRule.held_iff (recordAt t) x

/-- Every clocked course advances its rule by actual uptake. In this reciprocal swap
the stock held possible keeps widening while the uncounted levels stay at one.
The proper pair is closed, balanced, and receives no net rest gift under the first law.
Its configuration repeats across an opening and cannot read its exchange history. -/
theorem opening_on_record :
    (∀ (w : World) (c : w.Relatum) (one : ∀ t, w.flow.taken t c ≤ 1) t,
      ((clockedCourse w c one).state (t + 1)).1 =
        ((clockedCourse w c one).state t).1 + w.flow.taken t c) ∧
    Reaching.KeepsWidening possibleAt ∧
    (∀ t, (course.state t).2 = 0) ∧
    (∀ t c, world.web.level t c = 1) ∧
    (∀ t b, some b ∈ world.flow.present t ∧
      world.flow.take t (some b) (some b) = 1 ∧
      world.flow.give t (some b) (some (!b)) = 1) ∧
    (world.web.config sides 0 = world.web.config sides 1 ∧
      possibleAt 1 1 ∧ ¬ possibleAt 0 1) ∧
    world.flow.Gainless ∧ Distinct sides ∧ none ∉ sides ∧
    world.flow.Balances world.web ∧
    (∀ t, world.flow.ClosedAt sides t ∧
      ¬ (world.flow.withImbalance world.web).NetGiver sides t none) ∧
    ¬ world.flow.CarriesHistory world.web sides 0 := by
  have clock (n : Nat) : recordAt n = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact (world.flow.recorded_succ writes n).trans (congrArg Nat.succ ih)
  have toStock (t : Nat) : course.state t = RaisedRule.course.state t :=
    congrArg RaisedRule.course.state (clock t)
  have balanced : world.flow.Balances world.web := fun t c => by
    change Option Bool at c
    cases c with
    | none => rfl
    | some b => cases b <;> rfl
  have conserving : world.flow.Conserving := fun _ _ distinct closed f present =>
    (Passing.total_at distinct (Passing.holds_side fun c out => (closed f present c out).2)).trans
      (Passing.total_at distinct (Passing.holds_side fun c out => (closed f present c out).1)).symm
  have listed (b : Bool) : some b ∈ sides := by
    cases b with
    | false => exact .head _
    | true => exact .tail _ (.head _)
  have distinct : Distinct sides :=
    ⟨fun h => Bool.noConfusion (Option.some.inj (ListTests.mem_singleton_iff.mp h)),
      (fun h => nomatch h), trivial⟩
  have outside : none ∉ sides := fun h => match h with
    | .tail _ (.tail _ no) => nomatch no
  have closed (t : Nat) : world.flow.ClosedAt sides t := fun f _ c out =>
    match c with
    | none => ⟨rfl, rfl⟩
    | some b => absurd (listed b) out
  have atClock (t x : Nat) : possibleAt t x ↔
      Reaching.PossibleHeld RaisedRule.process RaisedRule.Same RaisedRule.adm (RaisedRule.course.state t) x := by
    unfold possibleAt
    rw [toStock t]
  refine ⟨fun w c _ t => w.flow.recorded_succ (fun s f => w.flow.take s f c) t,
    ?_, fun _ => rfl, fun _ _ => rfl, ?_,
    ⟨rfl, (possible_iff 1 1).mpr (Nat.le_refl 1),
      fun h => Nat.not_succ_le_zero 0 ((possible_iff 0 1).mp h)⟩,
    conserving.gainless, distinct, outside, balanced, fun t => ⟨closed t, (balanced.on sides t).rest_not_netGiver⟩,
    Flow.uncarried_of_bounded (K := 2) (fun _ _ => Nat.le_refl 2)
      (fun M => ⟨M, Nat.le_refl _, Nat.succ_pos 1⟩)⟩
  · have keeps := RaisedRule.held_keeps_widening
    refine ⟨fun t d x hit => (atClock (t + d) x).mpr (keeps.1 t d x ((atClock t x).mp hit)), ?_⟩
    intro t
    obtain ⟨d, x, later, new⟩ := keeps.2 t
    exact ⟨d, x, (atClock (t + d) x).mpr later, fun hit => new ((atClock t x).mp hit)⟩
  · intro t b
    cases b with
    | false => exact ⟨.head _, rfl, rfl⟩
    | true => exact ⟨.tail _ (.head _), rfl, rfl⟩

/-- Add the first side's cumulative uptake to the two sides of the swap. -/
def countedSides : List (Option (Option Bool)) := none :: sides.map some

/-- Count the swap's record as a level. It exceeds every bound and rises arbitrarily
late. The counted family stays balanced and closed. At every step the first formation
gives two units (one to the other side and one to the record) from its one unit taken,
so the flow with these writes violates the first law. -/
theorem counted_swap :
    let W := world.web.withRecord world.flow writes
    let G := world.flow.withRecord writes
    (∀ K M, ∃ t, M ≤ t ∧ K < W.level t none) ∧
    (∀ M, ∃ t, M ≤ t ∧ W.level t none < W.level (t + 1) none) ∧
    G.Balances W ∧ (∀ t, G.ClosedAt countedSides t) ∧
    (∀ t, G.NetGiver countedSides t (some false)) ∧ ¬ G.Gainless := by
  obtain ⟨_, widens, _, _, _, _, _, distinct, _, balanced, closed, _⟩ := opening_on_record
  have counted := Flow.counted_record_of_opening world.web world.flow writes
    (T := 0) (Q := possibleAt)
    (fun s _ _ later x hit => match le_dest later with
      | ⟨d, eq⟩ => eq ▸ widens.1 s d x hit)
    (fun s _ => match widens.2 s with
      | ⟨d, fresh⟩ => ⟨s + d, Nat.le_add_right s d, fresh⟩)
    (fun s t _ _ same x hit => (possible_iff s x).mpr
      (Nat.le_trans ((possible_iff t x).mp hit) (Nat.le_of_eq same.symm)))
  have net (t : Nat) : (world.flow.withRecord writes).NetGiver countedSides t (some false) :=
    ⟨.head _, Nat.lt_succ_self 1⟩
  have shut (t : Nat) : (world.flow.withRecord writes).ClosedAt countedSides t :=
    Flow.closedAt_withRecord.mpr (closed t).1
  have bal := (Flow.balances_withRecord (ρ := writes)).mp balanced
  refine ⟨counted.1, counted.2.1, bal, shut, net, fun first => ?_⟩
  obtain ⟨t, _, rest | boundary⟩ := counted.2.2 _ countedSides (.head _)
    (distinct_withRecord distinct) first 0
  · exact (bal.on countedSides t).rest_not_netGiver rest
  · exact boundary (shut t)

end Becoming.RecordedExchange
