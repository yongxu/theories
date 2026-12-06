import Becoming.OneEndWhateverOrder
import Becoming.CoreHelpers

/-!
# The order of exchanges completed: normal form, census, least footprint

`Becoming.Order` read the order of a world's exchanges off a footprint: two consecutive exchanges
not joined commute (`Footprinted.commute`), the order `Precedes` of joined exchanges is kept
(`reorder_precedes`), and the renumberings reached are exactly those keeping it (`sorts_iff`). This
module completes three things it left open: a canonical arrangement of the exchanges of a stretch
(a normal form) and exactly the decision it needs, the census along reordering, and the footprint
read off the world.

* **Commuting by a relation.** `Commutes J ts`: each commutation of the list takes two consecutive
  steps a relation `J` does not join, `J` read in the arrangement as it then stands. A world's
  commutations are those of the relation its footprint joins (`Footprinted.independent_iff_commutes`).
  For any symmetric relation the bubble sort of `Becoming.Order` runs unchanged (`sorts_by`,
  `sorts_by_iff`): the renumberings reached are exactly those keeping the order the relation gives
  (`KeepsOrder`, which for `Joined` is `Footprinted.Keeps`).
* **Arrangements of a stretch.** An arrangement takes each exchange of the stretch of `m` steps
  from `S` to a step of it (`Reindexes S m π σ`; commutations within the stretch are such,
  `reindexes_of_within`). The exchanges are named by the numbers `π` arranges, and joining is read
  between named exchanges. `Rearranges joined S m π σ π'`: `π'` is reached from `(π, σ)` by
  commutations within the stretch, each of two consecutive exchanges not joined as the arrangement
  then stands. `Orients joined S m π π'`: `π'` takes every two joined exchanges in the order `π` does.
  - **Mazurkiewicz's theorem, with no decision** (`rearranges_iff`): with joining symmetric, one
    arrangement is reached from another exactly where the two orient every joined pair alike. So
    reaching is an equivalence (`Rearranges.symm`, `Rearranges.trans`). From the arrangement a world
    is in, the arrangements reached are its reorderings (`Footprinted.rearranges_iff_independent`,
    `Footprinted.keeps_iff_orients`).
* **The lexicographic normal form.** Given a decision `apart` of apartness on the stretch
  (`DecidesApart`: for two different exchanges of it, `apart i j = true` exactly where they are not
  joined), the sort `normalSteps` fills the steps from `S` in turn: at each it brings forward, past
  exchanges not joined to it, the least-named exchange free from there (`freeAt`, `normalPick`; the
  exchange already there is free, `pick_spec`). `normalForm` is where the sort takes each exchange.
  - It is an arrangement reached from the given one (`normalForm_reindexes`,
    `normalForm_rearranges`), and it depends only on the order of joined exchanges: arrangements
    orienting joined pairs alike have the same exchange free at each stage (`free_transfer`), so the
    same sort result (`normalSteps_agree`, `normalForm_agree`).
  - **The normal form theorem** (`normalForm_iff`): with joining symmetric and apartness decided,
    two arrangements are reached from each other exactly where they have the same normal form. It is
    its own normal form (`normalForm_normal`), and it is lexicographically least among the
    arrangements reached: at the first step where it differs from one, it holds the lesser-named
    exchange (`normalForm_least`).
  - Three exchanges with the first and last joined (`Triple`): last to first, the normal form is
    middle, last, first (`Triple.reversed_normal`); first to last, it is that order
    (`Triple.identity_normal`); so the two orders are not reached from each other
    (`Triple.not_rearranged`).
* **Exactly the decision needed.** A complete invariant of arrangements (`CompleteInvariant`: a
  function of arrangements agreeing on two exactly where they are reached from each other) exists
  exactly where apartness is decided on the stretch (`complete_iff`): the normal form is one given
  the decision (`normalForm_complete`), and any one decides apartness of every two exchanges, by
  comparing the two ways of taking them side by side (`pair_rearranges`, `decides_of_complete`).
  Apartness, not joining, is what is decided: joining is then decided only up to its double
  negation, which is all the normal form uses.
* **The normal form of a world.** `Footprinted.normalize` commutes, two exchanges not joined at a
  time, a world's exchanges over a stretch into their normal form. It meets every premise exactly
  where the world does and keeps the order (`normalize_premises`, `normalize_precedes`). A
  reordering is determined by its arrangement (`Footprinted.reorder_determined`: two reorderings by
  commutations not joined taking each exchange to the same step take the same exchanges and show
  every relatum alike over the stretch), so **every reordering has the world's normal form**
  (`Footprinted.normalize_reorder`): reorder in any way, normalize with each exchange named by the
  step it held in the world, and the world reached agrees over the stretch with the world's own
  normal form.
* **The census along reordering.** A census carries along every commutation, joined or not, split
  or not (`Web.commute_census`, `Web.commute_standingCensus`, `World.commute_counted`): what is
  active, or stands, between the two steps is listed by keeping one side of the census before them
  and the other side of the census after them (`listed_splice`). Where the sides split the two steps
  it carries back (`Web.commute_census_back`, `World.commute_counted_iff`). So along every
  `Reorders`, joined or not, the web reached has a census of what is active, and of what stands,
  exactly where the web has one (`Reorders.census`); commuting a world's exchanges in any way keeps
  a census (`Footprinted.counted_reorder`, `Footprinted.standing_reorder`), and commuting exchanges
  not joined keeps it both ways (`Footprinted.reorder_census`). With `World.withoutIdle_counted`,
  neither removing idle steps nor reordering changes whether a world is counted.
* **The least footprint.** Where idleness is decided (`DecidesIdle`: at each step, whether a
  relatum takes no part in its exchange and is unmoved across it), the footprint touching each
  relatum not idle (`Footprinted.least`, `least_touch_iff`) contains the exchanges
  (`least_contains`) and is least: every containing footprint touches what it touches
  (`least_le`). So it joins least and orders least: its `Joined` and `Precedes` are contained in
  those of every containing footprint (`least_joined`, `least_precedes`), and every renumbering
  reached under a containing footprint is reached under it (`least_keeps`).
  - **The boundary** (`least_exists_iff`): with equality of relata decided, a least containing
    footprint exists exactly where idleness is decided; and since taking part is then decided,
    exactly where being unmoved is decided for the relata taking no part (`decidesIdle_iff`).

Reading (the AI's, adopted on Ren's delegation of 15 October 2026, DELEGATED-CHOICES D30): the order
of exchanges is an object of its own. Which arrangements of a stretch are the same course of change
is fixed by the order of joined exchanges alone, with no decision; picking one arrangement to stand
for each, a normal form, needs exactly that apartness be decided, and names for the exchanges.
Counting what is active or stands does not depend on the order at all. Read off the world, the order
is least where idleness is decided, and then it is the world's own rather than a footprint's.

Not shown: a normal form without names. The normal form is canonical relative to the names of the
exchanges, here the steps of one arrangement (`Footprinted.normalize_reorder` names each exchange by
the step it held in the world); a normal form read off the exchanges alone is not addressed. The Foata
normal form (steps of exchanges taken together) is not given. A normal form over an unbounded
run. Without idleness decided no least footprint is constructed; that it is then not constructible
is the equivalence, not a witness world. The sides of `Reorders` remain given. No ethical
predicate, ranking or axiom occurs.
-/

namespace Becoming

/-! ## Booleans, excess and searching -/

/-- Where `a ≤ b`, `a` with the excess of `b` over it is `b`. -/
theorem add_excess_of_le {a b : Nat} (le : a ≤ b) : a + excess b a = b :=
  (excess_balance a b).trans
    (congrArg (b + ·) (eq_zero_of_not_pos fun pos => Nat.not_lt_of_le le (excess_pos.mp pos)))

/-- The first number from `a`, among the next `n`, at which `P` holds; `a + n` where none does. -/
def firstWhere (P : Nat → Bool) : Nat → Nat → Nat
  | a, 0 => a
  | a, n + 1 => cond (P a) a (firstWhere P (a + 1) n)

theorem firstWhere_ge (P : Nat → Bool) : ∀ (a n : Nat), a ≤ firstWhere P a n
  | _, 0 => Nat.le_refl _
  | a, n + 1 => match h : P a with
    | true => Nat.le_of_eq (cond_of_true (x := a) (y := firstWhere P (a + 1) n) h).symm
    | false => Nat.le_trans (Nat.le_succ a) (Nat.le_trans (firstWhere_ge P (a + 1) n)
        (Nat.le_of_eq (cond_of_false (x := a) (y := firstWhere P (a + 1) n) h).symm))

/-- Before the first, `P` fails. -/
theorem firstWhere_before (P : Nat → Bool) : ∀ (a n j : Nat), a ≤ j → j < firstWhere P a n →
    P j = false
  | _, 0, _, from_, below => absurd below (Nat.not_lt_of_le from_)
  | a, n + 1, j, from_, below => match h : P a with
    | true => absurd (Nat.lt_of_lt_of_le below
        (Nat.le_of_eq (cond_of_true (x := a) (y := firstWhere P (a + 1) n) h)))
        (Nat.not_lt_of_le from_)
    | false => match Nat.decEq j a with
      | .isTrue same => Eq.subst (motive := fun k => P k = false) same.symm h
      | .isFalse other => firstWhere_before P (a + 1) n j
          (Nat.succ_le_of_lt (lt_of_le_ne from_ fun e => other e.symm))
          (Nat.lt_of_lt_of_le below
            (Nat.le_of_eq (cond_of_false (x := a) (y := firstWhere P (a + 1) n) h)))

/-- Where `P` holds somewhere among the `n` numbers from `a`, the first is no later and `P`
holds there. -/
theorem firstWhere_found (P : Nat → Bool) : ∀ (a n i : Nat), a ≤ i → i < a + n → P i = true →
    firstWhere P a n ≤ i ∧ P (firstWhere P a n) = true
  | _, 0, _, from_, below, _ => absurd below (Nat.not_lt_of_le from_)
  | a, n + 1, i, from_, below, holds => match h : P a with
    | true => Eq.subst (motive := fun k => k ≤ i ∧ P k = true)
        (cond_of_true (x := a) (y := firstWhere P (a + 1) n) h).symm ⟨from_, h⟩
    | false =>
      have other : a ≠ i := fun same => Bool.noConfusion
        (h.symm.trans (Eq.subst (motive := fun k => P k = true) same.symm holds))
      Eq.subst (motive := fun k => k ≤ i ∧ P k = true)
        (cond_of_false (x := a) (y := firstWhere P (a + 1) n) h).symm
        (firstWhere_found P (a + 1) n i (Nat.succ_le_of_lt (lt_of_le_ne from_ other))
          (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.add_right_comm a 1 n).symm)) holds)

/-- The first depends only on where `P` holds among the numbers searched. -/
theorem firstWhere_congr {P Q : Nat → Bool} : ∀ (a n : Nat),
    (∀ i, a ≤ i → i < a + n → P i = Q i) → firstWhere P a n = firstWhere Q a n
  | _, 0, _ => rfl
  | a, n + 1, same =>
    have here : P a = Q a := same a (Nat.le_refl a) (Nat.lt_succ_of_le (Nat.le_add_right a n))
    have rest := firstWhere_congr (a + 1) n fun i from_ below =>
      same i (Nat.le_of_succ_le from_)
        (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.add_right_comm a 1 n)))
    show cond (P a) a (firstWhere P (a + 1) n) = cond (Q a) a (firstWhere Q (a + 1) n) from
      (congrArg (fun b => cond b a (firstWhere P (a + 1) n)) here).trans
        (congrArg (cond (Q a) a) rest)

/-! ## Commuting exchanges a relation does not join -/

/-- Each commutation of the list takes two consecutive exchanges that `J` does not join, `J`
read in the arrangement as it then stands. -/
def Commutes : (Nat → Nat → Prop) → List Nat → Prop
  | _, [] => True
  | J, t :: ts => ¬ J t (t + 1) ∧ Commutes (fun a b => J (swapAt t a) (swapAt t b)) ts

/-- A renumbering keeps the order `J` gives the steps of a stretch. -/
def KeepsOrder (J : Nat → Nat → Prop) (S m : Nat) (π : Nat → Nat) : Prop :=
  ∀ i j, S ≤ i → j < S + m → i < j → J i j → π i < π j

theorem Commutes.of_iff : ∀ {J J' : Nat → Nat → Prop} {ts : List Nat},
    (∀ a b, J a b ↔ J' a b) → (Commutes J ts ↔ Commutes J' ts)
  | _, _, [], _ => Iff.rfl
  | _, _, t :: _, same =>
    ⟨fun ⟨apart, rest⟩ => ⟨fun j => apart ((same t (t + 1)).mpr j),
       (Commutes.of_iff fun a b => same (swapAt t a) (swapAt t b)).mp rest⟩,
     fun ⟨apart, rest⟩ => ⟨fun j => apart ((same t (t + 1)).mp j),
       (Commutes.of_iff fun a b => same (swapAt t a) (swapAt t b)).mpr rest⟩⟩

theorem Commutes.append : ∀ {J : Nat → Nat → Prop} {ts us : List Nat}, Commutes J ts →
    Commutes (fun a b => J (origin ts a) (origin ts b)) us → Commutes J (ts ++ us)
  | _, [], _, _, each => each
  | _, _ :: _, _, ⟨apart, rest⟩, each => ⟨apart, Commutes.append rest each⟩

/-- Commuting exchanges not joined keeps the order of joined ones. -/
theorem Commutes.keeps : ∀ {J : Nat → Nat → Prop} {ts : List Nat}, Commutes J ts →
    ∀ {a b : Nat}, a < b → J a b → place ts a < place ts b
  | _, [], _, _, _, lt, _ => lt
  | J, t :: _, ⟨apart, rest⟩, a, b, lt, joined =>
    Commutes.keeps rest
      (swapAt_lt lt fun ha hb => apart (Eq.subst (motive := fun k => J t k) hb
        (Eq.subst (motive := fun k => J k b) ha joined)))
      (cast (congr (congrArg J (swapAt_swapAt t a).symm) (swapAt_swapAt t b).symm) joined)

/-- The exchange a renumbering keeping the order brings first is joined to none before it. -/
theorem KeepsOrder.first_free {J : Nat → Nat → Prop} {S m : Nat} {π σ : Nat → Nat}
    (reindex : Reindexes S (m + 1) π σ) (keeps : KeepsOrder J S (m + 1) π) {p : Nat}
    (from_ : S ≤ p) (below : p < σ S) : ¬ J p (σ S) :=
  fun joined =>
    have hS := (reindex S (Nat.le_refl S) (Nat.lt_add_of_pos_right (Nat.succ_pos m))).2
    have hp := (reindex p from_ (Nat.lt_trans below hS.2.1)).1
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le (keeps p (σ S) from_ hS.2.1 below joined)
      (Nat.le_of_eq hS.2.2)) hp.1

/-- Where no exchange from step `a` up to step `a + d` is joined to the one across `a + d`,
bringing that one to `a` commutes exchanges not joined. -/
theorem lowering_commutes {a : Nat} : ∀ {d : Nat} {J : Nat → Nat → Prop},
    (∀ p, a ≤ p → p < a + d → ¬ J p (a + d)) → Commutes J (lowering a d)
  | 0, _, _ => trivial
  | d + 1, J, free =>
    ⟨free (a + d) (Nat.le_add_right a d) (Nat.lt_succ_self _),
     lowering_commutes (J := fun x y => J (swapAt (a + d) x) (swapAt (a + d) y))
      fun p from_ below joined => free p from_ (Nat.lt_succ_of_lt below)
        (cast (congr (congrArg J (swapAt_of_lt below)) (swapAt_first (a + d))) joined)⟩

/-- Brought forward, the rest keeps the order of the relation read there. -/
theorem lowered_keepsOrder {J : Nat → Nat → Prop} {S m d : Nat} {π : Nat → Nat}
    (symm : ∀ a b, J a b → J b a) (commutes : Commutes J (lowering S d))
    (keeps : KeepsOrder J S (m + 1) π) (dm : d ≤ m) :
    KeepsOrder (fun a b => J (origin (lowering S d) a) (origin (lowering S d) b)) (S + 1) m
      (fun a => π (origin (lowering S d) a)) :=
  fun a b from_ below lt joined =>
    have na := Footprinted.lowered_origin dm from_ (Nat.lt_trans lt below)
    have nb := Footprinted.lowered_origin dm (Nat.le_trans from_ (Nat.le_of_lt lt)) below
    match Nat.lt_or_ge (origin (lowering S d) a) (origin (lowering S d) b) with
    | .inl before => keeps _ _ na.1 nb.2.1 before joined
    | .inr ge => match Nat.lt_or_ge (origin (lowering S d) b) (origin (lowering S d) a) with
      | .inl after =>
        have back := Commutes.keeps commutes after (symm _ _ joined)
        have ba : b < a := Eq.subst (motive := fun k => k < a) (place_origin (lowering S d) b)
          (Eq.subst (motive := fun k => place (lowering S d) (origin (lowering S d) b) < k)
            (place_origin (lowering S d) a) back)
        absurd (Nat.lt_trans lt ba) (Nat.lt_irrefl a)
      | .inr ge' =>
        have same : a = b := (place_origin (lowering S d) a).symm.trans
          ((congrArg (place (lowering S d)) (Nat.le_antisymm ge' ge)).trans
            (place_origin (lowering S d) b))
        absurd (Eq.subst (motive := (a < ·)) same.symm lt) (Nat.lt_irrefl a)

/-- One step of the sort by a relation: bring forward the exchange the renumbering puts first,
then sort the rest. -/
theorem sorts_step_by {m S d : Nat} {J : Nat → Nat → Prop} {π σ : Nat → Nat}
    (symm : ∀ a b, J a b → J b a) (reindex : Reindexes S (m + 1) π σ)
    (keeps : KeepsOrder J S (m + 1) π) (hk : σ S = S + d)
    (sub : ∀ {J' : Nat → Nat → Prop} {π' σ' : Nat → Nat}, (∀ a b, J' a b → J' b a) →
      Reindexes (S + 1) m π' σ' → KeepsOrder J' (S + 1) m π' →
      ∃ ts, EachStep (fun t => S + 1 ≤ t ∧ t + 2 ≤ S + 1 + m) ts ∧ Commutes J' ts ∧
        ∀ i, S + 1 ≤ i → i < S + 1 + m → place ts i = π' i) :
    ∃ ts, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + (m + 1)) ts ∧ Commutes J ts ∧
      ∀ i, S ≤ i → i < S + (m + 1) → place ts i = π i :=
  have hS := (reindex S (Nat.le_refl S) (Nat.lt_add_of_pos_right (Nat.succ_pos m))).2
  have top : S + d < S + (m + 1) := Eq.subst (motive := (· < S + (m + 1))) hk hS.2.1
  have dm : d ≤ m :=
    Nat.le_of_lt_succ (Naturals.le_of_add_le_add_left (k := S) (a := d + 1) (b := m + 1) top)
  have free : ∀ p, S ≤ p → p < S + d → ¬ J p (S + d) := fun p from_ below =>
    Eq.subst (motive := fun k => ¬ J p k) hk
      (KeepsOrder.first_free reindex keeps from_ (Eq.subst (motive := (p < ·)) hk.symm below))
  have commutes := lowering_commutes free
  match sub (J' := fun a b => J (origin (lowering S d) a) (origin (lowering S d) b))
      (fun _ _ joined => symm _ _ joined) (Footprinted.lowered_reindexes reindex hk dm)
      (lowered_keepsOrder symm commutes keeps dm) with
  | ⟨rest, within, commutes', places⟩ =>
    ⟨lowering S d ++ rest,
     EachStep.append (lowering_within S (m + 1) d (Nat.lt_succ_of_le dm))
       (EachStep.mono (fun _ bounds => ⟨Nat.le_of_succ_le bounds.1,
         Nat.le_trans bounds.2 (Nat.le_of_eq (Nat.add_right_comm S 1 m))⟩) within),
     Commutes.append commutes commutes',
     fun i from_ below => (place_append (lowering S d) rest i).trans
       (match Nat.decEq i (S + d) with
       | .isTrue here =>
         have first : place (lowering S d) i = S :=
           (congrArg (place (lowering S d)) here).trans (place_lowering_top S d)
         (congrArg (place rest) first).trans
           ((place_fixed (p := fun t => S + 1 ≤ t ∧ t + 2 ≤ S + 1 + m)
             (fun _ bounds => ⟨Nat.ne_of_lt bounds.1,
               Nat.ne_of_lt (Nat.lt_succ_of_lt bounds.1)⟩) within).trans
             (hS.2.2.symm.trans (congrArg π (hk.trans here.symm))))
       | .isFalse other =>
         have placed := Footprinted.lowered_place dm from_ below other
         (places (place (lowering S d) i) placed.1 placed.2).trans
           (congrArg π (origin_place (lowering S d) i)))⟩

/-- **Sorting by a relation.** For a symmetric relation `J` on the steps of a stretch and a
renumbering of the stretch keeping the order `J` gives, commutations within the stretch, each of
two consecutive exchanges `J` does not join as it then stands, take each step where the
renumbering does. -/
theorem sorts_by : ∀ (m S : Nat) {J : Nat → Nat → Prop} {π σ : Nat → Nat},
    (∀ a b, J a b → J b a) → Reindexes S m π σ → KeepsOrder J S m π →
      ∃ ts, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts ∧ Commutes J ts ∧
        ∀ i, S ≤ i → i < S + m → place ts i = π i
  | 0, _, _, _, _, _, _, _ =>
    ⟨[], trivial, trivial, fun _ from_ below => absurd below (Nat.not_lt_of_le from_)⟩
  | m + 1, S, _, _, _, symm, reindex, keeps =>
    match le_dest (reindex S (Nat.le_refl S) (Nat.lt_add_of_pos_right (Nat.succ_pos m))).2.1 with
    | ⟨_, hk⟩ => sorts_step_by symm reindex keeps hk
        (fun symm' reindex' keeps' => sorts_by m (S + 1) symm' reindex' keeps')

/-- So the renumberings reached by commuting exchanges a symmetric relation does not join are
exactly those keeping the order it gives. -/
theorem sorts_by_iff {S m : Nat} {J : Nat → Nat → Prop} {π σ : Nat → Nat}
    (symm : ∀ a b, J a b → J b a) (reindex : Reindexes S m π σ) :
    (∃ ts, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts ∧ Commutes J ts ∧
        ∀ i, S ≤ i → i < S + m → place ts i = π i) ↔ KeepsOrder J S m π :=
  ⟨fun ⟨ts, _, commutes, places⟩ i j from_ below lt joined =>
    Eq.subst (motive := fun k => k < π j) (places i from_ (Nat.lt_trans lt below))
      (Eq.subst (motive := fun k => place ts i < k)
        (places j (Nat.le_trans from_ (Nat.le_of_lt lt)) below)
        (Commutes.keeps commutes lt joined)),
   sorts_by m S symm reindex⟩

namespace Footprinted

variable {X : Type}

/-- **A world's commutations are those of the relation its footprint joins.** Commuting
exchanges not joined, each in the world as it then stands, is commuting by `Joined` read in the
arrangement. -/
theorem independent_iff_commutes : ∀ {r : Footprinted X} {ts : List Nat}, r.Contains →
    (r.Independent ts ↔ Commutes r.Joined ts)
  | _, [], _ => Iff.rfl
  | r, t :: _, contains =>
    ⟨fun ⟨apart, rest⟩ => ⟨apart, (Commutes.of_iff fun _ _ => commute_joined contains apart).mp
        ((independent_iff_commutes (r := r.commute t) (commute_contains contains)).mp rest)⟩,
     fun ⟨apart, rest⟩ => ⟨apart,
       (independent_iff_commutes (r := r.commute t) (commute_contains contains)).mpr
        ((Commutes.of_iff fun _ _ => commute_joined contains apart).mpr rest)⟩⟩

end Footprinted

/-! ## Arrangements of a stretch -/

section Arrangements

/-- Exchanging `t` and `t + 1` within a stretch holding both keeps the stretch. -/
theorem swapAt_within {S m t n : Nat} (bounds : S ≤ t ∧ t + 2 ≤ S + m) (from_ : S ≤ n)
    (below : n < S + m) : S ≤ swapAt t n ∧ swapAt t n < S + m :=
  match Nat.decEq n t with
  | .isTrue here => Eq.subst (motive := fun k => S ≤ k ∧ k < S + m)
      ((swapAt_first t).symm.trans (congrArg (swapAt t) here.symm))
      ⟨Nat.le_succ_of_le bounds.1, bounds.2⟩
  | .isFalse other => match Nat.decEq n (t + 1) with
    | .isTrue here => Eq.subst (motive := fun k => S ≤ k ∧ k < S + m)
        ((swapAt_second t).symm.trans (congrArg (swapAt t) here.symm))
        ⟨bounds.1, Nat.lt_trans (Nat.lt_succ_self t) bounds.2⟩
    | .isFalse other' => Eq.subst (motive := fun k => S ≤ k ∧ k < S + m)
        (swapAt_away other other').symm ⟨from_, below⟩

theorem place_within {S m : Nat} : ∀ {ts : List Nat}, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts →
    ∀ {n : Nat}, S ≤ n → n < S + m → S ≤ place ts n ∧ place ts n < S + m
  | [], _, _, from_, below => ⟨from_, below⟩
  | _ :: _, ⟨bounds, rest⟩, _, from_, below =>
    have h := swapAt_within bounds from_ below
    place_within rest h.1 h.2

theorem origin_within {S m : Nat} : ∀ {ts : List Nat}, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts →
    ∀ {n : Nat}, S ≤ n → n < S + m → S ≤ origin ts n ∧ origin ts n < S + m
  | [], _, _, from_, below => ⟨from_, below⟩
  | _ :: _, ⟨bounds, rest⟩, _, from_, below =>
    have h := origin_within rest from_ below
    swapAt_within bounds h.1 h.2

/-- Commutations within a stretch renumber it among itself. -/
theorem reindexes_of_within {S m : Nat} {ts : List Nat}
    (within : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts) :
    Reindexes S m (place ts) (origin ts) :=
  fun i from_ below =>
    have p := place_within within from_ below
    have o := origin_within within from_ below
    ⟨⟨p.1, p.2, origin_place ts i⟩, ⟨o.1, o.2, place_origin ts i⟩⟩

theorem Reindexes.identity (S m : Nat) : Reindexes S m (fun i => i) (fun i => i) :=
  fun _ from_ below => ⟨⟨from_, below, rfl⟩, ⟨from_, below, rfl⟩⟩

theorem Reindexes.symm {S m : Nat} {π σ : Nat → Nat} (reindex : Reindexes S m π σ) :
    Reindexes S m σ π :=
  fun i from_ below => ⟨(reindex i from_ below).2, (reindex i from_ below).1⟩

theorem Reindexes.comp {S m : Nat} {π σ π' σ' : Nat → Nat} (first : Reindexes S m π σ)
    (second : Reindexes S m π' σ') : Reindexes S m (fun i => π' (π i)) (fun p => σ (σ' p)) :=
  fun i from_ below =>
    have a := (first i from_ below).1
    have b := (second (π i) a.1 a.2.1).1
    have c := (second i from_ below).2
    have d := (first (σ' i) c.1 c.2.1).2
    ⟨⟨b.1, b.2.1, (congrArg σ b.2.2).trans a.2.2⟩, ⟨d.1, d.2.1, (congrArg π' d.2.2).trans c.2.2⟩⟩

theorem origin_append : ∀ (ts us : List Nat) (p : Nat), origin (ts ++ us) p = origin ts (origin us p)
  | [], _, _ => rfl
  | t :: ts, us, p => congrArg (swapAt t) (origin_append ts us p)

theorem origin_lowering_below {a d p : Nat} (below : p < a) : origin (lowering a d) p = p :=
  (congrArg (origin (lowering a d)) (place_lowering_outside a d (.inl below))).symm.trans
    (origin_place (lowering a d) p)

theorem origin_lowering_top (a d : Nat) : origin (lowering a d) a = a + d :=
  (congrArg (origin (lowering a d)) (place_lowering_top a d)).symm.trans
    (origin_place (lowering a d) (a + d))

/-- Bringing forward an exchange of a stretch commutes within it. -/
theorem lowering_inside {S m a : Nat} : ∀ {d : Nat}, S ≤ a → a + d < S + m →
    EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (lowering a d)
  | 0, _, _ => trivial
  | _ + 1, from_, below => ⟨⟨Nat.le_trans from_ (Nat.le_add_right a _), below⟩,
      lowering_inside from_ (Nat.lt_trans (Nat.lt_succ_self _) below)⟩

variable {joined : Nat → Nat → Prop} {S m : Nat}

/-- **The order an arrangement gives joined exchanges.** `π'` takes every two joined exchanges
of the stretch in the order `π` does. -/
def Orients (joined : Nat → Nat → Prop) (S m : Nat) (π π' : Nat → Nat) : Prop :=
  ∀ i j, S ≤ i → i < S + m → S ≤ j → j < S + m → joined i j → π i < π j → π' i < π' j

theorem Orients.refl (π : Nat → Nat) : Orients joined S m π π :=
  fun _ _ _ _ _ _ _ lt => lt

theorem Orients.trans {π π' π'' : Nat → Nat} (first : Orients joined S m π π')
    (second : Orients joined S m π' π'') : Orients joined S m π π'' :=
  fun i j hi hi' hj hj' link lt => second i j hi hi' hj hj' link (first i j hi hi' hj hj' link lt)

/-- With joining symmetric and `π` one to one, orienting alike is symmetric. -/
theorem Orients.symm {π σ π' : Nat → Nat} (reindex : Reindexes S m π σ)
    (symm : ∀ a b, joined a b → joined b a) (orients : Orients joined S m π π') :
    Orients joined S m π' π :=
  fun i j hi hi' hj hj' link lt' => match Nat.lt_or_ge (π i) (π j) with
  | .inl lt => lt
  | .inr ge => match Nat.decEq (π j) (π i) with
    | .isTrue same =>
      have ij : j = i :=
        ((reindex j hj hj').1.2.2.symm.trans (congrArg σ same)).trans (reindex i hi hi').1.2.2
      absurd (Eq.subst (motive := fun k => π' i < π' k) ij lt') (Nat.lt_irrefl _)
    | .isFalse other =>
      absurd (orients j i hj hj' hi hi' (symm i j link) (lt_of_le_ne ge other)) (Nat.lt_asymm lt')

/-- **Rearranging.** The arrangement `π'` (each exchange of the stretch to its step) is reached
from the arrangement `(π, σ)` by commutations within the stretch, each of two consecutive
exchanges not joined in the arrangement as it then stands. -/
def Rearranges (joined : Nat → Nat → Prop) (S m : Nat) (π σ π' : Nat → Nat) : Prop :=
  ∃ ts, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts ∧
    Commutes (fun a b => joined (σ a) (σ b)) ts ∧ ∀ i, S ≤ i → i < S + m → place ts (π i) = π' i

/-- Commuting exchanges not joined keeps the order of joined exchanges. -/
theorem commutes_orients {π σ : Nat → Nat} (reindex : Reindexes S m π σ) {ts : List Nat}
    (commutes : Commutes (fun a b => joined (σ a) (σ b)) ts) :
    Orients joined S m π (fun i => place ts (π i)) :=
  fun i j hi hi' hj hj' link lt => Commutes.keeps commutes lt
    (cast (congr (congrArg joined (reindex i hi hi').1.2.2.symm) (reindex j hj hj').1.2.2.symm) link)

theorem Rearranges.orients {π σ π' : Nat → Nat} (reindex : Reindexes S m π σ) :
    Rearranges joined S m π σ π' → Orients joined S m π π'
  | ⟨_, _, commutes, places⟩, i, j, hi, hi', hj, hj', link, lt =>
    Eq.subst (motive := fun k => k < π' j) (places i hi hi')
      (Eq.subst (motive := fun k => place _ (π i) < k) (places j hj hj')
        (commutes_orients reindex commutes i j hi hi' hj hj' link lt))

/-- **Mazurkiewicz's theorem for arrangements.** With joining symmetric, one arrangement of a
stretch is reached from another by commuting exchanges not joined exactly where the two take every
two joined exchanges in the same order. No decision is needed. -/
theorem rearranges_iff {π σ π' σ' : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (reindex : Reindexes S m π σ) (reindex' : Reindexes S m π' σ') :
    Rearranges joined S m π σ π' ↔ Orients joined S m π π' :=
  ⟨Rearranges.orients reindex, fun orients =>
    have keeps : KeepsOrder (fun a b => joined (σ a) (σ b)) S m (fun p => π' (σ p)) :=
      fun p q hp hq lt link =>
        have hp' := (reindex p hp (Nat.lt_trans lt hq)).2
        have hq' := (reindex q (Nat.le_trans hp (Nat.le_of_lt lt)) hq).2
        orients (σ p) (σ q) hp'.1 hp'.2.1 hq'.1 hq'.2.1 link
          (Eq.subst (motive := fun k => k < π (σ q)) hp'.2.2.symm
            (Eq.subst (motive := fun k => p < k) hq'.2.2.symm lt))
    match sorts_by m S (J := fun a b => joined (σ a) (σ b)) (fun _ _ link => symm _ _ link)
        (reindex.symm.comp reindex') keeps with
    | ⟨ts, within, commutes, places⟩ => ⟨ts, within, commutes, fun i hi hi' =>
        have h := (reindex i hi hi').1
        (places (π i) h.1 h.2.1).trans (congrArg π' h.2.2)⟩⟩

/-- Reaching one arrangement from another is an equivalence. -/
theorem Rearranges.symm {π σ π' σ' : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (reindex : Reindexes S m π σ) (reindex' : Reindexes S m π' σ')
    (re : Rearranges joined S m π σ π') : Rearranges joined S m π' σ' π :=
  (rearranges_iff symm reindex' reindex).mpr (Orients.symm reindex symm (re.orients reindex))

theorem Rearranges.trans {π σ π' σ' π'' σ'' : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (reindex : Reindexes S m π σ) (reindex' : Reindexes S m π' σ')
    (reindex'' : Reindexes S m π'' σ'') (first : Rearranges joined S m π σ π')
    (second : Rearranges joined S m π' σ' π'') : Rearranges joined S m π σ π'' :=
  (rearranges_iff symm reindex reindex'').mpr
    ((first.orients reindex).trans (second.orients reindex'))

end Arrangements

namespace Footprinted

variable {X : Type} {r : Footprinted X} {S m : Nat}

/-- The order of `Footprinted.Keeps` is the order the identity arrangement gives. -/
theorem keeps_iff_orients {π : Nat → Nat} :
    r.Keeps S m π ↔ Orients r.Joined S m (fun i => i) π :=
  ⟨fun keeps i j hi _ _ hj' link lt => keeps i j hi hj' lt link,
   fun orients i j hi hj' lt link =>
     orients i j hi (Nat.lt_trans lt hj') (Nat.le_trans hi (Nat.le_of_lt lt)) hj' link lt⟩

/-- **The arrangements reached from a world are its reorderings.** From the arrangement the
world is in, the arrangements reached by commuting exchanges not joined are those its reorderings
by `Independent` commutations within the stretch take. -/
theorem rearranges_iff_independent (contains : r.Contains) {π : Nat → Nat} :
    Rearranges r.Joined S m (fun i => i) (fun i => i) π ↔
      ∃ ts, EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts ∧ r.Independent ts ∧
        ∀ i, S ≤ i → i < S + m → place ts i = π i :=
  ⟨fun ⟨ts, within, commutes, places⟩ =>
     ⟨ts, within, (independent_iff_commutes contains).mpr commutes, places⟩,
   fun ⟨ts, within, independent, places⟩ =>
     ⟨ts, within, (independent_iff_commutes contains).mp independent, places⟩⟩

end Footprinted

/-! ## The lexicographic normal form -/

section DistinctStretches

/-- Zero-based index of `x` in `w` (`w.length` if absent). -/
def posIn (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => if x = a then 0 else posIn x as + 1

theorem posIn_cons_eq (x : Nat) (as : List Nat) : posIn x (x :: as) = 0 := by
  change (if x = x then 0 else _) = 0; rw [if_pos rfl]

theorem posIn_cons_ne {x a : Nat} (as : List Nat) (h : x ≠ a) :
    posIn x (a :: as) = posIn x as + 1 := by
  change (if x = a then 0 else posIn x as + 1) = _; rw [if_neg h]

/-- Element of a `Nat` list at index `k` (`0` past the end). -/
def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => nthNat as k

theorem nthNat_mem : ∀ {w : List Nat} {k : Nat}, k < w.length → nthNat w k ∈ w
  | [], _, lt => absurd lt (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | _ :: _, _ + 1, lt => .tail _ (nthNat_mem (Nat.lt_of_succ_lt_succ lt))

theorem posIn_lt_length {x : Nat} : ∀ {w : List Nat}, x ∈ w → posIn x w < w.length
  | [], mem => nomatch mem
  | a :: as, mem => by
    unfold posIn
    by_cases h : x = a
    · rw [if_pos h]; exact Nat.zero_lt_succ _
    · rw [if_neg h]
      exact Nat.succ_lt_succ (posIn_lt_length ((ListTests.mem_cons_iff.mp mem).resolve_left h))

theorem nthNat_posIn {x : Nat} : ∀ {w : List Nat}, x ∈ w → nthNat w (posIn x w) = x
  | [], mem => nomatch mem
  | a :: as, mem => by
    unfold posIn
    by_cases h : x = a
    · rw [if_pos h]; exact h.symm
    · rw [if_neg h]; exact nthNat_posIn ((ListTests.mem_cons_iff.mp mem).resolve_left h)

theorem posIn_nthNat : ∀ {w : List Nat} {k : Nat}, Distinct w → k < w.length →
    posIn (nthNat w k) w = k
  | [], _, _, lt => absurd lt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by unfold nthNat posIn; rw [if_pos rfl]
  | a :: as, k + 1, ⟨fresh, dist⟩, lt => by
    unfold nthNat posIn
    have mem : nthNat as k ∈ as := nthNat_mem (Nat.lt_of_succ_lt_succ lt)
    have ne : nthNat as k ≠ a := fun same => fresh (same ▸ mem)
    rw [if_neg ne]
    exact congrArg Nat.succ (posIn_nthNat dist (Nat.lt_of_succ_lt_succ lt))

theorem posIn_inj {x y : Nat} {w : List Nat} (hx : x ∈ w) (hy : y ∈ w)
    (eq : posIn x w = posIn y w) : x = y :=
  (nthNat_posIn hx).symm.trans ((congrArg (nthNat w) eq).trans (nthNat_posIn hy))

theorem nthNat_map_steps {f : Nat → Nat} :
    ∀ {m S k : Nat}, k < m → nthNat ((steps S m).map f) k = f (S + k)
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | m + 1, S, k + 1, lt =>
    (nthNat_map_steps (m := m) (S := S + 1) (k := k) (Nat.lt_of_succ_lt_succ lt)).trans
      (congrArg f (Nat.add_right_comm S 1 k))

/-- Lexicographic strict order on equal-length `List Nat`. -/
def lexLT : List Nat → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then lexLT as bs else false

theorem lexLT_irrefl : ∀ u : List Nat, lexLT u u = false
  | [] => rfl
  | a :: as => by
    unfold lexLT
    rw [if_neg (Nat.lt_irrefl a), if_pos rfl]
    exact lexLT_irrefl as

theorem lexLT_trichotomy :
    ∀ {u v : List Nat}, u.length = v.length → lexLT u v = true ∨ u = v ∨ lexLT v u = true
  | [], [], _ => .inr (.inl rfl)
  | _ :: _, [], len => absurd len (by intro h; nomatch h)
  | [], _ :: _, len => absurd len (by intro h; nomatch h)
  | a :: as, b :: bs, len => by
    cases Nat.lt_trichotomy a b with
    | inl lt =>
      left; unfold lexLT; rw [if_pos lt]
    | inr rest =>
      cases rest with
      | inl eq =>
        subst eq
        cases lexLT_trichotomy (Nat.succ.inj len) with
        | inl h => left; unfold lexLT; rw [if_neg (Nat.lt_irrefl a), if_pos rfl]; exact h
        | inr h' =>
          cases h' with
          | inl eqTail => right; left; exact congrArg (a :: ·) eqTail
          | inr h => right; right; unfold lexLT; rw [if_neg (Nat.lt_irrefl a), if_pos rfl]; exact h
      | inr gt =>
        right; right; unfold lexLT; rw [if_pos gt]

theorem lexLT_of_least_diff :
    ∀ {u v : List Nat}, u.length = v.length →
      (∀ k, k < u.length → (∀ j, j < k → nthNat u j = nthNat v j) → nthNat u k ≤ nthNat v k) →
      u ≠ v → lexLT v u = false
  | [], [], _, _, ne => absurd rfl ne
  | _ :: _, [], len, _, _ => absurd len (by intro h; nomatch h)
  | [], _ :: _, len, _, _ => absurd len (by intro h; nomatch h)
  | a :: as, b :: bs, len, least, ne => by
    have ab : a ≤ b := least 0 (Nat.zero_lt_succ _) fun _ hj => absurd hj (Nat.not_lt_zero _)
    unfold lexLT
    rw [if_neg (Nat.not_lt_of_le ab)]
    by_cases eq : b = a
    · subst eq
      rw [if_pos rfl]
      apply lexLT_of_least_diff (Nat.succ.inj len)
      · intro k hk pref
        exact least (k + 1) (Nat.succ_lt_succ hk) fun j hj =>
          match j with
          | 0 => rfl
          | j' + 1 => pref j' (Nat.lt_of_succ_lt_succ hj)
      · exact fun h => ne (congrArg (b :: ·) h)
    · rw [if_neg eq]

/-- Base-`B` natural rank strictly compatible with `lexLT` on equal-length lists bounded by `B`. -/
def polyRank (B : Nat) (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc * B + x) 0

private theorem foldl_poly_lt {B : Nat} :
    ∀ {as bs : List Nat} {acc₁ acc₂ : Nat}, as.length = bs.length → (∀ x, x ∈ as → x < B) →
      acc₁ < acc₂ → as.foldl (fun acc x => acc * B + x) acc₁ < bs.foldl (fun acc x => acc * B + x) acc₂
  | [], [], _, _, _, _, lt => lt
  | _ :: _, [], _, _, len, _, _ => absurd len (by intro h; nomatch h)
  | [], _ :: _, _, _, len, _, _ => absurd len (by intro h; nomatch h)
  | a :: as, b :: bs, acc₁, acc₂, len, bound, lt => by
    apply foldl_poly_lt (Nat.succ.inj len) (fun x hx => bound x (.tail _ hx))
    have ha : a < B := bound a (.head _)
    calc
      acc₁ * B + a < acc₁ * B + B := Nat.add_lt_add_left ha (acc₁ * B)
      _ = (acc₁ + 1) * B := (Nat.succ_mul acc₁ B).symm
      _ ≤ acc₂ * B := Nat.mul_le_mul_right B lt
      _ ≤ acc₂ * B + b := Nat.le_add_right _ _

theorem polyRank_lt_of_lexLT {B : Nat} :
    ∀ {u v : List Nat}, u.length = v.length → (∀ x, x ∈ u → x < B) → lexLT u v = true →
      polyRank B u < polyRank B v := by
  intro u v len bound hlt
  have go : ∀ {as bs : List Nat} {acc : Nat}, as.length = bs.length → (∀ x, x ∈ as → x < B) →
      lexLT as bs = true →
      as.foldl (fun s x => s * B + x) acc < bs.foldl (fun s x => s * B + x) acc := by
    intro as
    induction as with
    | nil => intro bs _ _ _ h; cases bs <;> exact Bool.noConfusion h
    | cons a as ih =>
      intro bs acc l bnd h
      cases bs with
      | nil => exact Bool.noConfusion h
      | cons b bs =>
        unfold lexLT at h
        by_cases ab : a < b
        · dsimp only [List.foldl]
          exact foldl_poly_lt (Nat.succ.inj l) (fun x hx => bnd x (.tail _ hx))
            (Nat.add_lt_add_left ab (acc * B))
        · rw [if_neg ab] at h
          by_cases eq : a = b
          · subst eq
            rw [if_pos rfl] at h
            dsimp only [List.foldl]
            exact ih (Nat.succ.inj l) (fun x hx => bnd x (.tail _ hx)) h
          · rw [if_neg eq] at h; exact Bool.noConfusion h
  exact go len bound hlt

/-- `w` is a duplicate-free arrangement of the same elements as `locs`. -/
def SameMembers (locs w : List Nat) : Prop :=
  Distinct w ∧ w.length = locs.length ∧ ∀ x, x ∈ w ↔ x ∈ locs

def distinctB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinctB xs

theorem distinctB_iff : ∀ {w : List Nat}, distinctB w = true ↔ Distinct w
  | [] => ⟨fun _ => trivial, fun _ => rfl⟩
  | _ :: _ =>
    ListTests.and_true_iff.trans
      ⟨fun ⟨fresh, rest⟩ => ⟨ListTests.contains_false_iff.mp (ListTests.not_true_iff.mp fresh),
         distinctB_iff.mp rest⟩,
       fun ⟨fresh, rest⟩ => ⟨ListTests.not_true_iff.mpr (ListTests.contains_false_iff.mpr fresh),
         distinctB_iff.mpr rest⟩⟩

def sameMembersB (locs w : List Nat) : Bool :=
  distinctB w && Nat.beq w.length locs.length &&
    w.all (fun x => locs.contains x) && locs.all (fun x => w.contains x)

theorem sameMembersB_iff {locs w : List Nat} :
    sameMembersB locs w = true ↔ SameMembers locs w := by
  unfold sameMembersB SameMembers
  refine ⟨fun h => ?_, fun ⟨dist, len, mem⟩ => ?_⟩
  · have h1 := ListTests.and_true_iff.mp h
    have h2 := ListTests.and_true_iff.mp h1.1
    have h3 := ListTests.and_true_iff.mp h2.1
    refine ⟨distinctB_iff.mp h3.1, Nat.eq_of_beq_eq_true h3.2, fun x => ⟨?_, ?_⟩⟩
    · intro hx; exact ListTests.contains_true_iff.mp (ListTests.all_true_iff.mp h2.2 x hx)
    · intro hx; exact ListTests.contains_true_iff.mp (ListTests.all_true_iff.mp h1.2 x hx)
  · apply ListTests.and_true_iff.mpr
    refine ⟨ListTests.and_true_iff.mpr ⟨ListTests.and_true_iff.mpr ⟨distinctB_iff.mpr dist,
      len ▸ beq_self locs.length⟩, ListTests.all_true_iff.mpr fun x hx =>
      ListTests.contains_true_iff.mpr ((mem x).mp hx)⟩,
      ListTests.all_true_iff.mpr fun x hx => ListTests.contains_true_iff.mpr ((mem x).mpr hx)⟩

def insertAtAll (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertAtAll a xs).map (x :: ·)

def allPerms : List Nat → List (List Nat)
  | [] => [[]]
  | a :: xs => (allPerms xs).flatMap (insertAtAll a)

private theorem mem_insertAtAll (a : Nat) : ∀ (p q : List Nat), p ++ a :: q ∈ insertAtAll a (p ++ q)
  | [], q => by cases q <;> dsimp only [List.nil_append, insertAtAll] <;> exact .head _
  | x :: p, q => .tail _ (mem_map_of (mem_insertAtAll a p q))

theorem mem_allPerms : ∀ {locs w : List Nat}, Distinct locs → SameMembers locs w → w ∈ allPerms locs
  | [], [], _, _ => .head _
  | [], _ :: _, _, ⟨_, len, _⟩ => absurd len (by intro h; nomatch h)
  | a :: xs, w, ⟨fresh, distXs⟩, ⟨distW, lenW, memW⟩ => by
    obtain ⟨p, q, split⟩ := List.append_of_mem ((memW a).mpr (.head _))
    have distPQ : Distinct (p ++ q) := by
      subst split
      have go : ∀ {p' q' : List Nat}, Distinct (p' ++ a :: q') → Distinct (p' ++ q') := by
        intro p' q' h
        induction p' with
        | nil => exact h.2
        | cons x p' ih =>
          exact ⟨fun mem => h.1 (ListTests.mem_append_iff.mpr
            ((ListTests.mem_append_iff.mp mem).elim .inl (fun mq => .inr (.tail _ mq)))),
            ih h.2⟩
      exact go distW
    have notInPQ : ¬ a ∈ p ++ q := by
      subst split
      have go : ∀ {p' q' : List Nat}, Distinct (p' ++ a :: q') → ¬ a ∈ p' ++ q' := by
        intro p' q' h mem
        induction p' with
        | nil => exact h.1 mem
        | cons x p' ih =>
          cases ListTests.mem_cons_iff.mp mem with
          | inl eq => exact h.1 (eq ▸ ListTests.mem_append_iff.mpr (.inr (.head _)))
          | inr m => exact ih h.2 m
      exact go distW
    have lenPQ : (p ++ q).length = xs.length := by
      have lw := congrArg List.length split
      rw [ListTests.length_append, List.length_cons] at lw
      have hlen : p.length + q.length + 1 = xs.length + 1 :=
        (Nat.add_assoc p.length q.length 1).trans (lw.symm.trans lenW)
      exact (ListTests.length_append p q).trans (Nat.succ.inj hlen)
    have memPQ : ∀ x, x ∈ p ++ q ↔ x ∈ xs := fun x => by
      constructor
      · intro hx
        have inW : x ∈ w := split ▸ ListTests.mem_append_iff.mpr
          ((ListTests.mem_append_iff.mp hx).elim .inl (fun m => .inr (.tail _ m)))
        cases ListTests.mem_cons_iff.mp ((memW x).mp inW) with
        | inl eq => exact absurd (eq ▸ hx) notInPQ
        | inr m => exact m
      · intro hx
        have ne : x ≠ a := fun eq => fresh (eq ▸ hx)
        exact mem_remove ne (split ▸ (memW x).mpr (.tail _ hx))
    have ih := mem_allPerms distXs ⟨distPQ, lenPQ, memPQ⟩
    rw [split]
    exact ListTests.mem_flatMap_iff.mpr ⟨p ++ q, ih, mem_insertAtAll a p q⟩

/-- `DecidesApartOn joined locs apart`: on distinct members of `locs`, `apart a b = true ↔ ¬ joined a b`. -/
def DecidesApartOn (joined : Nat → Nat → Prop) (locs : List Nat) (apart : Nat → Nat → Bool) : Prop :=
  ∀ a b, a ∈ locs → b ∈ locs → a ≠ b → (apart a b = true ↔ ¬ joined a b)

/-- List arrangement `v` takes every joined pair of `locs` in the same order as `u`. -/
def OrientsList (joined : Nat → Nat → Prop) (locs u v : List Nat) : Prop :=
  ∀ a b, a ∈ locs → b ∈ locs → joined a b → posIn a u < posIn b u → posIn a v < posIn b v

theorem OrientsList.refl {joined : Nat → Nat → Prop} {locs u : List Nat} :
    OrientsList joined locs u u := fun _ _ _ _ _ lt => lt

theorem OrientsList.trans {joined : Nat → Nat → Prop} {locs u v w : List Nat}
    (h₁ : OrientsList joined locs u v) (h₂ : OrientsList joined locs v w) :
    OrientsList joined locs u w := fun a b ha hb j lt => h₂ a b ha hb j (h₁ a b ha hb j lt)

theorem OrientsList.symm {joined : Nat → Nat → Prop} {locs u v : List Nat}
    (symm : ∀ a b, joined a b → joined b a) (su : SameMembers locs u)
    (h : OrientsList joined locs u v) : OrientsList joined locs v u := by
  intro a b ha hb j lt
  cases Nat.lt_trichotomy (posIn a u) (posIn b u) with
  | inl lt' => exact lt'
  | inr rest =>
    cases rest with
    | inl eq =>
      have ab : a = b := posIn_inj ((su.2.2 a).mpr ha) ((su.2.2 b).mpr hb) eq
      exact absurd (ab ▸ lt) (Nat.lt_irrefl _)
    | inr gt => exact absurd (h b a hb ha (symm a b j) gt) (Nat.lt_asymm lt)

def orientsB (apart : Nat → Nat → Bool) (locs u v : List Nat) : Bool :=
  locs.all fun a => locs.all fun b =>
    if decide (a ≠ b) && decide (posIn a u < posIn b u) && decide (posIn b v < posIn a v) then apart a b
    else true

theorem orientsB_iff {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool} {locs u v : List Nat}
    (dec : DecidesApartOn joined locs apart) (sv : SameMembers locs v) :
    orientsB apart locs u v = true ↔ OrientsList joined locs u v := by
  unfold orientsB OrientsList
  constructor
  · intro h a b ha hb j ltu
    have all := ListTests.all_true_iff.mp (ListTests.all_true_iff.mp h a ha) b hb
    have ne : a ≠ b := fun eq => Nat.lt_irrefl _ (eq ▸ ltu)
    cases Nat.lt_trichotomy (posIn a v) (posIn b v) with
    | inl ltv => exact ltv
    | inr rest =>
      cases rest with
      | inl eqv => exact absurd (posIn_inj ((sv.2.2 a).mpr ha) ((sv.2.2 b).mpr hb) eqv) ne
      | inr gtv =>
        have cond : (decide (a ≠ b) && decide (posIn a u < posIn b u) && decide (posIn b v < posIn a v)) = true :=
          ListTests.and_true_iff.mpr ⟨ListTests.and_true_iff.mpr ⟨decide_eq_true ne, decide_eq_true ltu⟩,
            decide_eq_true gtv⟩
        rw [if_pos cond] at all
        exact absurd j ((dec a b ha hb ne).mp all)
  · intro h
    refine ListTests.all_true_iff.mpr fun a ha => ListTests.all_true_iff.mpr fun b hb => ?_
    by_cases cond : (decide (a ≠ b) && decide (posIn a u < posIn b u) && decide (posIn b v < posIn a v)) = true
    · rw [if_pos cond]
      have c1 := ListTests.and_true_iff.mp cond
      have c2 := ListTests.and_true_iff.mp c1.1
      have ne : a ≠ b := of_decide_eq_true c2.1
      have ltu : posIn a u < posIn b u := of_decide_eq_true c2.2
      have gtv : posIn b v < posIn a v := of_decide_eq_true c1.2
      exact (dec a b ha hb ne).mpr fun j => Nat.lt_asymm (h a b ha hb j ltu) gtv
    · rw [if_neg cond]

/-- Rewriting step used with Newman's lemma (`OneEndWhateverOrder.one_end_of_joinable_forks`):
an equivalent arrangement of `locs` strictly smaller lexicographically. -/
def EarlierEquiv (joined : Nat → Nat → Prop) (locs u v : List Nat) : Prop :=
  SameMembers locs u ∧ SameMembers locs v ∧ lexLT v u = true ∧ OrientsList joined locs u v

/-- **Normal-form uniqueness via Newman's lemma (`OneEndWhateverOrder.one_end_of_joinable_forks`):**
for any distinct stretch `locs : List Nat` with symmetric joining and decided apartness, any two
minimal arrangements equivalent to `w` are identical. -/
theorem earlierEquiv_unique_of_newman {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
    {locs w z₁ z₂ : List Nat} (dist : Distinct locs) (symm : ∀ a b, joined a b → joined b a)
    (dec : DecidesApartOn joined locs apart) (sw : SameMembers locs w)
    (sz₁ : SameMembers locs z₁) (sz₂ : SameMembers locs z₂)
    (o₁ : OrientsList joined locs w z₁) (o₂ : OrientsList joined locs w z₂)
    (min₁ : ∀ v, SameMembers locs v → OrientsList joined locs z₁ v → lexLT v z₁ = false)
    (min₂ : ∀ v, SameMembers locs v → OrientsList joined locs z₂ v → lexLT v z₂ = false) :
    z₁ = z₂ := by
  let B := CoreHelpers.foldNatMax locs (fun x => x) + 1
  let decRel : DecidableRel (EarlierEquiv joined locs) := fun u v =>
    letI : Decidable (SameMembers locs u) := decidable_of_iff (sameMembersB locs u = true) sameMembersB_iff
    letI : Decidable (SameMembers locs v) := decidable_of_iff (sameMembersB locs v = true) sameMembersB_iff
    if hu : SameMembers locs u then
      if hv : SameMembers locs v then
        if hl : lexLT v u = true then
          if ho : orientsB apart locs u v = true then
            isTrue ⟨hu, hv, hl, (orientsB_iff dec hv).mp ho⟩
          else isFalse fun h => ho ((orientsB_iff dec hv).mpr h.2.2.2)
        else isFalse fun h => hl h.2.2.1
      else isFalse fun h => hv h.2.1
    else isFalse fun h => hu h.1
  letI : DecidableRel (EarlierEquiv joined locs) := decRel
  have covers : ∀ {u v : List Nat}, EarlierEquiv joined locs u v → v ∈ allPerms locs :=
    fun h => mem_allPerms dist h.2.1
  have drops : ∀ {u v : List Nat}, EarlierEquiv joined locs u v → polyRank B v < polyRank B u := by
    intro u v ⟨su, sv, hl, _⟩
    exact polyRank_lt_of_lexLT (sv.2.1.trans su.2.1.symm)
      (fun x hx => Nat.lt_succ_of_le (CoreHelpers.le_foldNatMax_of_mem (f := fun x => x) ((sv.2.2 x).mp hx))) hl
  have joins : OneEndWhateverOrder.LocallyJoinable (EarlierEquiv joined locs) := by
    intro u y z ⟨su, sy, _, oy⟩ ⟨_, sz, _, oz⟩
    cases lexLT_trichotomy (sy.2.1.trans sz.2.1.symm) with
    | inl lt =>
      exact ⟨y, .refl y, .of_rel ⟨sz, sy, lt, (OrientsList.symm symm su oz).trans oy⟩⟩
    | inr rest =>
      cases rest with
      | inl eq => subst eq; exact ⟨y, .refl y, .refl y⟩
      | inr gt =>
        exact ⟨z, .of_rel ⟨sy, sz, gt, (OrientsList.symm symm su oy).trans oz⟩, .refl z⟩
  have reaches_of_min {z : List Nat} (sz : SameMembers locs z) (oz : OrientsList joined locs w z)
      (minZ : ∀ v, SameMembers locs v → OrientsList joined locs z v → lexLT v z = false) :
      WithinClosure (EarlierEquiv joined locs) w z ∧
        OneEndWhateverOrder.Irreducible (EarlierEquiv joined locs) z := by
    refine ⟨?_, fun v hv => Bool.noConfusion ((minZ v hv.2.1 hv.2.2.2).symm.trans hv.2.2.1)⟩
    cases lexLT_trichotomy (sz.2.1.trans sw.2.1.symm) with
    | inl lt => exact .of_rel ⟨sw, sz, lt, oz⟩
    | inr rest =>
      cases rest with
      | inl eq => exact eq ▸ .refl _
      | inr gt =>
        exact absurd gt (by rw [minZ w sw (OrientsList.symm symm sw oz)]; decide)
  obtain ⟨_, _, _, unique⟩ := OneEndWhateverOrder.one_end_of_joinable_forks
    (fun _ => allPerms locs) covers (OneEndWhateverOrder.terminating_of_rank (polyRank B) drops) joins w
  have r₁ := reaches_of_min sz₁ o₁ min₁
  have r₂ := reaches_of_min sz₂ o₂ min₂
  exact (unique z₁ r₁.1 r₁.2).trans (unique z₂ r₂.1 r₂.2).symm

/-- `b` is free in `w` when it lies in `w` and is apart from every earlier element of `w`. -/
def freeInList (apart : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => false
  | b, a :: as => if b = a then true else apart a b && freeInList apart b as

private theorem freeInList_iff {apart : Nat → Nat → Bool} {b : Nat} :
    ∀ {w : List Nat}, freeInList apart b w = true ↔
      b ∈ w ∧ ∀ a, a ∈ w → posIn a w < posIn b w → apart a b = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨m, _⟩ => nomatch m⟩
  | x :: xs => by
    unfold freeInList
    by_cases eq : b = x
    · subst eq
      rw [if_pos rfl]
      refine ⟨fun _ => ⟨.head _, fun a _ lt => ?_⟩, fun _ => rfl⟩
      have pb : posIn b (b :: xs) = 0 := posIn_cons_eq b xs
      rw [pb] at lt
      exact absurd lt (Nat.not_lt_zero _)
    · rw [if_neg eq]
      refine ListTests.and_true_iff.trans ⟨fun ⟨ax, rest⟩ => ?_, fun ⟨mem, all⟩ => ?_⟩
      · have ih := freeInList_iff.mp rest
        refine ⟨.tail _ ih.1, fun a ha lt => ?_⟩
        by_cases ex : a = x
        · exact ex ▸ ax
        · have ha' := (ListTests.mem_cons_iff.mp ha).resolve_left ex
          rw [posIn_cons_ne xs ex, posIn_cons_ne xs eq] at lt
          exact ih.2 a ha' (Nat.lt_of_succ_lt_succ lt)
      · have hb := (ListTests.mem_cons_iff.mp mem).resolve_left eq
        refine ⟨all x (.head _) ?_, freeInList_iff.mpr ⟨hb, fun a ha lt => ?_⟩⟩
        · rw [posIn_cons_eq, posIn_cons_ne xs eq]; exact Nat.zero_lt_succ _
        · by_cases ex : a = x
          · subst ex
            exact all a (.head _) (by rw [posIn_cons_eq, posIn_cons_ne xs eq]; exact Nat.zero_lt_succ _)
          · exact all a (.tail _ ha)
              (by rw [posIn_cons_ne xs ex, posIn_cons_ne xs eq]; exact Nat.succ_lt_succ lt)

def minFreeAux (apart : Nat → Nat → Bool) (w : List Nat) (cur : Nat) : List Nat → Nat
  | [] => cur
  | b :: bs =>
    let next := if freeInList apart b w && b < cur then b else cur
    minFreeAux apart w next bs

/-- Least-named member of `w` free from earlier members in `w`. -/
def minFreeList (apart : Nat → Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: as => minFreeAux apart (a :: as) a as

private theorem minFreeAux_spec {apart : Nat → Nat → Bool} {w : List Nat} :
    ∀ (rem : List Nat) (cur : Nat),
      cur ∈ w → freeInList apart cur w = true →
      minFreeAux apart w cur rem ∈ w ∧ freeInList apart (minFreeAux apart w cur rem) w = true ∧
        minFreeAux apart w cur rem ≤ cur ∧
        ∀ b, b ∈ rem → freeInList apart b w = true → minFreeAux apart w cur rem ≤ b
  | [], cur, hmem, hfree =>
    ⟨hmem, hfree, Nat.le_refl _, fun _ hb => nomatch hb⟩
  | x :: xs, cur, hmem, hfree => by
    by_cases cond : (freeInList apart x w && x < cur) = true
    · have hif : minFreeAux apart w cur (x :: xs) = minFreeAux apart w x xs :=
        congrArg (fun t => minFreeAux apart w t xs) (if_pos cond)
      rw [hif]
      have hx := ListTests.and_true_iff.mp cond
      have xmem := (freeInList_iff.mp hx.1).1
      have ih := minFreeAux_spec xs x xmem hx.1
      refine ⟨ih.1, ih.2.1, Nat.le_trans ih.2.2.1 (Nat.le_of_lt (of_decide_eq_true hx.2)), fun b hb hfb => ?_⟩
      cases ListTests.mem_cons_iff.mp hb with
      | inl eq => exact eq ▸ ih.2.2.1
      | inr hb' => exact ih.2.2.2 b hb' hfb
    · have hif : minFreeAux apart w cur (x :: xs) = minFreeAux apart w cur xs :=
        congrArg (fun t => minFreeAux apart w t xs) (if_neg cond)
      rw [hif]
      have ih := minFreeAux_spec xs cur hmem hfree
      refine ⟨ih.1, ih.2.1, ih.2.2.1, fun b hb hfb => ?_⟩
      cases ListTests.mem_cons_iff.mp hb with
      | inl eq =>
        subst eq
        have nlt : ¬ b < cur := fun hlt =>
          cond (ListTests.and_true_iff.mpr ⟨hfb, decide_eq_true hlt⟩)
        exact Nat.le_trans ih.2.2.1 (Nat.ge_of_not_lt nlt)
      | inr hb' => exact ih.2.2.2 b hb' hfb

theorem minFreeList_spec {apart : Nat → Nat → Bool} :
    ∀ {a : Nat} {as : List Nat},
      minFreeList apart (a :: as) ∈ a :: as ∧
      freeInList apart (minFreeList apart (a :: as)) (a :: as) = true ∧
      ∀ b, b ∈ a :: as → freeInList apart b (a :: as) = true → minFreeList apart (a :: as) ≤ b
  | a, as => by
    have hfa : freeInList apart a (a :: as) = true := by unfold freeInList; rw [if_pos rfl]
    have spec := minFreeAux_spec (apart := apart) (w := a :: as) as a (.head _) hfa
    refine ⟨spec.1, spec.2.1, fun b hb hfb => ?_⟩
    cases ListTests.mem_cons_iff.mp hb with
    | inl eq => exact eq ▸ spec.2.2.1
    | inr hb' => exact spec.2.2.2 b hb' hfb

/-- Remove the first occurrence of `x`. -/
def eraseOnce (x : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => if x = a then as else a :: eraseOnce x as

theorem eraseOnce_spec {x : Nat} : ∀ {w : List Nat}, Distinct w → x ∈ w →
    (eraseOnce x w).length + 1 = w.length ∧
    Distinct (eraseOnce x w) ∧
    (∀ y, y ∈ eraseOnce x w ↔ y ∈ w ∧ y ≠ x) ∧
    (∀ y z, y ∈ eraseOnce x w → z ∈ eraseOnce x w →
      (posIn y (eraseOnce x w) < posIn z (eraseOnce x w) ↔ posIn y w < posIn z w))
  | [], _, hx => nomatch hx
  | a :: as, ⟨fresh, dist⟩, hx => by
    by_cases eq : x = a
    · subst eq
      have hif : eraseOnce x (x :: as) = as := if_pos rfl
      rw [hif]
      refine ⟨rfl, dist, fun y => ⟨fun hy => ⟨.tail _ hy, fun h => fresh (h ▸ hy)⟩,
        fun ⟨hy, hne⟩ => (ListTests.mem_cons_iff.mp hy).resolve_left hne⟩, fun y z hy hz => ?_⟩
      have nya : y ≠ x := fun h => fresh (h ▸ hy)
      have nza : z ≠ x := fun h => fresh (h ▸ hz)
      rw [posIn_cons_ne as nya, posIn_cons_ne as nza]
      exact ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩
    · have hif : eraseOnce x (a :: as) = a :: eraseOnce x as := if_neg eq
      rw [hif]
      have hxs := (ListTests.mem_cons_iff.mp hx).resolve_left eq
      have ih := eraseOnce_spec dist hxs
      have fresh' : ¬ a ∈ eraseOnce x as := fun ha => fresh ((ih.2.2.1 a).mp ha).1
      refine ⟨congrArg Nat.succ ih.1, ⟨fresh', ih.2.1⟩, fun y => ?_, fun y z hy hz => ?_⟩
      · constructor
        · intro hy
          cases ListTests.mem_cons_iff.mp hy with
          | inl h => exact ⟨h ▸ .head _, fun hax => eq (h ▸ hax).symm⟩
          | inr h => have r := (ih.2.2.1 y).mp h; exact ⟨.tail _ r.1, r.2⟩
        · intro ⟨hy, hne⟩
          cases ListTests.mem_cons_iff.mp hy with
          | inl h => exact h ▸ .head _
          | inr h => exact .tail _ ((ih.2.2.1 y).mpr ⟨h, hne⟩)
      · by_cases hy' : y = a <;> by_cases hz' : z = a
        · subst hy' hz'; exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.lt_irrefl _)⟩
        · rw [hy', posIn_cons_eq, posIn_cons_ne _ hz', posIn_cons_eq, posIn_cons_ne _ hz']
          exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => Nat.zero_lt_succ _⟩
        · rw [hz', posIn_cons_ne _ hy', posIn_cons_eq, posIn_cons_ne _ hy', posIn_cons_eq]
          exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
        · have hyr := (ListTests.mem_cons_iff.mp hy).resolve_left hy'
          have hzr := (ListTests.mem_cons_iff.mp hz).resolve_left hz'
          rw [posIn_cons_ne (eraseOnce x as) hy', posIn_cons_ne (eraseOnce x as) hz',
            posIn_cons_ne as hy', posIn_cons_ne as hz']
          exact ⟨fun h => Nat.succ_lt_succ ((ih.2.2.2 y z hyr hzr).mp (Nat.lt_of_succ_lt_succ h)),
            fun h => Nat.succ_lt_succ ((ih.2.2.2 y z hyr hzr).mpr (Nat.lt_of_succ_lt_succ h))⟩

def normalListFuel (apart : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, w => w
  | _ + 1, [] => []
  | k + 1, a :: as =>
    let b := minFreeList apart (a :: as)
    b :: normalListFuel apart k (eraseOnce b (a :: as))

/-- **Lexicographic normal form on an arbitrary distinct stretch `locs : List Nat`.** -/
def normalList (apart : Nat → Nat → Bool) (w : List Nat) : List Nat :=
  normalListFuel apart w.length w

theorem normalListFuel_spec (apart : Nat → Nat → Bool) :
    ∀ (k : Nat) {w : List Nat}, Distinct w → w.length = k →
      SameMembers w (normalListFuel apart k w)
  | 0, [], _, _ => ⟨trivial, rfl, fun _ => Iff.rfl⟩
  | 0, _ :: _, _, len => absurd len (by intro h; nomatch h)
  | _ + 1, [], _, len => absurd len (by intro h; nomatch h)
  | k + 1, x :: xs, dist, len => by
    unfold normalListFuel
    have sp := minFreeList_spec (apart := apart) (a := x) (as := xs)
    have er := eraseOnce_spec dist sp.1
    have ih := normalListFuel_spec apart k er.2.1 (Nat.succ.inj (er.1.trans len))
    have fresh : ¬ minFreeList apart (x :: xs) ∈ normalListFuel apart k (eraseOnce (minFreeList apart (x :: xs)) (x :: xs)) :=
      fun mem => ((er.2.2.1 _).mp ((ih.2.2 _).mp mem)).2 rfl
    refine ⟨⟨fresh, ih.1⟩, (congrArg Nat.succ ih.2.1).trans er.1, ?_⟩
    · intro y
      constructor
      · intro hy
        cases ListTests.mem_cons_iff.mp hy with
        | inl eq => exact eq ▸ sp.1
        | inr mem => exact ((er.2.2.1 y).mp ((ih.2.2 y).mp mem)).1
      · intro hy
        by_cases eq : y = minFreeList apart (x :: xs)
        · exact eq ▸ .head _
        · exact .tail _ ((ih.2.2 y).mpr ((er.2.2.1 y).mpr ⟨hy, eq⟩))

theorem normalList_sameMembers (apart : Nat → Nat → Bool) {w : List Nat} (dist : Distinct w) :
    SameMembers w (normalList apart w) :=
  normalListFuel_spec apart w.length dist rfl

private theorem normalListFuel_orients {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool} :
    ∀ (k : Nat) {w : List Nat}, Distinct w → w.length = k →
      DecidesApartOn joined w apart → OrientsList joined w w (normalListFuel apart k w)
  | 0, [], _, _, _ => fun _ _ ha => nomatch ha
  | 0, _ :: _, _, len, _ => absurd len (by intro h; nomatch h)
  | _ + 1, [], _, len, _ => absurd len (by intro h; nomatch h)
  | k + 1, x :: xs, dist, len, dec => by
    unfold normalListFuel
    have sp := minFreeList_spec (apart := apart) (a := x) (as := xs)
    have er := eraseOnce_spec dist sp.1
    have ihSpec := normalListFuel_spec apart k er.2.1 (Nat.succ.inj (er.1.trans len))
    have ih := normalListFuel_orients k er.2.1 (Nat.succ.inj (er.1.trans len))
      (fun a b ha hb => dec a b ((er.2.2.1 a).mp ha).1 ((er.2.2.1 b).mp hb).1)
    intro a b ha hb j lt
    by_cases eqa : a = minFreeList apart (x :: xs)
    · have minEq : minFreeList apart (x :: xs) = a := eqa.symm
      rw [minEq]
      have nb : b ≠ a := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
      rw [posIn_cons_eq, posIn_cons_ne _ nb]
      exact Nat.zero_lt_succ _
    · by_cases eqb : b = minFreeList apart (x :: xs)
      · have minEq : minFreeList apart (x :: xs) = b := eqb.symm
        rw [minEq]
        have apartab : apart a b = true := (freeInList_iff.mp (minEq ▸ sp.2.1)).2 a ha lt
        exact absurd j ((dec a b ha hb (minEq ▸ eqa)).mp apartab)
      · have ha' := (er.2.2.1 a).mpr ⟨ha, eqa⟩
        have hb' := (er.2.2.1 b).mpr ⟨hb, eqb⟩
        have lte := (er.2.2.2 a b ha' hb').mpr lt
        have ltih := ih a b ha' hb' j lte
        rw [posIn_cons_ne _ eqa, posIn_cons_ne _ eqb]
        exact Nat.succ_lt_succ ltih

theorem normalList_orients {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
    {locs w : List Nat} (dec : DecidesApartOn joined locs apart) (sw : SameMembers locs w) :
    OrientsList joined locs w (normalList apart w) := by
  have h := normalListFuel_orients w.length sw.1 rfl
    (fun a b ha hb => dec a b ((sw.2.2 a).mp ha) ((sw.2.2 b).mp hb))
  intro a b ha hb j lt
  exact h a b ((sw.2.2 a).mpr ha) ((sw.2.2 b).mpr hb) j lt

private theorem normalListFuel_least {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool} :
    ∀ (k : Nat) {w v : List Nat}, Distinct w → SameMembers w v → w.length = k →
      DecidesApartOn joined w apart → OrientsList joined w w v →
      lexLT v (normalListFuel apart k w) = false
  | 0, [], [], _, _, _, _, _ => rfl
  | 0, [], _ :: _, _, sv, _, _, _ => absurd sv.2.1 (by intro h; nomatch h)
  | 0, _ :: _, _, _, _, len, _, _ => absurd len (by intro h; nomatch h)
  | _ + 1, [], _, _, _, len, _, _ => absurd len (by intro h; nomatch h)
  | k + 1, x :: xs, [], _, sv, _, _, _ => absurd sv.2.1 (by intro h; nomatch h)
  | k + 1, x :: xs, y :: ys, distW, sv, len, dec, orients => by
    unfold normalListFuel
    have sp := minFreeList_spec (apart := apart) (a := x) (as := xs)
    have hyw : y ∈ x :: xs := (sv.2.2 y).mp (.head _)
    have hfy : freeInList apart y (x :: xs) = true := by
      refine freeInList_iff.mpr ⟨hyw, fun a ha lt => ?_⟩
      have ne : a ≠ y := fun eq => Nat.lt_irrefl _ (eq ▸ lt)
      refine (dec a y ha hyw ne).mpr fun j => ?_
      have lt' := orients a y ha hyw j lt
      have py : posIn y (y :: ys) = 0 := posIn_cons_eq y ys
      rw [py] at lt'
      exact absurd lt' (Nat.not_lt_zero _)
    have ble : minFreeList apart (x :: xs) ≤ y := sp.2.2 y hyw hfy
    unfold lexLT
    rw [if_neg (Nat.not_lt_of_le ble)]
    by_cases eq : y = minFreeList apart (x :: xs)
    · rw [if_pos eq]
      have hyEq : minFreeList apart (x :: xs) = y := eq.symm
      rw [hyEq]
      have er := eraseOnce_spec distW (hyEq ▸ sp.1)
      have freshY : ¬ y ∈ ys := sv.1.1
      have sm : SameMembers (eraseOnce y (x :: xs)) ys := by
        refine ⟨sv.1.2, Nat.succ.inj (sv.2.1.trans er.1.symm), fun z => ?_⟩
        constructor
        · intro hz
          have nzy : z ≠ y := fun h => freshY (h ▸ hz)
          exact (er.2.2.1 z).mpr ⟨(sv.2.2 z).mp (.tail _ hz), nzy⟩
        · intro hz
          have r := (er.2.2.1 z).mp hz
          exact (ListTests.mem_cons_iff.mp ((sv.2.2 z).mpr r.1)).resolve_left r.2
      refine normalListFuel_least k er.2.1 sm (Nat.succ.inj (er.1.trans len))
        (fun a b ha hb => dec a b ((er.2.2.1 a).mp ha).1 ((er.2.2.1 b).mp hb).1) ?_
      intro a b ha hb j lt
      have ha' := (er.2.2.1 a).mp ha
      have hb' := (er.2.2.1 b).mp hb
      have ltw := (er.2.2.2 a b ha hb).mp lt
      have ltv := orients a b ha'.1 hb'.1 j ltw
      rw [posIn_cons_ne ys ha'.2, posIn_cons_ne ys hb'.2] at ltv
      exact Nat.lt_of_succ_lt_succ ltv
    · rw [if_neg eq]

theorem normalList_least {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
    {locs w v : List Nat} (dec : DecidesApartOn joined locs apart)
    (sw : SameMembers locs w) (sv : SameMembers locs v) (orients : OrientsList joined locs w v) :
    lexLT v (normalList apart w) = false := by
  have smWV : SameMembers w v :=
    ⟨sv.1, sv.2.1.trans sw.2.1.symm, fun x => (sv.2.2 x).trans (sw.2.2 x).symm⟩
  refine normalListFuel_least w.length sw.1 smWV rfl
    (fun a b ha hb => dec a b ((sw.2.2 a).mp ha) ((sw.2.2 b).mp hb)) ?_
  intro a b ha hb j lt
  exact orients a b ((sw.2.2 a).mp ha) ((sw.2.2 b).mp hb) j lt

/-- **General normal-form agreement on arbitrary distinct `locs : List Nat`**, proved directly from
Newman's lemma (`OneEndWhateverOrder.one_end_of_joinable_forks`). -/
theorem normalList_agree {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
    {locs w₁ w₂ : List Nat} (dist : Distinct locs) (symm : ∀ a b, joined a b → joined b a)
    (dec : DecidesApartOn joined locs apart) (sw₁ : SameMembers locs w₁)
    (sw₂ : SameMembers locs w₂) (orients : OrientsList joined locs w₁ w₂) :
    normalList apart w₁ = normalList apart w₂ := by
  have sm1 : SameMembers locs (normalList apart w₁) := by
    have s := normalList_sameMembers apart sw₁.1
    exact ⟨s.1, s.2.1.trans sw₁.2.1, fun x => (s.2.2 x).trans (sw₁.2.2 x)⟩
  have sm2 : SameMembers locs (normalList apart w₂) := by
    have s := normalList_sameMembers apart sw₂.1
    exact ⟨s.1, s.2.1.trans sw₂.2.1, fun x => (s.2.2 x).trans (sw₂.2.2 x)⟩
  have o1 : OrientsList joined locs w₁ (normalList apart w₁) := normalList_orients dec sw₁
  have o2 : OrientsList joined locs w₁ (normalList apart w₂) :=
    orients.trans (normalList_orients dec sw₂)
  exact earlierEquiv_unique_of_newman dist symm dec sw₁ sm1 sm2 o1 o2
    (fun v sv ov => normalList_least dec sw₁ sv ((normalList_orients dec sw₁).trans ov))
    (fun v sv ov => normalList_least dec sw₂ sv ((normalList_orients dec sw₂).trans ov))

theorem normalList_iff {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
    {locs w₁ w₂ : List Nat} (dist : Distinct locs) (symm : ∀ a b, joined a b → joined b a)
    (dec : DecidesApartOn joined locs apart) (sw₁ : SameMembers locs w₁)
    (sw₂ : SameMembers locs w₂) :
    OrientsList joined locs w₁ w₂ ↔ normalList apart w₁ = normalList apart w₂ := by
  constructor
  · exact normalList_agree dist symm dec sw₁ sw₂
  · intro same
    have sm1 : SameMembers locs (normalList apart w₁) := by
      have s := normalList_sameMembers apart sw₁.1
      exact ⟨s.1, s.2.1.trans sw₁.2.1, fun x => (s.2.2 x).trans (sw₁.2.2 x)⟩
    have o1 := normalList_orients dec sw₁
    have o2 := OrientsList.symm symm sw₂ (same.symm ▸ normalList_orients dec sw₂)
    exact o1.trans o2

theorem normalList_normal {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
    {locs w : List Nat} (dist : Distinct locs) (symm : ∀ a b, joined a b → joined b a)
    (dec : DecidesApartOn joined locs apart) (sw : SameMembers locs w) :
    normalList apart (normalList apart w) = normalList apart w := by
  have sm1 : SameMembers locs (normalList apart w) := by
    have s := normalList_sameMembers apart sw.1
    exact ⟨s.1, s.2.1.trans sw.2.1, fun x => (s.2.2 x).trans (sw.2.2 x)⟩
  exact (normalList_agree dist symm dec sw sm1 (normalList_orients dec sw)).symm

end DistinctStretches


section Normal

variable {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool} {S m : Nat}

/-- **The decision the normal form needs.** `apart` decides, for every two different exchanges of
the stretch, that they are not joined: apartness is decided, and joining only up to its double
negation. -/
def DecidesApart (joined : Nat → Nat → Prop) (S m : Nat) (apart : Nat → Nat → Bool) : Prop :=
  ∀ i j, S ≤ i → i < S + m → S ≤ j → j < S + m → i ≠ j → (apart i j = true ↔ ¬ joined i j)

/-- Every step from `a`, among the next `d`, holds an exchange `apart` says is apart from `e`. -/
def apartBelow (apart : Nat → Nat → Bool) (w : Nat → Nat) (e a : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => apart (w (a + d)) e && apartBelow apart w e a d

theorem apartBelow_iff {w : Nat → Nat} {e a : Nat} : ∀ d : Nat,
    apartBelow apart w e a d = true ↔ ∀ p, a ≤ p → p < a + d → apart (w p) e = true
  | 0 => ⟨fun _ _ from_ below => absurd below (Nat.not_lt_of_le from_), fun _ => rfl⟩
  | d + 1 => show (apart (w (a + d)) e && apartBelow apart w e a d) = true ↔ _ from
    ListTests.and_true_iff.trans
      ⟨fun ⟨last, rest⟩ p from_ below => match Nat.lt_or_ge p (a + d) with
        | .inl lt => (apartBelow_iff d).mp rest p from_ lt
        | .inr ge => Eq.subst (motive := fun k => apart (w k) e = true)
            (Nat.le_antisymm (Nat.le_of_lt_succ below) ge).symm last,
       fun all => ⟨all (a + d) (Nat.le_add_right a d) (Nat.lt_succ_self _),
         (apartBelow_iff d).mpr fun p from_ below => all p from_ (Nat.lt_succ_of_lt below)⟩⟩

/-- In the arrangement taking exchange `e` to step `pos e`, step `p` holding exchange `w p`,
exchange `e` is free from step `A`: not before `A`, and apart from every exchange from `A` up to
it, so it can be brought to `A`. -/
def freeAt (apart : Nat → Nat → Bool) (pos w : Nat → Nat) (A e : Nat) : Bool :=
  Nat.ble A (pos e) && apartBelow apart w e A (excess (pos e) A)

theorem freeAt_iff {pos w : Nat → Nat} {A e : Nat} :
    freeAt apart pos w A e = true ↔ A ≤ pos e ∧ ∀ p, A ≤ p → p < pos e → apart (w p) e = true :=
  ListTests.and_true_iff.trans
    ⟨fun ⟨le, all⟩ =>
      have le' := Nat.le_of_ble_eq_true le
      ⟨le', fun p from_ below => (apartBelow_iff _).mp all p from_
        (Nat.lt_of_lt_of_le below (Nat.le_of_eq (add_excess_of_le le').symm))⟩,
     fun ⟨le, all⟩ => ⟨Nat.ble_eq_true_of_le le, (apartBelow_iff _).mpr fun p from_ below =>
       all p from_ (Nat.lt_of_lt_of_le below (Nat.le_of_eq (add_excess_of_le le)))⟩⟩

/-- The exchange stage `k` of the sort brings to step `S + k`: the least exchange of the stretch,
by its name, free from there in the arrangement the commutations `us` have reached. -/
def normalPick (apart : Nat → Nat → Bool) (S m : Nat) (π σ : Nat → Nat) (k : Nat)
    (us : List Nat) : Nat :=
  firstWhere (freeAt apart (fun i => place us (π i)) (fun p => σ (origin us p)) (S + k)) S m

/-- Stage `k` of the sort: bring that exchange forward to step `S + k`. -/
def normalNext (apart : Nat → Nat → Bool) (S m : Nat) (π σ : Nat → Nat) (k : Nat)
    (us : List Nat) : List Nat :=
  us ++ lowering (S + k) (excess (place us (π (normalPick apart S m π σ k us))) (S + k))

/-- The commutations of the first `k` stages of the sort. -/
def normalSteps (apart : Nat → Nat → Bool) (S m : Nat) (π σ : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => normalNext apart S m π σ k (normalSteps apart S m π σ k)

/-- **The lexicographic normal form** of the arrangement `(π, σ)` of a stretch: the step its sort
takes each exchange to. The exchanges are named by the numbers `π` arranges, and each step of
the normal form holds the least-named exchange that can be brought there. -/
def normalForm (apart : Nat → Nat → Bool) (S m : Nat) (π σ : Nat → Nat) (i : Nat) : Nat :=
  place (normalSteps apart S m π σ m) (π i)

/-- The exchange a stage picks is of the stretch and free: the exchange already at the step is. -/
theorem pick_spec {π σ : Nat → Nat} (reindex : Reindexes S m π σ) {k : Nat} (lt : k < m)
    {us : List Nat} (within : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) us) :
    S ≤ normalPick apart S m π σ k us ∧ normalPick apart S m π σ k us < S + m ∧
      freeAt apart (fun i => place us (π i)) (fun p => σ (origin us p)) (S + k)
        (normalPick apart S m π σ k us) = true :=
  have cur := reindex.comp (reindexes_of_within within)
  have hc := (cur (S + k) (Nat.le_add_right S k) (Nat.add_lt_add_left lt S)).2
  have free : freeAt apart (fun i => place us (π i)) (fun p => σ (origin us p)) (S + k)
      (σ (origin us (S + k))) = true :=
    freeAt_iff.mpr ⟨Nat.le_of_eq hc.2.2.symm, fun _ from_ below =>
      absurd (Nat.lt_of_lt_of_le below (Nat.le_of_eq hc.2.2)) (Nat.not_lt_of_le from_)⟩
  have found := firstWhere_found
    (freeAt apart (fun i => place us (π i)) (fun p => σ (origin us p)) (S + k)) S m
    (σ (origin us (S + k))) hc.1 hc.2.1 free
  ⟨firstWhere_ge _ S m, Nat.lt_of_le_of_lt found.1 hc.2.1, found.2⟩

/-- **The pick is the least-named free exchange**: every exchange of the stretch named before it is
not free at that stage. -/
theorem pick_least {π σ : Nat → Nat} {k : Nat} {us : List Nat} {j : Nat} (from_ : S ≤ j)
    (below : j < normalPick apart S m π σ k us) :
    freeAt apart (fun i => place us (π i)) (fun p => σ (origin us p)) (S + k) j = false :=
  firstWhere_before _ S m j from_ below

/-- One stage commutes exchanges not joined, within the stretch, leaves the steps before it and
brings the picked exchange to its step. -/
theorem next_spec {π σ : Nat → Nat} (decides : DecidesApart joined S m apart)
    (reindex : Reindexes S m π σ) {k : Nat} (lt : k < m) {us : List Nat}
    (within : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) us)
    (commutes : Commutes (fun a b => joined (σ a) (σ b)) us) :
    EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (normalNext apart S m π σ k us) ∧
    Commutes (fun a b => joined (σ a) (σ b)) (normalNext apart S m π σ k us) ∧
    (∀ p, p < S + k → origin (normalNext apart S m π σ k us) p = origin us p) ∧
    σ (origin (normalNext apart S m π σ k us) (S + k)) = normalPick apart S m π σ k us :=
  have cur := reindex.comp (reindexes_of_within within)
  have spec := pick_spec (apart := apart) reindex lt within
  have free := freeAt_iff.mp spec.2.2
  have he := (cur (normalPick apart S m π σ k us) spec.1 spec.2.1).1
  have hq : S + k + excess (place us (π (normalPick apart S m π σ k us))) (S + k) =
      place us (π (normalPick apart S m π σ k us)) := add_excess_of_le free.1
  have eqe : σ (origin us (S + k + excess (place us (π (normalPick apart S m π σ k us))) (S + k))) =
      normalPick apart S m π σ k us :=
    (congrArg (fun q => σ (origin us q)) hq).trans he.2.2
  ⟨EachStep.append within (lowering_inside (Nat.le_add_right S k)
      (Eq.subst (motive := (· < S + m)) hq.symm he.2.1)),
   Commutes.append commutes
     (lowering_commutes (a := S + k) (J := fun a b => joined (σ (origin us a)) (σ (origin us b)))
       fun p from_ below link =>
         have below' : p < place us (π (normalPick apart S m π σ k us)) :=
           Eq.subst (motive := (p < ·)) hq below
         have hp := (cur p (Nat.le_trans (Nat.le_add_right S k) from_)
           (Nat.lt_trans below' he.2.1)).2
         have ne : σ (origin us p) ≠ normalPick apart S m π σ k us := fun same =>
           absurd (Eq.subst (motive := fun x => place us (π x) <
               place us (π (normalPick apart S m π σ k us))) same
             (Eq.subst (motive := (· < place us (π (normalPick apart S m π σ k us))))
               hp.2.2.symm below')) (Nat.lt_irrefl _)
         (decides _ _ hp.1 hp.2.1 spec.1 spec.2.1 ne).mp (free.2 p from_ below')
           (Eq.subst (motive := fun x => joined (σ (origin us p)) x) eqe link)),
   fun p below => (origin_append us _ p).trans
     (congrArg (origin us) (origin_lowering_below below)),
   (congrArg σ ((origin_append us _ (S + k)).trans
     (congrArg (origin us) (origin_lowering_top (S + k) _)))).trans eqe⟩

/-- Each stage of the sort commutes, within the stretch, exchanges not joined. -/
theorem normalSteps_spec {π σ : Nat → Nat} (decides : DecidesApart joined S m apart)
    (reindex : Reindexes S m π σ) : ∀ k, k ≤ m →
    EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (normalSteps apart S m π σ k) ∧
    Commutes (fun a b => joined (σ a) (σ b)) (normalSteps apart S m π σ k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, le =>
    have prev := normalSteps_spec decides reindex k (Nat.le_of_succ_le le)
    have next := next_spec decides reindex le prev.1 prev.2
    ⟨next.1, next.2.1⟩

/-- Later stages leave the steps earlier stages have filled. -/
theorem normalSteps_stable {π σ : Nat → Nat} (decides : DecidesApart joined S m apart)
    (reindex : Reindexes S m π σ) {k : Nat} : ∀ j, k + j ≤ m → ∀ p, p < S + k →
      origin (normalSteps apart S m π σ (k + j)) p = origin (normalSteps apart S m π σ k) p
  | 0, _, _, _ => rfl
  | j + 1, le, p, below =>
    have s := normalSteps_spec decides reindex (k + j) (Nat.le_of_succ_le le)
    have n := next_spec decides reindex le s.1 s.2
    (n.2.2.1 p (Nat.lt_of_lt_of_le below (Nat.add_le_add_left (Nat.le_add_right k j) S))).trans
      (normalSteps_stable decides reindex j (Nat.le_of_succ_le le) p below)

/-- The normal form is an arrangement of the stretch. -/
theorem normalForm_reindexes {π σ : Nat → Nat} (decides : DecidesApart joined S m apart)
    (reindex : Reindexes S m π σ) :
    Reindexes S m (normalForm apart S m π σ) (fun p => σ (origin (normalSteps apart S m π σ m) p)) :=
  reindex.comp (reindexes_of_within (normalSteps_spec decides reindex m (Nat.le_refl m)).1)

/-- **The normal form is reached** from the arrangement by commuting exchanges not joined. -/
theorem normalForm_rearranges {π σ : Nat → Nat} (decides : DecidesApart joined S m apart)
    (reindex : Reindexes S m π σ) : Rearranges joined S m π σ (normalForm apart S m π σ) :=
  have spec := normalSteps_spec decides reindex m (Nat.le_refl m)
  ⟨normalSteps apart S m π σ m, spec.1, spec.2, fun _ _ _ => rfl⟩

/-- **Being free carries between arrangements alike so far.** Where two arrangements hold the same
exchanges at the steps before `A` and the second takes joined exchanges in the order the first
does, an exchange free from `A` in the first is free from `A` in the second. -/
theorem free_transfer {pos₁ w₁ pos₂ w₂ : Nat → Nat} {A : Nat}
    (decides : DecidesApart joined S m apart) (cur₁ : Reindexes S m pos₁ w₁)
    (cur₂ : Reindexes S m pos₂ w₂) (start : S ≤ A) (prefix_ : ∀ p, S ≤ p → p < A → w₁ p = w₂ p)
    (orients : Orients joined S m pos₂ pos₁) {i : Nat} (hi : S ≤ i) (hi' : i < S + m)
    (free₁ : freeAt apart pos₁ w₁ A i = true) : freeAt apart pos₂ w₂ A i = true :=
  have f := freeAt_iff.mp free₁
  have ci₂ := (cur₂ i hi hi').1
  have placed : A ≤ pos₂ i := match Nat.lt_or_ge (pos₂ i) A with
    | .inl lt =>
      have back : w₁ (pos₂ i) = i := (prefix_ (pos₂ i) ci₂.1 lt).trans ci₂.2.2
      have h := (cur₁ (pos₂ i) ci₂.1 ci₂.2.1).2
      absurd (Nat.lt_of_le_of_lt f.1 (Eq.subst (motive := fun k => pos₁ k < A) back
          (Eq.subst (motive := (· < A)) h.2.2.symm lt)))
        (Nat.lt_irrefl A)
    | .inr ge => ge
  freeAt_iff.mpr ⟨placed, fun p from_ below =>
    have hp : S ≤ p ∧ p < S + m := ⟨Nat.le_trans start from_, Nat.lt_trans below ci₂.2.1⟩
    have cj₂ := (cur₂ p hp.1 hp.2).2
    match h : apart (w₂ p) i with
    | true => rfl
    | false =>
      have ne : w₂ p ≠ i := fun same => absurd
        (Eq.subst (motive := fun k => pos₂ k < pos₂ i) same
          (Eq.subst (motive := (· < pos₂ i)) cj₂.2.2.symm below)) (Nat.lt_irrefl _)
      have notNot : ¬ ¬ joined (w₂ p) i := fun apartj => Bool.noConfusion
        (h.symm.trans ((decides (w₂ p) i cj₂.1 cj₂.2.1 hi hi' ne).mpr apartj))
      have cj₁ := (cur₁ (w₂ p) cj₂.1 cj₂.2.1).1
      have before : pos₁ (w₂ p) < pos₁ i := match Nat.lt_or_ge (pos₁ (w₂ p)) (pos₁ i) with
        | .inl lt => lt
        | .inr ge => absurd (fun link => absurd (orients (w₂ p) i cj₂.1 cj₂.2.1 hi hi' link
            (Eq.subst (motive := (· < pos₂ i)) cj₂.2.2.symm below)) (Nat.not_lt_of_le ge)) notNot
      have later : A ≤ pos₁ (w₂ p) := match Nat.lt_or_ge (pos₁ (w₂ p)) A with
        | .inl lt =>
          have back : w₂ (pos₁ (w₂ p)) = w₂ p := (prefix_ _ cj₁.1 lt).symm.trans cj₁.2.2
          have h2 := (cur₂ (pos₁ (w₂ p)) cj₁.1 cj₁.2.1).2
          have eqpq : p = pos₁ (w₂ p) :=
            cj₂.2.2.symm.trans ((congrArg pos₂ back).symm.trans h2.2.2)
          absurd (Nat.lt_of_le_of_lt from_ (Eq.subst (motive := (· < A)) eqpq.symm lt))
            (Nat.lt_irrefl A)
        | .inr ge => ge
      Bool.noConfusion (h.symm.trans (Eq.subst (motive := fun k => apart k i = true) cj₁.2.2
        (f.2 (pos₁ (w₂ p)) later before)))⟩

/-- **The normal form is lexicographically least.** Of every arrangement reached, the normal form
holds, at the first step where the two differ, the lesser-named exchange: where they hold the
same exchanges before step `S + k`, the normal form's exchange there is no greater. -/
theorem normalForm_least {π σ π' σ' : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) (reindex : Reindexes S m π σ)
    (reindex' : Reindexes S m π' σ') (re : Rearranges joined S m π σ π') {k : Nat} (lt : k < m)
    (before : ∀ p, S ≤ p → p < S + k → σ (origin (normalSteps apart S m π σ m) p) = σ' p) :
    σ (origin (normalSteps apart S m π σ m) (S + k)) ≤ σ' (S + k) :=
  match le_dest lt with
  | ⟨j, hm⟩ =>
    have sk := normalSteps_spec decides reindex k (Nat.le_of_lt lt)
    have nk := next_spec decides reindex lt sk.1 sk.2
    have meq : m = k + (j + 1) := hm.trans (Nat.add_right_comm k 1 j)
    have final : ∀ q, q < S + k → origin (normalSteps apart S m π σ m) q =
        origin (normalSteps apart S m π σ k) q := fun q below =>
      Eq.subst (motive := fun n => origin (normalSteps apart S m π σ n) q =
          origin (normalSteps apart S m π σ k) q) meq.symm
        (normalSteps_stable decides reindex (j + 1) (Nat.le_of_eq meq.symm) q below)
    have here : origin (normalSteps apart S m π σ m) (S + k) =
        origin (normalSteps apart S m π σ (k + 1)) (S + k) :=
      Eq.subst (motive := fun n => origin (normalSteps apart S m π σ n) (S + k) =
          origin (normalSteps apart S m π σ (k + 1)) (S + k)) hm.symm
        (normalSteps_stable decides reindex j (Nat.le_of_eq hm.symm) (S + k) (Nat.lt_succ_self _))
    have cur := reindex.comp (reindexes_of_within sk.1)
    have hS : S + k < S + m := Nat.add_lt_add_left lt S
    have hj := (reindex' (S + k) (Nat.le_add_right S k) hS).2
    have free' : freeAt apart π' σ' (S + k) (σ' (S + k)) = true :=
      freeAt_iff.mpr ⟨Nat.le_of_eq hj.2.2.symm, fun _ from_ below =>
        absurd (Nat.lt_of_lt_of_le below (Nat.le_of_eq hj.2.2)) (Nat.not_lt_of_le from_)⟩
    have free := free_transfer decides reindex' cur (Nat.le_add_right S k)
      (fun q hq hq' => ((before q hq hq').symm.trans (congrArg σ (final q hq'))))
      ((Orients.symm reindex symm (commutes_orients reindex sk.2)).trans (re.orients reindex))
      hj.1 hj.2.1 free'
    have found := firstWhere_found _ S m _ hj.1 hj.2.1 free
    Nat.le_trans (Nat.le_of_eq ((congrArg σ here).trans nk.2.2.2)) found.1

private theorem sameMembers_map_steps {π σ : Nat → Nat} (reindex : Reindexes S m π σ) :
    SameMembers (steps S m) ((steps S m).map σ) := by
  have inj : ∀ a b, a ∈ steps S m → b ∈ steps S m → σ a = σ b → a = b := fun a b ha hb eq => by
    have h₁ := (reindex a (steps_mem ha) (steps_within ha)).2.2.2
    have h₂ := (reindex b (steps_mem hb) (steps_within hb)).2.2.2
    exact (h₁.symm.trans (congrArg π eq)).trans h₂
  refine ⟨distinct_map_on inj (steps_distinct S m),
    length_map σ (steps S m), fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := preimage_of_mem_map hx
    have h := (reindex p (steps_mem hp) (steps_within hp)).2
    exact steps_of_within h.1 h.2.1
  · intro hx
    have h := (reindex x (steps_mem hx) (steps_within hx)).1
    have hp : π x ∈ steps S m := steps_of_within h.1 h.2.1
    exact h.2.2 ▸ mem_map_of hp

private theorem sub_lt_left {a b c : Nat} (h1 : a ≤ b) (h2 : b < a + c) : b - a < c :=
  Naturals.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq (add_sub_of_le h1)) h2)

private theorem sub_lt_sub_r {a x y : Nat} (h1 : a ≤ x) (h2 : x < y) : x - a < y - a :=
  Naturals.lt_of_add_lt_add_left
    (Nat.lt_of_le_of_lt (Nat.le_of_eq (add_sub_of_le h1))
      (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (add_sub_of_le (Nat.le_trans h1 (Nat.le_of_lt h2))).symm)))

private theorem posIn_map_steps {π σ : Nat → Nat} (reindex : Reindexes S m π σ)
    {i : Nat} (hi : S ≤ i) (hi' : i < S + m) :
    posIn i ((steps S m).map σ) = π i - S := by
  have h := (reindex i hi hi').1
  have lt : π i - S < ((steps S m).map σ).length := by
    rw [length_map, steps_length]
    exact sub_lt_left h.1 h.2.1
  have eqNth : nthNat ((steps S m).map σ) (π i - S) = i :=
    (nthNat_map_steps (sub_lt_left h.1 h.2.1)).trans
      ((congrArg σ (add_sub_of_le h.1)).trans h.2.2)
  exact (congrArg (fun x => posIn x ((steps S m).map σ)) eqNth).symm.trans
    (posIn_nthNat (sameMembers_map_steps reindex).1 lt)

private theorem orients_iff_orientsList {π₁ σ₁ π₂ σ₂ : Nat → Nat}
    (reindex₁ : Reindexes S m π₁ σ₁) (reindex₂ : Reindexes S m π₂ σ₂) :
    Orients joined S m π₁ π₂ ↔
      OrientsList joined (steps S m) ((steps S m).map σ₁) ((steps S m).map σ₂) := by
  constructor
  · intro h a b ha hb j lt
    have l₁ := posIn_map_steps reindex₁ (steps_mem ha) (steps_within ha)
    have l₂ := posIn_map_steps reindex₁ (steps_mem hb) (steps_within hb)
    have r₁ := posIn_map_steps reindex₂ (steps_mem ha) (steps_within ha)
    have r₂ := posIn_map_steps reindex₂ (steps_mem hb) (steps_within hb)
    rw [l₁, l₂] at lt
    rw [r₁, r₂]
    have h1 := (reindex₁ a (steps_mem ha) (steps_within ha)).1.1
    have h2 := (reindex₂ b (steps_mem hb) (steps_within hb)).1.1
    have lt1 : π₁ a < π₁ b := by
      have s := Nat.add_lt_add_left lt S
      rwa [add_sub_of_le h1, add_sub_of_le (reindex₁ b (steps_mem hb) (steps_within hb)).1.1] at s
    have lt2 := h a b (steps_mem ha) (steps_within ha) (steps_mem hb) (steps_within hb) j lt1
    exact sub_lt_sub_r (reindex₂ a (steps_mem ha) (steps_within ha)).1.1 lt2
  · intro h a b ha ha' hb hb' j lt
    have ma : a ∈ steps S m := steps_of_within ha ha'
    have mb : b ∈ steps S m := steps_of_within hb hb'
    have l₁ := posIn_map_steps reindex₁ ha ha'
    have l₂ := posIn_map_steps reindex₁ hb hb'
    have r₁ := posIn_map_steps reindex₂ ha ha'
    have r₂ := posIn_map_steps reindex₂ hb hb'
    have lt1 : posIn a ((steps S m).map σ₁) < posIn b ((steps S m).map σ₁) := by
      rw [l₁, l₂]; exact sub_lt_sub_r (reindex₁ a ha ha').1.1 lt
    have lt2 := h a b ma mb j lt1
    rw [r₁, r₂] at lt2
    have h1 := (reindex₂ a ha ha').1.1
    have h2 := (reindex₂ b hb hb').1.1
    have s := Nat.add_lt_add_left lt2 S
    rwa [add_sub_of_le h1, add_sub_of_le h2] at s

private theorem nfWord_agree {π₁ σ₁ π₂ σ₂ : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) (reindex₁ : Reindexes S m π₁ σ₁)
    (reindex₂ : Reindexes S m π₂ σ₂) (orients : Orients joined S m π₁ π₂) :
    ∀ p, S ≤ p → p < S + m →
      σ₁ (origin (normalSteps apart S m π₁ σ₁ m) p) =
        σ₂ (origin (normalSteps apart S m π₂ σ₂ m) p) := by
  let nfσ₁ := fun p => σ₁ (origin (normalSteps apart S m π₁ σ₁ m) p)
  let nfσ₂ := fun p => σ₂ (origin (normalSteps apart S m π₂ σ₂ m) p)
  have nfRe₁ := normalForm_reindexes decides reindex₁
  have nfRe₂ := normalForm_reindexes decides reindex₂
  have decOn : DecidesApartOn joined (steps S m) apart :=
    fun a b ha hb => decides a b (steps_mem ha) (steps_within ha) (steps_mem hb) (steps_within hb)
  have isMin : ∀ {π σ : Nat → Nat} (re : Reindexes S m π σ) v,
      SameMembers (steps S m) v →
      OrientsList joined (steps S m) ((steps S m).map (fun p => σ (origin (normalSteps apart S m π σ m) p))) v →
      lexLT v ((steps S m).map (fun p => σ (origin (normalSteps apart S m π σ m) p))) = false := by
    intro π σ re v sv ov
    let π' : Nat → Nat := fun i => S + posIn i v
    let σ' : Nat → Nat := fun p => nthNat v (p - S)
    have re' : Reindexes S m π' σ' := fun i hi hi' => by
      have lenV : v.length = m := sv.2.1.trans (steps_length S m)
      have hiv : i ∈ v := (sv.2.2 i).mpr (steps_of_within hi hi')
      have piv : posIn i v < m := Nat.lt_of_lt_of_eq (posIn_lt_length hiv) lenV
      have nmem : nthNat v (i - S) ∈ v := nthNat_mem (Nat.lt_of_lt_of_eq (sub_lt_left hi hi') lenV.symm)
      have nst := (sv.2.2 _).mp nmem
      refine ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left piv S, ?_⟩,
        ⟨steps_mem nst, steps_within nst, ?_⟩⟩
      · exact (congrArg (nthNat v) (Naturals.add_sub_cancel_left S (posIn i v))).trans (nthNat_posIn hiv)
      · exact (congrArg (S + ·)
          (posIn_nthNat sv.1 (Nat.lt_of_lt_of_eq (sub_lt_left hi hi') lenV.symm))).trans
          (add_sub_of_le hi)
    have ori' : Orients joined S m (normalForm apart S m π σ) π' := by
      intro a b ha ha' hb hb' j lt
      have l₁ := posIn_map_steps (normalForm_reindexes decides re) ha ha'
      have ma := steps_of_within ha ha'
      have mb := steps_of_within hb hb'
      have l₂ := posIn_map_steps (normalForm_reindexes decides re) hb hb'
      have lt1 : posIn a ((steps S m).map (fun p => σ (origin (normalSteps apart S m π σ m) p))) <
          posIn b ((steps S m).map (fun p => σ (origin (normalSteps apart S m π σ m) p))) := by
        rw [l₁, l₂]; exact sub_lt_sub_r (normalForm_reindexes decides re a ha ha').1.1 lt
      exact Nat.add_lt_add_left (ov a b ma mb j lt1) S
    have rear : Rearranges joined S m π σ π' :=
      (rearranges_iff symm re re').mpr (((normalForm_rearranges decides re).orients re).trans ori')
    have lenEq : ((steps S m).map (fun p => σ (origin (normalSteps apart S m π σ m) p))).length = v.length :=
      (length_map _ _).trans sv.2.1.symm
    by_cases same : (steps S m).map (fun p => σ (origin (normalSteps apart S m π σ m) p)) = v
    · rw [← same]; exact lexLT_irrefl _
    · refine lexLT_of_least_diff lenEq ?_ same
      intro k hk pref
      have hm : k < m := Nat.lt_of_lt_of_eq hk ((length_map _ _).trans (steps_length S m))
      have before : ∀ p, S ≤ p → p < S + k →
          σ (origin (normalSteps apart S m π σ m) p) = σ' p := fun p hp hp' => by
        have pk : p - S < k := sub_lt_left hp hp'
        have eqp := pref (p - S) pk
        rw [nthNat_map_steps (Nat.lt_trans pk hm), add_sub_of_le hp] at eqp
        exact eqp
      have least := normalForm_least symm decides re re' rear hm before
      rw [nthNat_map_steps hm]
      exact Nat.le_trans least (Nat.le_of_eq (congrArg (nthNat v) (Naturals.add_sub_cancel_left S k)))
  have o₁ : OrientsList joined (steps S m) ((steps S m).map σ₁) ((steps S m).map nfσ₁) :=
    (orients_iff_orientsList reindex₁ nfRe₁).mp ((normalForm_rearranges decides reindex₁).orients reindex₁)
  have o₂ : OrientsList joined (steps S m) ((steps S m).map σ₁) ((steps S m).map nfσ₂) :=
    (orients_iff_orientsList reindex₁ nfRe₂).mp
      (orients.trans ((normalForm_rearranges decides reindex₂).orients reindex₂))
  have eqWords : (steps S m).map nfσ₁ = (steps S m).map nfσ₂ :=
    earlierEquiv_unique_of_newman (steps_distinct S m) symm decOn
      (sameMembers_map_steps reindex₁) (sameMembers_map_steps nfRe₁) (sameMembers_map_steps nfRe₂)
      o₁ o₂ (isMin reindex₁) (isMin reindex₂)
  intro p hp hp'
  have kp : p - S < m := sub_lt_left hp hp'
  have hnth := congrArg (fun l => nthNat l (p - S)) eqWords
  dsimp only at hnth
  rw [nthNat_map_steps kp, nthNat_map_steps kp, add_sub_of_le hp] at hnth
  exact hnth

/-- **The sort depends only on the order of joined exchanges**, derived from Newman's lemma
(`OneEndWhateverOrder.one_end_of_joinable_forks`) via `normalSteps_stable`. -/
theorem normalSteps_agree {π₁ σ₁ π₂ σ₂ : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) (reindex₁ : Reindexes S m π₁ σ₁)
    (reindex₂ : Reindexes S m π₂ σ₂) (orients : Orients joined S m π₁ π₂) :
    ∀ k, k ≤ m → ∀ p, S ≤ p → p < S + k →
      σ₁ (origin (normalSteps apart S m π₁ σ₁ k) p) = σ₂ (origin (normalSteps apart S m π₂ σ₂ k) p) := by
  intro k hk p hp hpk
  obtain ⟨j, hm⟩ := le_dest hk
  subst hm
  have s1 := normalSteps_stable decides reindex₁ j (Nat.le_refl _) p hpk
  have s2 := normalSteps_stable decides reindex₂ j (Nat.le_refl _) p hpk
  exact (congrArg σ₁ s1.symm).trans
    ((nfWord_agree symm decides reindex₁ reindex₂ orients p hp (Nat.lt_of_lt_of_le hpk (Nat.add_le_add_left hk S))).trans
      (congrArg σ₂ s2))

/-- So two arrangements taking joined exchanges in the same order have the same normal form. -/
theorem normalForm_agree {π₁ σ₁ π₂ σ₂ : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) (reindex₁ : Reindexes S m π₁ σ₁)
    (reindex₂ : Reindexes S m π₂ σ₂) (orients : Orients joined S m π₁ π₂) {i : Nat}
    (hi : S ≤ i) (hi' : i < S + m) :
    normalForm apart S m π₁ σ₁ i = normalForm apart S m π₂ σ₂ i :=
  have words := nfWord_agree symm decides reindex₁ reindex₂ orients
  have h₁ := (normalForm_reindexes decides reindex₁ i hi hi').1
  have same : σ₂ (origin (normalSteps apart S m π₂ σ₂ m) (normalForm apart S m π₁ σ₁ i)) = i :=
    (words _ h₁.1 h₁.2.1).symm.trans h₁.2.2
  have h₂ := (normalForm_reindexes decides reindex₂ _ h₁.1 h₁.2.1).2
  (Eq.subst (motive := fun k => normalForm apart S m π₂ σ₂ k = normalForm apart S m π₁ σ₁ i)
    same h₂.2.2).symm

/-- **The normal form theorem.** With joining symmetric and apartness decided on the stretch,
two arrangements of it are reached from each other by commuting exchanges not joined exactly
where they have the same lexicographic normal form. -/
theorem normalForm_iff {π₁ σ₁ π₂ σ₂ : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) (reindex₁ : Reindexes S m π₁ σ₁)
    (reindex₂ : Reindexes S m π₂ σ₂) :
    Rearranges joined S m π₁ σ₁ π₂ ↔
      ∀ i, S ≤ i → i < S + m → normalForm apart S m π₁ σ₁ i = normalForm apart S m π₂ σ₂ i :=
  ⟨fun re _ hi hi' =>
    normalForm_agree symm decides reindex₁ reindex₂ (re.orients reindex₁) hi hi',
   fun same => (rearranges_iff symm reindex₁ reindex₂).mpr
     (((normalForm_rearranges decides reindex₁).orients reindex₁).trans
       ((show Orients joined S m (normalForm apart S m π₁ σ₁) (normalForm apart S m π₂ σ₂) from
         fun i j hi hi' hj hj' _ lt =>
           Eq.subst (motive := fun k => k < normalForm apart S m π₂ σ₂ j) (same i hi hi')
             (Eq.subst (motive := fun k => normalForm apart S m π₁ σ₁ i < k) (same j hj hj') lt)).trans
         (Orients.symm reindex₂ symm ((normalForm_rearranges decides reindex₂).orients reindex₂))))⟩

/-- The normal form is its own normal form. -/
theorem normalForm_normal {π σ : Nat → Nat} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) (reindex : Reindexes S m π σ) {i : Nat}
    (hi : S ≤ i) (hi' : i < S + m) :
    normalForm apart S m (normalForm apart S m π σ)
        (fun p => σ (origin (normalSteps apart S m π σ m) p)) i = normalForm apart S m π σ i :=
  ((normalForm_iff symm decides reindex (normalForm_reindexes decides reindex)).mp
    (normalForm_rearranges decides reindex) i hi hi').symm

end Normal

/-! ## What the normal form needs: the boundary -/

section Boundary

variable {joined : Nat → Nat → Prop} {S m : Nat}

/-- Whether two functions agree at each of the `n` numbers from `a`. -/
def agreeFrom (f g : Nat → Nat) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => Nat.beq (f a) (g a) && agreeFrom f g (a + 1) n

theorem agreeFrom_iff {f g : Nat → Nat} : ∀ (a n : Nat),
    agreeFrom f g a n = true ↔ ∀ i, a ≤ i → i < a + n → f i = g i
  | _, 0 => ⟨fun _ _ from_ below => absurd below (Nat.not_lt_of_le from_), fun _ => rfl⟩
  | a, n + 1 => show (Nat.beq (f a) (g a) && agreeFrom f g (a + 1) n) = true ↔ _ from
    ListTests.and_true_iff.trans
      ⟨fun ⟨here, rest⟩ i from_ below => match Nat.decEq i a with
        | .isTrue same => Eq.subst (motive := fun k => f k = g k) same.symm
            (Nat.eq_of_beq_eq_true here)
        | .isFalse other => (agreeFrom_iff (a + 1) n).mp rest i
            (Nat.succ_le_of_lt (lt_of_le_ne from_ fun e => other e.symm))
            (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.add_right_comm a 1 n).symm)),
       fun all => ⟨Eq.subst (motive := fun k => Nat.beq (f a) k = true)
           (all a (Nat.le_refl a) (Nat.lt_succ_of_le (Nat.le_add_right a n))) (beq_self (f a)),
         (agreeFrom_iff (a + 1) n).mpr fun i from_ below => all i (Nat.le_of_succ_le from_)
           (Nat.lt_of_lt_of_le below (Nat.le_of_eq (Nat.add_right_comm a 1 n)))⟩⟩

/-- **A complete invariant of arrangements**: two arrangements of the stretch are reached from
each other exactly where it agrees on them over the stretch. -/
def CompleteInvariant (joined : Nat → Nat → Prop) (S m : Nat)
    (N : (Nat → Nat) → (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ π σ π' σ', Reindexes S m π σ → Reindexes S m π' σ' →
    (Rearranges joined S m π σ π' ↔ ∀ i, S ≤ i → i < S + m → N π σ i = N π' σ' i)

/-- Given a decision of apartness, the normal form is a complete invariant. -/
theorem normalForm_complete {apart : Nat → Nat → Bool} (symm : ∀ a b, joined a b → joined b a)
    (decides : DecidesApart joined S m apart) :
    CompleteInvariant joined S m (normalForm apart S m) :=
  fun _ _ _ _ reindex reindex' => normalForm_iff symm decides reindex reindex'

/-- The arrangement bringing exchange `j` to the step after exchange `i`. -/
def pairFirst (i j : Nat) : List Nat :=
  lowering (i + 1) (excess j (i + 1))

/-- And the one taking the two the other way. -/
def pairSecond (i j : Nat) : List Nat :=
  pairFirst i j ++ [i]

theorem pair_within {i j : Nat} (hi : S ≤ i) (lt : i < j) (hj : j < S + m) :
    EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (pairFirst i j) ∧
      EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (pairSecond i j) :=
  have first : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (pairFirst i j) :=
    lowering_inside (Nat.le_succ_of_le hi)
      (Eq.subst (motive := (· < S + m)) (add_excess_of_le lt).symm hj)
  ⟨first, EachStep.append first ⟨⟨hi, Nat.lt_of_le_of_lt lt hj⟩, trivial⟩⟩

/-- **The two ways of taking two exchanges side by side are reached from each other exactly where
the exchanges are not joined.** -/
theorem pair_rearranges {i j : Nat} (hi : S ≤ i) (lt : i < j) (hj : j < S + m) :
    Rearranges joined S m (place (pairFirst i j)) (origin (pairFirst i j)) (place (pairSecond i j)) ↔
      ¬ joined i j :=
  have hd : i + 1 + excess j (i + 1) = j := add_excess_of_le lt
  have within := pair_within hi lt hj
  have oi : origin (pairFirst i j) i = i := origin_lowering_below (Nat.lt_succ_self i)
  have oj : origin (pairFirst i j) (i + 1) = j := (origin_lowering_top (i + 1) _).trans hd
  have pi : place (pairFirst i j) i = i :=
    place_lowering_outside (i + 1) _ (.inl (Nat.lt_succ_self i))
  have pj : place (pairFirst i j) j = i + 1 :=
    (congrArg (place (pairFirst i j)) hd.symm).trans (place_lowering_top (i + 1) _)
  have hi' : i < S + m := Nat.lt_trans lt hj
  ⟨fun re link =>
    have o := re.orients (reindexes_of_within within.1) i j hi hi'
      (Nat.le_trans hi (Nat.le_of_lt lt)) hj link
      (Eq.subst (motive := (· < place (pairFirst i j) j)) pi.symm
        (Eq.subst (motive := (i < ·)) pj.symm (Nat.lt_succ_self i)))
    have second : place (pairSecond i j) i = i + 1 :=
      (place_append (pairFirst i j) [i] i).trans
        ((congrArg (swapAt i) pi).trans (swapAt_first i))
    have second' : place (pairSecond i j) j = i :=
      (place_append (pairFirst i j) [i] j).trans
        ((congrArg (swapAt i) pj).trans (swapAt_second i))
    absurd (Eq.subst (motive := (· < i)) second (Eq.subst (motive := (place (pairSecond i j) i < ·))
      second' o)) (Nat.not_lt_of_le (Nat.le_succ i)),
   fun apart => ⟨[i], ⟨⟨hi, Nat.lt_of_le_of_lt lt hj⟩, trivial⟩,
     ⟨fun link => apart (cast (congr (congrArg joined oi) oj) link), trivial⟩,
     fun e _ _ => (place_append (pairFirst i j) [i] e).symm⟩⟩

/-- What a function of arrangements says of two exchanges `i < j`: whether it agrees on the two
ways of taking them side by side. -/
def pairApart (N : (Nat → Nat) → (Nat → Nat) → Nat → Nat) (S m i j : Nat) : Bool :=
  agreeFrom (N (place (pairFirst i j)) (origin (pairFirst i j)))
    (N (place (pairSecond i j)) (origin (pairSecond i j))) S m

/-- The apartness a function of arrangements reads off, the earlier exchange first. -/
def apartOf (N : (Nat → Nat) → (Nat → Nat) → Nat → Nat) (S m i j : Nat) : Bool :=
  if i < j then pairApart N S m i j else pairApart N S m j i

/-- **Every complete invariant decides apartness.** A function of arrangements that agrees on two
of them exactly where they are reached from each other decides, for every two different exchanges
of the stretch, whether they are not joined. -/
theorem decides_of_complete {N : (Nat → Nat) → (Nat → Nat) → Nat → Nat}
    (symm : ∀ a b, joined a b → joined b a) (complete : CompleteInvariant joined S m N) :
    DecidesApart joined S m (apartOf N S m) :=
  have pairs : ∀ {a b : Nat}, S ≤ a → a < b → b < S + m →
      (pairApart N S m a b = true ↔ ¬ joined a b) := fun ha lt hb =>
    have within := pair_within ha lt hb
    (agreeFrom_iff S m).trans ((complete _ _ _ _ (reindexes_of_within within.1)
      (reindexes_of_within within.2)).symm.trans (pair_rearranges ha lt hb))
  fun i j hi hi' hj hj' ne => match Nat.lt_or_ge i j with
  | .inl lt => (Iff.of_eq (congrArg (· = true) (if_pos lt))).trans (pairs hi lt hj')
  | .inr ge =>
    have lt : j < i := lt_of_le_ne ge fun e => ne e.symm
    (Iff.of_eq (congrArg (· = true) (if_neg (Nat.not_lt_of_le ge)))).trans
      ((pairs hj lt hi').trans
        ⟨fun no link => no (symm _ _ link), fun no link => no (symm _ _ link)⟩)

/-- **A normal form exists exactly where apartness is decided.** With joining symmetric, a
complete invariant of the arrangements of a stretch exists exactly where apartness of its
exchanges is decided: deciding gives the lexicographic normal form, and any complete invariant
decides it. -/
theorem complete_iff (symm : ∀ a b, joined a b → joined b a) :
    (∃ N, CompleteInvariant joined S m N) ↔ ∃ apart, DecidesApart joined S m apart :=
  ⟨fun ⟨_, complete⟩ => ⟨_, decides_of_complete symm complete⟩,
   fun ⟨_, decides⟩ => ⟨_, normalForm_complete symm decides⟩⟩

end Boundary

/-! ## A world's exchanges in normal form -/

namespace Footprinted

variable {X : Type} {r : Footprinted X} {S m : Nat}

/-- **A reordering is determined by its arrangement.** Two reorderings of a world within a stretch,
each commuting exchanges not joined, that take every exchange of the stretch to the same step take
the same exchange across each step of the stretch and show every relatum alike at each step of
it. -/
theorem reorder_determined (contains : r.Contains) {us₁ us₂ : List Nat}
    (within₁ : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) us₁)
    (within₂ : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) us₂)
    (independent₁ : r.Independent us₁) (independent₂ : r.Independent us₂)
    (same : ∀ i, S ≤ i → i < S + m → place us₁ i = place us₂ i) :
    (∀ a, S ≤ a → a < S + m → (r.reorder us₁).flow.SameExchange a (r.reorder us₂).flow a) ∧
    ∀ k x, S ≤ k → k ≤ S + m → (r.reorder us₁).web.SameAt k (r.reorder us₂).web k x :=
  have origins : ∀ p, S ≤ p → p < S + m → origin us₂ p = origin us₁ p := fun p hp hp' =>
    have o := origin_within within₁ hp hp'
    have placed : place us₂ (origin us₁ p) = p :=
      (same _ o.1 o.2).symm.trans (place_origin us₁ p)
    (congrArg (origin us₂) placed).symm.trans (origin_place us₂ (origin us₁ p))
  have webs := converse_webs (r := r.reorder us₁) (r₂ := r.reorder us₂) (π := fun i => i)
    (σ := fun i => i) (ts := []) (reorder_contains contains independent₁)
    (reorder_contains contains independent₂) trivial trivial (Reindexes.identity S m)
    (fun _ _ _ => rfl)
    (fun i x hi hi' => (reorder_touch r us₂ i x).trans
      ((congrArg (fun k => r.touch k x) (origins i hi hi')).trans (reorder_touch r us₁ i x).symm))
    (fun i x hi hi' touched =>
      have t₁ : r.touch (origin us₁ i) x = true := (reorder_touch r us₁ i x).symm.trans touched
      have t₂ : r.touch (origin us₂ i) x = true :=
        Eq.subst (motive := fun k => r.touch k x = true) (origins i hi hi').symm t₁
      (reorder_shows contains independent₁ t₁).2.symm.trans
        (Eq.subst (motive := fun k => r.web.SameAt (k + 1) (r.reorder us₂).web (i + 1) x)
          (origins i hi hi') (reorder_shows contains independent₂ t₂).2))
    (fun x => (reorder_before within₁ x (Nat.le_refl S)).symm.trans
      (reorder_before within₂ x (Nat.le_refl S)))
  ⟨fun a ha ha' => (reorder_exchange r us₁ a).symm.trans
     (Eq.subst (motive := fun k => r.flow.SameExchange k (r.reorder us₂).flow a)
       (origins a ha ha') (reorder_exchange r us₂ a)),
   fun _ x from_ upto => match le_dest from_ with
     | ⟨e, hk⟩ => Eq.subst (motive := fun j => (r.reorder us₁).web.SameAt j (r.reorder us₂).web j x)
         hk.symm (webs e (Naturals.le_of_add_le_add_left
           (Eq.subst (motive := (· ≤ S + m)) hk upto)) x)⟩

/-- **A world's exchanges over a stretch in normal form**: commuted, two consecutive exchanges not
joined at a time, into the lexicographic normal form of their arrangement, each exchange named by
its step. -/
def normalize (r : Footprinted X) (apart : Nat → Nat → Bool) (S m : Nat) : Footprinted X :=
  r.reorder (normalSteps apart S m (fun i => i) (fun i => i) m)

variable {apart : Nat → Nat → Bool}

theorem normalize_independent (contains : r.Contains) (decides : DecidesApart r.Joined S m apart) :
    EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) (normalSteps apart S m (fun i => i) (fun i => i) m) ∧
      r.Independent (normalSteps apart S m (fun i => i) (fun i => i) m) :=
  have spec := normalSteps_spec decides (Reindexes.identity S m) m (Nat.le_refl m)
  ⟨spec.1, (independent_iff_commutes contains).mpr spec.2⟩

/-- **The normal form meets every premise exactly where the world does**, and keeps the order of
joined exchanges. -/
theorem normalize_premises (contains : r.Contains) (decides : DecidesApart r.Joined S m apart) :
    ((r.normalize apart S m).world.Balanced ↔ r.world.Balanced) ∧
    ((r.normalize apart S m).world.Dissipative ↔ r.world.Dissipative) ∧
    ((r.normalize apart S m).world.Acting ↔ r.world.Acting) ∧
    ((r.normalize apart S m).world.Taking ↔ r.world.Taking) ∧
    ((r.normalize apart S m).world.Dependent ↔ r.world.Dependent) ∧
    ((r.normalize apart S m).world.Embodied ↔ r.world.Embodied) ∧
    ((r.normalize apart S m).world.Transmitting ↔ r.world.Transmitting) :=
  reorder_premises contains (normalize_independent contains decides).2

theorem normalize_precedes (contains : r.Contains) (decides : DecidesApart r.Joined S m apart)
    {a b : Nat} : (r.normalize apart S m).Precedes a b ↔
      r.Precedes (origin (normalSteps apart S m (fun i => i) (fun i => i) m) a)
        (origin (normalSteps apart S m (fun i => i) (fun i => i) m) b) :=
  reorder_precedes contains (normalize_independent contains decides).2

/-- **Every reordering has the world's normal form.** Commute exchanges not joined within a
stretch in any way; bring the result to normal form, each exchange named by the step it held in
the world: the world reached takes the same exchange across each step of the stretch as the
world's own normal form and shows every relatum alike at each step of it. -/
theorem normalize_reorder (contains : r.Contains) (decides : DecidesApart r.Joined S m apart)
    {ts : List Nat} (within : EachStep (fun t => S ≤ t ∧ t + 2 ≤ S + m) ts)
    (independent : r.Independent ts) :
    (∀ a, S ≤ a → a < S + m → (r.normalize apart S m).flow.SameExchange a
        ((r.reorder ts).reorder (normalSteps apart S m (place ts) (origin ts) m)).flow a) ∧
    ∀ k x, S ≤ k → k ≤ S + m → (r.normalize apart S m).web.SameAt k
        ((r.reorder ts).reorder (normalSteps apart S m (place ts) (origin ts) m)).web k x :=
  have reindex := reindexes_of_within within
  have spec := normalize_independent contains decides
  have spec' := normalSteps_spec decides reindex m (Nat.le_refl m)
  have independent' : (r.reorder ts).Independent (normalSteps apart S m (place ts) (origin ts) m) :=
    (independent_iff_commutes (reorder_contains contains independent)).mpr
      ((Commutes.of_iff fun _ _ => reorder_joined contains independent).mpr spec'.2)
  have re : Rearranges r.Joined S m (fun i => i) (fun i => i) (place ts) :=
    ⟨ts, within, (independent_iff_commutes contains).mp independent, fun _ _ _ => rfl⟩
  have same := (normalForm_iff (fun _ _ => Joined.symm) decides (Reindexes.identity S m)
    reindex).mp re
  Eq.subst (motive := fun q : Footprinted X =>
      (∀ a, S ≤ a → a < S + m → (r.normalize apart S m).flow.SameExchange a q.flow a) ∧
      ∀ k x, S ≤ k → k ≤ S + m → (r.normalize apart S m).web.SameAt k q.web k x)
    (reorder_append r ts (normalSteps apart S m (place ts) (origin ts) m))
    (reorder_determined contains spec.1 (EachStep.append within spec'.1) spec.2
      (Independent.append independent independent')
      fun i hi hi' => (same i hi hi').trans
        (place_append ts (normalSteps apart S m (place ts) (origin ts) m) i).symm)

end Footprinted

/-! ## The census along reordering -/

section Census

/-- A listing with the listing at the step after `t` replaced by the first side of the listing at
`a` and the other side of the listing at `b`. -/
def spliceAt {α : Type} (l : Nat → List α) (t : Nat) (side : α → Bool) (a b : Nat) (n : Nat) :
    List α :=
  if n = t + 1 then keep (fun x => side x = true) (l a) ++ keep (fun x => side x = false) (l b)
  else l n

/-- **What holds, mixed by sides, is listed by splicing.** Where a determination holds as another
does away from the step after `t`, and there as the other held at `a` on the first side and at `b`
on the other, a listing of the other lists it, spliced at that step. -/
theorem listed_splice {α : Type} {p p' : α → Nat → Prop} {l : Nat → List α} {t a b : Nat}
    {side : α → Bool} (listed : Listed p l) (away : ∀ n x, n ≠ t + 1 → (p' x n ↔ p x n))
    (mix : ∀ x, p' x (t + 1) ↔ (side x = true ∧ p x a) ∨ (side x = false ∧ p x b)) :
    Listed p' (spliceAt l t side a b) :=
  fun n => match Nat.decEq n (t + 1) with
  | .isTrue here =>
    Eq.subst (motive := fun k => Distinct (spliceAt l t side a b k) ∧
        ∀ x, p' x k ↔ x ∈ spliceAt l t side a b k) here.symm
      (Eq.subst (motive := fun q => Distinct q ∧ ∀ x, p' x (t + 1) ↔ x ∈ q) (if_pos rfl).symm
        ⟨distinct_append (keep_distinct (listed a).1) (keep_distinct (listed b).1)
           fun _ here there => Bool.noConfusion ((mem_keep.mp here).2.symm.trans (mem_keep.mp there).2),
         fun x => ⟨fun holds => match (mix x).mp holds with
             | .inl ⟨yes, at_a⟩ => mem_append_of_left _ (mem_keep.mpr ⟨((listed a).2 x).mp at_a, yes⟩)
             | .inr ⟨no, at_b⟩ => mem_append_of_right _ (mem_keep.mpr ⟨((listed b).2 x).mp at_b, no⟩),
           fun mem => (mix x).mpr (match mem_append_cases mem with
             | .inl here => .inl ⟨(mem_keep.mp here).2, ((listed a).2 x).mpr (mem_keep.mp here).1⟩
             | .inr there => .inr ⟨(mem_keep.mp there).2,
                 ((listed b).2 x).mpr (mem_keep.mp there).1⟩)⟩⟩)
  | .isFalse other =>
    Eq.subst (motive := fun q => Distinct q ∧ ∀ x, p' x n ↔ x ∈ q) (if_neg other).symm
      ⟨(listed n).1, fun x => (away n x other).trans ((listed n).2 x)⟩

namespace Web

variable {F C : Type} {W : Web F C} {t : Nat} {sideF : F → Bool} {sideC : C → Bool}

theorem commute_active_false {f : F} (no : sideF f = false) :
    (W.commute t sideF sideC).active (t + 1) f = W.active (t + 2) f :=
  show (if t + 1 = t + 1 then cond (sideF f) (W.active t f) (W.active (t + 2) f)
    else W.active (t + 1) f) = W.active (t + 2) f from (if_pos rfl).trans (cond_of_false no)

theorem commute_level_away {n : Nat} {c : C} (other : n ≠ t + 1) :
    (W.commute t sideF sideC).level n c = W.level n c :=
  show (if n = t + 1 then cond (sideC c) (W.level t c) (W.level (t + 2) c)
    else W.level n c) = W.level n c from if_neg other

theorem mix_of_sides {P Q R : Prop} {b : Bool} (yes : b = true → (R ↔ P))
    (no : b = false → (R ↔ Q)) : R ↔ (b = true ∧ P) ∨ (b = false ∧ Q) :=
  match b, yes, no with
  | true, yes, _ => (yes rfl).trans ⟨fun p => .inl ⟨rfl, p⟩, fun
      | .inl ⟨_, p⟩ => p
      | .inr ⟨no, _⟩ => Bool.noConfusion no⟩
  | false, _, no => (no rfl).trans ⟨fun q => .inr ⟨rfl, q⟩, fun
      | .inl ⟨yes, _⟩ => Bool.noConfusion yes
      | .inr ⟨_, q⟩ => q⟩

/-- **A census carries along every commutation.** Whatever the sides, joined or not and split or
not, the web with two steps' changes taken in the other order has a census: what is active
between the two steps is listed by keeping the first side of the census before them and the other
side of the census after them. -/
theorem commute_census {alive : Nat → List F} (census : W.Census alive) :
    (W.commute t sideF sideC).Census (spliceAt alive t sideF t (t + 2)) :=
  listed_splice census (fun _ _ other => Iff.of_eq (commute_active_away other))
    fun _ => mix_of_sides (fun yes => Iff.of_eq (commute_active_true yes))
      (fun no => Iff.of_eq (commute_active_false no))

/-- And so does a census of what stands. -/
theorem commute_standingCensus {stand : Nat → List C} (census : W.StandingCensus stand) :
    (W.commute t sideF sideC).StandingCensus (spliceAt stand t sideC t (t + 2)) :=
  listed_splice census (fun _ _ other => Iff.of_eq (congrArg (0 < ·) (commute_level_away other)))
    fun _ => mix_of_sides (fun yes => Iff.of_eq (congrArg (0 < ·) (commute_level_true yes)))
      (fun no => Iff.of_eq (congrArg (0 < ·) (commute_level_false no)))

/-- Where the sides split the two steps, the census of the commuted web gives one of the web:
between the two steps a relatum on the first side is as after them, one on the other as before
them. -/
theorem commute_census_back {alive : Nat → List F} (split : W.Split t sideF sideC)
    (census : (W.commute t sideF sideC).Census alive) :
    W.Census (spliceAt alive t sideF (t + 2) t) :=
  listed_splice census (fun _ _ other => Iff.of_eq (commute_active_away other).symm)
    fun f => mix_of_sides
      (fun yes => Iff.of_eq ((split.2.2.1 f yes).1.trans (commute_active_away ne_last).symm))
      (fun no => Iff.of_eq ((split.2.2.2 f no).1.symm.trans (commute_active_away ne_first).symm))

theorem commute_standingCensus_back {stand : Nat → List C} (split : W.Split t sideF sideC)
    (census : (W.commute t sideF sideC).StandingCensus stand) :
    W.StandingCensus (spliceAt stand t sideC (t + 2) t) :=
  listed_splice census
    (fun _ _ other => Iff.of_eq (congrArg (0 < ·) (commute_level_away other).symm))
    fun c => mix_of_sides
      (fun yes => Iff.of_eq (congrArg (0 < ·)
        ((split.1 c yes).trans (commute_level_away ne_last).symm)))
      (fun no => Iff.of_eq (congrArg (0 < ·)
        ((split.2.1 c no).symm.trans (commute_level_away ne_first).symm)))

end Web

namespace World

variable {w : World} {t : Nat} {side : w.Relatum → Bool}

/-- A world with two exchanges taken in the other order is counted where the world is, whatever
the sides. -/
theorem commute_counted : w.Counted → (w.commute t side).Counted
  | ⟨_, census⟩ => ⟨_, Web.commute_census census⟩

/-- **And exactly where the world is**, where the sides split the two steps. -/
theorem commute_counted_iff (split : w.web.Split t side side) :
    (w.commute t side).Counted ↔ w.Counted :=
  ⟨fun ⟨_, census⟩ => ⟨_, Web.commute_census_back split census⟩, commute_counted⟩

end World

/-- **Along any reordering, a census.** However often exchanges the sides split are commuted,
joined or not, the web reached has a census of what is active exactly where the web has one,
and a census of what stands exactly where the web has one. -/
theorem Reorders.census {X : Type} {within : Nat → Prop} :
    ∀ {L L' : Flow X X} {W W' : Web X X}, Reorders within L W L' W' →
      ((∃ alive, W'.Census alive) ↔ ∃ alive, W.Census alive) ∧
      ((∃ stand, W'.StandingCensus stand) ↔ ∃ stand, W.StandingCensus stand)
  | _, _, _, _, .refl _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | _, _, _, _, .swap _ _ _ split more =>
    have next := Reorders.census more
    ⟨next.1.trans ⟨fun ⟨_, census⟩ => ⟨_, Web.commute_census_back split census⟩,
       fun ⟨_, census⟩ => ⟨_, Web.commute_census census⟩⟩,
     next.2.trans ⟨fun ⟨_, census⟩ => ⟨_, Web.commute_standingCensus_back split census⟩,
       fun ⟨_, census⟩ => ⟨_, Web.commute_standingCensus census⟩⟩⟩

namespace Footprinted

variable {X : Type}

/-- Commuting any exchanges, joined or not, keeps a census. -/
theorem counted_reorder : ∀ (r : Footprinted X) (ts : List Nat), r.world.Counted →
    (r.reorder ts).world.Counted
  | _, [], counted => counted
  | r, t :: ts, ⟨_, census⟩ => counted_reorder (r.commute t) ts ⟨_, Web.commute_census census⟩

theorem standing_reorder : ∀ (r : Footprinted X) (ts : List Nat),
    (∃ stand, r.web.StandingCensus stand) → ∃ stand, (r.reorder ts).web.StandingCensus stand
  | _, [], standing => standing
  | r, t :: ts, ⟨_, census⟩ =>
    standing_reorder (r.commute t) ts ⟨_, Web.commute_standingCensus census⟩

/-- **Commuting exchanges not joined keeps a census both ways**: the reordering is counted, and
has a census of what stands, exactly where the world does. -/
theorem reorder_census {r : Footprinted X} {ts : List Nat} (contains : r.Contains)
    (independent : r.Independent ts) :
    ((r.reorder ts).world.Counted ↔ r.world.Counted) ∧
    ((∃ stand, (r.reorder ts).web.StandingCensus stand) ↔ ∃ stand, r.web.StandingCensus stand) :=
  Reorders.census (reorder_reorders (within := fun _ => True) contains independent
    (EachStep.always ts))

end Footprinted

end Census

/-! ## The least footprint -/

theorem bool_cases : ∀ b : Bool, b = true ∨ b = false
  | true => .inl rfl
  | false => .inr rfl

theorem not_eq_false_iff : ∀ {b : Bool}, (!b) = false ↔ b = true
  | true => ⟨fun _ => rfl, fun _ => rfl⟩
  | false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

namespace Footprinted

variable {X : Type}

/-- `idle` decides, at each step, which relata are idle across it: taking no part in its exchange
and unmoved across it. -/
def DecidesIdle (L : Flow X X) (W : Web X X) (idle : Nat → X → Bool) : Prop :=
  ∀ n x, idle n x = true ↔ (¬ x ∈ L.present n ∧ W.Unmoved n x)

/-- **The least footprint**: each step touches every relatum not idle across it, so exactly what
takes part in its exchange or is moved across it. -/
def least (L : Flow X X) (W : Web X X) (idle : Nat → X → Bool) : Footprinted X :=
  ⟨L, W, fun n x => !idle n x⟩

variable {L : Flow X X} {W : Web X X} {idle : Nat → X → Bool}

theorem least_contains (decided : DecidesIdle L W idle) : (least L W idle).Contains :=
  fun n x untouched => (decided n x).mp (not_eq_false_iff.mp untouched)

/-- The least footprint touches a relatum exactly where it is not idle. -/
theorem least_touch_iff (decided : DecidesIdle L W idle) {n : Nat} {x : X} :
    (least L W idle).touch n x = true ↔ ¬ (¬ x ∈ L.present n ∧ W.Unmoved n x) :=
  ListTests.not_true_iff.trans ⟨fun no still => Bool.noConfusion (((decided n x).mpr still).symm.trans no),
    fun not_idle => match bool_cases (idle n x) with
      | .inl yes => absurd ((decided n x).mp yes) not_idle
      | .inr no => no⟩

/-- **The least footprint is least**: every footprint containing the exchanges touches what it
touches. -/
theorem least_le (decided : DecidesIdle L W idle) {touch : Nat → X → Bool}
    (contains : (⟨L, W, touch⟩ : Footprinted X).Contains) {n : Nat} {x : X}
    (touched : (least L W idle).touch n x = true) : touch n x = true :=
  match bool_cases (touch n x) with
  | .inl yes => yes
  | .inr no => Bool.noConfusion
      (((decided n x).mpr (contains n x no)).symm.trans (ListTests.not_true_iff.mp touched))

/-- So it joins least: exchanges it joins, every containing footprint joins. -/
theorem least_joined (decided : DecidesIdle L W idle) {touch : Nat → X → Bool}
    (contains : (⟨L, W, touch⟩ : Footprinted X).Contains) {i j : Nat}
    (joined : (least L W idle).Joined i j) : (⟨L, W, touch⟩ : Footprinted X).Joined i j :=
  Joined.mono (r := least L W idle) (fun _ _ touched => least_le decided contains touched) joined

/-- **And orders least**: the order of exchanges under the least footprint is contained in the
order under every footprint containing the exchanges. -/
theorem least_precedes (decided : DecidesIdle L W idle) {touch : Nat → X → Bool}
    (contains : (⟨L, W, touch⟩ : Footprinted X).Contains) {i j : Nat}
    (before : (least L W idle).Precedes i j) : (⟨L, W, touch⟩ : Footprinted X).Precedes i j :=
  Precedes.mono (r := least L W idle) (fun _ _ touched => least_le decided contains touched) before

/-- So every renumbering reached under a containing footprint is reached under the least
(`sorts_iff`): the least footprint reaches the most arrangements. -/
theorem least_keeps (decided : DecidesIdle L W idle) {touch : Nat → X → Bool}
    (contains : (⟨L, W, touch⟩ : Footprinted X).Contains) {S m : Nat} {π : Nat → Nat}
    (keeps : (⟨L, W, touch⟩ : Footprinted X).Keeps S m π) : (least L W idle).Keeps S m π :=
  fun i j hi hj lt joined => keeps i j hi hj lt (least_joined decided contains joined)

/-- **A least footprint exists exactly where idleness is decided.** With equality of relata
decided, the exchanges of a flow and web have a least containing footprint exactly where, at each
step, taking no part in its exchange and being unmoved across it is decided. -/
theorem least_exists_iff [DecidableEq X] (L : Flow X X) (W : Web X X) :
    (∃ touch₀ : Nat → X → Bool, (⟨L, W, touch₀⟩ : Footprinted X).Contains ∧
      ∀ touch : Nat → X → Bool, (⟨L, W, touch⟩ : Footprinted X).Contains →
        ∀ n x, touch₀ n x = true → touch n x = true) ↔
    ∃ idle : Nat → X → Bool, DecidesIdle L W idle :=
  ⟨fun ⟨touch₀, contains₀, least₀⟩ => ⟨fun n x => !touch₀ n x, fun n x =>
     ⟨fun idleTrue => contains₀ n x (ListTests.not_true_iff.mp idleTrue),
      fun still => ListTests.not_true_iff.mpr (match bool_cases (touch₀ n x) with
        | .inr no => no
        | .inl yes =>
          have contains₁ : (⟨L, W, fun n' x' => if n' = n ∧ x' = x then false else touch₀ n' x'⟩ :
              Footprinted X).Contains := fun n' x' untouched =>
            if same : n' = n ∧ x' = x then
              Eq.subst (motive := fun k => ¬ x' ∈ L.present k ∧ W.Unmoved k x') same.1.symm
                (Eq.subst (motive := fun y => ¬ y ∈ L.present n ∧ W.Unmoved n y) same.2.symm still)
            else contains₀ n' x' ((if_neg same).symm.trans untouched)
          Bool.noConfusion ((if_pos (⟨rfl, rfl⟩ : n = n ∧ x = x)).symm.trans
            (least₀ _ contains₁ n x yes)))⟩⟩,
   fun ⟨_, decided⟩ => ⟨_, least_contains decided,
     fun _ contains _ _ touched => least_le decided contains touched⟩⟩

/-- Whether a list holds a relatum, equality of relata decided. -/
def inList [DecidableEq X] (x : X) : List X → Bool
  | [] => false
  | y :: ys => if x = y then true else inList x ys

theorem inList_iff [DecidableEq X] {x : X} : ∀ {l : List X}, inList x l = true ↔ x ∈ l
  | [] => ⟨fun h => Bool.noConfusion h, fun mem => nomatch mem⟩
  | y :: ys =>
    if same : x = y then
      (Iff.of_eq (congrArg (· = true) (if_pos same))).trans
        ⟨fun _ => Eq.subst (motive := fun z => z ∈ y :: ys) same.symm (.head ys), fun _ => rfl⟩
    else
      (Iff.of_eq (congrArg (· = true) (if_neg same))).trans (inList_iff.trans
        ⟨.tail y, fun mem => match mem_cons_cases mem with
          | .inl e => absurd e same
          | .inr mem' => mem'⟩)

/-- **The decision needed is of being moved.** With equality of relata decided, taking part is
decided, and idleness is decided exactly where being unmoved is decided for the relata taking no
part. -/
theorem decidesIdle_iff [DecidableEq X] :
    (∃ idle, DecidesIdle L W idle) ↔
      ∃ moves : Nat → X → Bool, ∀ n x, ¬ x ∈ L.present n → (moves n x = false ↔ W.Unmoved n x) :=
  ⟨fun ⟨idle, decided⟩ => ⟨fun n x => !idle n x, fun n x out =>
     not_eq_false_iff.trans ((decided n x).trans ⟨fun both => both.2, fun still => ⟨out, still⟩⟩)⟩,
   fun ⟨moves, decided⟩ => ⟨fun n x => !inList x (L.present n) && !moves n x, fun n x =>
     ListTests.and_true_iff.trans
       ⟨fun ⟨out, still⟩ =>
          have out' : ¬ x ∈ L.present n := fun mem =>
            Bool.noConfusion ((inList_iff.mpr mem).symm.trans (ListTests.not_true_iff.mp out))
          ⟨out', (decided n x out').mp (ListTests.not_true_iff.mp still)⟩,
        fun ⟨out, still⟩ => ⟨ListTests.not_true_iff.mpr (match bool_cases (inList x (L.present n)) with
            | .inl yes => absurd (inList_iff.mp yes) out
            | .inr no => no),
          ListTests.not_true_iff.mpr ((decided n x out).mpr still)⟩⟩⟩⟩

end Footprinted

/-! ## Three exchanges, the first and the last joined -/

namespace Triple

/-- Of the steps `0, 1, 2`, two different ones are joined exactly where they are the first and the
last: their numbers add to two. -/
def apart (i j : Nat) : Bool :=
  !(Nat.beq (i + j) 2)

def joined (i j : Nat) : Prop :=
  apart i j = false

theorem symm (i j : Nat) (link : joined i j) : joined j i :=
  (congrArg (fun k => !(Nat.beq k 2)) (Nat.add_comm j i)).trans link

theorem decides : DecidesApart joined 0 3 apart :=
  fun i j _ _ _ _ _ => ⟨fun yes no => Bool.noConfusion (yes.symm.trans no),
    fun no => match bool_cases (apart i j) with
      | .inl yes => yes
      | .inr link => absurd link no⟩

/-- The three exchanges taken last to first. -/
def reversed (i : Nat) : Nat :=
  2 - i

theorem reversed_reindexes : Reindexes 0 3 reversed reversed :=
  fun i _ below => match i, below with
    | 0, _ => ⟨⟨Nat.zero_le _, Nat.lt_succ_self 2, rfl⟩, ⟨Nat.zero_le _, Nat.lt_succ_self 2, rfl⟩⟩
    | 1, _ => ⟨⟨Nat.zero_le _, Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2), rfl⟩,
        ⟨Nat.zero_le _, Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2), rfl⟩⟩
    | 2, _ => ⟨⟨Nat.zero_le _, Nat.zero_lt_succ 2, rfl⟩, ⟨Nat.zero_le _, Nat.zero_lt_succ 2, rfl⟩⟩
    | n + 3, below => absurd below (Nat.not_lt_of_le (Nat.le_add_left 3 n))

/-- **The normal form computed.** Last to first, the last exchange must come before the first;
the least-named exchange that can come first is the middle one: the normal form takes the middle,
then the last, then the first. -/
theorem reversed_normal :
    normalForm apart 0 3 reversed reversed 1 = 0 ∧ normalForm apart 0 3 reversed reversed 2 = 1 ∧
      normalForm apart 0 3 reversed reversed 0 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- In the order first to last, the normal form is that order itself. -/
theorem identity_normal :
    normalForm apart 0 3 (fun i => i) (fun i => i) 0 = 0 ∧
      normalForm apart 0 3 (fun i => i) (fun i => i) 1 = 1 ∧
      normalForm apart 0 3 (fun i => i) (fun i => i) 2 = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- So the two orders are not reached from each other: they take the joined first and last
exchanges in opposite orders. -/
theorem not_rearranged : ¬ Rearranges joined 0 3 reversed reversed (fun i => i) :=
  fun re => Nat.noConfusion (reversed_normal.2.2.symm.trans
    (((normalForm_iff symm decides reversed_reindexes (Reindexes.identity 0 3)).mp re 0
      (Nat.le_refl 0) (Nat.zero_lt_succ 2)).trans identity_normal.1))

end Triple

end Becoming

section OrderWorlds

/-!
## Order worlds: the arrangements of a world's exchanges, and its readings in time

`Becoming.OrderNormal` states, for any symmetric relation joining the exchanges of a stretch,
that reaching one arrangement from another by commuting exchanges not joined is fixed by the
order of joined pairs, that a lexicographic normal form exists given a decision of apartness, and
that a complete invariant exists exactly where apartness is decided. A world with a footprint
(`Footprinted`) joins its exchanges by `Footprinted.Joined`, read off the relata its exchanges
touch and the dependences of its web, and that relation is symmetric (`Footprinted.Joined.symm`).
This section states those laws of a world's exchanges, together with two laws of
`Becoming.Order` read of a world and a web: the halving, and the steps at which a family's stock
rises in commuted webs.

* **Reaching is an equivalence of a world's arrangements.** Every arrangement of a stretch of a
  world's exchanges is reached from itself (`rearranges_refl`), reaching is symmetric
  (`rearranges_symm`) and transitive (`rearranges_trans`).
* **The normal form of a world's exchanges.** Given a decision of apartness of a world's
  exchanges over a stretch, the normal form is its own normal form (`normalForm_normal`) and is
  lexicographically least among the arrangements reached (`normalForm_least`). A complete
  invariant of the arrangements of the world's exchanges exists exactly where their apartness is
  decided (`complete_iff`).
* **Every step read twice.** A world read through the halving, every step taken twice, meets
  balance, dissipation, only active relata giving and taking, activity needing support,
  embodiment and bounded transmission exactly where the world meets them (`halving_premises_iff`).
* **Commuted webs rise at as many steps.** Over a stretch holding both commuted steps, the steps
  at which a family's stock rises number the same in two commuted webs (`commuted_rise_count`).

No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

namespace OrderWorlds

/-! ### Arrangements of a world's exchanges -/

section Arrangements

variable {X : Type} (r : Footprinted X) {S m : Nat}

/-- **Every arrangement of a stretch of a world's exchanges is reached from itself.** -/
theorem rearranges_refl {π σ : Nat → Nat} (reindex : Reindexes S m π σ) :
    Rearranges r.Joined S m π σ π :=
  (rearranges_iff (fun _ _ => Footprinted.Joined.symm) reindex reindex).mpr (Orients.refl π)

/-- **Reaching one arrangement of a world's exchanges from another is symmetric.** -/
theorem rearranges_symm {π σ π' σ' : Nat → Nat} (reindex : Reindexes S m π σ)
    (reindex' : Reindexes S m π' σ') (re : Rearranges r.Joined S m π σ π') :
    Rearranges r.Joined S m π' σ' π :=
  Rearranges.symm (fun _ _ => Footprinted.Joined.symm) reindex reindex' re

/-- **And transitive.** -/
theorem rearranges_trans {π σ π' σ' π'' σ'' : Nat → Nat} (reindex : Reindexes S m π σ)
    (reindex' : Reindexes S m π' σ') (reindex'' : Reindexes S m π'' σ'')
    (first : Rearranges r.Joined S m π σ π') (second : Rearranges r.Joined S m π' σ' π'') :
    Rearranges r.Joined S m π σ π'' :=
  Rearranges.trans (fun _ _ => Footprinted.Joined.symm) reindex reindex' reindex'' first second

variable {apart : Nat → Nat → Bool}

/-- **The normal form of a world's exchanges is its own normal form**, given a decision of their
apartness over the stretch. -/
theorem normalForm_normal {π σ : Nat → Nat} (decides : DecidesApart r.Joined S m apart)
    (reindex : Reindexes S m π σ) {i : Nat} (hi : S ≤ i) (hi' : i < S + m) :
    normalForm apart S m (normalForm apart S m π σ)
        (fun p => σ (origin (normalSteps apart S m π σ m) p)) i = normalForm apart S m π σ i :=
  Becoming.normalForm_normal (fun _ _ => Footprinted.Joined.symm) decides reindex hi hi'

/-- **The normal form of a world's exchanges is lexicographically least** among the arrangements
reached: where it and one reached hold the same exchanges before step `S + k`, its exchange there
is no greater. -/
theorem normalForm_least {π σ π' σ' : Nat → Nat} (decides : DecidesApart r.Joined S m apart)
    (reindex : Reindexes S m π σ) (reindex' : Reindexes S m π' σ')
    (re : Rearranges r.Joined S m π σ π') {k : Nat} (lt : k < m)
    (before : ∀ p, S ≤ p → p < S + k → σ (origin (normalSteps apart S m π σ m) p) = σ' p) :
    σ (origin (normalSteps apart S m π σ m) (S + k)) ≤ σ' (S + k) :=
  Becoming.normalForm_least (fun _ _ => Footprinted.Joined.symm) decides reindex reindex' re lt
    before

/-- **A complete invariant of the arrangements of a world's exchanges over a stretch exists
exactly where their apartness is decided.** -/
theorem complete_iff :
    (∃ N, CompleteInvariant r.Joined S m N) ↔ ∃ apart, DecidesApart r.Joined S m apart :=
  Becoming.complete_iff (fun _ _ => Footprinted.Joined.symm)

end Arrangements

/-! ### Readings in time -/

/-- **A world read with every step taken twice meets the premises exactly where it meets
them.** -/
theorem halving_premises_iff (w : World) [DecidableEq w.Relatum] (once : w.flow.Once) :
    ((w.sample Pulse.half).Balanced ↔ w.Balanced) ∧
      ((w.sample Pulse.half).Dissipative ↔ w.Dissipative) ∧
      ((w.sample Pulse.half).Acting ↔ w.Acting) ∧ ((w.sample Pulse.half).Taking ↔ w.Taking) ∧
      ((w.sample Pulse.half).Dependent ↔ w.Dependent) ∧
      ((w.sample Pulse.half).Embodied ↔ w.Embodied) ∧
      ((w.sample Pulse.half).Transmitting ↔ w.Transmitting) :=
  World.stutter_premises_iff Order.Halving.stutter once

/-- **In two commuted webs, the steps at which a family's stock rises number the same** over a
stretch holding both commuted steps. -/
theorem commuted_rise_count {F C : Type} {W W' : Web F C} {t : Nat} (web : W.Commuted W' t)
    (cs : List C) {S m : Nat} (from_ : S ≤ t) (to : t + 2 ≤ S + m) :
    count (steps S m) (rise (W'.stock cs)) = count (steps S m) (rise (W.stock cs)) :=
  (web.stock cs).rise_count from_ to

end OrderWorlds

end Becoming

end OrderWorlds

namespace Becoming
namespace OneEndWhateverOrder

section ExchangeCatalogue

variable {n S m : Nat} {joined : Nat → Nat → Prop} {apart : Nat → Nat → Bool}
variable {π σ : Fin n → Nat → Nat}

/-- A block of allowed adjacent exchanges reaches an earlier entry in the catalogue. -/
def EarlierRearrangement (joined : Nat → Nat → Prop) (S m : Nat) (π σ : Fin n → Nat → Nat)
    (x y : Fin n) : Prop :=
  y.val < x.val ∧ Rearranges joined S m (π x) (σ x) (π y)

/-- With symmetric joining and decided apartness, a fork of descending exchange blocks
rejoins at the earlier target in at most one more block per branch. The terminal entry
has the least catalogue index in its exchange class. -/
theorem one_end_of_earlier_rearrangements
    (symm : ∀ a b, joined a b → joined b a) (decides : DecidesApart joined S m apart)
    (reindex : ∀ x, Reindexes S m (π x) (σ x))
    (states : List (Fin n)) (covers : ∀ x, x ∈ states) (start : Fin n) :
    ∃ z, WithinClosure (EarlierRearrangement joined S m π σ) start z ∧
      Irreducible (EarlierRearrangement joined S m π σ) z ∧
      Rearranges joined S m (π start) (σ start) (π z) ∧
      (∀ j, Rearranges joined S m (π start) (σ start) (π j) → z.val ≤ j.val) ∧
      ∀ y, WithinClosure (EarlierRearrangement joined S m π σ) start y →
        Irreducible (EarlierRearrangement joined S m π σ) y → y = z := by
  let word (x : Fin n) := normalForm apart S m (π x) (σ x)
  have same (x y : Fin n) : Rearranges joined S m (π x) (σ x) (π y) ↔
      ∀ i, S ≤ i → i < S + m → word x i = word y i :=
    normalForm_iff symm decides (reindex x) (reindex y)
  letI : DecidableRel (EarlierRearrangement joined S m π σ) := fun x y =>
    letI : Decidable (Rearranges joined S m (π x) (σ x) (π y)) :=
      decidable_of_iff (agreeFrom (word x) (word y) S m = true)
        ((agreeFrom_iff S m).trans (same x y).symm)
    inferInstanceAs (Decidable (y.val < x.val ∧ Rearranges joined S m (π x) (σ x) (π y)))
  have joins : LocallyJoinable (EarlierRearrangement joined S m π σ) := by
    intro x y z xy xz
    have wy := (same x y).mp xy.2
    have wz := (same x z).mp xz.2
    rcases Nat.lt_trichotomy y.val z.val with lt | eq | gt
    · exact ⟨y, .refl y, .of_rel ⟨lt, (same z y).mpr fun i hi hi' =>
        (wz i hi hi').symm.trans (wy i hi hi')⟩⟩
    · cases Fin.ext eq
      exact ⟨y, .refl y, .refl y⟩
    · exact ⟨z, .of_rel ⟨gt, (same y z).mpr fun i hi hi' =>
        (wy i hi hi').symm.trans (wz i hi hi')⟩, .refl z⟩
  obtain ⟨z, path, stop, unique⟩ := one_end_of_joinable_forks (R := EarlierRearrangement joined S m π σ)
    (fun _ => states) (fun {_ y} _ => covers y) (terminating_of_rank Fin.val (fun {_ _} h => h.1)) joins start
  have words : ∀ i, S ≤ i → i < S + m → word start i = word z i :=
    path (fun y => ∀ i, S ≤ i → i < S + m → word start i = word y i)
      (fun x y prev step i hi hi' => (prev i hi hi').trans ((same x y).mp step.2 i hi hi'))
      (fun _ _ _ => rfl)
  refine ⟨z, path, stop, (same start z).mpr words, ?_, unique⟩
  intro j equivalent
  apply Nat.le_of_not_lt
  intro earlier
  exact stop j ⟨earlier, (same z j).mpr fun i hi hi' =>
    (words i hi hi').symm.trans ((same start j).mp equivalent i hi hi')⟩

end ExchangeCatalogue

namespace ThreeExchanges

/-- The six chronological words for the stock `Triple`, whose events 0 and 2 are joined. -/
inductive Word where
  | w012 | w021 | w102 | w120 | w201 | w210
  deriving DecidableEq
open Word

private def fromIdentity : Word → List Nat
  | w012 => [] | w021 => [1] | w102 => [0]
  | w120 => [0,1] | w201 => [1,0] | w210 => [1,0,1]

def pos (x : Word) := place (fromIdentity x)
def inv (x : Word) := origin (fromIdentity x)

private theorem three {i : Nat} (h : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i, h with
  | 0, _ => .inl rfl | 1, _ => .inr (.inl rfl) | 2, _ => .inr (.inr rfl)
  | k+3, hk => (Nat.not_lt_of_le (Nat.le_add_left 3 k) hk).elim

private def adjacentAt (x y : Word) (t : Nat) : Bool :=
  decide (inv x (t+1) < inv x t) && Triple.apart (inv x t) (inv x (t+1)) &&
    (swapAt t (pos x 0) == pos y 0) && (swapAt t (pos x 1) == pos y 1) &&
    (swapAt t (pos x 2) == pos y 2)

abbrev AdjacentDescent (x y : Word) := (adjacentAt x y 0 || adjacentAt x y 1) = true

/-- In the stock `Triple`, orienting single independent swaps by decreasing the word
leaves two distinct irreducible orders after the two available swaps at 210. -/
theorem adjacent_descent_has_two_ends :
    AdjacentDescent w210 w120 ∧ AdjacentDescent w210 w201 ∧
    Irreducible AdjacentDescent w120 ∧ Irreducible AdjacentDescent w201 ∧ w120 ≠ w201 :=
  ⟨rfl, rfl, fun y => by cases y <;> decide, fun y => by cases y <;> decide, by decide⟩

private def wordRow (y : Word) (a012 a021 a102 a120 a201 a210 : List Nat) : List Nat :=
  match y with
  | w012 => a012 | w021 => a021 | w102 => a102
  | w120 => a120 | w201 => a201 | w210 => a210

/-- The entry in row x, column y lists the independent swaps taking x to y. -/
def block (x y : Word) : List Nat := wordRow x
  [] (wordRow y [1] [] [] [] [] []) (wordRow y [0] [] [] [] [] [])
  [] (wordRow y [] [] [] [1,0] [] []) (wordRow y [] [] [] [0] [1] [])

abbrev Step (x y : Word) := (block x y).isEmpty = false

/-- Each oriented move has a witness in the stock relation, namely its listed block
of independent adjacent swaps inside the three positions. -/
theorem step_rearranges {x y : Word} (h : Step x y) :
    Rearranges Triple.joined 0 3 (pos x) (inv x) (pos y) := by
  refine ⟨block x y, ?_, ?_, ?_⟩
  · cases x <;> cases y <;> dsimp only [block, wordRow, EachStep] <;> decide
  · cases x <;> cases y <;> dsimp only [block, wordRow, Commutes, Triple.joined] <;> decide
  · intro i _ hi
    rcases three hi with rfl | rfl | rfl <;> cases x <;> cases y <;>
      first | rfl | exact Bool.noConfusion h

private theorem word_reindexes (a : Word) : Reindexes 0 3 (pos a) (inv a) := by
  apply reindexes_of_within
  cases a <;> dsimp only [fromIdentity, EachStep] <;> decide

/-- Instance of `normalForm_agree` for all six arrangements of `Triple`. -/
theorem normal_forms_agree_of_orients (x y : Word) (h : Orients Triple.joined 0 3 (pos x) (pos y))
    {i : Nat} (hi : i < 3) :
    normalForm Triple.apart 0 3 (pos x) (inv x) i = normalForm Triple.apart 0 3 (pos y) (inv y) i :=
  normalForm_agree Triple.symm Triple.decides (word_reindexes x) (word_reindexes y) h (Nat.zero_le _) hi

/-- For the six arrangements of the stock Triple, independent exchanges connect two words
exactly when their stock normal forms agree on the three positions. -/
theorem rearranges_iff_same_normal_form (x y : Word) :
    Rearranges Triple.joined 0 3 (pos x) (inv x) (pos y) ↔
      ∀ i, 0 ≤ i → i < 3 →
        normalForm Triple.apart 0 3 (pos x) (inv x) i =
        normalForm Triple.apart 0 3 (pos y) (inv y) i :=
  normalForm_iff Triple.symm Triple.decides (word_reindexes x) (word_reindexes y)

end ThreeExchanges

end OneEndWhateverOrder
end Becoming
