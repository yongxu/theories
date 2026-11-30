import Becoming.GrammarLaws
import Becoming.Frame

/-!
# Finite cycles: where every member has a predecessor, a loop

One finite law in the grammar of relations, with cases in two regions of the account. For any relation
on a list, every member has a predecessor in the list exactly when every member is reached, along one
or more steps within the list, from a cycle within it (`hasPredecessors_iff_reached_from_cycle`); where
every member has a predecessor, a cycle exists exactly when the list is nonempty
(`exists_cycle_iff_nonempty`); a member without a self-step has, on its cycle, a distinct predecessor
(`cycle_has_distinct_predecessor`), and a list of one has a predecessor for its member exactly when the
member steps to itself (`singleton_hasPredecessors_iff`). The proof is built from the grammar's
«遍后则有线» (a line of any length from local successors) and «线有限则入返» (a finite line enters a
return), with no decidable equality. With every vertex listed and reach decided, each vertex reaches
some `c` such that everything `c` reaches reaches `c` (`exists_returnsAlong`).

The same law read in time. For a relation on members at steps, where every listed member, at every
step from `T + w` through `T + N`, has a listed predecessor at one of the `w` steps before
(`PredecessorsWithin`), every listed member at a step `t` from `T + length · w` through `T + N` is
the end of, or is reached within the relation's closure from the end of, a loop that returns to one
listed member at a later step, starts at most `length · w` steps before `t` and ends by `t`
(`returns_in_time`): the predecessors
traced back (`trace_back`) revisit a member within `length + 1` places (`revisits_within`), and the
grammar's «线则及» and «线则所闭» give the reaches. Along a grouping of members into groups, read
through the grammar's image (`«像»`), predecessors pass to the groups (`PredecessorsWithin.regroup`),
so the law holds for the groups with their number in place of the members'; a reach maps to a reach
of the image (the grammar's «保之及»), images compose (`image_image`), and a grouping without repeated
groups has no more groups than members (`groups_length_le`).

Its cases: on feeding, a composition fed from within holds a loop of feeding, and where no member
gives to the condition it consumes, one of two or more distinct formations
(`WhatLasts.lasting_composition_plural_loop`); on affecting, with the formations listed and reach
decided, every formation's reach holds a formation whose acts return (`Flow.exists_reachReturns` in
`Becoming.Centers`, the case of `exists_returnsAlong` at affecting); in time, where a list with a
member, closed under feeding, consumes at every step of a stretch conditions that fall by less than
`w` across any `w` steps, every window of `length · w` steps of the stretch holds a loop of feeding
in time (`WhatLasts.lasting_composition_loops_in_time`). A cycle of the
first law is a cycle of the relation; where the relation is read off steps in time, its edges may be
witnessed at different steps, and the law in time keeps their order. No Lean axiom is used.
-/

namespace Becoming

namespace Flow

variable {F : Type}

/-- A search through a list for a member meeting a decided test. -/
theorem search {p : F → Prop} (decided : ∀ x, Decidable (p x)) :
    ∀ xs : List F, (∃ x, x ∈ xs ∧ p x) ∨ (∀ x, x ∈ xs → ¬ p x)
  | [] => .inr fun _ mem => nomatch mem
  | x :: xs => match decided x with
    | isTrue holds => .inl ⟨x, .head _, holds⟩
    | isFalse fails => match search decided xs with
      | .inl ⟨y, mem, holds⟩ => .inl ⟨y, .tail _ mem, holds⟩
      | .inr nothing => .inr fun y mem => match mem with
        | .head _ => fails
        | .tail _ mem' => nothing y mem'

end Flow

namespace FiniteCycles

/-! ## Internal paths and loops

A feeding loop is a cycle of the relation with time collapsed. Different edges can have
witnesses at different steps, in any temporal order. -/

universe u
variable {α : Type u} {xs : List α} {R : α → α → Prop}

/-- An edge of the relation with both endpoints in the list. -/
def StepIn (xs : List α) (R : α → α → Prop) (a b : α) : Prop :=
  a ∈ xs ∧ b ∈ xs ∧ R a b

/-- A positive-length path of listed edges. A path from a member to itself is a cycle. -/
def PathIn (xs : List α) (R : α → α → Prop) : α → α → Prop :=
  «及» (StepIn xs R)

/-- Every member has a predecessor in the list. -/
def HasPredecessors (xs : List α) (R : α → α → Prop) : Prop :=
  ∀ x, x ∈ xs → ∃ y, y ∈ xs ∧ R y x

/-- **Every listed member has a listed predecessor exactly when each lies a positive number
of steps downstream of some listed cycle, with the whole path inside the list.**
The forward implication is built from `«遍后则有线»` and `«线有限则入返»` using list membership
witnesses. It needs no decision of equality. -/
theorem hasPredecessors_iff_reached_from_cycle :
    HasPredecessors xs R ↔ ∀ x, x ∈ xs → ∃ c, PathIn xs R c c ∧ PathIn xs R c x := by
  constructor
  · intro predecessors x member
    let vertex := {a : α // a ∈ xs}
    have next : ∀ a : vertex, ∃ b : vertex, R b.val a.val := fun a =>
      match predecessors a.val a.property with
      | ⟨b, listed, edge⟩ => ⟨⟨b, listed⟩, edge⟩
    obtain ⟨g, start, steps⟩ := «遍后则有线» next xs.length ⟨x, member⟩
    obtain ⟨i, _, toCycle, around⟩ := «线有限则入返» (R := «逆» (StepIn xs R))
      (l := xs) (g := fun n => (g n).val)
      (fun n lt => ⟨(g (n + 1)).property, (g n).property, steps n lt⟩)
      (fun n _ => (g n).property)
    obtain ⟨n, counted⟩ := «及即迭».mp around
    have loop : PathIn xs R (g i).val (g i).val :=
      «及即迭».mpr ⟨n, («迭之逆» (n + 1)).mp counted⟩
    have onward : WithinClosure (StepIn xs R) (g i).val x :=
      Eq.subst (motive := fun y => WithinClosure (StepIn xs R) (g i).val y)
        (congrArg Subtype.val start) («所闭之逆».mp toCycle)
    exact ⟨(g i).val, loop, onward (PathIn xs R (g i).val)
      (fun _ _ path edge => «及之传递» path (.one edge)) loop⟩
  · intro reached x member
    obtain ⟨c, _, path⟩ := reached x member
    match «及之末步» path with
    | .inl edge => exact ⟨c, edge.1, edge.2.2⟩
    | .inr ⟨y, _, edge⟩ => exact ⟨y, edge.1, edge.2.2⟩

/-- **When every member has a listed predecessor, the list contains a cycle exactly when
it is nonempty.** -/
theorem exists_cycle_iff_nonempty (predecessors : HasPredecessors xs R) :
    (∃ c, PathIn xs R c c) ↔ xs ≠ [] := by
  constructor
  · intro ⟨_, loop⟩ empty
    obtain ⟨_, edge⟩ := «及之首步» loop
    exact ListTests.not_mem_nil (empty ▸ edge.1)
  · intro nonempty
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons head tail =>
      obtain ⟨c, loop, _⟩ := hasPredecessors_iff_reached_from_cycle.mp predecessors head (.head _)
      exact ⟨c, loop⟩

/-- **A listed cycle through a vertex without a self-edge comes back through a different
listed predecessor, reached from that vertex within the list.** -/
theorem cycle_has_distinct_predecessor {x : α} (noSelf : ¬ R x x) (loop : PathIn xs R x x) :
    ∃ y, y ∈ xs ∧ y ≠ x ∧ R y x ∧ PathIn xs R x y := by
  match «及之末步» loop with
  | .inl edge => exact absurd edge.2.2 noSelf
  | .inr ⟨y, path, edge⟩ =>
    exact ⟨y, edge.1, fun same => noSelf (same ▸ edge.2.2), edge.2.2, path⟩

/-- **A singleton has a predecessor for its sole member exactly when that member has a
self-edge.** -/
theorem singleton_hasPredecessors_iff (x : α) : HasPredecessors [x] R ↔ R x x :=
  ⟨fun predecessors => match predecessors x (.head _) with
    | ⟨_, listed, edge⟩ => ListTests.mem_singleton_iff.mp listed ▸ edge,
   fun self _ listed => ⟨x, .head _, (ListTests.mem_singleton_iff.mp listed).symm ▸ self⟩⟩

/-! ## Loops in time

A line of predecessors read in time. Where every listed member, at every step from `T + w`
through `T + N`, has a listed predecessor at one of the `w` steps before, the predecessors traced
back from a step `length · w` or more into the stretch revisit a member (`revisits_within`), and
the stretch between the two visits is a loop returning to that member at a later step. The trace
is a bounded form of «遍后则有线»: a predecessor is promised only while a step at least `w` into the
stretch remains, so the line is built for `n` steps by recursion. Along it the grammar's «线则及» and
«线则所闭» give the reaches. The untimed law's forward half follows from this one at `w = 1`, with `Q`
read off `StepIn xs R` at consecutive steps (argued, not compiled); its own proof is kept. -/

section InTime

variable {α : Type u} {xs : List α} {Q : α × Nat → α × Nat → Prop} {T N w : Nat}

/-- Every listed member, at every step from `T + w` through `T + N`, has a listed predecessor at
one of the `w` steps before. -/
def PredecessorsWithin (xs : List α) (Q : α × Nat → α × Nat → Prop) (T N w : Nat) : Prop :=
  ∀ x, x ∈ xs → ∀ t, T + w ≤ t → t ≤ T + N → ∃ y s, y ∈ xs ∧ s < t ∧ t ≤ s + w ∧ Q (y, s) (x, t)

/-- **Predecessors traced back `n` times from a step `n · w` or more into the stretch.** The line
`h` starts at the given member and step; for each index below `n`, the next index is a listed
predecessor of it at an earlier step; and every index up to `n` is a listed member at a step at
most `n · w` before the start. -/
theorem trace_back (pred : PredecessorsWithin xs Q T N w) :
    ∀ n x t, x ∈ xs → T + n * w ≤ t → t ≤ T + N →
      ∃ h : Nat → α × Nat, h 0 = (x, t) ∧ (∀ i, i ≤ n → (h i).1 ∈ xs ∧ t ≤ (h i).2 + n * w) ∧
        ∀ i, i < n → Q (h (i + 1)) (h i) ∧ (h (i + 1)).2 < (h i).2
  | 0, x, t, member, _, _ =>
    ⟨fun _ => (x, t), rfl, fun _ _ => ⟨member, Nat.le_add_right t _⟩,
      fun _ below => absurd below (Nat.not_lt_zero _)⟩
  | n + 1, x, t, member, late, within => by
    have late' : T + n * w + w ≤ t := by rw [Nat.add_assoc, ← Nat.succ_mul]; exact late
    obtain ⟨y, s, listed, before, near, edge⟩ :=
      pred x member t (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right T _) w) late') within
    have late_s : w + (T + n * w) ≤ w + s := by
      rw [Nat.add_comm w, Nat.add_comm w]
      exact Nat.le_trans late' near
    obtain ⟨h, start, held, steps⟩ := trace_back pred n y s listed
      (Naturals.le_of_add_le_add_left late_s) (Nat.le_trans (Nat.le_of_lt before) within)
    refine ⟨fun i => match i with | 0 => (x, t) | i + 1 => h i, rfl, ?_, ?_⟩
    · intro i le
      cases i with
      | zero => exact ⟨member, Nat.le_add_right t _⟩
      | succ i =>
        have bound := held i (Nat.le_of_succ_le_succ le)
        refine ⟨bound.1, ?_⟩
        show t ≤ (h i).2 + (n + 1) * w
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.le_trans near (Nat.add_le_add_right bound.2 w)
    · intro i below
      cases i with
      | zero =>
        show Q (h 0) (x, t) ∧ (h 0).2 < t
        rw [start]
        exact ⟨edge, before⟩
      | succ i => exact steps i (Nat.lt_of_succ_lt_succ below)

/-- **A finite line in time returns.** Where every listed member has a listed predecessor within
the `w` steps before each step from `T + w` through `T + N`, every listed member `x` at a step `t`
from `T + length · w` through `T + N` is the end of, or is reached within the closure of `Q` from the
end of, a loop of `Q` that returns to one listed member `y` at a later step: the loop starts at `y`
at step `s`, at most `length · w` steps before `t`, and ends at `y` at step `s'`, with
`s < s' ≤ t`. Each step of the traced line runs forward in time; the statement keeps only that
bound. Built from `revisits_within`, «线则及» and «线则所闭», with no decidable equality. -/
theorem returns_in_time (pred : PredecessorsWithin xs Q T N w) {x : α} (member : x ∈ xs)
    {t : Nat} (late : T + xs.length * w ≤ t) (within : t ≤ T + N) :
    ∃ y s s', y ∈ xs ∧ t ≤ s + xs.length * w ∧ s < s' ∧ s' ≤ t ∧ «及» Q (y, s) (y, s') ∧
      «所闭» Q (y, s') (x, t) := by
  obtain ⟨h, start, held, steps⟩ := trace_back pred xs.length x t member late within
  obtain ⟨i, j, lt, le, same⟩ := revisits_within xs (fun n => (h n).1) (fun n le => (held n le).1)
  obtain ⟨d, gap⟩ := gap_of_lt lt
  subst gap
  have line : ∀ n, n < xs.length → «逆» (fun a b => Q a b ∧ a.2 < b.2) (h n) (h (n + 1)) := steps
  obtain ⟨m, counted⟩ := «及即迭».mp («线则及» line d i le)
  have loop : «及» (fun a b => Q a b ∧ a.2 < b.2) (h (i + (d + 1))) (h i) :=
    «及即迭».mpr ⟨m, («迭之逆» (m + 1)).mp counted⟩
  have onward : «所闭» (fun a b => Q a b ∧ a.2 < b.2) (h i) (h 0) :=
    «所闭之逆».mp («线则所闭» line i (Nat.le_trans (Nat.le_add_right i _) le))
  obtain ⟨_, first, rest⟩ := «及当且仅当一步而所闭».mp loop
  have later : (h (i + (d + 1))).2 < (h i).2 :=
    rest (fun z => (h (i + (d + 1))).2 < z.2) (fun _ _ before step => Nat.lt_trans before step.2)
      first.2
  have ending : (h i).2 ≤ (h 0).2 :=
    onward (fun z => (h i).2 ≤ z.2) (fun _ _ before step => Nat.le_trans before (Nat.le_of_lt step.2))
      (Nat.le_refl _)
  rw [start] at ending onward
  exact ⟨(h i).1, (h (i + (d + 1))).2, (h i).2, (held i (Nat.le_trans (Nat.le_add_right i _) le)).1,
    (held _ le).2, later, ending,
    Eq.subst (motive := fun a => «及» Q (a, (h (i + (d + 1))).2) (h i)) same.symm
      («及之单调» (fun _ _ q => q.1) _ _ loop),
    «所闭之单调» (fun _ _ q => q.1) _ _ onward⟩

/-- **Within the first `length · w` steps a loop returns.** The case of `returns_in_time` at
`t = T + length · w`, where the list has a member and the stretch has at least that many steps. -/
theorem returns_within (pred : PredecessorsWithin xs Q T N w) {x : α} (member : x ∈ xs)
    (room : xs.length * w ≤ N) :
    ∃ y s s', y ∈ xs ∧ T ≤ s ∧ s < s' ∧ s' ≤ T + xs.length * w ∧ «及» Q (y, s) (y, s') := by
  obtain ⟨y, s, s', listed, bound, later, ending, loop, _⟩ :=
    returns_in_time pred member (Nat.le_refl _) (Nat.add_le_add_left room T)
  have early : xs.length * w + T ≤ xs.length * w + s := by
    rw [Nat.add_comm _ T, Nat.add_comm _ s]
    exact bound
  exact ⟨y, s, s', listed, Naturals.le_of_add_le_add_left early, later, ending, loop⟩

/-! ### Along a grouping

A grouping maps members to groups. Read a relation on members at steps through it, by the grammar's
image (`«像»`) along `(q a.1, a.2)` (the map `Web.groupEvent q` of `Becoming.Regrouping`): one group
precedes another where some member of the first precedes some member of the second, at the same
steps. Steps are kept; only members are merged. A reach maps to a reach of the image by the grammar's
«保之及». Images compose (`image_image`), so a grouping of groups is a grouping of members by the
composite map, and the laws below hold along any tower of groupings. -/

universe v w

/-- **Images compose**: the image along `p` of the image along `q` is the image along their
composite. -/
theorem image_image {β : Type v} {γ : Type w} (q : α → β) (p : β → γ) {R : α → α → Prop} {x y : γ} :
    «像» p («像» q R) x y ↔ «像» (fun a => p (q a)) R x y :=
  ⟨fun ⟨_, _, hs, ⟨a, b, ha, r, hb⟩, hu⟩ => ⟨a, b, (congrArg p ha).trans hs, r, (congrArg p hb).trans hu⟩,
   fun ⟨a, b, ha, r, hb⟩ => ⟨q a, q b, ha, ⟨a, b, rfl, r, rfl⟩, hb⟩⟩

/-- **A grouping without repeated groups has no more groups than members**: each listed group holds
a listed member, and no member is in two groups (`length_le_of_matched`). -/
theorem groups_length_le {β : Type v} {ys : List β} (q : α → β) (distinct : Distinct ys)
    (onto : ∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ q x = y) : ys.length ≤ xs.length :=
  length_le_of_matched (S := fun y x => q x = y) distinct onto
    (fun _ _ _ _ _ named named' => named.symm.trans named')

/-- **Predecessors pass to a grouping.** Along a map `q` from the listed members into a list `ys`,
every member of which is the group of some listed member, each listed group has a listed
predecessor within the `w` steps before each step from `T + w` through `T + N`, in the image of `Q`:
the group of a predecessor of one of its members. -/
theorem PredecessorsWithin.regroup {β : Type v} {ys : List β} (q : α → β)
    (pred : PredecessorsWithin xs Q T N w) (into : ∀ x, x ∈ xs → q x ∈ ys)
    (onto : ∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ q x = y) :
    PredecessorsWithin ys («像» (fun a : α × Nat => (q a.1, a.2)) Q) T N w :=
  fun y listed t late within =>
    match onto y listed with
    | ⟨x, member, named⟩ => match pred x member t late within with
      | ⟨x', s, member', before, near, edge⟩ =>
        ⟨q x', s, into x' member', before, near,
          ⟨(x', s), (x, t), rfl, edge, congrArg (fun z => (z, t)) named⟩⟩


/-- **Along a chain whose links run forward in time, every link ends by the chain's end.** Where each
link of `R` ends at a later step than it starts, a chain from `a` to `b` ends later than it starts,
and it is a chain of links each ending by `b`'s step. -/
theorem within_end {D : Type} {R : D × Nat → D × Nat → Prop} (rises : ∀ x y, R x y → x.2 < y.2) :
    ∀ {a b : D × Nat}, «及» R a b → a.2 < b.2 ∧ «及» (fun x y => R x y ∧ y.2 ≤ b.2) a b
  | _, _, .one r => ⟨rises _ _ r, .one ⟨r, Nat.le_refl _⟩⟩
  | _, _, .more r rest => match within_end rises rest with
    | ⟨later, path⟩ => ⟨Nat.lt_trans (rises _ _ r) later, .more ⟨r, Nat.le_of_lt later⟩ path⟩

end InTime

/-! ## Returning reach as another case of the finite cycle theorem -/

/-- **When a list holds every vertex and reach is decidable, every vertex reaches a
vertex `c` such that everything `c` reaches reaches `c`.** At `L.Affects W`, this is the same
statement as `Flow.exists_reachReturns` by unfolding, proved through the cycle theorem. -/
theorem exists_returnsAlong {V : Type} {rel : V → V → Prop} (members : List V)
    (listed : ∀ x, x ∈ members) (decided : ∀ a b, Decidable (WithinClosure rel a b))
    (x : V) : ∃ c, WithinClosure rel x c ∧ ReturnsAlong rel c := by
  let advance := fun a b => WithinClosure rel b a ∧ (WithinClosure rel a b → ReturnsAlong rel a)
  have predecessors : HasPredecessors members advance := by
    intro b member
    match Flow.search (p := fun a => WithinClosure rel b a ∧ ¬ WithinClosure rel a b)
        (fun a => @instDecidableAnd _ _ (decided b a) (@instDecidableNot _ (decided a b))) members with
    | .inl ⟨a, inside, forward, noBack⟩ =>
      exact ⟨a, inside, forward, fun back => absurd back noBack⟩
    | .inr noAdvance =>
      refine ⟨b, member, WithinClosure.refl b, fun _ a forward => ?_⟩
      match decided a b with
      | isTrue back => exact back
      | isFalse noBack => exact absurd ⟨forward, noBack⟩ (noAdvance a (listed a))
  obtain ⟨c, loop, path⟩ := hasPredecessors_iff_reached_from_cycle.mp predecessors x (listed x)
  have keep (a : V) : ClosedUnder (StepIn members advance) (fun b => WithinClosure rel b a) :=
    fun _ _ reached edge => edge.2.2.1.trans reached
  obtain ⟨d, edge, rest⟩ := «及当且仅当一步而所闭».mp loop
  exact ⟨c, «闭之及» (keep c) (WithinClosure.refl c) path,
    edge.2.2.2 (rest _ (keep d) (WithinClosure.refl d))⟩

end FiniteCycles

end Becoming
