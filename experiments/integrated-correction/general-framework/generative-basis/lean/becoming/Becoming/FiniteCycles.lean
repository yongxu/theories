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

Its cases: on feeding, a composition fed from within holds a loop of feeding, and where no member
gives to the condition it consumes, one of two or more distinct formations
(`WhatLasts.lasting_composition_plural_loop`); on affecting, with the formations listed and reach
decided, every formation's reach holds a formation whose acts return (`Flow.exists_reachReturns` in
`Becoming.Centers`, the case of `exists_returnsAlong` at affecting). A cycle here is a cycle of
the relation; where the relation is read off steps in time, its edges may be witnessed at different
steps. No Lean axiom is used.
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
