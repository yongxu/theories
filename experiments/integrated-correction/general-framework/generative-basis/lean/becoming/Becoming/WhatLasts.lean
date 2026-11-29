import Becoming.Interdependence
import Becoming.MutualDependence
import Becoming.Decidedness
import Becoming.Centers
import Becoming.SelectionHorizon
import Becoming.ScopeDynamics
import Becoming.EndogenousTurning

/-!
# What lasts: fed from within, through a loop, plural where none gives back what it takes

`Becoming.SelectionHorizon` proved the negative half of a reading of evolution: what drains the
condition it depends on ends with it. This module proves the positive half. A composition that
nothing beyond it feeds, and that consumes longer than its stocks allow, is fed from within; with
finitely many members, what feeds it from within holds a loop of feeding; and where no member gives
back to the condition it takes from, every member is reached from a loop of two or more distinct
formations. On a condition a drain is certified on, no one's giving lets consumption outlast the
stock. Ren, 29 November 2026: "harmony isn't in the western theory is a problem with the theory";
and of evolution, that it "is also about harmony and plurality and their coexistence".

* **What consumes beyond its stock is given to from within.** Over `n` balanced steps on a condition
  `c`, a level whose end plus `n` exceeds its start means some step's giving covers its uptake
  (`withinJoint_of_stock_lt`, through `Flow.excess_bounded_at`). Where uptake is positive at each
  step and a member of a list closed under feeding (`Flow.FedClosed`) requires `c` throughout, a
  present member gave to `c` within the stretch (`givenFromWithin_of_stock_lt`); where only active
  formations give and activity needs support, that giver was supported at the step it gave
  (`GivenFromWithin.supported_giver`). On a list whose members each consume one required condition
  over a stretch longer than its starting level, every member has a feeder in the list, possibly
  itself (`members_given_from_within`, `members_have_supported_givers`), and one other than itself
  where no member gives to the condition it consumes (`members_fed_by_others`, through
  `GivenFromWithin.other_feeder`).
* **What is fed from within holds a loop.** For any relation on a list, every member has a
  predecessor in the list exactly when every member is reached, along one or more steps within the
  list, from a cycle within it (`hasPredecessors_iff_reached_from_cycle`); where every member has a
  predecessor, a cycle exists exactly when the list is nonempty (`exists_cycle_iff_nonempty`); a
  member without a self-step has, on its cycle, a distinct predecessor
  (`cycle_has_distinct_predecessor`). The proof is built from the grammar's «遍后则有线» and
  «线有限则入返», with no decidable equality. Read on feeding (`Feeds L W g f`: `g` gives, at some
  step, to a condition `f` requires there): every member of a list fed from within is fed, directly
  or at some remove, from a loop of feeding within the list (`fed_from_internal_loop`), and two
  members on one loop lie in each other's feeding closures (`mutually_fed_on_loop`). The edges of a
  loop may be witnessed at different steps: a loop here is a cycle of the relation, not a cycle in
  time. `exists_returnsAlong` restates `Flow.exists_reachReturns` (the same statement at
  `L.Affects W`, by unfolding) and proves it a second way, through the cycle theorem; the original
  proof is unchanged.
* **What lasts holds a loop, and where none gives back what it takes, the loop is plural.** A list
  closed under feeding whose members each consume a required condition over a stretch longer than its
  starting level: every member is fed from a loop of feeding within it
  (`lasting_composition_fed_from_a_loop`); where no member gives to the condition it consumes, every
  member is reached from a loop whose consecutive members are distinct
  (`lasting_composition_plural_loop`), and every such loop has two or more members
  (`distinct_feeding_loop_has_two_members`). A list of one closed under feeding that gives nothing back
  loses at least one unit of stock for each step it consumes (`singleton_stock_bound`, attained by
  `singleton_attains_bound`); in one steady example two formations, each giving to the other's
  condition and neither to its own, stay active at every step (`pair_lasts_without_self_return`) and
  form a two-member loop (`steady_pair_two_member_loop`). A formation whose needs at a horizon the
  starting levels already meet is supported at that horizon, where on every earlier step each
  condition it then requires balances and its giving covers its uptake (`members_supported_of_cover`,
  a finite-stretch generalization of `Flow.supported_of_within` and `Flow.level_kept`).
* **Where a drain is certified, nothing outlasts the stock.** A drain on a condition (`DrawGate`,
  `DrawGate.DrainedBy`): on the steps from its start to its deadline at which the condition meets its
  gate, the draw of a kind's members alone exceeds all giving, the consumers' own included, by at
  least `loss`, every positive giver requiring the condition at the gate. EV17's drawers, selected
  within their group, give such a certificate (`drainedBy_of_drawingCourse`). On a balanced flow where
  only active formations give and activity needs support, from the drain's start any `n` steps of
  positive uptake on the condition leave its level at most its start less `n`, whoever else gives
  (`DrawGate.DrainedBy.stock_bound`): the covered step `withinJoint_of_stock_lt` would find and the
  drain's shortfall contradict at one step. Past the latest deadline of the listed drains
  (`compositionHorizon`), a formation still active refutes every listed drain on a condition it needs
  at the gate (`active_excludes_listed_drain`), and every formation needing a drained condition at the
  gate is inactive (`inactive_of_listed_drain`, `draining_composition_childless`). Where groups share
  a condition below the gate, each leaves no offspring, nothing is selected among them, and where they
  cover the generation every later one is empty (`shared_low_ends_generations`,
  `shared_drain_ends_groups`, `shared_crossing_ends_generations`, by `GroupEnding.Flow.group_childless`
  and `GroupEnding.Flow.all_end`).
* **The mutual-fate system, read through these theorems.** The two substrate halves of
  `ScopeDynamics.mutual_fate_selects_wide_scope` are cases of `deficit_while_met_ends` (the narrow
  pool, exhausted from its `x₀` on) and of `Flow.joint_keeps_at` (the wide pool's floor), each on a
  one-member flow re-reading the pool's recursion (`mutual_fate_substrate_fit`); its lineage and
  transformation halves lie outside the fit. Its witness webs are not `Dependent`: a formation active
  at step zero requires more than the stock (`witness_pool_webs_fail_dependence`), so theorems about
  activity apply to its pools, not to those webs.

Read together, at one horizon: a composition that has consumed beyond its stocks has been fed from
within, through a loop; a composition on a drained condition has not lasted beyond its stock. Two
theorems, not a proved dichotomy of draining or renewing. Reading the plural loop as 和实生物，同则不继
is a reading on the map, not a theorem. Modelling choices: natural-number amounts, discrete steps,
finite lists of formations, balance only on the stretches stated; the giver is found by a search over
natural numbers, with no activity, support or equality decided (only `exists_returnsAlong` takes reach
as decided). No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming.WhatLasts

variable {F C : Type}

/-- **A condition given to from within over a stretch.** Some member of the list, present at a step
of the `n` steps from `T`, gives to the condition `c` there. -/
def GivenFromWithin (L : Flow F C) (members : List F) (c : C) (T n : Nat) : Prop :=
  ∃ k, k < n ∧ ∃ f, f ∈ members ∧ f ∈ L.present (T + k) ∧ 0 < L.give (T + k) f c

/-- The edge points from the giver to the formation requiring the condition it gives to. -/
def Feeds (L : Flow F C) (W : Web F C) (g f : F) : Prop := L.FedFrom W f g

section Stocks

variable {L : Flow F C} {W : Web F C}
variable {members : List F} {g : F} {c : C} {T n : Nat}

/-- **On a balanced stretch that loses less than one unit per step on average, some step's
giving covers its uptake.** The balance and the comparison of endpoint levels concern only
the one condition. A failed search would give the opposite bound by `Flow.excess_bounded_at`. -/
theorem withinJoint_of_stock_lt (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (beyond : W.level T c < W.level (T + n) c + n) :
    ∃ k, k < n ∧ L.WithinJoint (T + k) c :=
  match Decided.exists_below (M := 0) (U := n) (P := fun k => L.WithinJoint (T + k) c)
      (fun k _ _ => Decidable.em (L.taken (T + k) c ≤ L.given (T + k) c)) with
  | .inl ⟨k, _, below, within⟩ => ⟨k, below, within⟩
  | .inr absent => False.elim (Nat.not_le_of_lt beyond (Flow.excess_bounded_at n balances
      fun k below => Nat.lt_of_not_ge fun within => absent ⟨k, Nat.zero_le k, below, within⟩))

/-- **A closed list gives to a condition that a member requires throughout a balanced stretch
with positive uptake whenever the ending level plus the stretch length exceeds the start.**
Positive uptake is the total over the present formations at each step. At the covered step
`Flow.FedClosed` puts the witnessed giver in the list. -/
theorem givenFromWithin_of_stock_lt (closed : L.FedClosed W (fun f => f ∈ members))
    (member : g ∈ members) (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (requires : ∀ k, k < n → W.requires (T + k) g c)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) c)
    (beyond : W.level T c < W.level (T + n) c + n) :
    GivenFromWithin L members c T n := by
  obtain ⟨k, below, within⟩ := withinJoint_of_stock_lt balances beyond
  obtain ⟨f, present, gives⟩ := total_pos (L.present (T + k))
    (Nat.lt_of_lt_of_le (uptake k below) within)
  have fed : L.FedFrom W g f := ⟨T + k, rfl, c, requires k below, present, gives⟩
  exact ⟨k, below, f, closed g f member fed, present, gives⟩

/-- **An internal giver feeds any formation requiring its condition throughout the stretch.** -/
theorem GivenFromWithin.fedFrom {f : F} (given : GivenFromWithin L members c T n)
    (requires : ∀ k, k < n → W.requires (T + k) f c) :
    ∃ g, g ∈ members ∧ Feeds L W g f :=
  match given with
  | ⟨k, below, g, member, present, gives⟩ =>
    ⟨g, member, T + k, rfl, c, requires k below, present, gives⟩

/-- **If a formation requires a condition and gives nothing to it throughout the stretch,
a witnessed internal giver to that condition feeds the formation and is distinct from it.** -/
theorem GivenFromWithin.other_feeder {f : F} (given : GivenFromWithin L members c T n)
    (requires : ∀ k, k < n → W.requires (T + k) f c)
    (noReturn : ∀ k, k < n → L.give (T + k) f c = 0) :
    ∃ g, g ∈ members ∧ g ≠ f ∧ Feeds L W g f := by
  obtain ⟨k, below, g, member, present, gives⟩ := given
  refine ⟨g, member, ?_, T + k, rfl, c, requires k below, present, gives⟩
  intro same
  subst g
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le gives (Nat.le_of_eq (noReturn k below)))

/-- **When the givers on the stretch are supported, an internal giver is supported at the
very step it gives.** -/
theorem GivenFromWithin.supported_giver (given : GivenFromWithin L members c T n)
    (givers : ∀ k, k < n → L.GiversSupported W (T + k) c) :
    ∃ k, k < n ∧ ∃ f, f ∈ members ∧ f ∈ L.present (T + k) ∧
      0 < L.give (T + k) f c ∧ W.Supported (T + k) f :=
  match given with
  | ⟨k, below, f, member, present, gives⟩ =>
    ⟨k, below, f, member, present, gives, givers k below f present gives⟩

/-- **A formation is supported at the endpoint if the starting stocks cover its needs there
and giving covers uptake on every preceding step for each condition it requires there.**
This finite-stretch generalization of `Flow.supported_of_within` and `Flow.level_kept` uses
balance only on those steps and allows any number of endpoint requirements. -/
theorem members_supported_of_cover (g : F) (met : W.Admits (W.level T) (T + n) g)
    (covers : ∀ c, W.requires (T + n) g c → ∀ k, k < n →
      L.BalancesOn W [c] (T + k) ∧ L.WithinJoint (T + k) c) :
    W.Supported (T + n) g := by
  intro c requires
  have held : ∀ j, j ≤ n → W.level T c ≤ W.level (T + j) c := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.le_refl _
    | succ j earlier =>
      intro below
      obtain ⟨balance, cover⟩ := covers c requires j below
      exact Nat.le_trans (earlier (Nat.le_of_succ_le below)) (Flow.joint_keeps_at balance cover)
  exact Nat.le_trans (met c requires) (held n (Nat.le_refl n))

/-- **A closed singleton's ending stock plus its consuming steps is at most its starting
stock when it gives nothing back on those steps.** The condition balances, and on every step
of the stretch the singleton requires it, is present and takes from it. -/
theorem singleton_stock_bound (closed : L.FedClosed W (fun f => f ∈ [g]))
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (consumes : ∀ k, k < n → W.requires (T + k) g c ∧
      g ∈ L.present (T + k) ∧ 0 < L.take (T + k) g c)
    (noReturn : ∀ k, k < n → 0 < L.take (T + k) g c → L.give (T + k) g c = 0) :
    W.level (T + n) c + n ≤ W.level T c := by
  apply Nat.le_of_not_lt
  intro beyond
  have required := fun k below => (consumes k below).1
  have renewed := givenFromWithin_of_stock_lt closed (.head []) balances required
    (fun k below => total_pos_of_mem (q := fun h => L.take (T + k) h c)
      (consumes k below).2.1 (consumes k below).2.2) beyond
  obtain ⟨_, member, apart, _⟩ := renewed.other_feeder required
    (fun k below => noReturn k below (consumes k below).2.2)
  exact apart (ListTests.mem_singleton_iff.mp member)

/-- **One formation can consume the one starting unit in one active step and give nothing
back.** Its singleton is closed, the flow balances, only active formations give, activity needs
support, and the formation requires and takes the condition whenever active. It is inactive
after the first step and the condition is then empty. The one-step stock bound is attained. -/
theorem singleton_attains_bound :
    ∃ (L : Flow Unit Unit) (W : Web Unit Unit),
      L.Balances W ∧ L.Acting W ∧ W.Dependent ∧ L.FedClosed W (fun f => f ∈ [()]) ∧
      (∀ t f c, 0 < L.take t f c → L.give t f c = 0) ∧
      (∀ t, W.active t () → W.requires t () () ∧ () ∈ L.present t ∧ 0 < L.take t () ()) ∧
      W.level 0 () = 1 ∧ W.active 0 () ∧ W.level 1 () + 1 = W.level 0 () ∧
      ∀ t, W.level (t + 1) () = 0 ∧ ¬ W.active (t + 1) () := by
  let L : Flow Unit Unit := ⟨fun _ => [()], fun t _ _ => unitDrop t, fun _ _ _ => 0⟩
  let W : Web Unit Unit :=
    ⟨fun t _ => unitDrop t, fun t _ => t = 0, fun _ _ _ => True, fun _ _ _ => 1, fun _ _ _ => True⟩
  exact ⟨L, W, (fun t _ => by cases t <;> rfl),
    (fun _ _ _ _ gives => False.elim (Nat.lt_irrefl 0 gives)),
    (fun _ _ live _ _ => live ▸ Nat.le_refl 1), (fun _ () _ _ => .head []),
    (fun _ _ _ _ => rfl), (fun t live => by
      change t = 0 at live
      subst t
      exact ⟨trivial, .head [], Nat.zero_lt_one⟩),
    rfl, rfl, rfl, fun t => ⟨rfl, Naturals.succ_ne_zero t⟩⟩

open Overshoot (steadyFlow steadyWeb)

/-- **Two formations can both consume beyond their stocks while neither gives to any
condition it takes from.** In the steady two-member example the list is closed, the flow
balances, only active formations give, and activity needs support. Each formation is always
active and present and takes its own required condition, whose level stays at one. -/
theorem pair_lasts_without_self_return :
    steadyFlow.Balances steadyWeb ∧ steadyFlow.Acting steadyWeb ∧ steadyWeb.Dependent ∧
    steadyFlow.FedClosed steadyWeb (fun f => f ∈ [true, false]) ∧
    (∀ t f c, 0 < steadyFlow.take t f c → steadyFlow.give t f c = 0) ∧
    ∀ t g, steadyWeb.active t g ∧ g ∈ steadyFlow.present t ∧ steadyWeb.requires t g g ∧
      0 < steadyFlow.take t g g ∧ steadyWeb.level t g = 1 := by
  obtain ⟨balance, acting, _, dependent, live⟩ := Overshoot.steady_continues
  have member : ∀ g : Bool, g ∈ [true, false]
    | true => .head _
    | false => .tail _ (.head _)
  refine ⟨balance, acting, dependent, fun _ f _ _ => member f, ?_, ?_⟩
  · intro t f c takes
    cases f <;> cases c <;> first | rfl | exact False.elim (Nat.lt_irrefl 0 takes)
  · intro t g
    refine ⟨(live t g).1, member g, ?_, ?_, rfl⟩
    · cases g <;> trivial
    · cases g <;> exact Nat.zero_lt_one

end Stocks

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

section Feeding

variable {L : Flow F C} {W : Web F C} {members : List F}

/-- **Every member has an internal feeder at some step exactly when each is reached by
a positive feeding path from some internal feeding loop, entirely within the list.** -/
theorem fed_iff_reached_from_feeding_loop :
    (∀ f, f ∈ members → ∃ g, g ∈ members ∧ Feeds L W g f) ↔
      ∀ f, f ∈ members → ∃ c, PathIn members (Feeds L W) c c ∧ PathIn members (Feeds L W) c f :=
  hasPredecessors_iff_reached_from_cycle

/-- **When each member has an internal feeder at some step, an internal feeding loop exists
exactly when the list is nonempty.** -/
theorem exists_feeding_loop_iff_nonempty
    (fed : ∀ f, f ∈ members → ∃ g, g ∈ members ∧ Feeds L W g f) :
    (∃ c, PathIn members (Feeds L W) c c) ↔ members ≠ [] :=
  exists_cycle_iff_nonempty fed

/-- **The giver at the start of an internal feeding path lies in the recipient's feeding
closure.** -/
theorem withinFeeding_of_path {g f : F} (path : PathIn members (Feeds L W) g f) :
    L.WithinFeeding W f g := by
  have upstream : WithinClosure («逆» (StepIn members (Feeds L W))) f g :=
    WithinClosure.converse.mpr («及之所闭» _ _ path)
  exact upstream (L.WithinFeeding W f)
    (fun a b within edge => Flow.fedClosed_within f a b within edge.2.2)
    (Flow.WithinFeeding.refl f)

/-- **If every member has a feeder in the list, every member is fed at some remove
from an internal loop.** The loop may depend on the member. -/
theorem fed_from_internal_loop
    (fed : ∀ f ∈ members, ∃ g, g ∈ members ∧ Feeds L W g f) :
    ∀ f ∈ members, ∃ c, PathIn members (Feeds L W) c c ∧ L.WithinFeeding W f c := by
  intro f member
  obtain ⟨c, loop, path⟩ := fed_iff_reached_from_feeding_loop.mp fed f member
  exact ⟨c, loop, withinFeeding_of_path path⟩

/-- **Two formations on a loop feed each other at some remove.** The two internal paths
are the two arcs between them. This is the loop-local conclusion of `Flow.MutuallyFed`. -/
theorem mutually_fed_on_loop {f g : F}
    (outward : PathIn members (Feeds L W) f g) (back : PathIn members (Feeds L W) g f) :
    L.WithinFeeding W f g ∧ L.WithinFeeding W g f :=
  ⟨withinFeeding_of_path back, withinFeeding_of_path outward⟩

/-- **An internal loop through a formation that cannot feed itself has a different
member feeding it directly, which it feeds at some remove.** The premise says that
while present, `f` gives to no condition it requires at the same step. -/
theorem feeding_loop_plural {f : F} (noSelf : ¬ L.FedFrom W f f)
    (loop : PathIn members (Feeds L W) f f) :
    ∃ g, g ∈ members ∧ g ≠ f ∧ Feeds L W g f ∧ PathIn members (Feeds L W) f g :=
  cycle_has_distinct_predecessor (R := Feeds L W) noSelf loop

/-- **Every loop of feeding edges between distinct formations has at least two members.**
The last edge feeds `c` directly from `g`, and the rest of the loop feeds `g` from `c`. -/
theorem distinct_feeding_loop_has_two_members {c : F}
    (loop : PathIn members (fun g f => g ≠ f ∧ Feeds L W g f) c c) :
    ∃ g, g ∈ members ∧ g ≠ c ∧ Feeds L W g c ∧
      PathIn members (fun g f => g ≠ f ∧ Feeds L W g f) c g := by
  obtain ⟨g, member, apart, edge, path⟩ :=
    cycle_has_distinct_predecessor (fun self => self.1 rfl) loop
  exact ⟨g, member, apart, edge.2, path⟩

end Feeding

/-! ## Returning reach as another case of the finite cycle theorem -/

/-- **When a list holds every vertex and reach is decidable, every vertex reaches a
vertex that everything it reaches reaches back.** At `L.Affects W`, this is the same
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

example {F C : Type} {L : Flow F C} {W : Web F C} (members : List F)
    (listed : ∀ g, g ∈ members) (decided : ∀ a b, Decidable (L.WithinReach W a b)) :
    ∀ f, ∃ c, L.WithinReach W f c ∧ L.ReachReturns W c :=
  exists_returnsAlong members listed decided

/-! ## Lasting compositions -/

section Lasting

variable {L : Flow F C} {W : Web F C} {members : List F} {T : Nat}
variable (need : F → C) (length : F → Nat)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < length f → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < length f →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (beyond : ∀ f ∈ members, W.level T (need f) < length f)

include closed balances consumes beyond

/-- **For each member consuming beyond its starting stock, a feeder in the list, possibly
itself, gives to its required condition at some step of the stretch.** Each consumed
condition balances during its member's stretch. `Flow.excess_bounded_at` provides the
stock bound and `Flow.FedClosed` brings the giver into the list. Activity throughout
plus consumption whenever active supplies `consumes`. -/
theorem members_given_from_within :
    ∀ f ∈ members, GivenFromWithin L members (need f) T (length f) ∧
      ∃ g, g ∈ members ∧ Feeds L W g f := by
  intro f member
  have used := consumes f member
  have required := fun k below => (used k below).1
  have given := givenFromWithin_of_stock_lt closed member (balances f member) required
    (fun k below => total_pos_of_mem (q := fun h => L.take (T + k) h (need f))
      (used k below).2.1 (used k below).2.2)
    (Nat.lt_of_lt_of_le (beyond f member) (Nat.le_add_left _ _))
  exact ⟨given, given.fedFrom required⟩

/-- **If only active formations give and activity requires support, each member's
consumed condition receives a give from a member supported at the very step it gives.**
The same closure, balance, consumption and stock bound apply on each member's stretch. -/
theorem members_have_supported_givers (acting : L.Acting W) (dependent : W.Dependent) :
    ∀ f ∈ members, ∃ k, k < length f ∧ ∃ g, g ∈ members ∧ g ∈ L.present (T + k) ∧
      0 < L.give (T + k) g (need f) ∧ W.Supported (T + k) g :=
  fun f member =>
    have given := (members_given_from_within need length closed balances consumes beyond f member).1
    given.supported_giver (fun k _ => acting.giversSupported dependent (T + k) (need f))

/-- **Each member consuming beyond its starting stock is fed by a different member if it
gives nothing to its consumed condition on the stretch.** Only that condition is tested. -/
theorem members_fed_by_others
    (noReturn : ∀ f ∈ members, ∀ k, k < length f → L.give (T + k) f (need f) = 0) :
    ∀ f ∈ members, ∃ g, g ∈ members ∧ g ≠ f ∧ Feeds L W g f :=
  fun f member =>
    have given := (members_given_from_within need length closed balances consumes beyond f member).1
    given.other_feeder (fun k below => (consumes f member k below).1) (noReturn f member)

/-- **In a feeding-closed list whose members consume required, balanced conditions beyond
their starting stocks, every member is fed at some remove from a loop inside the list.** -/
theorem lasting_composition_fed_from_a_loop :
    ∀ f ∈ members, ∃ c, PathIn members (Feeds L W) c c ∧ L.WithinFeeding W f c :=
  fed_from_internal_loop fun f member =>
    (members_given_from_within need length closed balances consumes beyond f member).2

/-- **If each such member gives nothing back to its consumed condition, every member is
reached from an internal feeding loop along edges between distinct formations.** Every
such loop has at least two members by `distinct_feeding_loop_has_two_members`. A member
may still give to another condition it requires. -/
theorem lasting_composition_plural_loop
    (noReturn : ∀ f ∈ members, ∀ k, k < length f → L.give (T + k) f (need f) = 0) :
    let edge := fun g f => g ≠ f ∧ Feeds L W g f
    ∀ f ∈ members, ∃ c, PathIn members edge c c ∧ PathIn members edge c f :=
  hasPredecessors_iff_reached_from_cycle.mp
    (members_fed_by_others need length closed balances consumes beyond noReturn)

end Lasting

open Overshoot (steadyFlow steadyWeb)

/-- **The steady pair realizes the plural-loop theorem with the two direct edges
from true to false and from false to true.** Each takes its own condition for two
steps starting from stock one. The distinct neighbour on either side of a loop
vertex must be the other Boolean. -/
theorem steady_pair_two_member_loop :
    StepIn [true, false] (Feeds steadyFlow steadyWeb) true false ∧
      StepIn [true, false] (Feeds steadyFlow steadyWeb) false true := by
  obtain ⟨balances, _, _, closed, noReturn, lives⟩ := pair_lasts_without_self_return
  obtain ⟨c, loop, _⟩ := lasting_composition_plural_loop (T := 0) id (fun _ => 2) closed
    (fun f _ k _ => balances.on [f] (0 + k))
    (fun f _ k _ => by
      obtain ⟨_, present, requires, takes, _⟩ := lives (0 + k) f
      exact ⟨requires, present, takes⟩)
    (fun _ _ => Nat.lt_succ_self 1) (fun f _ k _ => noReturn _ f f (lives (0 + k) f).2.2.2.1)
    true (.head _)
  obtain ⟨a, cm, am, apartA, out⟩ := «及之首步» loop
  obtain ⟨b, bm, apartB, back, _⟩ := distinct_feeding_loop_has_two_members loop
  cases c <;> cases a <;> cases b <;> first
    | exact absurd rfl apartA
    | exact absurd rfl apartB
    | exact ⟨⟨cm, am, out⟩, ⟨bm, cm, back⟩⟩
    | exact ⟨⟨bm, cm, back⟩, ⟨cm, am, out⟩⟩

/-! ## Draining kinds and shared conditions -/

open SelectionTerm SelectionLevels SelectionHorizon

variable {X : Type}

/-- One condition, the level at which its givers require it, and the start and
size of the proposed per-step shortfall. -/
structure DrawGate (C : Type) where
  condition : C
  gate : Nat
  start : Nat
  loss : Nat

/-- The absolute step by which the proposed shortfall puts this condition below its gate. -/
def DrawGate.deadline (q : DrawGate C) (W : Web F C) : Nat :=
  q.start + drawDeadline (W.level q.start q.condition) q.gate q.loss

/-- The formation requires this condition at a need at least as high as the gate. -/
def DrawGate.RequiredAt (q : DrawGate C) (W : Web F C) (t : Nat) (p : F) : Prop :=
  W.requires t p q.condition ∧ q.gate ≤ W.need t p q.condition

/-- On met steps from `start` up to the deadline (exclusive), the drawers' draw alone
exceeds all giving, the groups' own included, by at least `loss > 0`. Every present giver
to this condition requires it at the gate. The kind filters the present list at each step.
A fixed list of drawers gives
the kind `fun p => decide (p ∈ drawers)` where membership is decidable. -/
structure DrawGate.DrainedBy (q : DrawGate C) (L : Flow F C) (W : Web F C)
    (kind : F → Bool) : Prop where
  strict : 0 < q.loss
  gated : ∀ t f, f ∈ L.present t → 0 < L.give t f q.condition → q.RequiredAt W t f
  deficit : ∀ j, j < drawDeadline (W.level q.start q.condition) q.gate q.loss →
    q.gate ≤ W.level (q.start + j) q.condition →
    L.given (q.start + j) q.condition + q.loss ≤ memberDraw L kind (q.start + j) q.condition

/-- **EV17's drawing course certifies a drain by the inherited kind from its first demand
threshold.** The loss is positive, the flow balances, positive givers require the gate,
only active formations give, and activity requires support. -/
theorem drainedBy_of_drawingCourse {L : Flow X X} {W : Web X X} {G : Generations X}
    {kind : X → Bool} {c : X} {S m d R loss : Nat} (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) :
    let start := S + firstDrawStep (drawersAt G kind S).length d (R + loss)
    (DrawGate.mk c m start loss).DrainedBy L W kind := by
  let i := firstDrawStep (drawersAt G kind S).length d (R + loss)
  refine ⟨strict, gated, ?_⟩
  intro j _ met
  change m ≤ W.level (S + i + j) c at met
  change L.given (S + i + j) c + loss ≤ memberDraw L kind (S + i + j) c
  rw [Nat.add_assoc] at met ⊢
  exact course.deficit_from_threshold balances acting dependent gated (Nat.le_add_right i j) met

/-- The latest absolute deadline among the listed conditions, or zero for an empty list. -/
def compositionHorizon (W : Web F C) (gates : List (DrawGate C)) : Nat :=
  CoreHelpers.foldNatMax gates (fun q => q.deadline W)

variable {L : Flow F C} {W : Web F C} {drawers : F → Bool} {t : Nat}

/-- **On a balanced flow with only active givers and supported activity, a
condition drained by the named kind stays below its gate from its deadline on.** -/
theorem DrawGate.DrainedBy.below {q : DrawGate C}
    (drain : q.DrainedBy L W drawers) (balances : L.Balances W) (acting : L.Acting W)
    (dependent : W.Dependent) (late : q.deadline W ≤ t) : W.level t q.condition < q.gate := by
  obtain ⟨k, rfl⟩ := le_dest late
  exact deficit_while_met_ends balances acting dependent drain.gated drain.strict
    (fun j lt met => deficit_of_memberDraw (drain.deficit j lt met)) k

/-- **On a balanced flow, a stretch of positive uptake after a drain starts costs at least
as many stock units as there are steps.** Only active formations give, and activity needs
support. If the bound failed, `withinJoint_of_stock_lt` would locate a covered step.
Its positive giving requires a met gate, hence a step before the deadline, where the
drawers' shortfall rules out coverage. The stretch may begin at the drain's start. -/
theorem DrawGate.DrainedBy.stock_bound {q : DrawGate C} (drain : q.DrainedBy L W drawers)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    {T n : Nat} (started : q.start ≤ T)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) q.condition) :
    W.level (T + n) q.condition + n ≤ W.level T q.condition := by
  apply Nat.le_of_not_lt
  intro beyond
  obtain ⟨k, lt, covered⟩ := withinJoint_of_stock_lt
    (fun k _ => balances.on [q.condition] (T + k)) beyond
  obtain ⟨g, present, gives⟩ := total_pos (L.present (T + k))
    (Nat.lt_of_lt_of_le (uptake k lt) covered)
  obtain ⟨requires, need⟩ := drain.gated (T + k) g present gives
  have met := Nat.le_trans need
    (acting.giversSupported dependent (T + k) q.condition g present gives q.condition requires)
  have before : T + k < q.deadline W := Nat.lt_of_not_ge fun late =>
    Nat.not_lt_of_ge met (drain.below balances acting dependent late)
  obtain ⟨j, time⟩ := le_dest (Nat.le_trans started (Nat.le_add_right T k))
  rw [time] at met before covered
  have deficit := deficit_of_memberDraw (drain.deficit j (Nat.lt_of_add_lt_add_left before) met)
  exact Nat.not_lt_of_ge covered
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right drain.strict) deficit)

/-- **From the latest listed deadline on, a formation requiring any listed drain
at its gate is inactive.** The flow balances, only active formations give, and
activity needs support. The formation can belong to any composition. -/
theorem inactive_of_listed_drain (balances : L.Balances W)
    (acting : L.Acting W) (dependent : W.Dependent) {gates : List (DrawGate C)}
    (late : compositionHorizon W gates ≤ t) {p : F}
    (exposed : ∃ q ∈ gates, q.DrainedBy L W drawers ∧ q.RequiredAt W t p) :
    ¬ W.active t p := by
  obtain ⟨q, listed, drain, requires, need⟩ := exposed
  exact Flow.ends_below_at (dependent t p) (drain.below balances acting dependent
    (Nat.le_trans (CoreHelpers.le_foldNatMax_of_mem (f := fun r => r.deadline W) listed) late))
    requires need

/-- **From the latest listed deadline on, a composition in a generation of descent
has zero offspring if each member requires, at its gate, a listed condition drained
by the named kind.**
The flow balances, only active formations give, and activity needs support. -/
theorem draining_composition_childless {L : Flow X X} {W : Web X X}
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    {G : Generations X} (descended : SelectionTerm.Flow.Descended L W G)
    {members : List X} {drawers : X → Bool} {gates : List (DrawGate X)}
    (late : compositionHorizon W gates ≤ t)
    (within : ∀ p ∈ members, p ∈ G.family t)
    (exposed : ∀ p ∈ members, ∃ q ∈ gates, q.DrainedBy L W drawers ∧ q.RequiredAt W t p) :
    total members (G.offspringNumber t) = 0 :=
  GroupEnding.Flow.group_childless acting descended within fun p mp =>
    inactive_of_listed_drain balances acting dependent late (exposed p mp)

/-- **At or after the largest composition horizon, any active formation rules out
a drain by any kind on any listed condition it requires at the gate.**
The flow balances, only active formations give, and activity needs support.
Each composition supplies its own finite list of gates. -/
theorem active_excludes_listed_drain (balances : L.Balances W)
    (acting : L.Acting W) (dependent : W.Dependent) {groups : List (List F)}
    {gates : List F → List (DrawGate C)}
    (late : CoreHelpers.foldNatMax groups (fun g => compositionHorizon W (gates g)) ≤ t)
    {g : List F} (listed : g ∈ groups) {p : F} (active : W.active t p)
    {q : DrawGate C} (inside : q ∈ gates g) (needs : q.RequiredAt W t p) :
    ¬ q.DrainedBy L W drawers :=
  fun drain => inactive_of_listed_drain balances acting dependent
    (Nat.le_trans (CoreHelpers.le_foldNatMax_of_mem
      (f := fun h => compositionHorizon W (gates h)) listed) late) ⟨q, inside, drain, needs⟩ active

/-- **If the whole generation requires a condition above its current level, every later
generation is empty.** This uses descent, giving only during activity, and supported activity. -/
theorem shared_low_ends_generations {L : Flow X X} {W : Web X X} {G : Generations X}
    (acting : L.Acting W) (dependent : W.Dependent) (descended : SelectionTerm.Flow.Descended L W G)
    {c : X} {m : Nat} (low : W.level t c < m)
    (shared : ∀ p ∈ G.family t, W.requires t p c ∧ m ≤ W.need t p c) :
    ∀ k, G.size (t + 1 + k) = 0 :=
  Reproduction.Generations.empty_from (GroupEnding.Flow.all_end acting descended fun p mp =>
    Flow.ends_below_at (dependent t p) low (shared p mp).1 (shared p mp).2)

/-- **Groups sharing a condition below their gate leave zero offspring, and both
among-group selection terms vanish for every amount.** If the groups cover the
generation of descent, every later generation is empty. Supported activity and giving
only during activity suffice at the failed gate. A drain certificate supplies `low`
from its deadline onward, and `DrawingCourse.first_crossing` supplies it at the first crossing. -/
theorem shared_drain_ends_groups {L : Flow X X} {W : Web X X}
    (acting : L.Acting W) (dependent : W.Dependent)
    {G : Generations X} (descended : SelectionTerm.Flow.Descended L W G)
    {c : X} {m : Nat} (low : W.level t c < m) {groups : List (List X)}
    (within : ∀ g ∈ groups, ∀ p ∈ g, p ∈ G.family t)
    (shared : ∀ g ∈ groups, ∀ p ∈ g, W.requires t p c ∧ m ≤ W.need t p c) :
    (∀ g ∈ groups, total g (G.offspringNumber t) = 0) ∧
      (∀ a : X → Nat, concordAmong groups (G.offspringNumber t) a = 0 ∧
        discordAmong groups (G.offspringNumber t) a = 0) ∧
      ((∀ p ∈ G.family t, ∃ g ∈ groups, p ∈ g) → ∀ k, G.size (t + 1 + k) = 0) := by
  have ends (g) (mg : g ∈ groups) := GroupEnding.Flow.group_childless acting descended (within g mg)
    fun p mp => Flow.ends_below_at (dependent t p) low (shared g mg p mp).1 (shared g mg p mp).2
  refine ⟨ends, fun a => ⟨concord_uniform ends (fun g => total g a),
    discord_uniform ends (fun g => total g a)⟩, fun covers =>
      shared_low_ends_generations acting dependent descended low ?_⟩
  intro p mp
  obtain ⟨g, listed, inside⟩ := covers p mp
  exact shared g listed p inside

/-- **On EV17's descended drawing course, sharing the condition at its first
crossing leaves every later generation empty.** The flow balances, only active
formations give, activity needs support, renewal is gated and the loss is positive.
Every member of the crossing generation requires the condition at the gate. -/
theorem shared_crossing_ends_generations {L : Flow X X} {W : Web X X} {G : Generations X}
    {kind : X → Bool} {c : X} {S m d R loss : Nat} (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) :
    let t := S + crossingStep W G kind c S m d R loss
    (∀ p ∈ G.family t, W.requires t p c ∧ m ≤ W.need t p c) →
      ∀ k, G.size (t + 1 + k) = 0 :=
  shared_low_ends_generations acting dependent course.descended
    ((course.first_crossing balances acting dependent gated strict).2.2.2 0)

/-! ## Fit to the mutual-fate system -/

/-- **A narrow pool is empty from its initial stock's step count on, and its
capability web admits no macro capability then.** Renewal is zero from nothing
and everywhere below demand. The capability web tracks the pool, and every
formation requires it at positive need. In the one-member realization of the pool recursion,
actual uptake is demand capped by the stock. -/
theorem narrow_pool_exhausts_by_drain {P : ScopeDynamics.SubstratePool} {K : Type}
    {W : Web F C} {cap : F → K} {c : C} (exceeds : ∀ z, P.g z < P.H)
    (level_eq : ∀ s, W.level s c = P.level s)
    (needs : ∀ s f, W.requires s f c ∧ 1 ≤ W.need s f c) :
    ∀ t, P.x₀ ≤ t → P.level t = 0 ∧ ∀ k, ¬ W.MacroAdmits cap (W.level t) t k := by
  let use := EndogenousTurning.actualTake (fun _ => P.H) P.level
  let L := StockFlowBridge.unitFlow use (fun s => P.g (P.level s - use s))
  let pool := UnifiedDrawdown.activeUnitWeb P.level (fun s => 1 ≤ P.level s) 1
  let q : DrawGate Unit := ⟨(), 1, 0, 1⟩
  have step (s : Nat) : P.level (s + 1) = RegimeMargin.step P.g P.H (P.level s) := rfl
  have balances : L.Balances pool := fun s u =>
    EndogenousTurning.clamped_balances_trap step s u (by cases u; exact .head _)
  have acting : L.Acting pool := fun s f _ present gives =>
    UnifiedDrawdown.unit_giversSupported_of_gated (levelFn := P.level) (takeFn := use)
      (activeFn := fun i => 1 ≤ P.level i) (UnifiedDrawdown.gated_one_of_fromNothing P.fromNothing)
      s f present gives () trivial
  have drain : q.DrainedBy L pool (fun _ => true) := by
    refine ⟨Nat.one_pos, fun _ _ _ _ => ⟨trivial, Nat.le_refl 1⟩, ?_⟩
    intro j _ met
    let z := P.level (0 + j)
    change 1 ≤ z at met
    change P.g (z - CoreHelpers.natMin P.H z) + 1 ≤ CoreHelpers.natMin P.H z
    cases Nat.lt_or_ge z P.H with
    | inl lt =>
      rw [CoreHelpers.natMin_eq_right (Nat.le_of_lt lt), sub_eq_zero_of_le (Nat.le_refl z),
        P.fromNothing]
      exact met
    | inr ge => rw [CoreHelpers.natMin_eq_left ge]; exact exceeds _
  have unitDeadline (x : Nat) : drawDeadline x 1 1 = x := by
    cases x with
    | zero => rfl
    | succ n =>
      unfold drawDeadline
      rw [if_neg (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le n)))]
      change n / 1 + 1 = n + 1
      obtain ⟨split, rem⟩ := CoreHelpers.div_mod_decomp Nat.one_pos n
      rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ rem), Nat.add_zero, Nat.mul_one] at split
      exact congrArg Nat.succ split.symm
  intro t late
  have passed : q.deadline pool ≤ t := by
    change 0 + drawDeadline P.x₀ 1 1 ≤ t
    rw [Nat.zero_add, unitDeadline]
    exact late
  have zero : P.level t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (drain.below
    balances acting (UnifiedDrawdown.activeUnitWeb_dependent (fun _ met => met)) passed))
  refine ⟨zero, fun k ⟨f, _, admitted⟩ => ?_⟩
  have positive := Nat.le_trans (needs t f).2 (admitted c (needs t f).1)
  rw [level_eq t, zero] at positive
  exact Nat.not_succ_le_zero 0 positive

/-- **Both capability webs of the mutual-fate witness fail dependence at step zero.**
`poolWeb` makes every formation active. The tool for step one already needs thirteen
at step zero in each web, when each stock is nine. -/
theorem witness_pool_webs_fail_dependence :
    ¬ ScopeDynamics.MutualFateWitness.system.narrow.W.Dependent ∧
    ¬ ScopeDynamics.MutualFateWitness.system.wide.W.Dependent :=
  have fails (level : Nat → Nat) (initial : level 0 = 9) :
      ¬ (ScopeDynamics.poolWeb 8 13 level).Dependent := fun dependent =>
    (by decide : ¬ 13 ≤ 9) (initial ▸ dependent 0 (.fTool 1) trivial () trivial)
  ⟨fails _ rfl, fails _ rfl⟩

/-- **A scalar pool starting in the wide coalition's band has a balanced one-member
realization whose giving covers uptake at every step and whose level stays between
its initial value and the ceiling.** Renewal meets the draw on the band and the
step preserves its upper bound. The single member accounts for the whole pool's
extraction and return. -/
theorem wide_pool_within_joint {g : Nat → Nat} {H y hi x : Nat}
    (meets : RegimeMargin.Meets g H y hi) (keeps : RegimeMargin.Keeps g H hi)
    (low : H + y ≤ x) (high : x ≤ hi) :
    let level := (Law.run (RegimeMargin.step g H) x).state
    let L := StockFlowBridge.unitFlow (fun _ => H) (fun t => g (level t - H))
    L.Balances (StockFlowBridge.unitWeb level) ∧
      ∀ t, L.WithinJoint t () ∧ x ≤ level t ∧ level t ≤ hi := by
  intro level L
  let W := StockFlowBridge.unitWeb level
  have atStep (t : Nat) (band : x ≤ level t ∧ level t ≤ hi) :
      L.BalancesOn W [()] t ∧ L.WithinJoint t () := by
    have floor := Nat.le_trans low band.1
    have enough := Nat.le_trans (Nat.le_add_right H y) floor
    refine ⟨StockFlowBridge.unitBalancesOn_of_le rfl enough, ?_⟩
    change H + 0 ≤ g (level t - H) + 0
    exact meets _ (Naturals.le_sub_of_add_le floor)
      (Nat.le_trans (Nat.le_of_eq (Naturals.sub_add_cancel enough)) band.2)
  have band (t : Nat) : x ≤ level t ∧ level t ≤ hi := by
    induction t with
    | zero => exact ⟨Nat.le_refl x, high⟩
    | succ t prior =>
      obtain ⟨balances, within⟩ := atStep t prior
      exact ⟨Nat.le_trans prior.1 (Flow.joint_keeps_at balances within), keeps _ prior.2⟩
  exact ⟨fun t u => (atStep t (band t)).1 u (by cases u; exact .head []),
    fun t => ⟨(atStep t (band t)).2, band t⟩⟩

/-- **From step `x₀` onward the narrow pool is empty and its web admits no macro
capability. The wide pool stays in its reserve band at every step.** Each one-member flow reads its pool's
recursion. The narrow substrate is a case of `deficit_while_met_ends`. On the wide
substrate `Flow.joint_keeps_at` preserves the lower bound and `Keeps` preserves the ceiling.
The lineage and transformation conclusions of the mutual-fate theorem lie outside this fit. -/
theorem mutual_fate_substrate_fit {Fn Cn Kn Fw Cw Kw X : Type}
    (sys : ScopeDynamics.MutualFateSystem Fn Cn Kn Fw Cw Kw X) :
    (let T_end := sys.narrow.sub.x₀
     (∀ t, T_end ≤ t → sys.narrow.sub.level t = 0) ∧
      (∀ t, T_end ≤ t → ∀ k, ¬ sys.narrow.W.MacroAdmits sys.narrow.cap (sys.narrow.W.level t) t k)) ∧
    (let P := sys.wide.sub
     let L := StockFlowBridge.unitFlow (fun _ => P.H) (fun t => P.g (P.level t - P.H))
     L.Balances (StockFlowBridge.unitWeb P.level) ∧
       ∀ t, L.WithinJoint t () ∧ sys.wide.S_safe ≤ P.level t ∧ P.level t ≤ sys.wide.hi) := by
  have ends := narrow_pool_exhausts_by_drain (cap := sys.narrow.cap)
    (fun z => Nat.lt_of_le_of_lt (sys.narrow.atMost z) sys.narrow.exceeds)
    sys.narrow.level_eq sys.narrow.posNeed
  obtain ⟨balances, covered⟩ := wide_pool_within_joint sys.wide.meets sys.wide.keeps
    (Nat.le_trans sys.wide.safeFloor sys.wide.initFloor) sys.wide.initCeil
  exact ⟨⟨fun t le => (ends t le).1, fun t le => (ends t le).2⟩,
    balances, fun t => ⟨(covered t).1, Nat.le_trans sys.wide.initFloor (covered t).2.1,
      (covered t).2.2⟩⟩

end Becoming.WhatLasts
