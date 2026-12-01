import Becoming.Interdependence
import Becoming.MutualDependence
import Becoming.Decidedness
import Becoming.Centers
import Becoming.FiniteCycles
import Becoming.SelectionHorizon
import Becoming.ScopeDynamics
import Becoming.EndogenousTurning
import Becoming.WholeFlows

/-!
# What lasts: fed from within, through a loop, plural where none gives back what it takes

`Becoming.SelectionHorizon` proved the negative half of a reading of evolution: what drains the
condition it depends on ends with it. This module proves the positive half. A composition that
nothing beyond it feeds, and that consumes longer than its stocks allow, is fed from within; with
finitely many members, what feeds it from within holds a loop of feeding; and where no member gives
back to the condition it takes from, every member is reached from a loop of two or more distinct
formations. Where no consumed condition falls by `w` across `w` steps of one stretch, as under a
capacity of `w - 1`, a loop is also found in time: feeding links at strictly increasing steps
return to a member within every `length · w` steps of the stretch. Grouped into wholes, the
composition closes loops of wholes in time at the wholes' scale, from its members' premises alone;
a loop of members is one of their wholes, and a whole can close one that none of its members is on.
On a condition a drain is certified on, no one's giving lets consumption outlast the stock. Ren, 29 November 2026: "harmony isn't in the western theory is a problem with the theory";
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
  `GivenFromWithin.other_feeder`). Each is a direct call, each formation its own kind, of a law
  for any map of formations into kinds: where no member of a member's kind gives to the condition
  that member consumes on its stretch, its feeder is of another kind
  (`members_fed_by_other_kinds`, `GivenFromWithin.other_kind_feeder`). This is a reading of
  `members_given_from_within`: the giver that law finds gives a positive amount, so it lies outside
  any kind barred from giving; the plurality is in the premise.
* **What is fed from within holds a loop.** The finite cycle law is `Becoming.FiniteCycles`'s
  (`FiniteCycles.hasPredecessors_iff_reached_from_cycle`). Read on feeding (`Feeds L W g f`: `g` gives, at some
  step, to a condition `f` requires there): every member of a list fed from within is fed, directly
  or at some remove, from a loop of feeding within the list (`fed_from_internal_loop`), and two
  members on one loop lie in each other's feeding closures (`mutually_fed_on_loop`). The edges of a
  loop may be witnessed at different steps: a loop here is a cycle of the relation, not a cycle in
  time.
* **What lasts holds a loop, and where none gives back what it takes, the loop is plural.** A list
  closed under feeding whose members each consume a required condition over a stretch longer than its
  starting level: every member is fed from a loop of feeding within it
  (`lasting_composition_fed_from_a_loop`); where no member gives to the condition it consumes, every
  member is reached from a loop whose consecutive members are distinct
  (`lasting_composition_plural_loop`), and every such loop has two or more members
  (`distinct_feeding_loop_has_two_members`). The kind form: where no member of a kind gives to the
  condition a member of that kind consumes on its stretch, every member is reached from a loop
  whose consecutive members are of different kinds (`lasting_composition_kinds_loop`), and every
  such loop has members of two kinds, one of another kind than the member it starts from
  (`kinds_feeding_loop_has_two_kinds`). `distinct_feeding_loop_has_two_members` is a direct call of
  the latter, each formation its own kind; `lasting_composition_plural_loop` reaches the kind law
  through `members_fed_by_others`. With the kind the consumed condition, a nonempty such list
  consumes two different conditions (`lasting_composition_two_needs`). A list closed under feeding
  that gives nothing to a condition one member requires, where that condition balances, loses at
  least one unit of it for each step of positive uptake (`list_stock_bound`); for a list of one
  that gives nothing back on the steps it consumes (`singleton_stock_bound`, attained by
  `singleton_attains_bound`). In one steady example two formations, each giving to the other's
  condition and neither to its own, stay active at every step (`pair_lasts_without_self_return`)
  and form a two-member loop (`steady_pair_two_member_loop`). In a three-member example two
  formations consume one condition and a third another, each is fed across kinds, and the two of
  one kind are distinct members (`Trio.fed_across_kinds`): the kind law at a kind coarser than the
  formation. A "kind" here is a map of formations, read in the two-condition law as the condition
  a member consumes, nothing more: the same map as the grouping `q` of the wholes below. Under the
  window premise `wholes_plural_loops_in_time` is its counterpart in time at the wholes' scale, a loop
  of wholes and not a loop of members of differing kinds; the two are compared by their statements,
  and no theorem joins them. Being reached from a loop does not join a composition into one: two
  pairs, each feeding within itself, meet the capacity form's premises at capacity one on every
  stretch of eight steps or more, from every start, yet no member of one lies within the feeding
  closure of a member of the other and no formation feeds a member of each (`two_pairs_last_apart`).
  Members of a nonempty list closed under feeding, all requiring one condition through a balanced
  stretch of positive uptake across which it falls by less than the stretch's length, have a common
  feeder, which lies in each member's feeding closure
  (`shared_need_common_feeder`, through `feeds_of_gives`): it gives to the condition at a step of the
  stretch, so the shared need is renewed by a member that requires it, and members all requiring one
  condition, none giving to a condition it requires, cannot meet those premises (`list_stock_bound`,
  argued from the two statements). A common feeder is not mutual feeding (for that,
  `Flow.feeding_whole_of_common`), and need not be fed back, even at a remove
  (`one_need_not_one_forward`, which meets these premises). Two givers to a condition both
  require feed each other (`givers_feed_each_other`, two calls of `feeds_of_gives`). Where members are
  linked two at a time by a condition given from within over a stretch on which both require it, each
  link has a member feeding both its ends (`SharesGiven.common_feeder`), so the two ends of every chain
  of such links are joined by a chain of members, each feeding or fed by the next, passing through the
  givers (`shared_given_join`). In a list closed under feeding a shared need is such a link
  (`SharesNeed.given`), so chains of shared needs join the list's members read either way
  (`shared_needs_join`). Read forward, where every member lies within every other member's feeding
  closure (where the list holds every formation, `Flow.MutuallyFed`), joining is bracketed.
  Sufficient: both linked members give to their shared condition, so chains of links lie within the
  feeding closure both ways (`sharers_giving_join_forward`, a call of `shares_from_join_forward`). Necessary, in a list closed under feeding
  with two distinct members, where equality of formations is decidable: every member feeds another
  member and is fed by another (`one_forward_feeds_and_fed`, from `reached_feeds_another` and
  `reaching_fed_by_another`, the last and the first link of the chains that reach it, through
  `last_from_other`, `first_to_other`); two distinct linked members both giving meet it on sight. The
  necessary condition is not sufficient: two pairs, each renewing its own condition, sharing a third
  that one member renews for all, meet the premises of `shared_need_common_feeder` and are joined read
  either way, and every member feeds another and is fed by another, yet the common feeder's closure
  holds only its own pair (`one_need_not_one_forward`). No condition on the totals and the shared
  needs decides it. Shared needs are read off the web and the totals taken and given
  (`SharesNeed.of_totals`). On that witness's web, the flow in which all four renew the shared
  condition, one unit each, has the same formations taking part, the same takes and the same totals,
  so the same shared needs, and is one piece read forward (`same_needs_apart_forward`,
  `no_shared_need_condition_decides_forward`): joining read forward turns on who gives, which the totals and
  the needs do not show; every two members share a need in both flows. Chains of links in which both
  require a condition at a step and the second, taking part, then gives to it (`SharesFrom`, lighter
  than `SharesNeed`) join read forward (`shares_from_join_forward`); in a list closed under feeding whose
  members give only to conditions they then require (`GivesOnlyNeeded`), from a member, they are exactly
  joining read forward (`forward_iff_shares_from`), near-definitionally, such a link being a feeding
  whose giver also requires; where members give to what they do not require, gifts join read forward
  with no shared requirement, in a balanced composition that consumes (`forward_by_gifts`). Where every
  formation taking part is a member, giving only to what one requires passes to the wholes
  (`GivesOnlyNeeded.wholes`), so the exact form applies at the wholes' scale (argued). Over wholes listed without
  repeats holding every formation taking part, a shared need of two members whose wholes are listed
  passes to the wholes as an image (`SharesNeed.wholes`); where the wholes also hold every listed
  member, chains of shared needs join wholes, kinds among them, read either way in their own flow
  (`wholes_shared_needs_join`, through the grammar's `«保之所闭»`), the members' own closure under
  feeding not needed; two kinds every two of whose members share a need need not be one piece read
  forward (`kinds_joined_not_forward`). In a list closed
  under feeding, every present giver to a condition a member requires is a member feeding it
  (`giver_within`); so at a step where a balanced condition a member requires loses less than is taken
  from it, as wherever it rises, something is given to it, all by members (`given_from_within_at`). A
  formation whose needs at a horizon the
  starting levels already meet is supported at that horizon, where on every earlier step each
  condition it then requires balances and its giving covers its uptake (`members_supported_of_cover`,
  a finite-stretch generalization of `Flow.supported_of_within` and `Flow.level_kept`).
* **What lasts closes loops of feeding in time.** A member feeds another before a step
  (`FeedsBefore`) when it gives, at an earlier step, to a condition the other requires there; a loop
  in time (`LoopInTime`) is a chain of such links at strictly increasing steps from a member back to
  it, and with time collapsed it is a loop of feeding (`feedsBefore_reach`). Take a list closed under
  feeding whose members each consume, at every step of one stretch of `N` steps, a required condition
  that balances there and falls by less than `w` across any `w` steps of it. Each member's consumed
  condition is given to by a member, possibly itself, at one of every `w` consecutive steps of the
  stretch (`fed_within_window`); every member at every step `t` from `length · w` steps into the
  stretch through its end is the end of, or is reached by feeding before from the end of, a loop in
  time that starts at most `length · w` steps before `t` and ends by `t`
  (`lasting_composition_loops_in_time`, the case of `FiniteCycles.returns_in_time`). So, where the
  list has a member, every window of `length · w` steps of the stretch holds a loop in time (that
  theorem at the window's last step), the first window among them (`loop_in_time_within`). Where no
  member gives to the condition it consumes, every member at every such step is, or is reached from
  the end of, a loop in time each of whose links joins two distinct formations
  (`lasting_composition_plural_loops_in_time`). A capacity `cap` on each consumed condition gives
  `w = cap + 1` (`keeps_of_capped`, `loop_in_time_within_capacity`); the steady pair closes a loop in
  time within every four steps (`steady_pair_loops_in_time`). Two formations that exchange once, each
  starting with `stock` units of its own condition and giving `gift` to the other's across step
  `stock`, meet the premises other than the stretch's length (closed, balanced, each present,
  requiring and taking, both conditions at most `cap` where `stock ≤ cap` and `gift ≤ cap + 1`) for
  `stock + gift` steps with no loop in time, though where `gift` is positive they feed each other
  with time collapsed (`exchange_once_without_loop_in_time`). Support is not among the premises: at
  step `stock` both conditions stand at zero. At `stock = cap` and `gift = cap + 1` that is
  `2 · cap + 1` steps, so at two members the capacity form's stretch cannot be one step shorter; from
  empty conditions it is `gift` steps for any `gift`, from which it follows that without a capacity
  no bound in the members and their starting stocks holds. The bound is exact at every positive
  number of members, the capacity form's stretch cannot be one step shorter: `n` formations round a circle, each giving `cap + 1` to the next one's condition
  at every `(cap + 1)`-th step, all at the same steps, `n - 1` times in all, meet every premise of the
  capacity form but its length on `n · (cap + 1) - 1` steps with no loop in time
  (`rotation_without_loop_in_time`, the case of the wholes' rotation below where each whole is one
  member). However many refills the rotation makes, no loop closes before the bound
  (`loops_not_sooner`, `whole_loops_not_sooner`); with as many refills as places a loop closes exactly
  at it (`loop_at_the_bound`, `whole_loop_at_the_bound`), so a longer stretch need not bring the first
  loop sooner. Lasting does not bound the levels; it is renewal or the running down of a store: for any
  level `M`, every member at every step `t` from `T + length · (M + 1)` through `T + N` is reached from
  a loop in time begun within the `length · (M + 1)` steps before `t`, or some member's consumed
  condition is given nothing across `M + 1` consecutive steps of them and falls by at least `M + 1`,
  having stood above `M` (`renew_or_store`, the case of `unfed_or_renewed` on that window; a starting
  stock counts). Under a non-decreasing capacity `cap` bounding every consumed level,
  every member at every step `t` with `T + length · (cap t + 1) ≤ t ≤ T + N` is reached from a loop in
  time begun within the `length · (cap t + 1)` steps before `t`
  (`loops_in_time_under_rising_capacity`). A loop need keep no capacity:
  two formations each giving two units to the other's condition while taking one of their own close a
  loop in time from every step while both conditions rise past every bound (`loop_without_capacity`).
  No net gain keeps one: a condition balanced and given no more than is taken from it never rises
  above its start (`levels_kept_of_no_gain`, the case of `Flow.held_below_within`), so a closed list
  with a member whose consumed conditions balance, gain nothing net and each start at most at `S`
  closes a loop in time within the first `length · (S + 1)` steps of a stretch that long
  (`loop_in_time_within_of_no_gain`).
* **Wholes close loops in time at their own scale.** Group the members into wholes by `q`, listing
  the wholes so that each member's whole is listed and each listed whole holds a member. Read feeding
  before through the grouping by the grammar's image (`WholesFeedBefore`, `«像»`): a whole feeds
  another before a step where some member of the first feeds some member of the second; a link may
  join two members of one whole, and the links of a loop of wholes (`WholeLoopInTime`) meet in a
  whole, not necessarily in one member. From the members' premises alone, every listed whole at
  every step `t` from `wholes.length · w` steps into the stretch through its end is the end of, or is
  reached from the end of, a loop of wholes in time starting at most `wholes.length · w` steps before
  `t` and ending by `t` (`wholes_loops_in_time`, the case of `FiniteCycles.returns_in_time` through
  `FiniteCycles.PredecessorsWithin.regroup`); where a whole is listed and the stretch has at least
  that many steps, a loop of wholes closes within the first `wholes.length · w` steps
  (`whole_loop_in_time_within`); listed without repeats, the wholes are no more than the members, so
  the bound is at most the members' (`FiniteCycles.groups_length_le`). Where no member gives, on the
  stretch, to the consumed condition of a member of its own whole, every link of these loops joins
  two distinct wholes (`wholes_plural_loops_in_time`). Every loop in time of members is one of their
  wholes (`LoopInTime.whole`), and loops of wholes go up any tower of groupings
  (`WholeLoopInTime.up`). Where no two members share a whole, a loop of wholes is a loop of members
  (`WholeLoopInTime.lift`); where members are merged it need not be: read as one whole, the
  exchange-once pair with a positive gift closes a loop of one link at step `stock` while no loop in
  time of members exists (`FeedsBefore.whole_loop`, `exchange_once_whole_loop`); and two wholes of
  two members each close a loop between them, each link joining distinct wholes, while no loop in
  time of members exists, the handoff inside a whole untraced (`two_wholes_loop_without_member_loop`,
  a witness of the relations only). For every grouping, whatever the wholes' sizes, the wholes' stretch
  cannot be one step shorter: grouped by any `q` onto `k ≥ 1` wholes each with a member, its head, `n`
  formations whose heads each refill every formation of the next whole round the circle (only heads
  give), `k - 1` times, meet every premise of `whole_loop_in_time_within` under a capacity
  (`keeps_of_capped`) but its length, one step short, on `k · (cap + 1) - 1` steps, with no loop of
  wholes at any steps; wholes feed one another only
  by steps round their circle (`rotation_wholes_without_loop_in_time`, `Rotation.whole_link`; one place
  per refill on the core's Euclidean clock, `Rotation.chain`, `Rotation.no_return`); with `k` refills
  the first loop of wholes closes exactly at step `k · (cap + 1)` (`whole_loop_at_the_bound`). Summed into a flow
  of their own (`Becoming.WholeFlows`) over
  wholes listed without repeats that hold every formation taking part, where a member of each whole
  meets the members' premises, the wholes' flow meets them too (`wholes_flow_premises`) and closes
  loops in time within every `wholes.length · w` steps, between distinct wholes where no formation of
  a whole gives to its representative's condition (`wholes_flow_loops_in_time`,
  `wholes_flow_plural_loops_in_time`); under that listing each loop of wholes read off the members is
  a loop of that flow (`WholeLoopInTime.flow`), and where every formation taking part or requiring a
  condition is a member, each loop of that flow is one read off the members
  (`WholeLoopInTime.of_flow`); loops of the netted flow are loops of the summed flow
  (`wholesNet_loop_in_time`). Which further laws of the members pass to that flow,
  and under which readings of a whole's need, `Becoming.WholeFlows` states. A member's balance and
  consumption at a step are its whole's (`wholes_at_member`), so the members' lasting premises pass
  to that flow at representatives (`wholes_lasting_premises`): over wholes listed without repeats, each
  holding a representative that consumes a balanced condition beyond its starting stock on its stretch,
  every formation taking part there in a listed whole, where no formation taking part whose whole is of
  a listed whole's kind gives to its representative's condition on the stretch, every listed whole is
  fed by a whole of another kind and reached from a loop of wholes changing kind at every link
  (`wholes_fed_by_other_kinds`, `wholes_kinds_loop`).
* **Fed within every window, or unfed.** In a list closed under feeding whose members each require a
  condition at every step of a stretch, where something gives to each member's condition within
  every `w` steps, every member at every step from `w` steps in is fed before by a member giving
  within the `w` steps before it (`predecessorsWithin_of_fed`), and so from `length · w` steps in is
  reached from loops of feeding in time (`FiniteCycles.returns_in_time`): no balance, uptake or
  capacity enters, the amount premises above being one way to meet it. So at every window size some
  member's condition goes unfed across some `w` steps, or every member is reached from loops in time
  (`unfed_or_renewed`), decided over the finitely many members, windows and givers. Where the condition
  balances, a member that goes unfed while it consumes runs it down by at least `w` across that window
  (`unfed_runs_down`). Each side holds without the other at window size one: the steady pair is fed at
  every step and renews (`fed_and_renewing`); of two formations exchanging two units once at step zero
  from empty conditions, one's condition goes unfed at step one, and no loop in time exists
  (`unfed_without_renewing`). Where members consume, an unfed condition is drawn down, taken from
  more than it is given to at each step, so at every window size some member's condition is drawn
  down across a window or loops in time close (`drawn_down_or_renewed`), the weaker form of
  `unfed_or_renewed`. A certified drain is drawn down on its gated steps before its deadline
  (`DrawGate.DrainedBy.drawn_down`); where the drained condition is a member's consumed condition and
  a window of such steps lies in the stretch, that window witnesses the first side, by the two
  statements, no theorem joining them. Where every present giver to a condition, at every step,
  requires it at a gate, a window on whose met steps a kind's draw exceeds all giving by `loss > 0`,
  long enough that such losses would take the level below the gate, is a certified drain by that kind
  at that loss (`DrawGate.drainedBy_of_drawn_down`, through `SelectionHorizon.drawDeadline_le_iff`); at
  the kind of every formation and loss one its premise is that the window is drawn down
  (`SelectionHorizon.memberDraw_all`), a converse of `DrawGate.DrainedBy.drawn_down`. A giving by a
  present formation that does not require the condition at the gate at that step blocks every
  certificate (`DrawGate.not_drainedBy_of_ungated`). The gating is what makes a drawn-down window a
  one-way loss: where a renewer that does not require a condition gives to it, on a flow that
  balances with only active givers and supported activity, a window meeting every other premise of the
  certificate is followed by the condition's return to the gate (`renewed_without_gating`). A certified
  drain passes to wholes: over wholes listed without repeats holding every formation taking part,
  certified among the members by a kind made of whole wholes, it is certified in the wholes' own flow by
  that kind of wholes, at the same gate, start and loss, under a reading of a whole's need covering each
  present giver's (`DrawGate.DrainedBy.wholes`, through `memberDraw_wholes`); only the certificate
  passes, its conclusions on levels being the members' already.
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
within, through a loop; a composition on a drained condition has not lasted beyond its stock; and at
every window size, some member goes unfed across a window of that size, and runs its condition down
where it consumes and the condition balances, or every member is reached from loops of feeding in time
(`unfed_or_renewed`). That dichotomy is of unfed
windows and loops, not of certified drains (`DrawGate.DrainedBy`) and renewal. Reading the plural loop as 和实生物，同则不继
is a reading on the map, not a theorem. Modelling choices: natural-number amounts, discrete steps,
finite lists of formations, balance only on the stretches stated; the giver is found by a search over
natural numbers, with no activity, support or equality decided. No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming.WhatLasts

open FiniteCycles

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

/-- **In a list closed under feeding, every present giver to a condition a member requires is a
member, and feeds it**: closure under feeding, read at one step. -/
theorem giver_within (closed : L.FedClosed W (fun f => f ∈ members)) (member : g ∈ members) {t : Nat}
    {f : F} (requires : W.requires t g c) (present : f ∈ L.present t) (gives : 0 < L.give t f c) :
    f ∈ members ∧ Feeds L W f g :=
  have fed : L.FedFrom W g f := ⟨t, rfl, c, requires, present, gives⟩
  ⟨closed g f member fed, fed⟩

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
  exact ⟨k, below, f, (giver_within closed member (requires k below) present gives).1, present, gives⟩

/-- **A giver feeds every formation requiring its condition throughout a stretch**: `g`, present
and giving to `c` at some step of the stretch, feeds any formation requiring `c` at every step of it. -/
theorem feeds_of_gives {f : F} (gives : ∃ k, k < n ∧ g ∈ L.present (T + k) ∧ 0 < L.give (T + k) g c)
    (requires : ∀ k, k < n → W.requires (T + k) f c) : Feeds L W g f :=
  match gives with
  | ⟨k, below, present, giving⟩ => ⟨T + k, rfl, c, requires k below, present, giving⟩

/-- **An internal giver feeds, at once, every formation requiring its condition throughout the
stretch**: one member, giving at one step of the stretch, feeds them all. -/
theorem GivenFromWithin.common_feeder (given : GivenFromWithin L members c T n) :
    ∃ g, g ∈ members ∧ ∀ f, (∀ k, k < n → W.requires (T + k) f c) → Feeds L W g f :=
  match given with
  | ⟨k, below, g, member, present, gives⟩ =>
    ⟨g, member, fun _ requires => feeds_of_gives ⟨k, below, present, gives⟩ requires⟩

/-- **An internal giver feeds any formation requiring its condition throughout the stretch.** -/
theorem GivenFromWithin.fedFrom {f : F} (given : GivenFromWithin L members c T n)
    (requires : ∀ k, k < n → W.requires (T + k) f c) :
    ∃ g, g ∈ members ∧ Feeds L W g f :=
  match given.common_feeder with
  | ⟨g, member, feeds⟩ => ⟨g, member, feeds f requires⟩

/-- **If a formation requires a condition throughout the stretch and no member of its kind
gives to that condition there, a witnessed internal giver to it feeds the formation and is of
another kind.** A kind is any map of formations; the premise names only the members whose kind
is the formation's own. -/
theorem GivenFromWithin.other_kind_feeder {K : Type} (kind : F → K) {f : F}
    (given : GivenFromWithin L members c T n)
    (requires : ∀ k, k < n → W.requires (T + k) f c)
    (noReturn : ∀ g ∈ members, kind g = kind f → ∀ k, k < n → L.give (T + k) g c = 0) :
    ∃ g, g ∈ members ∧ kind g ≠ kind f ∧ Feeds L W g f :=
  match given with
  | ⟨k, below, g, member, present, gives⟩ =>
    ⟨g, member, fun same => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le gives
        (Nat.le_of_eq (noReturn g member same k below))),
      T + k, rfl, c, requires k below, present, gives⟩

/-- **If a formation requires a condition and gives nothing to it throughout the stretch,
a witnessed internal giver to that condition feeds the formation and is distinct from it.**
Each formation its own kind in `GivenFromWithin.other_kind_feeder`. -/
theorem GivenFromWithin.other_feeder {f : F} (given : GivenFromWithin L members c T n)
    (requires : ∀ k, k < n → W.requires (T + k) f c)
    (noReturn : ∀ k, k < n → L.give (T + k) f c = 0) :
    ∃ g, g ∈ members ∧ g ≠ f ∧ Feeds L W g f :=
  given.other_kind_feeder id requires fun g _ same k below => by
    have same' : g = f := same
    subst same'
    exact noReturn k below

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

/-- **A closed list that gives nothing to a condition one member requires throughout a
balanced stretch of positive uptake loses at least one unit of it for each step.** The ending
level plus the stretch length is at most the starting level. Otherwise
`givenFromWithin_of_stock_lt` finds a member giving to the condition within the stretch. -/
theorem list_stock_bound (closed : L.FedClosed W (fun f => f ∈ members))
    (member : g ∈ members) (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (requires : ∀ k, k < n → W.requires (T + k) g c)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) c)
    (noGiving : ∀ f ∈ members, ∀ k, k < n → L.give (T + k) f c = 0) :
    W.level (T + n) c + n ≤ W.level T c :=
  Nat.le_of_not_lt fun beyond =>
    match givenFromWithin_of_stock_lt closed member balances requires uptake beyond with
    | ⟨k, below, f, listed, _, gives⟩ =>
      Nat.not_lt_zero _ (Nat.lt_of_lt_of_le gives (Nat.le_of_eq (noGiving f listed k below)))

/-- **A closed singleton's ending stock plus its consuming steps is at most its starting
stock when it gives nothing back on those steps.** The condition balances, and on every step
of the stretch the singleton requires it, is present and takes from it. The list of one in
`list_stock_bound`. -/
theorem singleton_stock_bound (closed : L.FedClosed W (fun f => f ∈ [g]))
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (consumes : ∀ k, k < n → W.requires (T + k) g c ∧
      g ∈ L.present (T + k) ∧ 0 < L.take (T + k) g c)
    (noReturn : ∀ k, k < n → 0 < L.take (T + k) g c → L.give (T + k) g c = 0) :
    W.level (T + n) c + n ≤ W.level T c :=
  list_stock_bound closed (.head []) balances (fun k below => (consumes k below).1)
    (fun k below => total_pos_of_mem (q := fun h => L.take (T + k) h c)
      (consumes k below).2.1 (consumes k below).2.2)
    (fun f listed k below => by
      have same : f = g := ListTests.mem_singleton_iff.mp listed
      subst same
      exact noReturn k below (consumes k below).2.2)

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

/-- **Every loop of feeding edges between formations of different kinds has members of two
kinds, one of another kind than the member it starts from.** The last edge feeds `c` directly from `g`, of another
kind, and the rest of the loop feeds `g` from `c`. A kind is any map of formations. -/
theorem kinds_feeding_loop_has_two_kinds {K : Type} {kind : F → K} {c : F}
    (loop : PathIn members (fun g f => kind g ≠ kind f ∧ Feeds L W g f) c c) :
    ∃ g, g ∈ members ∧ kind g ≠ kind c ∧ Feeds L W g c ∧
      PathIn members (fun g f => kind g ≠ kind f ∧ Feeds L W g f) c g := by
  obtain ⟨g, member, _, edge, path⟩ :=
    cycle_has_distinct_predecessor (fun self => self.1 rfl) loop
  exact ⟨g, member, edge.1, edge.2, path⟩

/-- **Every loop of feeding edges between distinct formations has at least two members.**
The last edge feeds `c` directly from `g`, and the rest of the loop feeds `g` from `c`.
Each formation its own kind in `kinds_feeding_loop_has_two_kinds`. -/
theorem distinct_feeding_loop_has_two_members {c : F}
    (loop : PathIn members (fun g f => g ≠ f ∧ Feeds L W g f) c c) :
    ∃ g, g ∈ members ∧ g ≠ c ∧ Feeds L W g c ∧
      PathIn members (fun g f => g ≠ f ∧ Feeds L W g f) c g :=
  kinds_feeding_loop_has_two_kinds (kind := id) loop

end Feeding

/-- **A member's balance and consumption at a step are its whole's.** Over wholes listed without repeats
holding every formation taking part at step `t`, under any reading of a whole's need: where a condition
balances across the step among the formations, it does among the wholes (`Flow.wholes_balancesOn_iff`);
where a member of a listed whole requires, takes part in and takes from it, the whole does
(`grouped_pos_of_mem`). -/
theorem wholes_at_member {D : Type} [DecidableEq D] {L : Flow F C} {W : Web F C} {q : F → D}
    {ws : List D} {nd : Nat → D → C → Nat} (distinct : Distinct ws) {t : Nat}
    (into : ∀ f, f ∈ L.present t → q f ∈ ws) {g : F} {d : D} {c : C} (named : q g = d)
    (listed : d ∈ ws) (balances : L.BalancesOn W [c] t)
    (consumes : W.requires t g c ∧ g ∈ L.present t ∧ 0 < L.take t g c) :
    (L.wholes q ws).BalancesOn (W.wholesWith q nd) [c] t ∧
      ((W.wholesWith q nd).requires t d c ∧ d ∈ (L.wholes q ws).present t ∧
        0 < (L.wholes q ws).take t d c) :=
  ⟨(Flow.wholes_balancesOn_iff distinct into).mpr balances, ⟨g, named, consumes.1⟩, listed,
    grouped_pos_of_mem (g := fun f => L.take t f c) consumes.2.1 named consumes.2.2⟩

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

/-- **Each member consuming beyond its starting stock is fed by a member of another kind if no
member of its kind gives to its consumed condition on its stretch.** A kind is any map of
formations; with the kind the consumed condition (`need`), the premise says that no member gives
to the condition it consumes on the stretch of a member consuming the same one. Only the consumed
conditions are tested. This is a reading of `members_given_from_within`: the giver that law finds
gives a positive amount, so it lies outside any kind barred from giving; the plurality is in the
premise. -/
theorem members_fed_by_other_kinds {K : Type} (kind : F → K)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, kind g = kind f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0) :
    ∀ f ∈ members, ∃ g, g ∈ members ∧ kind g ≠ kind f ∧ Feeds L W g f :=
  fun f member =>
    have given := (members_given_from_within need length closed balances consumes beyond f member).1
    given.other_kind_feeder kind (fun k below => (consumes f member k below).1) (noReturn f member)

/-- **Each member consuming beyond its starting stock is fed by a different member if it
gives nothing to its consumed condition on the stretch.** Only that condition is tested.
Each formation its own kind in `members_fed_by_other_kinds`. -/
theorem members_fed_by_others
    (noReturn : ∀ f ∈ members, ∀ k, k < length f → L.give (T + k) f (need f) = 0) :
    ∀ f ∈ members, ∃ g, g ∈ members ∧ g ≠ f ∧ Feeds L W g f :=
  members_fed_by_other_kinds need length closed balances consumes beyond id
    fun f member g _ same k below => by
      have same' : g = f := same
      subst same'
      exact noReturn g member k below

omit closed in
/-- **The members' lasting premises pass to the wholes' own flow at representatives.** Over wholes listed
without repeats, each listed whole `d` holding a member `rep d` and every formation taking part on its
stretch lying in a listed whole: on the wholes' flow, under any reading of a whole's need, each listed
whole's representative's condition balances on its stretch, the whole requires it, takes part and takes
from it there (`wholes_at_member`), and its starting level is below the stretch's length.
The members' closure is not used: the listed wholes are closed under feeding in their flow
(`Flow.wholes_fedClosed`). -/
theorem wholes_lasting_premises {D : Type} [DecidableEq D] (q : F → D) {ws : List D}
    (distinct : Distinct ws) (rep : D → F) (reps : ∀ d, d ∈ ws → rep d ∈ members ∧ q (rep d) = d)
    (into : ∀ d, d ∈ ws → ∀ k, k < length (rep d) → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (nd : Nat → D → C → Nat) :
    (∀ d ∈ ws, ∀ k, k < length (rep d) →
      (L.wholes q ws).BalancesOn (W.wholesWith q nd) [need (rep d)] (T + k)) ∧
    (∀ d ∈ ws, ∀ k, k < length (rep d) → (W.wholesWith q nd).requires (T + k) d (need (rep d)) ∧
      d ∈ (L.wholes q ws).present (T + k) ∧ 0 < (L.wholes q ws).take (T + k) d (need (rep d))) ∧
    (∀ d ∈ ws, (W.wholesWith q nd).level T (need (rep d)) < length (rep d)) :=
  ⟨fun d listed k below => (wholes_at_member distinct (into d listed k below) (reps d listed).2 listed
      (balances (rep d) (reps d listed).1 k below) (consumes (rep d) (reps d listed).1 k below)).1,
    fun d listed k below => (wholes_at_member distinct (into d listed k below) (reps d listed).2 listed
      (balances (rep d) (reps d listed).1 k below) (consumes (rep d) (reps d listed).1 k below)).2,
    fun d listed => beyond (rep d) (reps d listed).1⟩

omit closed in
/-- **Kinds at the wholes' scale.** Sum the flow into wholes listed without repeats that hold every
formation taking part, each listed whole `d` holding a member `rep d` that, on its stretch, requires,
takes part in and takes from a condition that balances there and whose starting level is below the
stretch's length. Where no formation taking part whose whole is of `d`'s kind gives, on `rep d`'s
stretch, to `rep d`'s condition, every listed whole is fed in the wholes' own flow by a whole of
another kind: `members_fed_by_other_kinds` on that flow (`wholes_lasting_premises`), whose premise is
this one read through the grouping, since a whole gives nothing exactly where none of its members
taking part does (`Flow.wholes_give_eq_zero_iff`). -/
theorem wholes_fed_by_other_kinds {D K : Type} [DecidableEq D] (q : F → D) {ws : List D}
    (distinct : Distinct ws) (rep : D → F) (reps : ∀ d, d ∈ ws → rep d ∈ members ∧ q (rep d) = d)
    (into : ∀ d, d ∈ ws → ∀ k, k < length (rep d) → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (nd : Nat → D → C → Nat) (kind : D → K)
    (noReturn : ∀ d ∈ ws, ∀ k, k < length (rep d) → ∀ g, g ∈ L.present (T + k) →
      kind (q g) = kind d → L.give (T + k) g (need (rep d)) = 0) :
    ∀ d ∈ ws, ∃ e, e ∈ ws ∧ kind e ≠ kind d ∧ Feeds (L.wholes q ws) (W.wholesWith q nd) e d :=
  match wholes_lasting_premises need length balances consumes beyond q distinct rep reps into nd with
  | ⟨balanced, consuming, below⟩ =>
    members_fed_by_other_kinds (L := L.wholes q ws) (W := W.wholesWith q nd) (members := ws)
      (fun d => need (rep d)) (fun d => length (rep d)) Flow.wholes_fedClosed balanced consuming below
      kind (fun d listed _ _ same k below => Flow.wholes_give_eq_zero_iff.mpr fun g present named =>
        noReturn d listed k below g present (named ▸ same))

/-- **In a feeding-closed list whose members consume required, balanced conditions beyond
their starting stocks, every member is fed at some remove from a loop inside the list.** -/
theorem lasting_composition_fed_from_a_loop :
    ∀ f ∈ members, ∃ c, PathIn members (Feeds L W) c c ∧ L.WithinFeeding W f c :=
  fed_from_internal_loop fun f member =>
    (members_given_from_within need length closed balances consumes beyond f member).2

/-- **If no member of a kind gives to the condition a member of that kind consumes, on that
member's stretch, every member is reached from an internal feeding loop along edges between
formations of different kinds.** Every such loop has members of two kinds, one of another kind
than the member it starts from, by `kinds_feeding_loop_has_two_kinds`. A member may still give to another condition
it requires. -/
theorem lasting_composition_kinds_loop {K : Type} (kind : F → K)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, kind g = kind f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0) :
    let edge := fun g f => kind g ≠ kind f ∧ Feeds L W g f
    ∀ f ∈ members, ∃ c, PathIn members edge c c ∧ PathIn members edge c f :=
  hasPredecessors_iff_reached_from_cycle.mp
    (members_fed_by_other_kinds need length closed balances consumes beyond kind noReturn)

omit closed in
/-- **At the wholes' scale, every whole is reached from a loop of wholes changing kind at every link**,
under the premises of `wholes_fed_by_other_kinds`: its conclusion read through
`hasPredecessors_iff_reached_from_cycle`, as `lasting_composition_kinds_loop` reads
`members_fed_by_other_kinds`. -/
theorem wholes_kinds_loop {D K : Type} [DecidableEq D] (q : F → D) {ws : List D}
    (distinct : Distinct ws) (rep : D → F) (reps : ∀ d, d ∈ ws → rep d ∈ members ∧ q (rep d) = d)
    (into : ∀ d, d ∈ ws → ∀ k, k < length (rep d) → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (nd : Nat → D → C → Nat) (kind : D → K)
    (noReturn : ∀ d ∈ ws, ∀ k, k < length (rep d) → ∀ g, g ∈ L.present (T + k) →
      kind (q g) = kind d → L.give (T + k) g (need (rep d)) = 0) :
    let edge := fun e d => kind e ≠ kind d ∧ Feeds (L.wholes q ws) (W.wholesWith q nd) e d
    ∀ d ∈ ws, ∃ e, PathIn ws edge e e ∧ PathIn ws edge e d :=
  hasPredecessors_iff_reached_from_cycle.mp
    (wholes_fed_by_other_kinds need length balances consumes beyond q distinct rep reps into nd kind
      noReturn)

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

/-- **Two consumed conditions.** If no member gives to the condition it consumes on the stretch
of a member consuming the same one, a nonempty list has two members consuming different
conditions: `members_fed_by_other_kinds` with the kind the consumed condition. -/
theorem lasting_composition_two_needs
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, need g = need f →
      ∀ k, k < length f → L.give (T + k) g (need f) = 0)
    (nonempty : members ≠ []) :
    ∃ f g, f ∈ members ∧ g ∈ members ∧ need g ≠ need f :=
  have some : ∃ f, f ∈ members := match members, nonempty with
    | [], absent => absurd rfl absent
    | f :: _, _ => ⟨f, .head _⟩
  match some with
  | ⟨f, member⟩ =>
    match members_fed_by_other_kinds need length closed balances consumes beyond need noReturn
        f member with
    | ⟨g, listed, apart, _⟩ => ⟨f, g, member, listed, apart⟩

end Lasting

/-- **Members sharing a required condition have a common feeder.** In a list closed under feeding
with a member, where every member requires one condition `c` at every step of a balanced stretch of
positive uptake (by whatever takes part) across which `c` falls by less than the stretch's length,
as when the stretch is longer than `c`'s starting level, one member gives to `c` at a step of the
stretch and so feeds every member: each member's feeding closure holds it (`feeds_of_gives`). The
shared need is renewed by a member that requires it; so members all requiring one condition, none
giving to a condition it requires, cannot meet these premises (`list_stock_bound`, argued from the two
statements). A common feeder is not mutual feeding;
where every formation gives to the shared condition at one step, every formation lies in every
other's feeding closure (`Flow.feeding_whole_of_common`). Without a shared condition there need be
no common feeder: two pairs on separate conditions have none (`two_pairs_last_apart`). -/
theorem shared_need_common_feeder {L : Flow F C} {W : Web F C} {members : List F} {c : C}
    {T n : Nat} {f₀ : F} (closed : L.FedClosed W (fun f => f ∈ members)) (member : f₀ ∈ members)
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (requires : ∀ f ∈ members, ∀ k, k < n → W.requires (T + k) f c)
    (uptake : ∀ k, k < n → 0 < L.taken (T + k) c)
    (beyond : W.level T c < W.level (T + n) c + n) :
    ∃ g, g ∈ members ∧ (∃ k, k < n ∧ g ∈ L.present (T + k) ∧ 0 < L.give (T + k) g c) ∧
      ∀ f ∈ members, Feeds L W g f ∧ L.WithinFeeding W f g :=
  match givenFromWithin_of_stock_lt closed member balances (requires f₀ member) uptake beyond with
  | ⟨k, below, g, listed, present, gives⟩ =>
    have feeds := fun f inside => feeds_of_gives (W := W) ⟨k, below, present, gives⟩ (requires f inside)
    ⟨g, listed, ⟨k, below, present, gives⟩, fun f inside =>
      ⟨feeds f inside, WithinClosure.of_rel (feeds f inside)⟩⟩

/-- **Two members joined under feeding, read either way**: both members, one feeding the other. -/
def Joined (L : Flow F C) (W : Web F C) (members : List F) (f g : F) : Prop :=
  f ∈ members ∧ g ∈ members ∧ (Feeds L W f g ∨ Feeds L W g f)

/-- **Two members share a condition given from within**: both require `c` at every step of a
stretch on which some member, present, gives to it. -/
def SharesGiven (L : Flow F C) (W : Web F C) (members : List F) (f g : F) : Prop :=
  f ∈ members ∧ g ∈ members ∧ ∃ c T n, GivenFromWithin L members c T n ∧
    ∀ k, k < n → W.requires (T + k) f c ∧ W.requires (T + k) g c

/-- **Two members sharing a condition given from within have a common feeder among the members.** -/
theorem SharesGiven.common_feeder {L : Flow F C} {W : Web F C} {members : List F} {f g : F}
    (shares : SharesGiven L W members f g) :
    ∃ h, h ∈ members ∧ Feeds L W h f ∧ Feeds L W h g :=
  match shares with
  | ⟨_, _, _, _, _, given, requires⟩ =>
    match given.common_feeder (W := W) with
    | ⟨h, listed, feeds⟩ =>
      ⟨h, listed, feeds f fun k below => (requires k below).1, feeds g fun k below => (requires k below).2⟩

/-- **Chains of shared conditions join their ends read either way.** Where members are linked, two at
a time, by a condition given from within over a stretch on which both require it, the two ends of every
chain of such links are joined by a chain of members, each feeding or fed by the next, passing through
the givers: each link has a member feeding both its ends (`SharesGiven.common_feeder`). Where such
chains link every two members, the group is one piece under feeding read either way; read forward it
need not be, since a common feeder need not be fed back (`one_need_not_one_forward`). -/
theorem shared_given_join {L : Flow F C} {W : Web F C} {members : List F} :
    «则» («所闭» (SharesGiven L W members)) («所闭» (Joined L W members)) :=
  fun _ _ within => «保之所闭» (fun x => x) (fun _ _ shares =>
      match shares, shares.common_feeder with
      | ⟨inX, inY, _⟩, ⟨_, listed, feedsX, feedsY⟩ =>
        «所闭之传递» («缘在所闭» ⟨inX, listed, .inr feedsX⟩) («缘在所闭» ⟨listed, inY, .inl feedsY⟩))
    within

/-- **Two members share a need**: both require `c` at every step of a balanced stretch of positive
uptake across which `c` falls by less than the stretch's length. -/
def SharesNeed (L : Flow F C) (W : Web F C) (members : List F) (f g : F) : Prop :=
  f ∈ members ∧ g ∈ members ∧ ∃ c T n, (∀ k, k < n → L.BalancesOn W [c] (T + k)) ∧
    (∀ k, k < n → W.requires (T + k) f c ∧ W.requires (T + k) g c) ∧
    (∀ k, k < n → 0 < L.taken (T + k) c) ∧ W.level T c < W.level (T + n) c + n

/-- **In a list closed under feeding, a shared need is a shared condition given from within**
(`givenFromWithin_of_stock_lt`). -/
theorem SharesNeed.given {L : Flow F C} {W : Web F C} {members : List F}
    (closed : L.FedClosed W (fun f => f ∈ members)) {f g : F} (shares : SharesNeed L W members f g) :
    SharesGiven L W members f g :=
  match shares with
  | ⟨inF, inG, c, T, n, balances, requires, uptake, beyond⟩ =>
    ⟨inF, inG, c, T, n, givenFromWithin_of_stock_lt closed inF balances
      (fun k below => (requires k below).1) uptake beyond, requires⟩

/-- **Shared needs are read off the web and the totals.** On one web, two flows that take from and give
to every condition the same totals at every step have the same shared needs: `SharesNeed` reads a flow
only through balance and what is taken, both totals. -/
theorem SharesNeed.of_totals {L L' : Flow F C} {W : Web F C} {members : List F}
    (taken : ∀ t c, L.taken t c = L'.taken t c) (given : ∀ t c, L.given t c = L'.given t c)
    {f g : F} (shares : SharesNeed L W members f g) : SharesNeed L' W members f g :=
  match shares with
  | ⟨inF, inG, c, T, n, balances, requires, uptake, beyond⟩ =>
    ⟨inF, inG, c, T, n, fun k below x listed => by
        have kept := balances k below x listed
        rw [taken, given] at kept
        exact kept,
      requires, fun k below => by rw [← taken]; exact uptake k below, beyond⟩

/-- **Shared needs pass to the wholes, as images.** Over wholes listed without repeats holding every
formation taking part, a shared need of two members whose wholes are listed is a shared need of their
wholes in the wholes' own flow, under any reading of a whole's need: the condition balances there as it
does among the members, each whole requires it through its member, and what is taken from it is what
the members take (`Flow.wholes_balancesOn_iff`, `Flow.wholes_taken`). Two members of one whole sharing
a need make a link from that whole to itself. Chains of shared needs so join the wholes read either
way (`wholes_shared_needs_join`). -/
theorem SharesNeed.wholes {L : Flow F C} {W : Web F C} {members : List F} {D : Type} [DecidableEq D]
    {q : F → D} {ws : List D} {nd : Nat → D → C → Nat} (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) {f g : F} (listedF : q f ∈ ws) (listedG : q g ∈ ws)
    (shares : SharesNeed L W members f g) :
    SharesNeed (L.wholes q ws) (W.wholesWith q nd) ws (q f) (q g) :=
  match shares with
  | ⟨_, _, c, T, n, balances, requires, uptake, beyond⟩ =>
    ⟨listedF, listedG, c, T, n,
      fun k below => (Flow.wholes_balancesOn_iff distinct (into (T + k))).mpr (balances k below),
      fun k below => ⟨⟨f, rfl, (requires k below).1⟩, ⟨g, rfl, (requires k below).2⟩⟩,
      fun k below => by rw [Flow.wholes_taken distinct (into (T + k))]; exact uptake k below, beyond⟩

/-- **Chains of shared needs join a lasting group read either way.** In a list closed under feeding,
every chain of members linked two at a time by a shared need (`SharesNeed`) is a chain of members each
feeding or fed by the next: each shared need is given from within (`SharesNeed.given`), and
`shared_given_join` applies. Where such chains link every two members, the group is one piece under
feeding read either way; read forward it need not be (`one_need_not_one_forward`). -/
theorem shared_needs_join {L : Flow F C} {W : Web F C} {members : List F}
    (closed : L.FedClosed W (fun f => f ∈ members)) :
    «则» («所闭» (SharesNeed L W members)) («所闭» (Joined L W members)) :=
  fun f g within => shared_given_join f g
    («所闭之单调» (fun _ _ shares => SharesNeed.given closed shares) f g within)

/-- **Chains of shared needs join wholes, kinds among them, read either way.** Over wholes listed
without repeats holding every formation taking part, and holding every listed member, the wholes of
two members joined by a chain of shared needs are joined, in the wholes' own flow, by a chain of
wholes each feeding or fed by the next: the grouping carries each shared need to one of the wholes
(`SharesNeed.wholes`), so it carries the chains (`«保之所闭»`), and the listed wholes are closed under
feeding there (`Flow.wholes_fedClosed`), so `shared_needs_join` applies. A grouping by kind makes this
the joining of kinds. Read forward it need not hold (`kinds_joined_not_forward`). -/
theorem wholes_shared_needs_join {L : Flow F C} {W : Web F C} {members : List F} {D : Type}
    [DecidableEq D] {q : F → D} {ws : List D} {nd : Nat → D → C → Nat} (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) (listed : ∀ f, f ∈ members → q f ∈ ws) {f g : F}
    (within : «所闭» (SharesNeed L W members) f g) :
    «所闭» (Joined (L.wholes q ws) (W.wholesWith q nd) ws) (q f) (q g) :=
  shared_needs_join Flow.wholes_fedClosed (q f) (q g)
    («保之所闭» q (fun _ _ shares => match shares with
      | ⟨inX, inY, _⟩ => «缘在所闭» (SharesNeed.wholes distinct into (listed _ inX) (listed _ inY) shares))
      within)

/-- **What a closed group keeps of a condition beyond what is taken from it, its members give.** In a
list closed under feeding, at a step where a balanced condition that a member requires loses less than
is taken from it (in particular, wherever it rises), something is given to it, and every present
giver to it there is a member feeding that member (`giver_within`). Under balance the premise is
exactly that something is given. -/
theorem given_from_within_at {L : Flow F C} {W : Web F C} {members : List F} {g : F} {c : C}
    {t : Nat} (closed : L.FedClosed W (fun f => f ∈ members)) (member : g ∈ members)
    (requires : W.requires t g c) (balances : L.BalancesOn W [c] t)
    (kept : W.level t c < W.level (t + 1) c + L.taken t c) :
    0 < L.given t c ∧
      ∀ f, f ∈ L.present t → 0 < L.give t f c → f ∈ members ∧ Feeds L W f g :=
  ⟨Nat.pos_of_ne_zero fun zero => by
      have same := balances c (.head _)
      rw [zero, Nat.add_zero] at same
      rw [same] at kept
      exact Nat.lt_irrefl _ kept,
    fun _ present gives => giver_within closed member requires present gives⟩

/-- **Givers to a shared condition feed one another.** Where `g` and `g'` each give to `c` at some
step of a stretch on which both require it, each feeds the other: two calls of `feeds_of_gives`, by
which each also feeds every formation requiring `c` throughout the stretch. Where only some of the
members sharing a condition give to it, the givers feed one another and, by `feeds_of_gives`, every
member sharing it; lasting asks one giver (`shared_need_common_feeder`), not two. The stretch
form matches `GivenFromWithin.common_feeder`; each giver need only require `c` at the step the other
gives. At `g = g'` it says a giver that requires its condition feeds itself. -/
theorem givers_feed_each_other {L : Flow F C} {W : Web F C} {c : C} {T n : Nat} {g g' : F}
    (gives : ∃ k, k < n ∧ g ∈ L.present (T + k) ∧ 0 < L.give (T + k) g c)
    (gives' : ∃ k, k < n ∧ g' ∈ L.present (T + k) ∧ 0 < L.give (T + k) g' c)
    (requires : ∀ k, k < n → W.requires (T + k) g c ∧ W.requires (T + k) g' c) :
    Feeds L W g g' ∧ Feeds L W g' g :=
  ⟨feeds_of_gives gives fun k below => (requires k below).2,
    feeds_of_gives gives' fun k below => (requires k below).1⟩

/-- **Two members share a condition both give to**: both require `c` at every step of a stretch, and
each, present, gives to it at some step of the stretch. -/
def SharesGiving (L : Flow F C) (W : Web F C) (members : List F) (f g : F) : Prop :=
  f ∈ members ∧ g ∈ members ∧ ∃ c T n,
    (∀ k, k < n → W.requires (T + k) f c ∧ W.requires (T + k) g c) ∧
    (∃ k, k < n ∧ f ∈ L.present (T + k) ∧ 0 < L.give (T + k) f c) ∧
    (∃ k, k < n ∧ g ∈ L.present (T + k) ∧ 0 < L.give (T + k) g c)

/-- **A member shares a need with another that the other gives to**: both require `c` at a step at
which the other, taking part, gives to it; a feeding of the first by the second whose giver also
requires the condition. -/
def SharesFrom (L : Flow F C) (W : Web F C) (members : List F) (f g : F) : Prop :=
  f ∈ members ∧ g ∈ members ∧ ∃ t c, W.requires t f c ∧ W.requires t g c ∧ g ∈ L.present t ∧
    0 < L.give t g c

/-- **Chains of shared needs each giving member also requiring join read forward**: each such link is a
feeding (`Flow.FedBy`), so its chains lie within the feeding closure (`«所闭之单调»`). -/
theorem shares_from_join_forward {L : Flow F C} {W : Web F C} {members : List F} {f g : F}
    (within : «所闭» (SharesFrom L W members) f g) : L.WithinFeeding W f g :=
  «所闭之单调» (fun _ _ ⟨_, _, t, c, requires, _, present, gives⟩ => ⟨t, rfl, c, requires, present, gives⟩)
    f g within

/-- **Members give only to conditions they require**: a member taking part gives only to conditions it
then requires (`requires`, not `need`). -/
def GivesOnlyNeeded (L : Flow F C) (W : Web F C) (members : List F) : Prop :=
  ∀ t g c, g ∈ members → g ∈ L.present t → 0 < L.give t g c → W.requires t g c

/-- **Where members give only to conditions they require, joining read forward is exactly chains of
shared needs each giving member also requiring**, near-definitionally. In a list closed under feeding whose members give only to conditions
they require, a member's feeding closure is its closure under sharing a need the other gives to: every
feeding between members is then such a sharing, and conversely (`shares_from_join_forward`). So the
list is one piece read forward exactly where, for every two members, such chains run from each to the
other. -/
theorem forward_iff_shares_from {L : Flow F C} {W : Web F C} {members : List F}
    (closed : L.FedClosed W (fun f => f ∈ members)) (needed : GivesOnlyNeeded L W members) {f g : F}
    (member : f ∈ members) : L.WithinFeeding W f g ↔ «所闭» (SharesFrom L W members) f g :=
  ⟨fun within => (within (fun z => z ∈ members ∧ «所闭» (SharesFrom L W members) f z)
      (fun x y ⟨inX, reached⟩ fed =>
        have inY := closed x y inX fed
        ⟨inY, «所闭之传递» reached («缘在所闭» (match fed with
          | ⟨t, _, c, requires, present, gives⟩ =>
            ⟨inX, inY, t, c, requires, needed t y c inY present gives, present, gives⟩))⟩)
      ⟨member, «所闭之自反» _ f⟩).2,
    shares_from_join_forward⟩

/-- **Giving only to what one requires passes to the wholes**: where every formation taking part is a
member and members give only to conditions they require, a whole gives only to conditions it requires,
through the member that gives (`grouped_pos`), under any reading of a whole's need. So
`forward_iff_shares_from` applies at the wholes' scale. -/
theorem GivesOnlyNeeded.wholes {L : Flow F C} {W : Web F C} {members : List F} {D : Type}
    [DecidableEq D] {q : F → D} {ws : List D} {nd : Nat → D → C → Nat}
    (present : ∀ t g, g ∈ L.present t → g ∈ members) (needed : GivesOnlyNeeded L W members) :
    GivesOnlyNeeded (L.wholes q ws) (W.wholesWith q nd) ws :=
  fun t _ c _ _ gives =>
    match grouped_pos (g := fun g => L.give t g c) gives with
    | ⟨g, there, named, positive⟩ => ⟨g, named, needed t g c (present t g there) there positive⟩

/-- **Chains of shared conditions that the linked members all give to join a group read forward.**
Where members are linked, two at a time, by a condition both require throughout a stretch and both give
to on it, every chain of such links lies within the feeding closure both ways: each link is a
`SharesFrom` each way, so `shares_from_join_forward` applies each way. A premise sufficient for one piece read forward, every
member within every other's feeding closure; beside it, `Flow.feeding_whole_of_common` asks every
formation to give at one step. -/
theorem sharers_giving_join_forward {L : Flow F C} {W : Web F C} {members : List F} {f g : F}
    (within : «所闭» (SharesGiving L W members) f g) :
    L.WithinFeeding W f g ∧ L.WithinFeeding W g f :=
  have toward : «则» (SharesGiving L W members) (SharesFrom L W members) := fun _ _ shares =>
    match shares with
    | ⟨inX, inY, _, T, _, requires, _, ⟨k, below, present, gives⟩⟩ =>
      ⟨inX, inY, T + k, _, (requires k below).1, (requires k below).2, present, gives⟩
  have swap : «则» (SharesGiving L W members) («逆» (SharesGiving L W members)) := fun _ _ shares =>
    match shares with
    | ⟨inX, inY, c, T, n, requires, gives, gives'⟩ =>
      ⟨inY, inX, c, T, n, fun k below => ⟨(requires k below).2, (requires k below).1⟩, gives', gives⟩
  ⟨shares_from_join_forward («所闭之单调» toward f g within),
    shares_from_join_forward («所闭之单调» toward g f («所闭之对称» swap f g within))⟩

/-- **The last link of a chain from one place to another comes from a place other than the end.** -/
theorem last_from_other [DecidableEq F] {R : F → F → Prop} :
    ∀ {g f : F}, «及» R g f → g ≠ f → ∃ x, «所闭» R g x ∧ x ≠ f ∧ R x f
  | _, _, .one r, apart => ⟨_, «所闭之自反» _ _, apart, r⟩
  | g, f, @«及».more _ _ _ y _ r rest, apart =>
    if same : y = f then ⟨g, «所闭之自反» _ g, apart, same ▸ r⟩
    else match last_from_other rest same with
      | ⟨x, reached, other, last⟩ => ⟨x, «所闭之传递» («缘在所闭» r) reached, other, last⟩

/-- **The first link of a chain from one place to another goes to a place other than the start.** -/
theorem first_to_other [DecidableEq F] {R : F → F → Prop} :
    ∀ {g f : F}, «及» R g f → g ≠ f → ∃ x, R g x ∧ x ≠ g ∧ «所闭» R x f
  | _, _, .one r, apart => ⟨_, r, fun same => apart same.symm, «所闭之自反» _ _⟩
  | g, _, @«及».more _ _ _ y _ r rest, apart =>
    if same : y = g then
      match first_to_other rest (fun yf => apart (same ▸ yf)) with
      | ⟨x, step, other, reach⟩ => ⟨x, same ▸ step, same ▸ other, reach⟩
    else ⟨y, r, same, «及之所闭» _ _ rest⟩

/-- **In a group one piece read forward, every member feeds another member.** Where equality of
formations is decidable, in a list closed under feeding, a formation `f` within a member `g`'s feeding
closure, other than `g`, feeds a member other than itself: the last link of the chain that reaches it
(`last_from_other`). So where every member lies within every other's feeding closure and the list has two
distinct members, every member gives, while present, to a condition that another member requires at
that step (from the theorem at any other member); in particular nobody in such a group only takes. With
`reaching_fed_by_another` it is a necessary condition; it is not sufficient
(`one_need_not_one_forward`). -/
theorem reached_feeds_another [DecidableEq F] {L : Flow F C} {W : Web F C} {members : List F}
    (closed : L.FedClosed W (fun f => f ∈ members)) {g f : F} (member : g ∈ members)
    (within : L.WithinFeeding W g f) (apart : g ≠ f) :
    ∃ x, x ∈ members ∧ x ≠ f ∧ Feeds L W f x :=
  match («所闭当且仅当同一或及» (R := L.FedFrom W)).mp within with
  | .inl same => absurd same apart
  | .inr reach =>
    match last_from_other reach apart with
    | ⟨x, reached, other, fed⟩ => ⟨x, reached (fun z => z ∈ members) closed member, other, fed⟩

/-- **In a group one piece read forward, every member is fed by another member.** Where equality of
formations is decidable, in a list closed under feeding, a member `g` whose feeding closure holds a
formation other than `g` is fed by a member other than itself: the first link of the chain that reaches
it (`first_to_other`). So in a group one piece read forward with two distinct members, every member
feeds another and is fed by another. -/
theorem reaching_fed_by_another [DecidableEq F] {L : Flow F C} {W : Web F C} {members : List F}
    (closed : L.FedClosed W (fun f => f ∈ members)) {g f : F} (member : g ∈ members)
    (within : L.WithinFeeding W g f) (apart : g ≠ f) :
    ∃ x, x ∈ members ∧ x ≠ g ∧ Feeds L W x g :=
  match («所闭当且仅当同一或及» (R := L.FedFrom W)).mp within with
  | .inl same => absurd same apart
  | .inr reach =>
    match first_to_other reach apart with
    | ⟨x, fed, other, _⟩ => ⟨x, closed g x member fed, other, fed⟩

/-- **In a closed list one piece read forward, every member feeds another and is fed by another.** Where
equality of formations is decidable, in a list closed under feeding with two distinct members, where
every member lies within every other member's feeding closure, every member feeds another member and
is fed by another (`reached_feeds_another` and `reaching_fed_by_another` at another member). Where the
list holds every formation this is `Flow.MutuallyFed`. Not sufficient (`one_need_not_one_forward`). -/
theorem one_forward_feeds_and_fed [DecidableEq F] {L : Flow F C} {W : Web F C} {members : List F}
    (closed : L.FedClosed W (fun f => f ∈ members))
    (one : ∀ g, g ∈ members → ∀ f, f ∈ members → L.WithinFeeding W g f)
    {a b : F} (inA : a ∈ members) (inB : b ∈ members) (apart : a ≠ b) :
    ∀ f, f ∈ members →
      (∃ x, x ∈ members ∧ x ≠ f ∧ Feeds L W f x) ∧ (∃ x, x ∈ members ∧ x ≠ f ∧ Feeds L W x f) :=
  fun f member =>
    have other : ∃ g, g ∈ members ∧ g ≠ f :=
      if same : a = f then ⟨b, inB, fun bf => apart (same.trans bf.symm)⟩ else ⟨a, inA, same⟩
    match other with
    | ⟨g, listed, apartG⟩ =>
      ⟨reached_feeds_another closed listed (one g listed f member) apartG,
        reaching_fed_by_another closed member (one f member g listed) (fun fg => apartG fg.symm)⟩

namespace PairsSharing

/-- Two pairs, `a` with `b` and `c` with `d`. -/
inductive Member where
  | a
  | b
  | c
  | d

/-- Three conditions: `p` the first pair's, `q` the second's, `s` shared by all. -/
inductive Cond where
  | p
  | q
  | s

/-- The four, listed. -/
def members : List Member := [.a, .b, .c, .d]

theorem listed : ∀ f : Member, f ∈ members
  | .a => .head _
  | .b => .tail _ (.head _)
  | .c => .tail _ (.tail _ (.head _))
  | .d => .tail _ (.tail _ (.tail _ (.head _)))

/-- Each member takes one unit a step of its pair's condition and of `s`; each gives one unit a step to
its pair's condition; `a` also gives four to `s`. -/
def flow : Flow Member Cond :=
  ⟨fun _ => members,
    fun _ f x => match f with
      | .a | .b => (match x with | .p => 1 | .q => 0 | .s => 1)
      | .c | .d => (match x with | .p => 0 | .q => 1 | .s => 1),
    fun _ f x => match f with
      | .a => (match x with | .p => 1 | .q => 0 | .s => 4)
      | .b => (match x with | .p => 1 | .q => 0 | .s => 0)
      | .c | .d => (match x with | .p => 0 | .q => 1 | .s => 0)⟩

/-- Each member requires its pair's condition and `s`; the pairs' conditions stand at two, `s` at
four, never below what is taken from them in a step. -/
def web : Web Member Cond :=
  ⟨fun _ x => match x with | .p => 2 | .q => 2 | .s => 4, fun _ _ => True,
    fun _ f x => match f with
      | .a | .b => (match x with | .p => True | .q => False | .s => True)
      | .c | .d => (match x with | .p => False | .q => True | .s => True),
    fun _ _ _ => 1, fun _ _ _ => True⟩

theorem balances : flow.Balances web := fun _ x => by cases x <;> rfl

/-- Whatever feeds `a` or `b` is `a` or `b`. -/
theorem feeders_stay {x y : Member} (inside : x = .a ∨ x = .b) (fed : flow.FedFrom web x y) :
    y = .a ∨ y = .b := by
  obtain ⟨_, _, cond, required, _, gives⟩ := fed
  rcases inside with rfl | rfl <;> cases cond <;> cases y <;>
    first
    | exact .inl rfl
    | exact .inr rfl
    | exact absurd gives (Nat.lt_irrefl 0)
    | exact False.elim required

/-- The same exchange with the shared condition renewed by all four, one unit each, in place of four
from `a`: what is taken is unchanged, and so is what each condition is given in total. -/
def everyone : Flow Member Cond :=
  ⟨fun _ => members, flow.take,
    fun _ f x => match x with
      | .p => (match f with | .a | .b => 1 | .c | .d => 0)
      | .q => (match f with | .a | .b => 0 | .c | .d => 1)
      | .s => 1⟩

theorem same_totals (t : Nat) (x : Cond) :
    flow.taken t x = everyone.taken t x ∧ flow.given t x = everyone.given t x :=
  ⟨rfl, by cases x <;> rfl⟩

end PairsSharing

/-- **One shared need, every member feeding and fed by another, and still not one piece read forward.**
Two pairs, `a` with `b` and `c` with `d`, each pair renewing its own condition; all four also require
and take from one shared condition `s`, which `a` renews for all. The list is closed under feeding and
balances; every member requires `s` at every step, its uptake is positive and its level stands at four,
so the premises of `shared_need_common_feeder` hold, and `a` feeds every member; every two members share
the need, so all four are joined read either way (`shared_needs_join`). Every member feeds another
member and is fed by another. Yet `a`'s feeding closure holds only `a` and `b`: the common feeder is not
fed back by `c`, even at a remove, and the four are not mutually fed. The necessary condition of
`one_forward_feeds_and_fed` is not sufficient. Beside `two_pairs_last_apart`: two pairs given one shared
need and a common feeder are joined read either way, not read forward. -/
theorem one_need_not_one_forward :
    PairsSharing.flow.FedClosed PairsSharing.web (fun f => f ∈ PairsSharing.members) ∧
    PairsSharing.flow.Balances PairsSharing.web ∧
    (∀ f, f ∈ PairsSharing.members → ∀ t, PairsSharing.web.requires t f .s) ∧
    (∀ t, 0 < PairsSharing.flow.taken t .s) ∧
    (∀ T n, 0 < n → PairsSharing.web.level T .s < PairsSharing.web.level (T + n) .s + n) ∧
    (∀ f, f ∈ PairsSharing.members → Feeds PairsSharing.flow PairsSharing.web .a f) ∧
    (∀ f g, f ∈ PairsSharing.members → g ∈ PairsSharing.members →
      «所闭» (Joined PairsSharing.flow PairsSharing.web PairsSharing.members) f g) ∧
    (∀ f, f ∈ PairsSharing.members →
      (∃ x, x ∈ PairsSharing.members ∧ x ≠ f ∧ Feeds PairsSharing.flow PairsSharing.web f x) ∧
      (∃ x, x ∈ PairsSharing.members ∧ x ≠ f ∧ Feeds PairsSharing.flow PairsSharing.web x f)) ∧
    (∀ y, PairsSharing.flow.WithinFeeding PairsSharing.web .a y → y = .a ∨ y = .b) ∧
    ¬ PairsSharing.flow.MutuallyFed PairsSharing.web := by
  have closure : ∀ y, PairsSharing.flow.WithinFeeding PairsSharing.web .a y → y = .a ∨ y = .b :=
    fun _ within => within (fun z => z = .a ∨ z = .b)
      (fun _ _ inside fed => PairsSharing.feeders_stay inside fed) (.inl rfl)
  have needs : ∀ f t, PairsSharing.web.requires t f .s := fun f _ => by cases f <;> exact trivial
  have closed : PairsSharing.flow.FedClosed PairsSharing.web (fun f => f ∈ PairsSharing.members) :=
    fun _ y _ _ => PairsSharing.listed y
  refine ⟨closed, PairsSharing.balances, fun f _ t => needs f t, fun _ => Nat.succ_pos 3,
    fun _ _ positive => Nat.lt_add_of_pos_right positive, ?_,
    fun f g _ _ => shared_needs_join closed f g («缘在所闭»
      ⟨PairsSharing.listed f, PairsSharing.listed g, .s, 0, 1,
        fun k _ c _ => PairsSharing.balances (0 + k) c, fun k _ => ⟨needs f (0 + k), needs g (0 + k)⟩,
        fun _ _ => Nat.succ_pos 3, by decide⟩), ?_, closure, fun everyone =>
      match closure .c (everyone .a .c) with
      | .inl wrong => nomatch wrong
      | .inr wrong => nomatch wrong⟩
  · intro f _
    cases f <;> exact ⟨0, rfl, .s, trivial, PairsSharing.listed _, Nat.succ_pos 3⟩
  · intro f _
    cases f with
    | a => exact ⟨⟨.b, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .p, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩,
        ⟨.b, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .p, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩⟩
    | b => exact ⟨⟨.a, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .p, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩,
        ⟨.a, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .p, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩⟩
    | c => exact ⟨⟨.d, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .q, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩,
        ⟨.d, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .q, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩⟩
    | d => exact ⟨⟨.c, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .q, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩,
        ⟨.c, PairsSharing.listed _, (fun same => nomatch same),
          ⟨0, rfl, .q, trivial, PairsSharing.listed _, Nat.zero_lt_one⟩⟩⟩

/-- **Gifts join read forward with no shared requirement, in a balanced composition that consumes.**
Two formations each take a unit a step from their own condition and give one to the other's
(`NotPassing.cycle`): the flow balances, only active formations give and take, activity needs support,
and each lies within the other's feeding closure, so the two are one piece read forward; yet no
condition is required by both at any step. So where members give to what they do not require, chains
of shared requirements are not necessary for joining read forward; where they give only to conditions
they require, they are exactly it (`forward_iff_shares_from`). -/
theorem forward_by_gifts :
    NotPassing.cycle.Balances NotPassing.web ∧ NotPassing.cycle.Acting NotPassing.web ∧
      NotPassing.cycle.Taking NotPassing.web ∧ NotPassing.web.Dependent ∧
      (∀ f g, Flow.WithinFeeding NotPassing.cycle NotPassing.web f g) ∧
      ∀ t c, ¬ (NotPassing.web.requires t true c ∧ NotPassing.web.requires t false c) :=
  match netting_hides_feeding with
  | ⟨balances, fed, _⟩ =>
    ⟨balances, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨trivial, trivial⟩,
      fun _ f _ c _ => if here : c = f then Nat.le_of_eq (if_pos here)
        else Nat.le_trans (Nat.le_of_eq (if_neg here)) (Nat.zero_le 1),
      fun f g => match f, g with
        | true, true => «所闭之自反» _ _
        | false, false => «所闭之自反» _ _
        | true, false => «缘在所闭» ⟨0, fed 0 true⟩
        | false, true => «缘在所闭» ⟨0, fed 0 false⟩,
      fun _ _ ⟨first, second⟩ => Bool.noConfusion (first.symm.trans second)⟩

/-- **Everything but who gives the same, one piece read forward and not.** On `PairsSharing`'s web, its
flow, where `a` alone renews the shared condition `s` with four units a step, and the flow where all four
renew it with one unit each have the same formations taking part and the same takes, and give every
condition the same totals at every step. So both balance and have the same shared needs
(`SharesNeed.of_totals`), every two members sharing `s`. Where all four renew `s`, every member lies
within every other's feeding closure (`Flow.feeding_whole_of_common`); where `a` alone does, not
(`one_need_not_one_forward`). Who gives is what the totals and the needs do not show. -/
theorem same_needs_apart_forward :
    (∀ t, PairsSharing.flow.present t = PairsSharing.everyone.present t) ∧
    (∀ t f x, PairsSharing.flow.take t f x = PairsSharing.everyone.take t f x) ∧
    (∀ t x, PairsSharing.flow.taken t x = PairsSharing.everyone.taken t x ∧
      PairsSharing.flow.given t x = PairsSharing.everyone.given t x) ∧
    PairsSharing.everyone.Balances PairsSharing.web ∧
    (∀ f g, SharesNeed PairsSharing.flow PairsSharing.web PairsSharing.members f g ↔
      SharesNeed PairsSharing.everyone PairsSharing.web PairsSharing.members f g) ∧
    (∀ f g, SharesNeed PairsSharing.everyone PairsSharing.web PairsSharing.members f g) ∧
    PairsSharing.everyone.MutuallyFed PairsSharing.web ∧
    ¬ PairsSharing.flow.MutuallyFed PairsSharing.web :=
  have same := PairsSharing.same_totals
  have balanced : PairsSharing.everyone.Balances PairsSharing.web := fun _ x => by cases x <;> rfl
  have needs : ∀ f t, PairsSharing.web.requires t f .s := fun f _ => by cases f <;> exact trivial
  ⟨fun _ => rfl, fun _ _ _ => rfl, same, balanced, fun _ _ =>
      ⟨SharesNeed.of_totals (fun t x => (same t x).1) (fun t x => (same t x).2),
        SharesNeed.of_totals (fun t x => (same t x).1.symm) (fun t x => (same t x).2.symm)⟩,
    fun f g => ⟨PairsSharing.listed f, PairsSharing.listed g, .s, 0, 1,
      fun k _ x _ => balanced (0 + k) x, fun k _ => ⟨needs f (0 + k), needs g (0 + k)⟩,
      fun _ _ => Nat.succ_pos 3, by decide⟩,
    Flow.feeding_whole_of_common (t := 0) (c := .s) fun g =>
      ⟨PairsSharing.listed g, needs g 0, Nat.zero_lt_one⟩,
    one_need_not_one_forward.2.2.2.2.2.2.2.2.2⟩

/-- **No condition on the totals and the links of shared needs decides one piece read forward.** No
condition on what is taken and what is given in total at every step and on which members share a
need (`SharesNeed`), reading each only up to equal values and equivalent links, holds of exactly those
balanced flows on `PairsSharing`'s web whose members lie within each other's feeding closures: the two
flows of `same_needs_apart_forward` give it the same values and links, every two members sharing a
need in both, and differ in joining. On one web the links are read off the totals
(`SharesNeed.of_totals`), so this is that witness put as the answer to whether the links decide. The
links of a condition both members give to (`SharesGiving`) do differ between the two flows, and the
two also meet only active formations giving and taking, activity needing support and closure of the
list (argued), which the condition is not given. -/
theorem no_shared_need_condition_decides_forward :
    ¬ ∃ P : (Nat → PairsSharing.Cond → Nat) → (Nat → PairsSharing.Cond → Nat) →
        (PairsSharing.Member → PairsSharing.Member → Prop) → Prop,
      (∀ a a' b b' R R', (∀ t x, a t x = a' t x) → (∀ t x, b t x = b' t x) →
        (∀ f g, R f g ↔ R' f g) → P a b R → P a' b' R') ∧
      ∀ L : Flow PairsSharing.Member PairsSharing.Cond, L.Balances PairsSharing.web →
        (P L.taken L.given (SharesNeed L PairsSharing.web PairsSharing.members) ↔
          L.MutuallyFed PairsSharing.web) :=
  fun ⟨_, respects, decides⟩ =>
    match same_needs_apart_forward with
    | ⟨_, _, same, balanced, links, _, joined, apart⟩ =>
      apart ((decides PairsSharing.flow PairsSharing.balances).mp
        (respects _ _ _ _ _ _ (fun t x => (same t x).1.symm) (fun t x => (same t x).2.symm)
          (fun f g => (links f g).symm) ((decides PairsSharing.everyone balanced).mpr joined)))

/-- **Kinds joined along shared needs, not read forward.** Read `PairsSharing`'s two pairs as two kinds,
`a` and `b` of one, `c` and `d` of the other, under any reading of a kind's need. `a` and `c` share a
need (as every two members do, `same_needs_apart_forward`), so the two kinds are joined read either way
in their own summed flow (`wholes_shared_needs_join`); yet the first kind's feeding closure there holds
only itself: a kind feeding it feeds it through members, whose feeders are
`a` or `b` (`Flow.wholes_fedBy_members`, `PairsSharing.feeders_stay`). -/
theorem kinds_joined_not_forward (nd : Nat → Bool → PairsSharing.Cond → Nat) :
    let kind := fun f : PairsSharing.Member => match f with | .a | .b => true | .c | .d => false
    «所闭» (Joined (PairsSharing.flow.wholes kind [true, false])
        (PairsSharing.web.wholesWith kind nd) [true, false]) true false ∧
      ¬ (PairsSharing.flow.wholes kind [true, false]).WithinFeeding
        (PairsSharing.web.wholesWith kind nd) true false := by
  intro kind
  have into : ∀ (t : Nat) (f : PairsSharing.Member), f ∈ PairsSharing.flow.present t →
      kind f ∈ [true, false] := fun _ f _ => by cases f <;> first | exact .head _ | exact .tail _ (.head _)
  have needs : ∀ f t, PairsSharing.web.requires t f .s := fun f _ => by cases f <;> exact trivial
  refine ⟨wholes_shared_needs_join (f := .a) (g := .c)
      (show Distinct [true, false] from ⟨fun mem => match mem_cons_cases mem with
        | .inl same => (nomatch same)
        | .inr rest => (nomatch rest), ⟨(fun mem => nomatch mem), trivial⟩⟩)
      into (fun f _ => into 0 f (PairsSharing.listed f))
      («缘在所闭» ⟨PairsSharing.listed _, PairsSharing.listed _, .s, 0, 1,
        fun k _ c _ => PairsSharing.balances (0 + k) c, fun k _ => ⟨needs _ (0 + k), needs _ (0 + k)⟩,
        fun _ _ => Nat.succ_pos 3, by decide⟩), fun within => ?_⟩
  have stays : «闭» ((PairsSharing.flow.wholes kind [true, false]).FedFrom
      (PairsSharing.web.wholesWith kind nd)) (fun e => e = true) :=
    fun _ e inside ⟨t, fed⟩ =>
      match Flow.wholes_fedBy_members fed with
      | ⟨f, g, named, named', fedBy⟩ =>
        have inPair : f = .a ∨ f = .b := by
          subst inside
          cases f
          · exact .inl rfl
          · exact .inr rfl
          · exact nomatch named
          · exact nomatch named
        match PairsSharing.feeders_stay inPair ⟨t, fedBy⟩ with
        | .inl same => by rw [← named', same]
        | .inr same => by rw [← named', same]
  exact nomatch (within (fun e => e = true) stays rfl)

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

/-! ## Loops in time

A loop of feeding collapses time: its edges may be witnessed at any steps, in any order. A loop
in time keeps the order. A member gives at a step to a condition another member requires there;
that member gives at a later step; and so on, until a giving feeds the first member again. The
links are givings at strictly increasing steps; which units are given on, and whether one giving
makes the next, are not asked. Each link is feeding at one step (`Flow.FedBy`, feeding across steps
at delay zero); carrying across steps (`Flow.FedAcross`) is not asked, since a flow where nothing
stands after a step carries nothing to a later one. A loop in time is witnessed by givings and
requirements, not by couplings carrying a difference around conditions (`Frequency.RoundTrip`). -/

section InTime

variable (L : Flow F C) (W : Web F C) (members : List F)

/-- **A member feeds another before a step.** `a.1`, a member present at step `a.2`, gives there
to some condition that `b.1`, a member, requires at `a.2`; and `a.2` is before `b.2`. Along a path,
`b.2` is the step at which `b.1` gives next. -/
def FeedsBefore (a b : F × Nat) : Prop :=
  a.1 ∈ members ∧ b.1 ∈ members ∧ a.2 < b.2 ∧ L.FedBy W (b.1, a.2) a

/-- **A loop of feeding in time**: feeding links at strictly increasing steps, from `f` giving at
step `s`, through members each giving later than the one before, to a giving that feeds `f`
before step `s'`. -/
def LoopInTime (f : F) (s s' : Nat) : Prop :=
  «及» (FeedsBefore L W members) (f, s) (f, s')

/-- **Wholes feed one another before a step**: feeding before read through a grouping `q` of
formations into wholes, by the grammar's image (`«像»`). Whole `a.1` feeds whole `b.1` before step
`b.2` where some member grouped into `a.1` feeds, from step `a.2`, some member grouped into `b.1`
before step `b.2`. A link may join two members of one whole. The image keeps feeding within a whole.
The summed flow of `Becoming.WholeFlows` keeps it too (`Flow.wholes_fedBy_iff`, and
`WholeLoopInTime.flow` for loops); the netted flow can hide it (`netting_hides_feeding`). -/
def WholesFeedBefore {D : Type} (q : F → D) : D × Nat → D × Nat → Prop :=
  «像» (fun a : F × Nat => (q a.1, a.2)) (FeedsBefore L W members)

/-- **A loop of wholes in time**: wholes feeding one another before, at strictly increasing
steps, from whole `d` at step `s` back to `d` before step `s'`. Successive links meet in a whole at a
step, not necessarily in one of its members, so a single feeding between two members of one whole is
already a loop of that whole (`FeedsBefore.whole_loop`). -/
def WholeLoopInTime {D : Type} (q : F → D) (d : D) (s s' : Nat) : Prop :=
  «及» (WholesFeedBefore L W members q) (d, s) (d, s')

variable {L W members}

/-- **Feeding before runs forward in time and, with time collapsed, is a path of feeding.** So a
loop in time is a loop of feeding (`PathIn members (Feeds L W) f f`) whose links are witnessed at
strictly increasing steps. -/
theorem feedsBefore_reach {a b : F × Nat} (reach : «及» (FeedsBefore L W members) a b) :
    a.2 < b.2 ∧ PathIn members (Feeds L W) a.1 b.1 := by
  induction reach with
  | one step => exact ⟨step.2.2.1, .one ⟨step.1, step.2.1, _, step.2.2.2⟩⟩
  | more step _ ih =>
    exact ⟨Nat.lt_trans step.2.2.1 ih.1, .more ⟨step.1, step.2.1, _, step.2.2.2⟩ ih.2⟩

/-- **Every loop in time of members is a loop in time of their wholes**, along any grouping. -/
theorem LoopInTime.whole {D : Type} (q : F → D) {f : F} {s s' : Nat}
    (loop : LoopInTime L W members f s s') : WholeLoopInTime L W members q (q f) s s' :=
  «保之及» (fun a : F × Nat => (q a.1, a.2)) (fun x y r => ⟨x, y, rfl, r, rfl⟩) loop

/-- **A link between two members of one whole is a loop of that whole.** -/
theorem FeedsBefore.whole_loop {D : Type} (q : F → D) {a b : F × Nat}
    (edge : FeedsBefore L W members a b) (same : q a.1 = q b.1) :
    WholeLoopInTime L W members q (q a.1) a.2 b.2 :=
  «及».one ⟨a, b, rfl, edge, congrArg (fun z => (z, b.2)) same.symm⟩

/-- **Loops of wholes go up a tower.** Grouping the wholes by `p` groups the members by the
composite; every loop in time of wholes along `q` is a loop in time of the larger wholes along the
composite (`FiniteCycles.image_image`). -/
theorem WholeLoopInTime.up {D E : Type} (q : F → D) (p : D → E) {d : D} {s s' : Nat}
    (loop : WholeLoopInTime L W members q d s s') :
    WholeLoopInTime L W members (fun f => p (q f)) (p d) s s' :=
  «保之及» (S := WholesFeedBefore L W members (fun f => p (q f))) (fun b : D × Nat => (p b.1, b.2))
    (fun x y r => (image_image (R := FeedsBefore L W members) (fun a : F × Nat => (q a.1, a.2))
      (fun b : D × Nat => (p b.1, b.2))).mp ⟨x, y, rfl, r, rfl⟩) loop

/-- **Where the grouping keeps members apart, a loop of wholes is a loop of members.** If no two
distinct members share a whole, every loop in time of the whole of a member `f` is a loop in time of
`f`. So where members are kept apart no whole has a loop that is not its member's; such a loop
needs members merged: some link ends at one member of a whole and the next link, or the loop's own
start, is at another (`exchange_once_whole_loop`). -/
theorem WholeLoopInTime.lift {D : Type} (q : F → D)
    (apart : ∀ f g, f ∈ members → g ∈ members → q f = q g → f = g) {f : F} (member : f ∈ members)
    {s s' : Nat} (loop : WholeLoopInTime L W members q (q f) s s') : LoopInTime L W members f s s' := by
  have meet : ∀ {a a' : F × Nat} {x : D × Nat}, a.1 ∈ members → a'.1 ∈ members →
      (q a.1, a.2) = x → (q a'.1, a'.2) = x → a = a' := by
    intro a a' x listed listed' named named'
    have same := Prod.mk.inj (named.trans named'.symm)
    exact Prod.ext (apart _ _ listed listed' same.1) same.2
  have lift : ∀ {x y : D × Nat}, «及» (WholesFeedBefore L W members q) x y →
      ∀ a : F × Nat, a.1 ∈ members → (q a.1, a.2) = x →
        ∃ b : F × Nat, b.1 ∈ members ∧ (q b.1, b.2) = y ∧ «及» (FeedsBefore L W members) a b := by
    intro x y reach
    induction reach with
    | one link =>
      intro a listed named
      obtain ⟨a', b', named', edge, ended⟩ := link
      have same : a = a' := meet listed edge.1 named named'
      subst same
      exact ⟨b', edge.2.1, ended, .one edge⟩
    | more link _ ih =>
      intro a listed named
      obtain ⟨a', b', named', edge, ended⟩ := link
      have same : a = a' := meet listed edge.1 named named'
      subst same
      obtain ⟨b, listed_b, ended_b, rest⟩ := ih b' edge.2.1 ended
      exact ⟨b, listed_b, ended_b, .more edge rest⟩
  obtain ⟨b, listed, ended, reach⟩ := lift loop (f, s) member rfl
  have last : b = (f, s') := meet listed member ended rfl
  subst last
  exact reach

/-- **A loop of wholes read off the members is a loop of the wholes' own flow.** Where every member's
whole is listed in `ws` and every formation taking part is in a listed whole, each link of wholes
feeding before is a link of feeding before in the summed flow of the wholes (`Flow.wholes_fedBy_iff`),
so every loop of wholes in time is a loop in time of that flow. -/
theorem WholeLoopInTime.flow {D : Type} [DecidableEq D] (q : F → D) {ws : List D}
    {nd : Nat → D → C → Nat} (listed : ∀ f, f ∈ members → q f ∈ ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws) {d : D} {s s' : Nat}
    (loop : WholeLoopInTime L W members q d s s') :
    LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws d s s' :=
  «保之及» (fun a => a) (fun a b link => by
    obtain ⟨x, y, named, edge, ended⟩ := link
    subst named
    subst ended
    exact ⟨listed _ edge.1, listed _ edge.2.1, edge.2.2.1,
      (Flow.wholes_fedBy_iff (into x.2)).mpr ⟨y.1, x.1, rfl, rfl, edge.2.2.2⟩⟩) loop

/-- **A loop of the wholes' own flow is a loop of wholes read off the members**, where every formation
taking part is a member and every formation requiring a condition is a member, under any reading of a
whole's need: each link of the flow is fed through members (`Flow.wholes_fedBy_members`). With
`WholeLoopInTime.flow`, which asks every member's whole listed and every formation taking part in a
listed whole, the two kinds of loop are the same. -/
theorem WholeLoopInTime.of_flow {D : Type} [DecidableEq D] (q : F → D) {ws : List D}
    {nd : Nat → D → C → Nat} (present : ∀ t g, g ∈ L.present t → g ∈ members)
    (requirers : ∀ t f c, W.requires t f c → f ∈ members) {d : D} {s s' : Nat}
    (loop : LoopInTime (L.wholes q ws) (W.wholesWith q nd) ws d s s') :
    WholeLoopInTime L W members q d s s' :=
  «保之及» (fun a => a) (fun a b link => by
    obtain ⟨_, _, before, fed⟩ := link
    obtain ⟨f, g, named, named', fedBy⟩ := Flow.wholes_fedBy_members fed
    obtain ⟨_, c, requires, present', gives⟩ := fedBy
    exact ⟨(g, a.2), (f, b.2), by show (q g, a.2) = a; rw [named'],
      ⟨present _ _ present', requirers _ _ _ requires, before, rfl, c, requires, present', gives⟩,
      by show (q f, b.2) = b; rw [named]⟩) loop

/-- **Loops of the netted flow in time are loops of the summed flow**: each netted link of feeding
before a step is a summed one (`Flow.wholesNet_fedBy`). -/
theorem wholesNet_loop_in_time {D : Type} [DecidableEq D] (q : F → D) {ws : List D} {V : Web D C}
    {d : D} {s s' : Nat} (loop : LoopInTime (L.wholesNet q ws) V ws d s s') :
    LoopInTime (L.wholes q ws) V ws d s s' :=
  «及之单调» (fun _ _ ⟨inA, inB, before, fed⟩ => ⟨inA, inB, before, Flow.wholesNet_fedBy fed⟩) _ _ loop

section Window

variable {T N w : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (keeps : ∀ f ∈ members, ∀ k, k + w ≤ N →
      W.level (T + k) (need f) < W.level (T + k + w) (need f) + w)

include closed balances consumes keeps

/-- **Where no consumed condition falls by `w` across `w` steps, each member's consumed condition
is given to by a member, possibly itself, at one of every `w` consecutive steps of the stretch.**
At every step `t` from `T + w` through `T + N`, a member gives positively,
at one of the `w` steps before `t`, to `need f`, the condition `f` consumes: across those steps at
least `w` units are taken from it and it falls by less (`givenFromWithin_of_stock_lt`). -/
theorem fed_within_window :
    ∀ f ∈ members, ∀ t, T + w ≤ t → t ≤ T + N →
      ∃ g k, k < N ∧ T + k < t ∧ t ≤ T + k + w ∧
        FeedsBefore L W members (g, T + k) (f, t) ∧ 0 < L.give (T + k) g (need f) := by
  intro f member t late within
  obtain ⟨d, start⟩ := Nat.le.dest late
  have room : w + d ≤ N := by
    apply Naturals.le_of_add_le_add_left (k := T)
    rw [← Nat.add_assoc, start]
    exact within
  have inside : ∀ k, k < w → d + k < N := fun k below =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left below d)
      (Nat.le_trans (Nat.le_of_eq (Nat.add_comm d _)) room)
  have given := givenFromWithin_of_stock_lt (T := T + d) (n := w) closed member
    (fun k below => by rw [Nat.add_assoc]; exact balances f member (d + k) (inside k below))
    (fun k below => by rw [Nat.add_assoc]; exact (consumes f member (d + k) (inside k below)).1)
    (fun k below => by
      rw [Nat.add_assoc]
      obtain ⟨_, present, takes⟩ := consumes f member (d + k) (inside k below)
      exact total_pos_of_mem (q := fun h => L.take (T + (d + k)) h (need f)) present takes)
    (keeps f member d (Nat.le_trans (Nat.le_of_eq (Nat.add_comm d w)) room))
  obtain ⟨k, below, g, listed, present, gives⟩ := given
  rw [Nat.add_assoc] at present gives
  have end_eq : t = T + (d + w) := by
    rw [← start, Nat.add_assoc, Nat.add_comm w d]
  have before : T + (d + k) < t := by
    rw [end_eq]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left below d) T
  refine ⟨g, d + k, inside k below, before, ?_,
    ⟨listed, member, before, rfl, need f, (consumes f member (d + k) (inside k below)).1, present,
      gives⟩, gives⟩
  rw [end_eq, Nat.add_assoc T (d + k)]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right d k) w) T

/-- **Feeding before has predecessors within every `w` steps of the stretch**: `fed_within_window`
read as `FiniteCycles.PredecessorsWithin`. -/
theorem predecessorsWithin_feedsBefore : PredecessorsWithin members (FeedsBefore L W members) T N w :=
  fun f member t late within =>
    match fed_within_window need closed balances consumes keeps f member t late within with
    | ⟨g, k, _, before, near, feeds, _⟩ => ⟨g, T + k, feeds.1, before, near, feeds⟩

/-- **What lasts lives from loops of feeding in time.** In a list closed under feeding whose
members each consume, at every step of a stretch, a required condition that balances there and
falls by less than `w` across any `w` steps of it, every member `f` at every step `t` from
`T + length · w` through `T + N` is the end of, or is reached by feeding before from the end of, a
loop in time of a member `g`, which starts at most `length · w` steps before `t` and ends by `t`.
The case of `FiniteCycles.returns_in_time` at feeding before. -/
theorem lasting_composition_loops_in_time :
    ∀ f ∈ members, ∀ t, T + members.length * w ≤ t → t ≤ T + N →
      ∃ g s s', g ∈ members ∧ t ≤ s + members.length * w ∧ s' ≤ t ∧
        LoopInTime L W members g s s' ∧ «所闭» (FeedsBefore L W members) (g, s') (f, t) :=
  fun _ member _ late within =>
    match returns_in_time (predecessorsWithin_feedsBefore need closed balances consumes keeps)
      member late within with
    | ⟨g, s, s', listed, early, _, ending, loop, onward⟩ => ⟨g, s, s', listed, early, ending, loop, onward⟩

/-- **A loop in time closes within the first `length · w` steps** of a stretch of at least that
length, where the list has a member: `lasting_composition_loops_in_time` at `t = T + length · w`.
At a later `t` the same theorem puts a loop within the `length · w` steps ending at `t`. -/
theorem loop_in_time_within {f : F} (member : f ∈ members) (room : members.length * w ≤ N) :
    ∃ g s s', T ≤ s ∧ s' ≤ T + members.length * w ∧ LoopInTime L W members g s s' :=
  match returns_within (predecessorsWithin_feedsBefore need closed balances consumes keeps) member
    room with
  | ⟨g, s, s', _, early, _, ending, loop⟩ => ⟨g, s, s', early, ending, loop⟩

/-- **Where no member gives to the condition it consumes, each member at each such step is, or is
reached from the end of, a loop in time each of whose links joins two distinct formations**; the
loop's first link leaves `g` for another formation. A member may still feed itself through another condition it requires.
The case of `FiniteCycles.returns_in_time` at feeding before between distinct formations. -/
theorem lasting_composition_plural_loops_in_time
    (noReturn : ∀ f ∈ members, ∀ k, k < N → L.give (T + k) f (need f) = 0) :
    let feeds := fun a b => a.1 ≠ b.1 ∧ FeedsBefore L W members a b
    ∀ f ∈ members, ∀ t, T + members.length * w ≤ t → t ≤ T + N →
      ∃ g s s', g ∈ members ∧ t ≤ s + members.length * w ∧ s < s' ∧ s' ≤ t ∧
        «及» feeds (g, s) (g, s') ∧ «所闭» feeds (g, s') (f, t) :=
  fun _ member _ late within =>
    returns_in_time (Q := fun a b => a.1 ≠ b.1 ∧ FeedsBefore L W members a b)
      (fun f member t late within =>
        match fed_within_window need closed balances consumes keeps f member t late within with
        | ⟨g, k, inside, before, near, feeds, gives⟩ =>
          ⟨g, T + k, feeds.1, before, near, fun same => by
            change g = f at same
            subst same
            exact Nat.lt_irrefl 0
              (Nat.lt_of_lt_of_le gives (Nat.le_of_eq (noReturn _ member k inside))), feeds⟩)
      member late within

/-- **Wholes close loops in time at their own scale, the bound counting the wholes.** Group the
members into wholes listed in `wholes`, each member's whole listed and each listed whole holding a
member. Every listed whole at every step `t` from `T + wholes.length · w` through `T + N` is the end
of, or is reached by wholes feeding before from the end of, a loop of wholes in time that starts at
most `wholes.length · w` steps before `t` and ends by `t`. Nothing is assumed at the scale of the
wholes: the members' premises and the grouping suffice (`PredecessorsWithin.regroup`). Listed
without repeats, the wholes are no more than the members (`FiniteCycles.groups_length_le`), so the
bound is at most the members'; for one whole it says only that some member is given to within every
`w` steps (`fed_within_window`). -/
theorem wholes_loops_in_time {D : Type} (q : F → D) {wholes : List D}
    (into : ∀ f, f ∈ members → q f ∈ wholes) (onto : ∀ d, d ∈ wholes → ∃ f, f ∈ members ∧ q f = d) :
    ∀ d ∈ wholes, ∀ t, T + wholes.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ wholes ∧ t ≤ s + wholes.length * w ∧ s' ≤ t ∧
        WholeLoopInTime L W members q e s s' ∧
          «所闭» (WholesFeedBefore L W members q) (e, s') (d, t) :=
  fun _ listed _ late within =>
    match returns_in_time ((predecessorsWithin_feedsBefore need closed balances consumes keeps).regroup
        q into onto) listed late within with
    | ⟨e, s, s', listed', early, _, ending, loop, onward⟩ =>
      ⟨e, s, s', listed', early, ending, loop, onward⟩

/-- **A loop of wholes in time closes within the first `wholes.length · w` steps** of a stretch of
at least that length, where `wholes` has a member. -/
theorem whole_loop_in_time_within {D : Type} (q : F → D) {wholes : List D}
    (into : ∀ f, f ∈ members → q f ∈ wholes) (onto : ∀ d, d ∈ wholes → ∃ f, f ∈ members ∧ q f = d)
    {d : D} (listed : d ∈ wholes) (room : wholes.length * w ≤ N) :
    ∃ e s s', T ≤ s ∧ s' ≤ T + wholes.length * w ∧ WholeLoopInTime L W members q e s s' :=
  match returns_within ((predecessorsWithin_feedsBefore need closed balances consumes keeps).regroup
      q into onto) listed room with
  | ⟨e, s, s', _, early, _, ending, loop⟩ => ⟨e, s, s', early, ending, loop⟩

/-- **Where no member gives, on the stretch, to the consumed condition `need f` of a member `f` of
its own whole (itself included), loops of wholes run between distinct wholes.** Every listed whole at
every step `t` from `T + wholes.length · w` through `T + N` is the end of, or is reached from the end
of, a loop of wholes in time each of whose links joins two distinct wholes, starting at most
`wholes.length · w` steps before `t` and ending by `t`. -/
theorem wholes_plural_loops_in_time {D : Type} (q : F → D) {wholes : List D}
    (into : ∀ f, f ∈ members → q f ∈ wholes) (onto : ∀ d, d ∈ wholes → ∃ f, f ∈ members ∧ q f = d)
    (noReturn : ∀ f ∈ members, ∀ g ∈ members, q g = q f → ∀ k, k < N →
      L.give (T + k) g (need f) = 0) :
    let feeds := fun a b : D × Nat => a.1 ≠ b.1 ∧ WholesFeedBefore L W members q a b
    ∀ d ∈ wholes, ∀ t, T + wholes.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ wholes ∧ t ≤ s + wholes.length * w ∧ s < s' ∧ s' ≤ t ∧
        «及» feeds (e, s) (e, s') ∧ «所闭» feeds (e, s') (d, t) :=
  fun _ listed _ late within =>
    returns_in_time (Q := fun a b : D × Nat => a.1 ≠ b.1 ∧ WholesFeedBefore L W members q a b)
      (fun d listed t late within =>
        match onto d listed with
        | ⟨f, member, named⟩ =>
          match fed_within_window need closed balances consumes keeps f member t late within with
          | ⟨g, k, inside, before, near, feeds, gives⟩ =>
            ⟨q g, T + k, into g feeds.1, before, near, ⟨fun same => by
              change q g = d at same
              exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le gives (Nat.le_of_eq
                (noReturn f member g feeds.1 (same.trans named.symm) k inside))),
              ⟨(g, T + k), (f, t), rfl, feeds, congrArg (fun z => (z, t)) named⟩⟩⟩)
      listed late within

omit closed in
/-- **The members' premises pass to the wholes' own flow.** Sum the flow along the grouping
(`Flow.wholes`, `Web.wholes`): the wholes listed without repeats in `ws`, every formation taking part
at each step of the stretch in a listed whole, each listed whole `d` holding a member `rep d` whose
consumed condition it is read to consume. Then on the wholes' own flow each listed whole's condition
balances (`Flow.wholes_balancesOn_iff`), is required, taken from and kept as its representative's is.
The members' closure is not used: every giver in the wholes' flow is a listed whole
(`Flow.wholes_fedClosed`); in its place every formation taking part is in a listed whole (`into`).
The members' other premises are used only at the representatives. -/
theorem wholes_flow_premises {D : Type} [DecidableEq D] (q : F → D) {ws : List D}
    (distinct : Distinct ws) (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (rep : D → F) (reps : ∀ d, d ∈ ws → rep d ∈ members ∧ q (rep d) = d) (fs : List F) :
    (∀ d ∈ ws, ∀ k, k < N → (L.wholes q ws).BalancesOn (W.wholes q fs) [need (rep d)] (T + k)) ∧
    (∀ d ∈ ws, ∀ k, k < N → (W.wholes q fs).requires (T + k) d (need (rep d)) ∧
      d ∈ (L.wholes q ws).present (T + k) ∧ 0 < (L.wholes q ws).take (T + k) d (need (rep d))) ∧
    (∀ d ∈ ws, ∀ k, k + w ≤ N → (W.wholes q fs).level (T + k) (need (rep d)) <
      (W.wholes q fs).level (T + k + w) (need (rep d)) + w) :=
  ⟨fun d listed k below => (wholes_at_member distinct (into k below) (reps d listed).2 listed
      (balances (rep d) (reps d listed).1 k below) (consumes (rep d) (reps d listed).1 k below)).1,
   fun d listed k below => (wholes_at_member distinct (into k below) (reps d listed).2 listed
      (balances (rep d) (reps d listed).1 k below) (consumes (rep d) (reps d listed).1 k below)).2,
   fun d listed k room => keeps (rep d) (reps d listed).1 k room⟩

omit closed in
/-- **The loops-in-time law holds for the wholes' own flow.** Under the premises of
`wholes_flow_premises`, every listed whole at every step `t` from `T + ws.length · w` through `T + N`
is the end of, or is reached by feeding before in that flow from the end of, a loop in time of the
wholes' flow that starts at most `ws.length · w` steps before `t` and ends by `t`. -/
theorem wholes_flow_loops_in_time {D : Type} [DecidableEq D] (q : F → D) {ws : List D}
    (distinct : Distinct ws) (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (rep : D → F) (reps : ∀ d, d ∈ ws → rep d ∈ members ∧ q (rep d) = d) (fs : List F) :
    ∀ d ∈ ws, ∀ t, T + ws.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * w ∧ s' ≤ t ∧
        LoopInTime (L.wholes q ws) (W.wholes q fs) ws e s s' ∧
          «所闭» (FeedsBefore (L.wholes q ws) (W.wholes q fs) ws) (e, s') (d, t) :=
  match wholes_flow_premises need balances consumes keeps q distinct into rep reps fs with
  | ⟨balanced, consuming, kept⟩ =>
    lasting_composition_loops_in_time (L := L.wholes q ws) (W := W.wholes q fs) (members := ws)
      (fun d => need (rep d)) Flow.wholes_fedClosed balanced consuming kept

omit closed in
/-- **Where no formation of a whole gives to the condition its representative consumes, the loops of
the wholes' own flow run between distinct wholes**: every listed whole at every such step is, or is
reached from the end of, a loop in time of the wholes' flow each of whose links joins two distinct
wholes (`lasting_composition_plural_loops_in_time` on that flow). -/
theorem wholes_flow_plural_loops_in_time {D : Type} [DecidableEq D] (q : F → D) {ws : List D}
    (distinct : Distinct ws) (into : ∀ k, k < N → ∀ f, f ∈ L.present (T + k) → q f ∈ ws)
    (rep : D → F) (reps : ∀ d, d ∈ ws → rep d ∈ members ∧ q (rep d) = d) (fs : List F)
    (noReturn : ∀ d ∈ ws, ∀ k, k < N → ∀ g, g ∈ L.present (T + k) → q g = d →
      L.give (T + k) g (need (rep d)) = 0) :
    let feeds := fun a b : D × Nat => a.1 ≠ b.1 ∧ FeedsBefore (L.wholes q ws) (W.wholes q fs) ws a b
    ∀ d ∈ ws, ∀ t, T + ws.length * w ≤ t → t ≤ T + N →
      ∃ e s s', e ∈ ws ∧ t ≤ s + ws.length * w ∧ s < s' ∧ s' ≤ t ∧
        «及» feeds (e, s) (e, s') ∧ «所闭» feeds (e, s') (d, t) :=
  match wholes_flow_premises need balances consumes keeps q distinct into rep reps fs with
  | ⟨balanced, consuming, kept⟩ =>
    lasting_composition_plural_loops_in_time (L := L.wholes q ws) (W := W.wholes q fs)
      (members := ws) (fun d => need (rep d)) Flow.wholes_fedClosed balanced consuming kept
      (fun d listed k below => Flow.wholes_give_eq_zero_iff.mpr
        (noReturn d listed k below))

end Window

section Fed

variable {T N w : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (requires : ∀ f ∈ members, ∀ k, k < N → W.requires (T + k) f (need f))

include closed requires

/-- **Fed within every `w` steps, a closed list has predecessors within every `w` steps.** Where in
every window of `w` steps of the stretch some formation taking part gives positively to the condition
each member requires, that giver is a member (by closure) feeding the member before the window's end.
No balance, uptake or capacity enters: the amount premises of `predecessorsWithin_feedsBefore` are one
way to meet the premise. -/
theorem predecessorsWithin_of_fed
    (fed : ∀ f ∈ members, ∀ k, k + w ≤ N →
      ∃ j, j < w ∧ ∃ g, g ∈ L.present (T + k + j) ∧ 0 < L.give (T + k + j) g (need f)) :
    PredecessorsWithin members (FeedsBefore L W members) T N w := by
  intro f member t late within
  obtain ⟨d, start⟩ := Nat.le.dest late
  have room : d + w ≤ N := by
    apply Naturals.le_of_add_le_add_left (k := T)
    rw [Nat.add_comm d w, ← Nat.add_assoc, start]
    exact within
  obtain ⟨j, below, g, present, gives⟩ := fed f member d room
  have inside : d + j < N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left below d) room
  have required : W.requires (T + d + j) f (need f) := by
    rw [Nat.add_assoc]; exact requires f member (d + j) inside
  have edge : L.FedBy W (f, T + d + j) (g, T + d + j) := ⟨rfl, need f, required, present, gives⟩
  have giver : g ∈ members := (giver_within closed member required present gives).1
  have before : T + d + j < t := by
    rw [← start, Nat.add_right_comm T w d]
    exact Nat.add_lt_add_left below (T + d)
  have near : t ≤ T + d + j + w := by
    rw [← start, Nat.add_right_comm T w d]
    exact Nat.add_le_add_right (Nat.le_add_right (T + d) j) w
  exact ⟨g, T + d + j, giver, before, near, ⟨giver, member, before, edge⟩⟩

/-- **Unfed or renewed.** In a list closed under feeding whose members each require a condition at
every step of a stretch, at every window size `w` one of two holds: some member's condition is given
nothing, by anything taking part, across some `w` steps of the stretch; or every member at every step
`t` from `T + length · w` through `T + N` is the end of, or is reached by feeding before from the end
of, a loop in time that starts at most `length · w` steps before `t` and ends by `t`. Which holds is
decided over the finitely many members, windows, steps and givers, with no excluded middle
(`Decided.exists_mem`, `Decided.exists_below`); the second side is `predecessorsWithin_of_fed` with
`FiniteCycles.returns_in_time`. Where the condition balances, an unfed member that consumes runs it
down by at least `w` (`unfed_runs_down`). At `w = 0` the first side holds wherever the list has a member. Each side
holds without the other (`fed_and_renewing`, `unfed_without_renewing`); they
are not shown to exclude each other. -/
theorem unfed_or_renewed (w : Nat) :
    (∃ f, f ∈ members ∧ ∃ k, k + w ≤ N ∧
      ∀ j, j < w → ∀ g, g ∈ L.present (T + k + j) → L.give (T + k + j) g (need f) = 0) ∨
    (∀ f ∈ members, ∀ t, T + members.length * w ≤ t → t ≤ T + N →
      ∃ g s s', g ∈ members ∧ t ≤ s + members.length * w ∧ s' ≤ t ∧
        LoopInTime L W members g s s' ∧ «所闭» (FeedsBefore L W members) (g, s') (f, t)) := by
  have decidedFed : ∀ f k, Decided (∃ j, 0 ≤ j ∧ j < w ∧
      ∃ g, g ∈ L.present (T + k + j) ∧ 0 < L.give (T + k + j) g (need f)) :=
    fun f k => Decided.exists_below fun j _ _ => Decided.exists_mem fun g _ =>
      Decidable.em (0 < L.give (T + k + j) g (need f))
  match Decided.exists_mem (l := members) (P := fun f => ∃ k, 0 ≤ k ∧ k < N + 1 ∧ (k + w ≤ N ∧
      ¬ ∃ j, 0 ≤ j ∧ j < w ∧ ∃ g, g ∈ L.present (T + k + j) ∧ 0 < L.give (T + k + j) g (need f)))
      (fun f _ => Decided.exists_below fun k _ _ =>
        match Nat.decLe (k + w) N, decidedFed f k with
        | isTrue room, .inr unfedHere => .inl ⟨room, unfedHere⟩
        | isTrue _, .inl fed => .inr fun ⟨_, unfedHere⟩ => unfedHere fed
        | isFalse late, _ => .inr fun ⟨room, _⟩ => late room) with
  | .inl ⟨f, member, k, _, _, room, unfed⟩ =>
    exact .inl ⟨f, member, k, room, fun j below g present =>
      match Nat.eq_zero_or_pos (L.give (T + k + j) g (need f)) with
      | .inl zero => zero
      | .inr positive => absurd ⟨j, Nat.zero_le j, below, g, present, positive⟩ unfed⟩
  | .inr absent =>
    refine .inr fun f member t late within =>
      match returns_in_time (predecessorsWithin_of_fed need closed requires fun f member k room =>
          match decidedFed f k with
          | .inl ⟨j, _, below, g, present, gives⟩ => ⟨j, below, g, present, gives⟩
          | .inr unfedHere => absurd ⟨f, member, k, Nat.zero_le k,
              Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right k w) room), room, unfedHere⟩ absent)
        member late within with
      | ⟨g, s, s', listed, early, _, ending, loop, onward⟩ =>
        ⟨g, s, s', listed, early, ending, loop, onward⟩

end Fed

/-- **An unfed member that consumes runs its condition down.** Where a member's condition balances and
is taken from positively at each of `w` steps, at which nothing taking part gives to it, its level
falls by at least `w` across them (`Flow.excess_bounded_at`). -/
theorem unfed_runs_down {c : C} {f : F} {T w : Nat}
    (balances : ∀ j, j < w → L.BalancesOn W [c] (T + j))
    (takes : ∀ j, j < w → f ∈ L.present (T + j) ∧ 0 < L.take (T + j) f c)
    (unfed : ∀ j, j < w → ∀ g, g ∈ L.present (T + j) → L.give (T + j) g c = 0) :
    W.level (T + w) c + w ≤ W.level T c :=
  Flow.excess_bounded_at w balances fun j below => by
    have none : L.given (T + j) c = 0 := total_eq_zero (unfed j below)
    rw [none]
    exact total_pos_of_mem (q := fun g => L.take (T + j) g c) (takes j below).1 (takes j below).2

/-- **Drawn down or renewed.** In a list closed under feeding whose members each consume, at every
step of a stretch, a required condition, at every window size `w` one of two holds: some member's
condition is drawn down across some `w` steps of the stretch, what is taken from it exceeding what is
given to it at each of them; or every member at every step `t` from `T + length · w` through `T + N`
is the end of, or is reached by feeding before from the end of, a loop in time that starts at most
`length · w` steps before `t` and ends by `t`. A condition given nothing while its member takes from
it is drawn down, so this follows from `unfed_or_renewed` and is its weaker form: an unfed window gives
a drawn-down one where members consume, not conversely. A certified drain is drawn down on its gated
steps before its deadline (`DrawGate.DrainedBy.drawn_down`); where the drained condition is a member's
consumed condition and a window of such steps lies in the stretch, that window witnesses the first
side, by the two statements, no theorem joining them. Where the condition balances, a drawn-down
window falls by at least its length (`Flow.excess_bounded_at`). -/
theorem drawn_down_or_renewed {T N : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (w : Nat) :
    (∃ f, f ∈ members ∧ ∃ k, k + w ≤ N ∧
      ∀ j, j < w → L.given (T + k + j) (need f) < L.taken (T + k + j) (need f)) ∨
    (∀ f ∈ members, ∀ t, T + members.length * w ≤ t → t ≤ T + N →
      ∃ g s s', g ∈ members ∧ t ≤ s + members.length * w ∧ s' ≤ t ∧
        LoopInTime L W members g s s' ∧ «所闭» (FeedsBefore L W members) (g, s') (f, t)) :=
  match unfed_or_renewed (T := T) (N := N) need closed (fun f member k below =>
      (consumes f member k below).1) w with
  | .inl ⟨f, member, k, room, unfed⟩ => .inl ⟨f, member, k, room, fun j below => by
      have inside : k + j < N := Nat.lt_of_lt_of_le (Nat.add_lt_add_left below k) room
      obtain ⟨_, present, takes⟩ := consumes f member (k + j) inside
      rw [← Nat.add_assoc] at present takes
      have none : L.given (T + k + j) (need f) = 0 := total_eq_zero (unfed j below)
      rw [none]
      exact total_pos_of_mem (q := fun g => L.take (T + k + j) g (need f)) present takes⟩
  | .inr renewed => .inr renewed

/-- **A capacity keeps every window.** A condition holding at most `cap` at the start of a window of
`cap + 1` steps falls by less than `cap + 1` across it. -/
theorem keeps_of_capped {T N cap : Nat} {need : F → C}
    (capped : ∀ f ∈ members, ∀ k, k < N → W.level (T + k) (need f) ≤ cap) :
    ∀ f ∈ members, ∀ k, k + (cap + 1) ≤ N →
      W.level (T + k) (need f) < W.level (T + k + (cap + 1)) (need f) + (cap + 1) :=
  fun f member k room =>
    Nat.lt_of_le_of_lt
      (capped f member k (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos cap)) room))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self cap) (Nat.le_add_left (cap + 1) _))

/-- **Under a capacity, a loop in time closes within the first `length · (cap + 1)` steps.** The
case of `loop_in_time_within` where each consumed condition holds at most `cap` throughout the
stretch (`keeps_of_capped`). -/
theorem loop_in_time_within_capacity {T N : Nat} (need : F → C) (cap : Nat)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (capped : ∀ f ∈ members, ∀ k, k < N → W.level (T + k) (need f) ≤ cap)
    {f : F} (member : f ∈ members) (room : members.length * (cap + 1) ≤ N) :
    ∃ g s s', T ≤ s ∧ s' ≤ T + members.length * (cap + 1) ∧ LoopInTime L W members g s s' :=
  loop_in_time_within need closed balances consumes (keeps_of_capped capped) member room

/-- **Renew or store.** In a list closed under feeding whose members each consume, at every step of a
stretch of `N` steps, a required condition that balances there, take any level `M`. Every member at
every step `t` from `T + length · (M + 1)` through `T + N` is the end of, or is reached by feeding
before from the end of, a loop in time that starts at most `length · (M + 1)` steps before `t` and
ends by `t`; or some member's consumed condition is given nothing across `M + 1` steps of the
`length · (M + 1)` steps before `t` (consecutive), and so falls by at least `M + 1` across them,
having stood above `M` at their start (a starting stock counts; no rise is proved). No capacity is assumed. It is the case of
`unfed_or_renewed` on that window, its unfed side read in levels by `unfed_runs_down`. -/
theorem renew_or_store {T N : Nat} (need : F → C) (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (M : Nat) :
    ∀ f ∈ members, ∀ t, T + members.length * (M + 1) ≤ t → t ≤ T + N →
      (∃ g, g ∈ members ∧ ∃ k, k + (M + 1) ≤ N ∧ t ≤ T + k + members.length * (M + 1) ∧
        T + k + (M + 1) ≤ t ∧
        (∀ j, j < M + 1 → ∀ h, h ∈ L.present (T + k + j) → L.give (T + k + j) h (need g) = 0) ∧
        W.level (T + k + (M + 1)) (need g) + (M + 1) ≤ W.level (T + k) (need g)) ∨
      ∃ g s s', g ∈ members ∧ t ≤ s + members.length * (M + 1) ∧ s' ≤ t ∧
        LoopInTime L W members g s s' ∧ «所闭» (FeedsBefore L W members) (g, s') (f, t) := by
  intro f member t late within
  obtain ⟨d, start⟩ := Nat.le.dest late
  have ending : T + d + members.length * (M + 1) = t := by
    rw [← start, Nat.add_right_comm]
  have room : d + members.length * (M + 1) ≤ N := by
    apply Naturals.le_of_add_le_add_left (k := T)
    rw [← Nat.add_assoc, ending]
    exact within
  have inside : ∀ j, j < members.length * (M + 1) → d + j < N := fun j below =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left below d) room
  have shifted : ∀ j, T + (d + j) = T + d + j := fun _ => (Nat.add_assoc _ _ _).symm
  match unfed_or_renewed (T := T + d) (N := members.length * (M + 1)) need closed
      (fun g listed j below => by
        rw [← shifted j]; exact (consumes g listed (d + j) (inside j below)).1) (M + 1) with
  | .inl ⟨g, listed, k, fits, unfed⟩ =>
    have near : ∀ j, j < M + 1 → d + (k + j) < N := fun j below =>
      inside _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left below k) fits)
    have at_ : ∀ j, T + d + k + j = T + (d + (k + j)) := fun j => by
      rw [Nat.add_assoc, Nat.add_assoc]
    have fall := unfed_runs_down (W := W) (T := T + d + k) (w := M + 1)
      (fun j below => by rw [at_ j]; exact balances g listed _ (near j below))
      (fun j below => by rw [at_ j]; exact (consumes g listed _ (near j below)).2) unfed
    refine .inl ⟨g, listed, d + k, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left fits d) room
    · rw [← ending, ← Nat.add_assoc T d k]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) _
    · rw [← Nat.add_assoc T d k, Nat.add_assoc (T + d) k (M + 1), ← ending]
      exact Nat.add_le_add_left fits _
    · rw [← Nat.add_assoc T d k]; exact unfed
    · rw [← Nat.add_assoc T d k]; exact fall
  | .inr renewed => exact .inr (renewed f member t (Nat.le_of_eq ending) (Nat.le_of_eq ending.symm))

/-- **Under a capacity that rises, the window at each step is set by the capacity at that step.** In a
list closed under feeding whose members each require, are present at and take from a balanced condition
at every step of the stretch, where each consumed level at each step is at most a non-decreasing `cap`
of that step, every member at every step `t` with `T + length · (cap t + 1) ≤ t ≤ T + N` is the end of,
or is reached by feeding before from the end of, a loop in time that starts at most
`length · (cap t + 1)` steps before `t` and ends by `t`: the unfed side of `renew_or_store` at
`M = cap t` would put a level above `cap t`. So loops close at each such step; which growth of `cap`
keeps that inequality from some step on is not stated as a theorem. At a constant `cap` and
`t = T + length · (cap + 1)` it gives `loop_in_time_within_capacity`. -/
theorem loops_in_time_under_rising_capacity {T N : Nat} (need : F → C)
    (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (cap : Nat → Nat) (rising : ∀ s s', s ≤ s' → cap s ≤ cap s')
    (capped : ∀ f ∈ members, ∀ k, k < N → W.level (T + k) (need f) ≤ cap (T + k)) :
    ∀ f ∈ members, ∀ t, T + members.length * (cap t + 1) ≤ t → t ≤ T + N →
      ∃ g s s', g ∈ members ∧ t ≤ s + members.length * (cap t + 1) ∧ s' ≤ t ∧
        LoopInTime L W members g s s' ∧ «所闭» (FeedsBefore L W members) (g, s') (f, t) :=
  fun f member t late within =>
    match renew_or_store need closed balances consumes (cap t) f member t late within with
    | .inl ⟨g, listed, k, fits, _, before, _, fall⟩ =>
      absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (cap t))
          (Nat.le_add_left (cap t + 1) _)) fall)
        (Nat.not_lt_of_ge (Nat.le_trans (capped g listed k
          (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) fits))
          (rising _ _ (Nat.le_trans (Nat.le_add_right _ _) before))))
    | .inr renewed => renewed

/-- **The steady pair closes a loop in time within every four steps.** Each of its two formations
takes its own condition at every step and gives to the other's; the condition stays at one, so
the capacity is one and `length · (cap + 1)` is four. -/
theorem steady_pair_loops_in_time (t : Nat) :
    ∃ g s s', t ≤ s ∧ s' ≤ t + 4 ∧ LoopInTime steadyFlow steadyWeb [true, false] g s s' := by
  obtain ⟨balances, _, _, closed, _, lives⟩ := pair_lasts_without_self_return
  exact loop_in_time_within_capacity (T := t) (N := 4) (fun f => f) 1 closed
    (fun f _ k _ => balances.on [f] (t + k))
    (fun f _ k _ => ⟨(lives (t + k) f).2.2.1, (lives (t + k) f).2.1, (lives (t + k) f).2.2.2.1⟩)
    (fun f _ k _ => Nat.le_of_eq (lives (t + k) f).2.2.2.2)
    (.head _) (Nat.le_refl _)

/-! ### Two formations that exchange once

Each starts with `stock` units of its own condition, takes one a step, and gives `gift` to the
other's condition across step `stock` only. -/

namespace ExchangeOnce

/-- The common level: `stock`, falling by one a step to zero at step `stock`; then `gift - 1`,
falling by one a step again. -/
def level (stock gift t : Nat) : Nat := if t ≤ stock then stock - t else stock + gift - t

/-- What each formation gives to the other's condition: `gift` across step `stock`, nothing
otherwise. -/
def pulse (stock gift t : Nat) : Nat := if t = stock then gift else 0

/-- Two formations, present at every step, each taking one unit of its own condition and giving
`pulse` to the other's. -/
def flow (stock gift : Nat) : Flow Bool Bool :=
  ⟨fun _ => [true, false], fun _ f c => if f = c then 1 else 0,
    fun t f c => if f = c then 0 else pulse stock gift t⟩

/-- Each formation requires its own condition at every step; both conditions stand at `level`. -/
def web (stock gift : Nat) : Web Bool Bool :=
  ⟨fun t _ => level stock gift t, fun _ _ => True, fun _ f c => c = f, fun _ _ _ => 1,
    fun _ _ _ => True⟩

theorem sub_succ_add_one {a t : Nat} (lt : t < a) : a - (t + 1) + 1 = a - t := by
  obtain ⟨r, start⟩ := Nat.le.dest lt
  subst start
  rw [Naturals.add_sub_cancel_left (t + 1) r, Nat.add_assoc t 1 r,
    Naturals.add_sub_cancel_left t (1 + r), Nat.add_comm r 1]

theorem level_step (stock gift t : Nat) (within : t < stock + gift) :
    level stock gift (t + 1) + 1 = level stock gift t + pulse stock gift t := by
  unfold level pulse
  match Nat.lt_or_ge t stock with
  | .inl before =>
    rw [if_pos (show t + 1 ≤ stock from before), if_pos (Nat.le_of_lt before),
      if_neg (Nat.ne_of_lt before)]
    exact sub_succ_add_one before
  | .inr after =>
    match Nat.eq_or_lt_of_le after with
    | .inl same =>
      subst same
      match gift, within with
      | 0, within => exact absurd within (Nat.lt_irrefl stock)
      | q + 1, _ =>
        rw [if_neg (show ¬ stock + 1 ≤ stock from Nat.not_succ_le_self stock),
          if_pos (Nat.le_refl stock), if_pos (Eq.refl stock), Nat.sub_self, Nat.zero_add,
          ← Nat.add_assoc, Naturals.succ_sub_succ, Naturals.add_sub_cancel_left]
    | .inr later =>
      rw [if_neg (Nat.not_le_of_gt (Nat.lt_succ_of_lt later)), if_neg (Nat.not_le_of_gt later),
        if_neg (Nat.ne_of_gt later)]
      exact sub_succ_add_one within

theorem level_le {stock gift cap : Nat} (low : stock ≤ cap) (small : gift ≤ cap + 1) (t : Nat) :
    level stock gift t ≤ cap := by
  unfold level
  match Nat.lt_or_ge stock t with
  | .inl after =>
    rw [if_neg (Nat.not_le_of_gt after)]
    obtain ⟨r, start⟩ := Nat.le.dest after
    subst start
    rw [← Naturals.sub_sub, Nat.succ_eq_add_one, ← Naturals.sub_sub, Naturals.add_sub_cancel_left]
    refine Nat.le_trans (Nat.sub_le _ r) ?_
    match gift, small with
    | 0, _ => exact Nat.zero_le cap
    | q + 1, small =>
      exact Nat.le_trans (Nat.le_of_eq (Naturals.add_sub_cancel q 1)) (Nat.le_of_succ_le_succ small)
  | .inr before =>
    rw [if_pos before]
    exact Nat.le_trans (Nat.sub_le stock t) low

theorem pulse_at {stock gift t : Nat} (positive : 0 < pulse stock gift t) : t = stock :=
  match Nat.decEq t stock with
  | .isTrue same => same
  | .isFalse other => absurd positive (by unfold pulse; rw [if_neg other]; exact Nat.lt_irrefl 0)

theorem taken_eq (stock gift t : Nat) (c : Bool) : (flow stock gift).taken t c = 1 := by
  cases c <;> rfl

theorem given_eq (stock gift t : Nat) (c : Bool) :
    (flow stock gift).given t c = pulse stock gift t := by
  cases c
  · rfl
  · exact Nat.zero_add _

theorem balances (stock gift t : Nat) (within : t < stock + gift) (c : Bool) :
    (flow stock gift).BalancesOn (web stock gift) [c] t := by
  intro d _
  show level stock gift (t + 1) + (flow stock gift).taken t d =
    level stock gift t + (flow stock gift).given t d
  rw [taken_eq, given_eq]
  exact level_step stock gift t within

/-- Each link of feeding before in the pair is at step `stock`, between the two formations. -/
theorem feedsBefore_at {stock gift : Nat} {a b : Bool × Nat}
    (step : FeedsBefore (flow stock gift) (web stock gift) [true, false] a b) :
    a.2 = stock ∧ a.1 ≠ b.1 := by
  obtain ⟨_, _, _, _, c, required, _, gives⟩ := step
  obtain ⟨f, s⟩ := a
  obtain ⟨g, u⟩ := b
  change c = g at required
  subst required
  change 0 < (if f = c then 0 else pulse stock gift s) at gives
  cases f <;> cases c <;> first
    | exact absurd gives (Nat.lt_irrefl 0)
    | exact ⟨pulse_at gives, fun same => Bool.noConfusion same⟩

end ExchangeOnce

open ExchangeOnce in
/-- **Two formations that exchange once meet the premises for `stock + gift` steps with no loop in
time.** In `ExchangeOnce` the two formations form a list closed under feeding; at every step of the
stretch each requires and takes one unit of its own condition, which balances, and gives nothing to
it; where `stock ≤ cap` and `gift ≤ cap + 1`, both conditions hold at most `cap` throughout; where the
gift is positive they feed each other with time collapsed; and no loop in time exists at any steps.
Support is not among these: at step `stock` both conditions stand at zero. At `stock = cap`,
`gift = cap + 1` the stretch is `2 · cap + 1` steps, one fewer than `loop_in_time_within_capacity`
asks at two members. At `stock = 0` it is `gift` steps for any `gift`; choosing `gift` above any
proposed bound, no bound in the members and their starting stocks holds without a capacity. -/
theorem exchange_once_without_loop_in_time (stock gift cap : Nat) (low : stock ≤ cap)
    (small : gift ≤ cap + 1) :
    (flow stock gift).FedClosed (web stock gift) (fun f => f ∈ [true, false]) ∧
    (∀ f ∈ [true, false], ∀ k, k < stock + gift →
      (flow stock gift).BalancesOn (web stock gift) [f] (0 + k)) ∧
    (∀ f ∈ [true, false], ∀ k, k < stock + gift →
      (web stock gift).requires (0 + k) f f ∧ f ∈ (flow stock gift).present (0 + k) ∧
        0 < (flow stock gift).take (0 + k) f f) ∧
    (∀ f ∈ [true, false], ∀ k, k < stock + gift → (web stock gift).level (0 + k) f ≤ cap) ∧
    (∀ f ∈ [true, false], ∀ k, k < stock + gift → (flow stock gift).give (0 + k) f f = 0) ∧
    (0 < gift → Feeds (flow stock gift) (web stock gift) true false ∧
      Feeds (flow stock gift) (web stock gift) false true) ∧
    ¬ ∃ g s s', LoopInTime (flow stock gift) (web stock gift) [true, false] g s s' := by
  have member : ∀ g : Bool, g ∈ [true, false]
    | true => .head _
    | false => .tail _ (.head _)
  have pulsed : pulse stock gift stock = gift := by unfold pulse; rw [if_pos (Eq.refl stock)]
  refine ⟨fun _ f _ _ => member f, fun f _ k within => balances stock gift (0 + k) (by
      rw [Nat.zero_add]; exact within) f,
    fun f _ k _ => ⟨rfl, member f, by cases f <;> exact Nat.zero_lt_one⟩,
    fun _ _ k _ => level_le low small (0 + k), fun f _ _ _ => by cases f <;> rfl,
    fun positive => ⟨⟨stock, rfl, false, rfl, member true,
        by show 0 < pulse stock gift stock; rw [pulsed]; exact positive⟩,
      ⟨stock, rfl, true, rfl, member false,
        by show 0 < pulse stock gift stock; rw [pulsed]; exact positive⟩⟩, ?_⟩
  intro ⟨g, s, s', loop⟩
  cases loop with
  | one step => exact (feedsBefore_at step).2 rfl
  | more step rest =>
    obtain ⟨_, next⟩ := «及之首步» rest
    exact Nat.lt_irrefl stock (Nat.lt_of_le_of_lt (Nat.le_of_eq (feedsBefore_at step).1.symm)
      (Nat.lt_of_lt_of_le step.2.2.1 (Nat.le_of_eq (feedsBefore_at next).1)))

open ExchangeOnce in
/-- **A whole closes a loop in time that none of its parts is on.** Read as one whole, the two
formations of `ExchangeOnce` with a positive gift close a loop of the whole in time at step `stock`,
of one link: one member's gift there feeds the other, a member of the same whole
(`FeedsBefore.whole_loop`). No loop in time of members exists at all
(`exchange_once_without_loop_in_time`). So a loop in time of a whole need not lift to its members
where they are merged; where they are kept apart it does (`WholeLoopInTime.lift`). -/
theorem exchange_once_whole_loop (stock gift : Nat) (positive : 0 < gift) :
    WholeLoopInTime (flow stock gift) (web stock gift) [true, false] (fun _ => ()) () stock
        (stock + 1) ∧
      ¬ ∃ g s s', LoopInTime (flow stock gift) (web stock gift) [true, false] g s s' := by
  have gives : 0 < (flow stock gift).give stock true false := by
    show 0 < pulse stock gift stock
    unfold pulse
    rw [if_pos (Eq.refl stock)]
    exact positive
  exact ⟨FeedsBefore.whole_loop (fun _ => ()) (a := (true, stock)) (b := (false, stock + 1))
      ⟨.head _, .tail _ (.head _), Nat.lt_succ_self stock, rfl, false, rfl, .head _, gives⟩ rfl,
    (exchange_once_without_loop_in_time stock gift (stock + gift) (Nat.le_add_right stock gift)
      (Nat.le_trans (Nat.le_add_left gift stock) (Nat.le_succ _))).2.2.2.2.2.2⟩

/-- **Renewing without running down.** In the steady pair, at window size one, no member's
condition goes unfed at any step: its level stays at one while it is taken from, so it is given to.
So the first side of `unfed_or_renewed` fails at every stretch, and the second holds there. -/
theorem fed_and_renewing (T N : Nat) :
    (¬ ∃ f, f ∈ [true, false] ∧ ∃ k, k + 1 ≤ N ∧ ∀ j, j < 1 → ∀ g,
      g ∈ steadyFlow.present (T + k + j) → steadyFlow.give (T + k + j) g f = 0) ∧
    (∀ f ∈ [true, false], ∀ t, T + [true, false].length * 1 ≤ t → t ≤ T + N →
      ∃ g s s', g ∈ [true, false] ∧ t ≤ s + [true, false].length * 1 ∧ s' ≤ t ∧
        LoopInTime steadyFlow steadyWeb [true, false] g s s' ∧
          «所闭» (FeedsBefore steadyFlow steadyWeb [true, false]) (g, s') (f, t)) := by
  obtain ⟨balances, _, _, closed, _, lives⟩ := pair_lasts_without_self_return
  have fedAlways : ¬ ∃ f, f ∈ [true, false] ∧ ∃ k, k + 1 ≤ N ∧ ∀ j, j < 1 → ∀ g,
      g ∈ steadyFlow.present (T + k + j) → steadyFlow.give (T + k + j) g f = 0 := by
    intro ⟨f, _, k, _, unfed⟩
    have balance := balances (T + k + 0) f
    rw [(lives (T + k + 0 + 1) f).2.2.2.2, (lives (T + k + 0) f).2.2.2.2] at balance
    have taken : 0 < steadyFlow.taken (T + k + 0) f :=
      total_pos_of_mem (q := fun g => steadyFlow.take (T + k + 0) g f) (lives (T + k + 0) f).2.1
        (lives (T + k + 0) f).2.2.2.1
    have given : 0 < steadyFlow.given (T + k + 0) f :=
      Nat.lt_of_lt_of_le taken (Nat.le_of_eq (Naturals.add_left_cancel balance))
    obtain ⟨g, present, gives⟩ := total_pos _ given
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le gives (Nat.le_of_eq (unfed 0 Nat.zero_lt_one g present)))
  exact ⟨fedAlways, (unfed_or_renewed (T := T) (N := N) (fun f => f) closed
    (fun f _ k _ => (lives (T + k) f).2.2.1) 1).resolve_left fedAlways⟩

open ExchangeOnce in
/-- **Running down without renewing.** Two formations that exchange two units once, at step zero,
from empty conditions, form a list closed under feeding whose members require their conditions at
both steps of the stretch; at step one nothing is given to the first's condition, so the first side
of `unfed_or_renewed` holds at window size one; and no loop in time exists at any steps, so the
second side fails. -/
theorem unfed_without_renewing :
    (flow 0 2).FedClosed (web 0 2) (fun f => f ∈ [true, false]) ∧
    (∀ f ∈ [true, false], ∀ k, k < 2 → (web 0 2).requires (0 + k) f f) ∧
    (∃ f, f ∈ [true, false] ∧ ∃ k, k + 1 ≤ 2 ∧ ∀ j, j < 1 → ∀ g,
      g ∈ (flow 0 2).present (0 + k + j) → (flow 0 2).give (0 + k + j) g f = 0) ∧
    ¬ (∀ f ∈ [true, false], ∀ t, 0 + [true, false].length * 1 ≤ t → t ≤ 0 + 2 →
      ∃ g s s', g ∈ [true, false] ∧ t ≤ s + [true, false].length * 1 ∧ s' ≤ t ∧
        LoopInTime (flow 0 2) (web 0 2) [true, false] g s s' ∧
          «所闭» (FeedsBefore (flow 0 2) (web 0 2) [true, false]) (g, s') (f, t)) := by
  obtain ⟨closed, _, consumes, _, _, _, noLoop⟩ :=
    exchange_once_without_loop_in_time 0 2 1 (Nat.zero_le 1) (Nat.le_refl 2)
  refine ⟨closed, fun f member k below => (consumes f member k below).1,
    ⟨true, .head _, 1, Nat.le_refl 2, fun j below g _ => ?_⟩, fun renewed => ?_⟩
  · have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ below)
    subst zero
    cases g <;> rfl
  · obtain ⟨g, s, s', _, _, _, loop, _⟩ := renewed true (.head _) 2 (by decide) (by decide)
    exact noLoop ⟨g, s, s', loop⟩

/-! ### Two wholes whose loop is no loop of members -/

namespace TwoWholes

/-- Four formations: `a₁`, `a₂` of one whole and `b₁`, `b₂` of another. -/
inductive Four
  | a₁ | a₂ | b₁ | b₂

/-- A value for each of the four. -/
def Four.pick {α : Type} (a₁ a₂ b₁ b₂ : α) : Four → α
  | .a₁ => a₁
  | .a₂ => a₂
  | .b₁ => b₁
  | .b₂ => b₂

/-- `a₁` gives one unit to `b₁`'s condition at step zero and `b₂` one unit to `a₂`'s at step one;
nothing else is given or taken. -/
def flow : Flow Four Four :=
  ⟨fun _ => [.a₁, .a₂, .b₁, .b₂], fun _ _ _ => 0, fun t f c =>
    f.pick (c.pick 0 0 (if t = 0 then 1 else 0) 0) 0 0 (c.pick 0 (if t = 1 then 1 else 0) 0 0)⟩

/-- Each formation requires its own condition. -/
def web : Web Four Four :=
  ⟨fun _ _ => 0, fun _ _ => True, fun _ f c => c = f, fun _ _ _ => 0, fun _ _ _ => True⟩

/-- The grouping: the `a`s into `true`, the `b`s into `false`. -/
def whole : Four → Bool
  | .a₁ | .a₂ => true
  | .b₁ | .b₂ => false

/-- All four, listed. -/
def all : List Four := [.a₁, .a₂, .b₁, .b₂]

theorem listed : ∀ f : Four, f ∈ all
  | .a₁ => .head _
  | .a₂ => .tail _ (.head _)
  | .b₁ => .tail _ (.tail _ (.head _))
  | .b₂ => .tail _ (.tail _ (.tail _ (.head _)))

theorem at_step {s n : Nat} (positive : 0 < if s = n then 1 else 0) : s = n :=
  match Nat.decEq s n with
  | .isTrue same => same
  | .isFalse other => absurd positive (by rw [if_neg other]; exact Nat.lt_irrefl 0)

/-- Each link of feeding before here is `a₁` at step zero to `b₁`, or `b₂` at step one to `a₂`. -/
theorem link {a b : Four × Nat} (step : FeedsBefore flow web all a b) :
    (a = (.a₁, 0) ∧ b.1 = .b₁) ∨ (a = (.b₂, 1) ∧ b.1 = .a₂) := by
  obtain ⟨_, _, _, _, c, required, _, gives⟩ := step
  obtain ⟨f, s⟩ := a
  obtain ⟨g, u⟩ := b
  change c = g at required
  subst required
  cases f <;> cases c <;> first
    | exact absurd gives (Nat.lt_irrefl 0)
    | exact .inl ⟨congrArg (Prod.mk Four.a₁) (at_step gives), rfl⟩
    | exact .inr ⟨congrArg (Prod.mk Four.b₂) (at_step gives), rfl⟩

end TwoWholes

open TwoWholes in
/-- **A loop between two distinct wholes can be no loop of members.** `a₁` feeds `b₁` at step zero
and `b₂` feeds `a₂` at step one: the whole of the `a`s feeds the whole of the `b`s, which feeds it
back later, a loop of wholes in time each of whose links joins distinct wholes. No loop in time of
members exists, since `b₁` and `a₂` never give: the handoff inside the `b`s, from `b₁` fed to `b₂`
giving, is what the loop of wholes does not trace. `WholeLoopInTime.lift` needs members kept apart;
here each whole holds two. The witness is of the relations only: nothing is taken and the two
conditions given to do not balance, so it does not meet the balance and uptake premises of the
loops-in-time theorems. -/
theorem two_wholes_loop_without_member_loop :
    «及» (fun a b : Bool × Nat => a.1 ≠ b.1 ∧ WholesFeedBefore flow web all whole a b)
        (true, 0) (true, 2) ∧
      ¬ ∃ g s s', LoopInTime flow web all g s s' := by
  have first : 0 < flow.give 0 .a₁ .b₁ := by
    show 0 < (if (0 : Nat) = 0 then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one
  have second : 0 < flow.give 1 .b₂ .a₂ := by
    show 0 < (if (1 : Nat) = 1 then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one
  refine ⟨.more ⟨fun same => Bool.noConfusion same, (.a₁, 0), (.b₁, 1), rfl,
      ⟨listed _, listed _, Nat.zero_lt_one, rfl, .b₁, rfl, listed _, first⟩, rfl⟩
    (.one ⟨fun same => Bool.noConfusion same, (.b₂, 1), (.a₂, 2), rfl,
      ⟨listed _, listed _, Nat.lt_succ_self 1, rfl, .a₂, rfl, listed _, second⟩, rfl⟩), ?_⟩
  intro ⟨g, s, s', loop⟩
  cases loop with
  | one step =>
    match link step with
    | .inl ⟨start, ended⟩ =>
      exact nomatch ((congrArg Prod.fst start).symm.trans ended : Four.a₁ = Four.b₁)
    | .inr ⟨start, ended⟩ =>
      exact nomatch ((congrArg Prod.fst start).symm.trans ended : Four.b₂ = Four.a₂)
  | more step rest =>
    obtain ⟨_, next⟩ := «及之首步» rest
    match link step, link next with
    | .inl ⟨_, ended⟩, .inl ⟨start, _⟩ =>
      exact nomatch (ended.symm.trans (congrArg Prod.fst start) : Four.b₁ = Four.a₁)
    | .inl ⟨_, ended⟩, .inr ⟨start, _⟩ =>
      exact nomatch (ended.symm.trans (congrArg Prod.fst start) : Four.b₁ = Four.b₂)
    | .inr ⟨_, ended⟩, .inl ⟨start, _⟩ =>
      exact nomatch (ended.symm.trans (congrArg Prod.fst start) : Four.a₂ = Four.a₁)
    | .inr ⟨_, ended⟩, .inr ⟨start, _⟩ =>
      exact nomatch (ended.symm.trans (congrArg Prod.fst start) : Four.a₂ = Four.b₂)

/-! ### Two pairs that last apart -/

namespace TwoPairs

/-- Four formations in two pairs, `(p, m)` the member `m` of pair `p`. -/
def all : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

theorem listed : ∀ f : Bool × Bool, f ∈ all
  | (true, true) => .head _
  | (true, false) => .tail _ (.head _)
  | (false, true) => .tail _ (.tail _ (.head _))
  | (false, false) => .tail _ (.tail _ (.tail _ (.head _)))

/-- The other member of the same pair. -/
def partner (f : Bool × Bool) : Bool × Bool := (f.1, !f.2)

/-- Each formation takes one unit of its own condition and gives one to its partner's, at every
step. -/
def flow : Flow (Bool × Bool) (Bool × Bool) :=
  ⟨fun _ => all, fun _ f c => if c = f then 1 else 0, fun _ f c => if c = partner f then 1 else 0⟩

/-- Each formation requires its own condition, which stands at one. -/
def web : Web (Bool × Bool) (Bool × Bool) :=
  ⟨fun _ _ => 1, fun _ _ => True, fun _ f c => c = f, fun _ _ _ => 1, fun _ _ _ => True⟩

theorem amounts (t : Nat) : ∀ c, flow.taken t c = 1 ∧ flow.given t c = 1
  | (true, true) => ⟨rfl, rfl⟩
  | (true, false) => ⟨rfl, rfl⟩
  | (false, true) => ⟨rfl, rfl⟩
  | (false, false) => ⟨rfl, rfl⟩

/-- Each pair's region is closed under feeding: whatever gives to a condition a member of the pair
requires is of the pair. -/
theorem pair_closed (p : Bool) : ClosedUnder (flow.FedFrom web) (fun x : Bool × Bool => x.1 = p) := by
  intro x y inside ⟨t, _, c, required, _, gives⟩
  change c = x at required
  subst required
  change 0 < (if c = partner y then 1 else 0) at gives
  match decEq c (partner y) with
  | isTrue same => exact (congrArg Prod.fst same).symm.trans inside
  | isFalse other => rw [if_neg other] at gives; exact absurd gives (Nat.lt_irrefl 0)

end TwoPairs

open TwoPairs in
/-- **Loops do not make a composition one.** Two pairs, each member taking one unit of its own
condition and giving one to its partner's at every step, form a list closed under feeding that
balances, consumes at every step and holds each condition at one: from every start they meet the
premises of the capacity form at capacity one (`loop_in_time_within_capacity`, window two) on every
stretch of eight steps or more, and all but its length on every stretch. Yet the pairs are apart: no
member of one pair lies within the feeding closure of a member of the other, and no formation feeds a
member of each. A shared required condition gives a
common feeder (`shared_need_common_feeder`). -/
theorem two_pairs_last_apart :
    flow.FedClosed web (fun f => f ∈ all) ∧ (∀ t c, flow.BalancesOn web [c] t) ∧
    (∀ t f, web.requires t f f ∧ f ∈ flow.present t ∧ 0 < flow.take t f f) ∧
    (∀ t f, web.level t f ≤ 1) ∧
    (∀ f g : Bool × Bool, f.1 ≠ g.1 → ¬ flow.WithinFeeding web f g) ∧
    (∀ f h : Bool × Bool, f.1 ≠ h.1 → ¬ ∃ g, Feeds flow web g f ∧ Feeds flow web g h) := by
  refine ⟨fun _ f _ _ => listed f, fun t c d _ => ?_, fun t f => ⟨rfl, listed f, ?_⟩,
    fun _ _ => Nat.le_refl 1, fun f g apart within => apart (within _ (pair_closed f.1) rfl).symm,
    fun f h apart ⟨g, first, second⟩ =>
      apart ((pair_closed f.1 f g rfl first).symm.trans (pair_closed h.1 h g rfl second))⟩
  · show 1 + flow.taken t d = 1 + flow.given t d
    rw [(TwoPairs.amounts t d).1, (TwoPairs.amounts t d).2]
  · show 0 < (if f = f then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one

/-! ### What a capacity does and does not do -/

namespace Growing

/-- Two formations, each taking one unit of its own condition and giving two to the other's at
every step. -/
def flow : Flow Bool Bool :=
  ⟨fun _ => [true, false], fun _ f c => if c = f then 1 else 0, fun _ f c => if c = f then 0 else 2⟩

/-- Each requires its own condition; both conditions stand at one more than the step. -/
def web : Web Bool Bool :=
  ⟨fun t _ => t + 1, fun _ _ => True, fun _ f c => c = f, fun _ _ _ => 1, fun _ _ _ => True⟩

theorem amounts (t : Nat) : ∀ c, flow.taken t c = 1 ∧ flow.given t c = 2
  | true => ⟨rfl, rfl⟩
  | false => ⟨rfl, rfl⟩

theorem member : ∀ f : Bool, f ∈ [true, false]
  | true => .head _
  | false => .tail _ (.head _)

theorem feedsBefore (s : Nat) (f : Bool) :
    FeedsBefore flow web [true, false] (f, s) (!f, s + 1) := by
  refine ⟨member f, member (!f), Nat.lt_succ_self s, rfl, !f, rfl, member f, ?_⟩
  cases f <;> exact Nat.zero_lt_two

end Growing

open Growing in
/-- **A loop does not keep a capacity.** Two formations, each taking one unit of its own condition and
giving two to the other's at every step, form a list closed under feeding that balances and consumes
at every step and closes a loop in time from every step, two steps later; yet both conditions rise
past every bound. So the loop law asks no capacity of what it finds, and a loop need keep none: what a
capacity does is force the loop (`keeps_of_capped`, `fed_within_window`), and no net gain keeps one
(`levels_kept_of_no_gain`). -/
theorem loop_without_capacity :
    flow.FedClosed web (fun f => f ∈ [true, false]) ∧ (∀ t c, flow.BalancesOn web [c] t) ∧
    (∀ t f, web.requires t f f ∧ f ∈ flow.present t ∧ 0 < flow.take t f f) ∧
    (∀ s, LoopInTime flow web [true, false] true s (s + 2)) ∧
    ∀ cap c, ∃ t, cap < web.level t c := by
  refine ⟨fun _ f _ _ => member f, fun t c d _ => ?_, fun t f => ⟨rfl, member f, ?_⟩,
    fun s => .more (feedsBefore s true) (.one (feedsBefore (s + 1) false)),
    fun cap _ => ⟨cap, Nat.lt_succ_self cap⟩⟩
  · show t + 1 + 1 + flow.taken t d = t + 1 + flow.given t d
    rw [(Growing.amounts t d).1, (Growing.amounts t d).2]
  · show 0 < (if f = f then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one

/-- **No net gain keeps the starting stock as a capacity.** Where a condition balances and is given no
more than is taken from it at each of `n` steps, its level never rises above its start: the case of
`Flow.held_below_within` at the bound one above the starting level. -/
theorem levels_kept_of_no_gain {L : Flow F C} {W : Web F C} {c : C} {T n : Nat}
    (balances : ∀ k, k < n → L.BalancesOn W [c] (T + k))
    (noGain : ∀ k, k < n → L.given (T + k) c ≤ L.taken (T + k) c) :
    ∀ k, k ≤ n → W.level (T + k) c ≤ W.level T c :=
  have inside : ∀ {k t : Nat}, T + k = t → t < T + n → k < n := fun {k t} start late =>
    Naturals.le_of_add_le_add_left (k := T)
      (show T + (k + 1) ≤ T + n by rw [← Nat.add_assoc, start]; exact late)
  Flow.held_below_within (m := W.level T c + 1) (N := n)
    (fun t early late => match Nat.le.dest early with
      | ⟨k, start⟩ => by rw [← start]; exact balances k (inside start late))
    (fun t early late _ => match Nat.le.dest early with
      | ⟨k, start⟩ => by rw [← start]; exact noGain k (inside start late))
    (Nat.lt_succ_self _)

/-- **With no net gain, a composition closes loops within its own stock.** In a list closed under
feeding whose members consume, at every step of a stretch, a required condition that balances there,
is given no more than is taken from it, and starts at most at `S`, a loop in time closes within the
first `length · (S + 1)` steps, where the list has a member and the stretch is that long: the
starting stock is a capacity the composition keeps (`levels_kept_of_no_gain`,
`loop_in_time_within_capacity`). Without the no-gain premise no such bound holds: the pair that
exchanges once meets every other premise at `S = stock` on `stock + gift` steps with no loop, and its
gift may exceed the one unit taken (`exchange_once_without_loop_in_time`; by the two statements). -/
theorem loop_in_time_within_of_no_gain {L : Flow F C} {W : Web F C} {members : List F} {T N S : Nat}
    (need : F → C) (closed : L.FedClosed W (fun f => f ∈ members))
    (balances : ∀ f ∈ members, ∀ k, k < N → L.BalancesOn W [need f] (T + k))
    (consumes : ∀ f ∈ members, ∀ k, k < N →
      W.requires (T + k) f (need f) ∧ f ∈ L.present (T + k) ∧ 0 < L.take (T + k) f (need f))
    (noGain : ∀ f ∈ members, ∀ k, k < N → L.given (T + k) (need f) ≤ L.taken (T + k) (need f))
    (start : ∀ f ∈ members, W.level T (need f) ≤ S)
    {f : F} (member : f ∈ members) (room : members.length * (S + 1) ≤ N) :
    ∃ g s s', T ≤ s ∧ s' ≤ T + members.length * (S + 1) ∧ LoopInTime L W members g s s' :=
  loop_in_time_within_capacity need S closed balances consumes
    (fun g inside k below => Nat.le_trans
      (levels_kept_of_no_gain (balances g inside) (noGain g inside) k (Nat.le_of_lt below))
      (start g inside))
    member room

/-! ### A rotation: the bound attained for every number of members, and of wholes -/

namespace Rotation

/-- Steps since the last refill: zero, one, …, `cap`, then zero again: the step modulo `cap + 1` on
the core's Euclidean clock (`UnifiedDrawdown.cycleRem`). -/
def phase (cap t : Nat) : Nat := UnifiedDrawdown.cycleRem (cap + 1) t

/-- Refills before step `t`: how many times the phase has come round, the step divided by `cap + 1`
(`UnifiedDrawdown.cyclePair`). -/
def refills (cap t : Nat) : Nat := (UnifiedDrawdown.cyclePair (cap + 1) t).1

theorem phase_le (cap t : Nat) : phase cap t ≤ cap :=
  Nat.le_of_lt_succ (UnifiedDrawdown.cyclePair_spec (cap + 1) (Nat.succ_pos cap) t).2

/-- **The clock.** Every step is so many whole rounds of `cap + 1` steps and the phase
(`UnifiedDrawdown.cyclePair_spec`). -/
theorem clock (cap t : Nat) : t = refills cap t * (cap + 1) + phase cap t := by
  rw [Nat.mul_comm]
  exact (UnifiedDrawdown.cyclePair_spec (cap + 1) (Nat.succ_pos cap) t).1.symm

/-- The phase counts up to `cap`, then returns to zero. -/
theorem phase_succ (cap t : Nat) :
    phase cap (t + 1) = if phase cap t = cap then 0 else phase cap t + 1 := by
  have low := phase_le cap t
  unfold phase UnifiedDrawdown.cycleRem at *
  dsimp only [UnifiedDrawdown.cyclePair]
  cases hb : Nat.blt ((UnifiedDrawdown.cyclePair (cap + 1) t).2 + 1) (cap + 1) with
  | true =>
    dsimp only
    rw [if_neg (Nat.ne_of_lt (Nat.lt_of_succ_lt_succ (CoreHelpers.natBlt_true_iff.mp hb)))]
  | false =>
    dsimp only
    rw [if_pos (Nat.le_antisymm low (Nat.le_of_succ_le_succ (CoreHelpers.natBlt_false_iff.mp hb)))]

/-- Refill steps come in order of their counts. -/
theorem refills_lt {cap s u : Nat} (before : s < u) (atS : phase cap s = cap)
    (atU : phase cap u = cap) : refills cap s < refills cap u :=
  Nat.lt_of_not_le fun le => Nat.lt_irrefl s (Nat.lt_of_lt_of_le before (by
    rw [clock cap u, clock cap s, atS, atU]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (cap + 1) le) cap))

/-- Before the stretch of `E · (cap + 1) - 1` steps ends, a refill step has count below `E - 1`. -/
theorem refills_bound {E cap t : Nat} (within : t + 1 < E * (cap + 1)) (at_ : phase cap t = cap) :
    refills cap t + 1 < E := by
  apply Naturals.lt_of_mul_lt_mul_right (v := cap + 1)
  rw [Nat.succ_mul]
  have round := clock cap t
  rw [at_] at round
  have : t + 1 = refills cap t * (cap + 1) + (cap + 1) :=
    (congrArg (· + 1) round).trans (Nat.add_assoc _ _ _)
  rw [← this]
  exact within

/-- The member feeding condition `c`: the one before it round the circle of `n`. -/
def prev (n c : Nat) : Nat := if c = 0 then n - 1 else c - 1

/-- What a member gives across a refill step: `cap + 1` while fewer than `E - 1` refills are done. -/
def pulse (E cap t : Nat) : Nat := if phase cap t = cap ∧ refills cap t + 1 < E then cap + 1 else 0

/-- `n` formations grouped by `q` into wholes round a circle of `k`, each taking one unit of its own
condition at every step; the head of each whole (`head`) gives `pulse E cap` to the condition of every
formation of the next whole round the circle, all at the same steps. With `q` and `head` the identity
and `k = n` it is a circle of `n` formations, each giving to the next one's condition. -/
def flow (n k : Nat) (q head : Nat → Nat) (E cap : Nat) : Flow Nat Nat :=
  ⟨fun _ => Undecided.upto n, fun _ j c => if c = j then 1 else 0,
    fun t j c => if head (prev k (q c)) = j then pulse E cap t else 0⟩

/-- Each formation requires its own condition; every condition stands at `cap` less the phase. -/
def web (cap : Nat) : Web Nat Nat :=
  ⟨fun t _ => cap - phase cap t, fun _ _ => True, fun _ j c => c = j, fun _ _ _ => 1,
    fun _ _ _ => True⟩

theorem prev_lt {n c : Nat} (inside : c < n) : prev n c < n := by
  unfold prev
  match Nat.decEq c 0 with
  | isTrue zero =>
    rw [if_pos zero]
    exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le c) inside) Nat.zero_lt_one
  | isFalse other =>
    rw [if_neg other]
    exact Nat.lt_of_le_of_lt (Nat.sub_le c 1) inside

theorem prev_cases {n x y : Nat} (pos : 0 < n) (fed : prev n y = x) :
    (y = 0 ∧ x + 1 = n) ∨ y = x + 1 := by
  unfold prev at fed
  match Nat.decEq y 0 with
  | isTrue zero =>
    rw [if_pos zero] at fed
    subst fed
    exact .inl ⟨zero, Naturals.sub_add_cancel pos⟩
  | isFalse other =>
    rw [if_neg other] at fed
    subst fed
    exact .inr (Naturals.sub_add_cancel (Nat.pos_of_ne_zero other)).symm

theorem prev_of {n x y : Nat} : (y = 0 ∧ x + 1 = n) ∨ y = x + 1 → prev n y = x
  | .inl ⟨zero, wrap⟩ => by
    unfold prev
    rw [if_pos zero, ← wrap, Naturals.add_sub_cancel]
  | .inr next => by
    unfold prev
    rw [if_neg (next ▸ Naturals.succ_ne_zero x), next, Naturals.add_sub_cancel]

/-- **A step round a circle of `k`**: from place `a.1`, at a refill step `a.2` with fewer than
`E - 1` refills done, to the next place `b.1` on the circle, at a later step `b.2`. -/
def Step (k E cap : Nat) (a b : Nat × Nat) : Prop :=
  a.1 < k ∧ b.1 < k ∧ prev k b.1 = a.1 ∧ a.2 < b.2 ∧ phase cap a.2 = cap ∧ refills cap a.2 + 1 < E

/-- **Along a chain of steps, a place moves one round the circle per refill.** Where `a` reaches
`b` by steps round a circle of `k` with `E ≤ k`, `a.2` is a refill step, and for some `m > 0` (the number of
steps, in the proof) `refills + m < E` and `b.1` sits `m` places after `a.1`, wrapping round at most
once, as `E ≤ k` allows. -/
theorem chain {k E cap : Nat} (few : E ≤ k) : ∀ {a b : Nat × Nat}, «及» (Step k E cap) a b →
    a.1 < k ∧ phase cap a.2 = cap ∧
      ∃ m, 0 < m ∧ refills cap a.2 + m < E ∧ (b.1 = a.1 + m ∨ b.1 + k = a.1 + m) := by
  intro a b reach
  induction reach with
  | one step =>
    obtain ⟨giver, _, fed, _, atRefill, fewer⟩ := step
    refine ⟨giver, atRefill, 1, Nat.zero_lt_one, fewer, ?_⟩
    match prev_cases (Nat.lt_of_le_of_lt (Nat.zero_le _) giver) fed with
    | .inl ⟨zero, wrap⟩ => exact .inr (by rw [zero, Nat.zero_add]; exact wrap.symm)
    | .inr next => exact .inl next
  | more step _ ih =>
    obtain ⟨giver, _, fed, before, atRefill, _⟩ := step
    obtain ⟨_, atNext, m, _, fewer, place⟩ := ih
    have earlier := refills_lt before atRefill atNext
    refine ⟨giver, atRefill, m + 1, Nat.succ_pos m, ?_, ?_⟩
    · rw [← Nat.add_assoc, Nat.add_right_comm]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right earlier m) fewer
    · match prev_cases (Nat.lt_of_le_of_lt (Nat.zero_le _) giver) fed, place with
      | .inr next, .inl ahead =>
        exact .inl (by rw [ahead, next, Nat.add_assoc, Nat.add_comm 1 m])
      | .inr next, .inr round =>
        exact .inr (by rw [round, next, Nat.add_assoc, Nat.add_comm 1 m])
      | .inl ⟨zero, wrap⟩, .inl ahead =>
        exact .inr (by rw [ahead, zero, Nat.zero_add, ← wrap]; exact Nat.add_left_comm m _ 1)
      | .inl ⟨zero, _⟩, .inr round =>
        rw [zero, Nat.zero_add] at round
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_add_left k _) (Nat.le_of_eq round))
          (Nat.lt_of_le_of_lt (Nat.le_add_left m _) fewer)) few) (Nat.lt_irrefl k)

/-- **No chain of steps returns where refills are no more than places.** With `E ≤ k`, fewer than
`k` refills are ever counted, and a return needs `k` steps. -/
theorem no_return {k E cap : Nat} (few : E ≤ k) {d s s' : Nat} :
    ¬ «及» (Step k E cap) (d, s) (d, s') := by
  intro loop
  obtain ⟨_, _, m, positive, fewer, place⟩ := chain few loop
  match place with
  | .inl same =>
    have zero : 0 = m := Naturals.add_left_cancel (k := d) (by rw [Nat.add_zero]; exact same)
    exact Nat.lt_irrefl 0 (zero ▸ positive)
  | .inr round =>
    have equal : k = m := Naturals.add_left_cancel round
    exact Nat.lt_irrefl k (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq equal)
      (Nat.le_add_left m _)) (Nat.lt_of_lt_of_le fewer few))

/-- **Each link of feeding before in a rotation is a refill from the head of the whole before**: at a
refill step with fewer than `E - 1` refills done, to a later step. -/
theorem link {n k E cap : Nat} {q head : Nat → Nat} {a b : Nat × Nat}
    (step : FeedsBefore (flow n k q head E cap) (web cap) (Undecided.upto n) a b) :
    a.1 = head (prev k (q b.1)) ∧ a.1 < n ∧ b.1 < n ∧ a.2 < b.2 ∧ phase cap a.2 = cap ∧
      refills cap a.2 + 1 < E := by
  obtain ⟨giver, fedIn, before, _, c, required, _, gives⟩ := step
  change c = b.1 at required
  change 0 < (if head (prev k (q c)) = a.1 then pulse E cap a.2 else 0) at gives
  match Nat.decEq (head (prev k (q c))) a.1 with
  | isFalse other => rw [if_neg other] at gives; exact absurd gives (Nat.lt_irrefl 0)
  | isTrue same =>
    rw [if_pos same] at gives
    unfold pulse at gives
    match Nat.decEq (phase cap a.2) cap, Nat.decLt (refills cap a.2 + 1) E with
    | isTrue atRefill, isTrue fewer =>
      exact ⟨(required ▸ same).symm, PacedStock.upto_lt giver, PacedStock.upto_lt fedIn, before,
        atRefill, fewer⟩
    | isFalse other, _ =>
      rw [if_neg (fun both => other both.1)] at gives; exact absurd gives (Nat.lt_irrefl 0)
    | _, isFalse other =>
      rw [if_neg (fun both => other both.2)] at gives; exact absurd gives (Nat.lt_irrefl 0)

/-- **A rotation meets the capacity form's premises while its gifts last.** Where `q` sends each of
the `n` formations into the circle of `k` and each whole's head is one of them, the `n` form a list
closed under feeding; at every step `t` with `t + 1 < E · (cap + 1)` each balances; at every step each
requires, is present at and takes its own condition, which stands at most `cap`. -/
theorem premises (n k : Nat) {q head : Nat → Nat} (E cap : Nat) (low : ∀ j, j < n → q j < k)
    (heads : ∀ d, d < k → head d < n) :
    (flow n k q head E cap).FedClosed (web cap) (fun f => f ∈ Undecided.upto n) ∧
    (∀ f ∈ Undecided.upto n, ∀ t, t + 1 < E * (cap + 1) →
      (flow n k q head E cap).BalancesOn (web cap) [f] (0 + t)) ∧
    (∀ f ∈ Undecided.upto n, ∀ t,
      (web cap).requires (0 + t) f f ∧ f ∈ (flow n k q head E cap).present (0 + t) ∧
        0 < (flow n k q head E cap).take (0 + t) f f) ∧
    (∀ f ∈ Undecided.upto n, ∀ t, (web cap).level (0 + t) f ≤ cap) := by
  refine ⟨fun _ _ _ ⟨_, _, _, _, present, _⟩ => present, ?_, ?_, fun _ _ t => Nat.sub_le cap _⟩
  · intro f inside t within
    rw [Nat.zero_add]
    intro d listed
    have same : d = f := match listed with
      | .head _ => rfl
      | .tail _ nothing => nomatch nothing
    subst same
    have taken : (flow n k q head E cap).taken t d = 1 :=
      total_single (PacedStock.upto_distinct n) (Undecided.mem_upto (PacedStock.upto_lt inside)) 1
    have given : (flow n k q head E cap).given t d = pulse E cap t :=
      total_single (PacedStock.upto_distinct n)
        (Undecided.mem_upto (heads _ (prev_lt (low d (PacedStock.upto_lt inside))))) (pulse E cap t)
    show cap - phase cap (t + 1) + (flow n k q head E cap).taken t d =
      cap - phase cap t + (flow n k q head E cap).given t d
    rw [taken, given, phase_succ]
    unfold pulse
    match Nat.decEq (phase cap t) cap with
    | isTrue atRefill =>
      rw [if_pos atRefill, if_pos ⟨atRefill, refills_bound within atRefill⟩, atRefill,
        Nat.sub_zero, Nat.sub_self, Nat.zero_add]
    | isFalse other =>
      rw [if_neg other, if_neg (fun both => other both.1), Nat.add_zero]
      exact ExchangeOnce.sub_succ_add_one (Nat.lt_of_le_of_ne (phase_le cap t) other)
  · intro f inside t
    refine ⟨rfl, inside, ?_⟩
    show 0 < (if f = f then 1 else 0)
    rw [if_pos rfl]
    exact Nat.zero_lt_one

/-- **Wholes of a rotation feed one another before only by steps round their circle**: the whole of
the head of the whole before is that whole. -/
theorem whole_link {n k E cap : Nat} {q head : Nat → Nat} (low : ∀ j, j < n → q j < k)
    (heads : ∀ d, d < k → head d < n ∧ q (head d) = d) :
    «则» (WholesFeedBefore (flow n k q head E cap) (web cap) (Undecided.upto n) q) (Step k E cap) := by
  intro a b image
  obtain ⟨x, y, named, step, named'⟩ := image
  obtain ⟨fromHead, giver, fedIn, before, atRefill, fewer⟩ := link step
  subst named
  subst named'
  refine ⟨low _ giver, low _ fedIn, ?_, before, atRefill, fewer⟩
  show prev k (q y.1) = q x.1
  rw [fromHead, (heads _ (prev_lt (low _ fedIn))).2]

end Rotation

open Rotation in
/-- **The wholes' stretch cannot be one step shorter, for every grouping, whatever the wholes' sizes.** Take `n`
formations and any grouping `q` of them onto `k` wholes in which each whole has a member, its head
(`head`). Round the circle of wholes, each formation takes one unit of its own condition at every step,
and each head gives `cap + 1` to the condition of every formation of the next whole at every
`(cap + 1)`-th step, all at the same steps, `k - 1` times in all. They form a list closed under feeding
that, at every step `t` with `t + 1 < k · (cap + 1)`, balances, and at every step requires, holds and
takes its conditions, each at most `cap`; every member's whole is listed and every listed whole holds a
member; and no loop of wholes in time exists at any steps. So for `0 < k` they meet every premise of
`whole_loop_in_time_within` under a capacity (`need := id`, `keeps_of_capped` with `w = cap + 1`) but
its length, on a stretch of `k · (cap + 1) - 1` steps, one fewer than `wholes.length · (cap + 1)`: the
bound counting wholes cannot be shortened, for any number of members and any sizes of the wholes.
Wholes feed one another before only by steps round their circle (`Rotation.whole_link`), one place per
refill, and only `k - 1` refills are made (`Rotation.no_return`). -/
theorem rotation_wholes_without_loop_in_time {n k : Nat} {q head : Nat → Nat} (cap : Nat)
    (low : ∀ j, j < n → q j < k) (heads : ∀ d, d < k → head d < n ∧ q (head d) = d) :
    (flow n k q head k cap).FedClosed (web cap) (fun f => f ∈ Undecided.upto n) ∧
    (∀ f ∈ Undecided.upto n, ∀ t, t + 1 < k * (cap + 1) →
      (flow n k q head k cap).BalancesOn (web cap) [f] (0 + t)) ∧
    (∀ f ∈ Undecided.upto n, ∀ t,
      (web cap).requires (0 + t) f f ∧ f ∈ (flow n k q head k cap).present (0 + t) ∧
        0 < (flow n k q head k cap).take (0 + t) f f) ∧
    (∀ f ∈ Undecided.upto n, ∀ t, (web cap).level (0 + t) f ≤ cap) ∧
    (∀ f, f ∈ Undecided.upto n → q f ∈ Undecided.upto k) ∧
    (∀ d, d ∈ Undecided.upto k → ∃ f, f ∈ Undecided.upto n ∧ q f = d) ∧
    (Undecided.upto k).length = k ∧
    ¬ ∃ d s s', WholeLoopInTime (flow n k q head k cap) (web cap) (Undecided.upto n) q d s s' :=
  match premises n k k cap low fun d below => (heads d below).1 with
  | ⟨closed, balances, consumes, capped⟩ =>
    ⟨closed, balances, consumes, capped,
      fun f inside => Undecided.mem_upto (low f (PacedStock.upto_lt inside)),
      fun d listed => have named := heads d (PacedStock.upto_lt listed)
        ⟨head d, Undecided.mem_upto named.1, named.2⟩,
      Undecided.upto_length k,
      fun ⟨_, _, _, loop⟩ => no_return (Nat.le_refl k) («及之单调» (whole_link low heads) _ _ loop)⟩

open Rotation in
/-- **The capacity form's stretch cannot be one step shorter at any positive number of members**: the case of
`rotation_wholes_without_loop_in_time` where each whole is one member (`q` and `head` the identity).
For every `n` and every `cap`, `n` formations round a circle, each giving `cap + 1` to the next one's
condition at every `(cap + 1)`-th step, all at the same steps, `n - 1` times in all, form a list of `n`
closed under feeding that, at every step `t` with `t + 1 < n · (cap + 1)`, balances, and at every step
requires, is present at and takes its conditions, each at most `cap`; and no loop in time exists at any steps,
since a loop of members is a loop of their wholes (`LoopInTime.whole`). For `0 < n` the list has a
member, so they meet every premise of `loop_in_time_within_capacity` but `room`, on a stretch of
`n · (cap + 1) - 1` steps, one fewer than it asks: its bound cannot be shortened at any positive number
of members. -/
theorem rotation_without_loop_in_time (n cap : Nat) :
    (flow n n id id n cap).FedClosed (web cap) (fun f => f ∈ Undecided.upto n) ∧
    (∀ f ∈ Undecided.upto n, ∀ t, t + 1 < n * (cap + 1) →
      (flow n n id id n cap).BalancesOn (web cap) [f] (0 + t)) ∧
    (∀ f ∈ Undecided.upto n, ∀ t,
      (web cap).requires (0 + t) f f ∧ f ∈ (flow n n id id n cap).present (0 + t) ∧
        0 < (flow n n id id n cap).take (0 + t) f f) ∧
    (∀ f ∈ Undecided.upto n, ∀ t, (web cap).level (0 + t) f ≤ cap) ∧
    (Undecided.upto n).length = n ∧
    ¬ ∃ g s s', LoopInTime (flow n n id id n cap) (web cap) (Undecided.upto n) g s s' :=
  match rotation_wholes_without_loop_in_time (n := n) (k := n) (q := id) (head := id) cap
      (fun _ below => below) (fun _ below => ⟨below, rfl⟩) with
  | ⟨closed, balances, consumes, capped, _, _, length, noLoop⟩ =>
    ⟨closed, balances, consumes, capped, length,
      fun ⟨g, s, s', loop⟩ => noLoop ⟨id g, s, s', loop.whole id⟩⟩

open Rotation in
/-- **No loop of wholes closes before the bound, however many refills are made.** In the rotation of
any grouping onto `k` wholes with a head in each, for any `E` (`E - 1` refills are made), every loop of
wholes in time ends at step `k · (cap + 1)` or later, so its last giving is at step `k · (cap + 1) - 1`
or later: its links before that step start at refill steps with fewer than `k - 1` refills done
(`Rotation.refills_bound`), so they are steps of the rotation with `E = k`, which never returns
(`Rotation.no_return`; `FiniteCycles.within_end` keeps every link by the loop's end). At `E = k + 1` a
loop closes exactly at the bound (`whole_loop_at_the_bound`). -/
theorem whole_loops_not_sooner {n k : Nat} {q head : Nat → Nat} (E cap : Nat)
    (low : ∀ j, j < n → q j < k) (heads : ∀ d, d < k → head d < n ∧ q (head d) = d) {d s s' : Nat}
    (loop : WholeLoopInTime (flow n k q head E cap) (web cap) (Undecided.upto n) q d s s') :
    k * (cap + 1) ≤ s' :=
  Nat.le_of_not_lt fun early =>
    match within_end (R := Step k E cap) (fun _ _ step => step.2.2.2.1)
        («及之单调» (whole_link low heads) _ _ loop) with
    | ⟨_, path⟩ => no_return (Nat.le_refl k) («及之单调»
        (fun _ _ ⟨⟨fromLow, toLow, back, before, atRefill, _⟩, ending⟩ =>
          ⟨fromLow, toLow, back, before, atRefill,
            refills_bound (Nat.lt_of_le_of_lt (Nat.le_trans before ending) early) atRefill⟩)
        _ _ path)

open Rotation in
/-- **The first loop of wholes closes exactly at the bound.** For `k ≥ 1` wholes of any grouping with
a head in each, the rotation with `k` refills (`E = k + 1`) meets every premise of
`whole_loop_in_time_within` under a capacity (`need := id`, `T = 0`, `w = cap + 1`) on a stretch of
exactly `k · (cap + 1)` steps (`Rotation.premises`), so a loop of wholes closes by step
`k · (cap + 1)`; none closes sooner (`whole_loops_not_sooner`). So some loop of wholes ends exactly at
step `k · (cap + 1)`: the bound is attained, whatever the wholes' sizes. -/
theorem whole_loop_at_the_bound {n k : Nat} {q head : Nat → Nat} (cap : Nat) (wholes : 0 < k)
    (low : ∀ j, j < n → q j < k) (heads : ∀ d, d < k → head d < n ∧ q (head d) = d) :
    ∃ d s, WholeLoopInTime (flow n k q head (k + 1) cap) (web cap) (Undecided.upto n) q d s
      (k * (cap + 1)) :=
  have enough : ∀ t, t < k * (cap + 1) → t + 1 < (k + 1) * (cap + 1) := fun _ below => by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt below (Nat.lt_add_of_pos_right (Nat.succ_pos cap))
  match premises n k (k + 1) cap low (fun d below => (heads d below).1) with
  | ⟨closed, balances, consumes, capped⟩ =>
    match whole_loop_in_time_within (T := 0) (N := k * (cap + 1)) (w := cap + 1) (fun f => f) closed
        (fun f inside t below => balances f inside t (enough t below))
        (fun f inside t _ => consumes f inside t)
        (keeps_of_capped fun f inside t _ => capped f inside t)
        q (fun f inside => Undecided.mem_upto (low f (PacedStock.upto_lt inside)))
        (fun d listed => have named := heads d (PacedStock.upto_lt listed)
          ⟨head d, Undecided.mem_upto named.1, named.2⟩)
        (Undecided.mem_upto wholes) (by rw [Undecided.upto_length]; exact Nat.le_refl _) with
    | ⟨e, s, s', _, ending, loop⟩ =>
      have by_ : s' ≤ k * (cap + 1) := by
        rw [Undecided.upto_length, Nat.zero_add] at ending; exact ending
      have same : s' = k * (cap + 1) :=
        Nat.le_antisymm by_ (whole_loops_not_sooner (k + 1) cap low heads loop)
      ⟨e, s, same ▸ loop⟩

open Rotation in
/-- **No loop of members closes before the bound**: the case of `whole_loops_not_sooner` where each
whole is one member, a loop of members being a loop of their wholes (`LoopInTime.whole`). At
`E = n + 1`, for `0 < n`, `loop_in_time_within_capacity` closes a loop by step `n · (cap + 1)` and none
closes sooner (by the two statements). -/
theorem loops_not_sooner {n : Nat} (E cap : Nat) {g s s' : Nat}
    (loop : LoopInTime (flow n n id id E cap) (web cap) (Undecided.upto n) g s s') :
    n * (cap + 1) ≤ s' :=
  whole_loops_not_sooner E cap (fun _ below => below) (fun _ below => ⟨below, rfl⟩) (loop.whole id)

open Rotation in
/-- **The first loop of members closes exactly at the bound.** For `n ≥ 1`, the members' rotation with
`n` refills (`E = n + 1`) meets every premise of `loop_in_time_within_capacity` on a stretch of exactly
`n · (cap + 1)` steps, so a loop in time closes by step `n · (cap + 1)`; none closes sooner
(`loops_not_sooner`). So some loop in time ends exactly at step `n · (cap + 1)`. -/
theorem loop_at_the_bound {n : Nat} (cap : Nat) (pos : 0 < n) :
    ∃ g s, LoopInTime (flow n n id id (n + 1) cap) (web cap) (Undecided.upto n) g s (n * (cap + 1)) :=
  have enough : ∀ t, t < n * (cap + 1) → t + 1 < (n + 1) * (cap + 1) := fun _ below => by
    rw [Nat.succ_mul]
    exact Nat.lt_of_le_of_lt below (Nat.lt_add_of_pos_right (Nat.succ_pos cap))
  match premises n n (q := id) (head := id) (n + 1) cap (fun _ below => below) (fun _ below => below) with
  | ⟨closed, balances, consumes, capped⟩ =>
    match loop_in_time_within_capacity (T := 0) (N := n * (cap + 1)) (fun f => f) cap closed
        (fun f inside t below => balances f inside t (enough t below))
        (fun f inside t _ => consumes f inside t) (fun f inside t _ => capped f inside t)
        (Undecided.mem_upto pos) (by rw [Undecided.upto_length]; exact Nat.le_refl _) with
    | ⟨g, s, s', _, ending, loop⟩ =>
      have by_ : s' ≤ n * (cap + 1) := by
        rw [Undecided.upto_length, Nat.zero_add] at ending; exact ending
      have same : s' = n * (cap + 1) := Nat.le_antisymm by_ (loops_not_sooner (n + 1) cap loop)
      ⟨g, s, same ▸ loop⟩

end InTime

namespace Trio

/-- Three formations: `a` and `b` consume one condition, `c` another. -/
inductive Member where
  | a
  | b
  | c

/-- The three, listed. -/
def members : List Member := [.a, .b, .c]

/-- The condition each consumes: `true` for `a` and `b`, `false` for `c`. -/
def need : Member → Bool
  | .a => true
  | .b => true
  | .c => false

/-- Each takes one unit of the condition it consumes at every step; `c` gives two to `a`'s and
`b`'s condition, `a` gives one to `c`'s. No formation gives to a condition its own kind consumes. -/
def flow : Flow Member Bool where
  present _ := members
  take _ f d := match f, d with
    | .a, true => 1
    | .a, false => 0
    | .b, true => 1
    | .b, false => 0
    | .c, true => 0
    | .c, false => 1
  give _ f d := match f, d with
    | .a, true => 0
    | .a, false => 1
    | .b, true => 0
    | .b, false => 0
    | .c, true => 2
    | .c, false => 0

/-- Both conditions stand at one; each formation is active throughout and requires, at need one,
the condition it consumes. -/
def web : Web Member Bool where
  level _ _ := 1
  active _ _ := True
  requires _ f d := d = need f
  need _ _ _ := 1
  draws _ f d := d = need f

/-- **Fed across kinds, at a kind coarser than the formation.** The flow balances, only active
formations give, and activity needs support. `a` and `b` are distinct members of one kind, each
consuming its condition for two steps from stock one, and every member is fed by a member of
another kind: `members_fed_by_other_kinds` with the kind the consumed condition. -/
theorem fed_across_kinds :
    flow.Balances web ∧ flow.Acting web ∧ web.Dependent ∧
      need .a = need .b ∧ Member.a ≠ Member.b ∧
      ∀ f ∈ members, ∃ g, g ∈ members ∧ need g ≠ need f ∧ Feeds flow web g f := by
  have member : ∀ f : Member, f ∈ members
    | .a => .head _
    | .b => .tail _ (.head _)
    | .c => .tail _ (.tail _ (.head _))
  have balances : flow.Balances web := fun _ d => match d with
    | true => rfl
    | false => rfl
  refine ⟨balances, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => Nat.le_refl 1, rfl,
    fun same => Member.noConfusion same, ?_⟩
  exact members_fed_by_other_kinds (T := 0) need (fun _ => 2) (fun _ f _ _ => member f)
    (fun f _ k _ => balances.on [need f] (0 + k))
    (fun f _ _ _ => ⟨rfl, member f, by cases f <;> exact Nat.zero_lt_one⟩)
    (fun _ _ => Nat.lt_succ_self 1) need
    (fun f _ g _ same _ _ => by
      cases f <;> cases g <;> first | rfl | exact Bool.noConfusion same)

end Trio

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

/-- **A certified drain is drawn down on its gated steps.** Wherever, before its deadline, the
drained condition meets its gate at each of `w` steps from `start + k`, what is taken from it
exceeds what is given to it at each of them: the drawers' draw alone exceeds all giving by
`loss > 0` (`deficit_of_memberDraw`). Where the drained condition is a member's consumed condition and
such a window lies in a stretch, it witnesses the first side of `drawn_down_or_renewed` there. -/
theorem DrawGate.DrainedBy.drawn_down {q : DrawGate C} (drain : q.DrainedBy L W drawers) {k w : Nat}
    (within : k + w ≤ drawDeadline (W.level q.start q.condition) q.gate q.loss)
    (met : ∀ j, j < w → q.gate ≤ W.level (q.start + k + j) q.condition) :
    ∀ j, j < w → L.given (q.start + k + j) q.condition < L.taken (q.start + k + j) q.condition :=
  fun j below => by
    have lt : k + j < drawDeadline (W.level q.start q.condition) q.gate q.loss :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left below k) within
    have gated : q.gate ≤ W.level (q.start + (k + j)) q.condition := by
      rw [← Nat.add_assoc]; exact met j below
    have deficit := deficit_of_memberDraw (drain.deficit (k + j) lt gated)
    rw [← Nat.add_assoc] at deficit
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right drain.strict) deficit

/-- **A window drawn down by a kind is a certified drain where the givers are gated.** Where every
present giver to `c`, at every step, requires it at a need of at least `gate`, and at every step of a
window of `w` steps from `start` at which `c` meets the gate the draw of `kind`'s members exceeds all
giving by at least `loss > 0`, the window long enough that such losses would take the level below the
gate (`level < gate + w · loss` at `start`), the gate is a certified drain by `kind` at that loss. It
is the certificate's constructor, with the deadline replaced by any such `w`
(`SelectionHorizon.drawDeadline_le_iff`). At the kind of every formation the draw is what is taken
(`SelectionHorizon.memberDraw_all`), so at that kind and loss one the window's premise is that `c` is
drawn down, taken from more than it is given to, at each step where it meets the gate: there it is a
converse of `DrawGate.DrainedBy.drawn_down`; at another kind or loss its premise is stronger. On a
balanced flow with only active givers and supported activity, the condition then stays below the gate
from the deadline on (`DrawGate.DrainedBy.below`). A giving by a present formation that does not
require the condition at the gate at that step blocks every certificate
(`DrawGate.not_drainedBy_of_ungated`). -/
theorem DrawGate.drainedBy_of_drawn_down {kind : F → Bool} {c : C} {gate start loss w : Nat}
    (strict : 0 < loss)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ gate ≤ W.need t f c)
    (room : W.level start c < gate + w * loss)
    (drawn : ∀ j, j < w → gate ≤ W.level (start + j) c →
      L.given (start + j) c + loss ≤ memberDraw L kind (start + j) c) :
    (DrawGate.mk c gate start loss).DrainedBy L W kind :=
  ⟨strict, gated, fun j before met =>
    drawn j (Nat.lt_of_lt_of_le before ((drawDeadline_le_iff _ _ strict).mpr room)) met⟩

/-- **A giving by a formation that does not require the condition at the gate blocks every
certificate**, at any gate, start, loss and kind: the certificate asks every present giver, at every
step, to require the condition at a need of at least the gate. -/
theorem DrawGate.not_drainedBy_of_ungated {q : DrawGate C} {kind : F → Bool} {s : Nat} {f : F}
    (present : f ∈ L.present s) (gives : 0 < L.give s f q.condition)
    (unrequired : ¬ q.RequiredAt W s f) : ¬ q.DrainedBy L W kind :=
  fun drain => unrequired (drain.gated s f present gives)

/-- **A kind's draw among the wholes is its draw among their members.** Over wholes listed without
repeats holding every formation taking part, the draw of a kind of wholes in the wholes' own flow is
the draw of the members whose wholes are of that kind (`total_regroup`). -/
theorem memberDraw_wholes {D : Type} [DecidableEq D] {q : F → D} {ws : List D}
    (distinct : Distinct ws) {t : Nat} (into : ∀ f, f ∈ L.present t → q f ∈ ws) (kind : D → Bool)
    (c : C) : memberDraw (L.wholes q ws) kind t c = memberDraw L (fun f => kind (q f)) t c := by
  have piece : ∀ d, (bif kind d then total (L.present t)
      (fun f => if q f = d then L.take t f c else 0) else 0) =
      total (L.present t) (fun f => if q f = d then (bif kind (q f) then L.take t f c else 0) else 0) := by
    intro d
    cases named : kind d with
    | true =>
      exact total_congr (fun f => match decEq (q f) d with
        | isTrue same => by rw [if_pos same, if_pos same, same, named]; try rfl
        | isFalse other => by rw [if_neg other, if_neg other]) _
    | false =>
      exact (total_eq_zero fun f _ => match decEq (q f) d with
        | isTrue same => by rw [if_pos same, same, named]; try rfl
        | isFalse other => by rw [if_neg other]).symm
  show total ws (fun d => bif kind d then total (L.present t)
      (fun f => if q f = d then L.take t f c else 0) else 0) =
    total (L.present t) (fun f => bif kind (q f) then L.take t f c else 0)
  rw [total_congr piece]
  exact total_regroup distinct (fun f => bif kind (q f) then L.take t f c else 0) into

/-- **A certified drain passes to the wholes.** A drain certified among the members by a kind made of
whole wholes (each member read by its whole's kind) is certified in the wholes' own flow, by that
kind of wholes, at the same gate, start and loss, under a reading of a whole's need covering what
each present giver to the condition needs of it. Over wholes listed without repeats holding every
formation taking part, what is given and the kind's draw are the members' (`Flow.wholes_given`,
`memberDraw_wholes`); a whole gives only through a member that gives (`grouped_pos`), which requires
the condition at the gate, and so does its whole under such a reading. The summed reading covers
every listed member (`Web.wholes_covers`). Only the certificate passes: what a drain concludes of levels
(`DrawGate.DrainedBy.below`, `DrawGate.DrainedBy.stock_bound`) the members' certificate already gives,
the levels being the members'. -/
theorem DrawGate.DrainedBy.wholes {D : Type} [DecidableEq D] {gate : DrawGate C} {q : F → D}
    {ws : List D} {nd : Nat → D → C → Nat} {kind : D → Bool}
    (drain : gate.DrainedBy L W (fun f => kind (q f))) (distinct : Distinct ws)
    (into : ∀ t f, f ∈ L.present t → q f ∈ ws)
    (covers : ∀ t f, f ∈ L.present t → 0 < L.give t f gate.condition →
      W.need t f gate.condition ≤ nd t (q f) gate.condition) :
    gate.DrainedBy (L.wholes q ws) (W.wholesWith q nd) kind :=
  ⟨drain.strict,
    fun t d _ gives =>
      match grouped_pos (g := fun f => L.give t f gate.condition) gives with
      | ⟨f, present, named, positive⟩ =>
        match drain.gated t f present positive with
        | ⟨required, atGate⟩ => ⟨⟨f, named, required⟩, by
            show gate.gate ≤ nd t d gate.condition
            rw [← named]
            exact Nat.le_trans atGate (covers t f present positive)⟩,
    fun j before met => by
      rw [Flow.wholes_given distinct (into _), memberDraw_wholes distinct (into _)]
      exact drain.deficit j before met⟩

namespace Renewer

/-- Odd steps. -/
def odd : Nat → Bool
  | 0 => false
  | t + 1 => !odd t

theorem odd_double : ∀ r, odd (2 * r) = false
  | 0 => rfl
  | r + 1 => by
    show (!!odd (2 * r)) = false
    rw [odd_double r]
    rfl

/-- A renewer (`true`) and a drawer (`false`) share one condition. The drawer takes one unit at even
steps; the renewer gives one at odd steps. -/
def flow : Flow Bool Unit :=
  ⟨fun _ => [true, false], fun t f _ => bif f then 0 else bif odd t then 0 else 1,
    fun t f _ => bif f then (bif odd t then 1 else 0) else 0⟩

/-- The condition stands at one at even steps and zero at odd ones. Only the drawer requires it, at
need one, and is active at even steps; the renewer, requiring nothing, is always active. -/
def web : Web Bool Unit :=
  ⟨fun t _ => bif odd t then 0 else 1, fun t f => f = true ∨ odd t = false, fun _ f _ => f = false,
    fun _ _ _ => 1, fun _ _ _ => True⟩

end Renewer

/-- **Without the gating, a drawn-down window need not be a one-way loss.** A drawer and a renewer
share one condition. The drawer requires it and takes one unit at even steps; the renewer, which does
not require it, gives one at odd steps; the condition stands at one at even steps and zero at odd
ones. The flow balances, only active formations give, and activity needs support: every premise of
`DrawGate.DrainedBy.below` but the certificate holds. At gate one, start zero, loss one and the kind
of every formation, the first step is a window meeting every premise of
`DrawGate.drainedBy_of_drawn_down` but the gating. Yet the condition is back at the gate at every
even step, so the conclusion of `DrawGate.DrainedBy.below` fails; and the renewer's giving blocks
every certificate (`DrawGate.not_drainedBy_of_ungated`). -/
theorem renewed_without_gating :
    Renewer.flow.Balances Renewer.web ∧ Renewer.flow.Acting Renewer.web ∧ Renewer.web.Dependent ∧
    Renewer.web.level 0 () < 1 + 1 * 1 ∧
    (∀ j, j < 1 → 1 ≤ Renewer.web.level (0 + j) () →
      Renewer.flow.given (0 + j) () + 1 ≤ memberDraw Renewer.flow (fun _ => true) (0 + j) ()) ∧
    (∀ r, Renewer.web.level (2 * r) () = 1) ∧
    ∀ (gate start loss : Nat) (kind : Bool → Bool),
      ¬ (DrawGate.mk () gate start loss).DrainedBy Renewer.flow Renewer.web kind := by
  refine ⟨?_, ?_, ?_, by decide, ?_, fun r => congrArg (fun b => bif b then 0 else 1)
    (Renewer.odd_double r), ?_⟩
  · intro t c
    show (bif !Renewer.odd t then 0 else 1) + (0 + ((bif Renewer.odd t then 0 else 1) + 0)) =
      (bif Renewer.odd t then 0 else 1) + ((bif Renewer.odd t then 1 else 0) + (0 + 0))
    cases Renewer.odd t <;> rfl
  · intro t f _ _ gives
    cases f with
    | true => exact .inl rfl
    | false => exact absurd gives (Nat.lt_irrefl 0)
  · intro t f active c required
    cases f with
    | true => exact nomatch (required : true = false)
    | false =>
      have even : Renewer.odd t = false := match active with
        | .inl wrong => nomatch wrong
        | .inr even => even
      show 1 ≤ (bif Renewer.odd t then 0 else 1)
      rw [even]
      exact Nat.le_refl 1
  · intro j below _
    match j, below with
    | 0, _ => decide
    | _ + 1, below => exact absurd (Nat.lt_of_succ_lt_succ below) (Nat.not_lt_zero _)
  · intro gate start loss kind
    exact DrawGate.not_drainedBy_of_ungated (s := 1) (f := true)
      (show true ∈ [true, false] from .head _) (show 0 < 1 from Nat.zero_lt_one)
      (fun required => nomatch (required.1 : true = false))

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
