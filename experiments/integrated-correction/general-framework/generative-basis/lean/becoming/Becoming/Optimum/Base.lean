import Becoming.DrawnBeyond
import Becoming.Frontier
import Becoming.Prelude

/-!
# Optimum: what optimizing through couplings does beyond them

(Drawers in turn ranking their position rather than their draw, the race of
`Becoming.RelativePosition` read on the draws, are in `InTurn`'s section *A race for position*.)

`Becoming.DrawnBeyond` showed that where the whole gains nothing the beyond falls by the rise and
the loss, that above the slack a dependence beyond breaks, and that a selection rewarding the rise
rewards that break unseen. It did not say what an *optimum* does: how far a selection that takes
the best it can, by an order rising with what couples in, lowers what lies beyond. This module
states it, over any set of outcomes and any such order, and on a web's dependences. An outcome is
the levels after a step (`C → Nat`); the eligible outcomes are any set of them; an optimum is a
member of the frontier of `Requirement.Frontier` (eligible, with no eligible outcome ranked above
it). The family `ds` is what couples in, `rest` the conditions beyond, listed apart.

* **The drive to the least level, exactly.** Call an order *rising* with a family where it ranks
  above every outcome exceeding another on the family (at least as high at each of its conditions
  and higher at one), whatever either holds beyond (`Optimum.Rising`). Every rising order's optima
  stand at the least level beyond, condition by condition, among the eligible outcomes, exactly
  where every eligible outcome standing above another at a condition beyond is not unbeaten on the
  family (`Optimum.least_iff`). So, where lowering a condition beyond leaves the family room to
  rise (`Optimum.Room`), every optimum is at the least level beyond (`Optimum.least_of_room`); where
  it does not, an optimum need not be (`Drain.room_needed`). One case of room is *shared units*:
  the eligible outcomes are closed under moving a unit from a condition beyond that holds one into
  a condition of the family (`Optimum.Shared.room`, `Optimum.least_of_shared`).
* **Counting the beyond after the proxy changes nothing.** An order ranking above wherever a rising
  order does is rising (`Optimum.Rising.mono`): a lexicographic order with the family first and
  the beyond counted after has its optima at the least level beyond (`Drain.counted_after_drains`).
  The stock of the family is a rising order (`Optimum.rising_total`); an order rising only to a
  target is not, and its optima include the outcome keeping what lies beyond and the outcome
  ending it (`Drain.satisficing_either`).
* **An optimum breaks exactly what any outcome breaks.** On a web whose levels after the step are
  an optimum of a rising order with room, with each condition beyond depended on at a need it meets,
  a dependence beyond is broken exactly where some eligible outcome leaves its condition below the
  need (`Web.optimum_broken_iff`): of the dependences beyond, the optimum breaks the most any
  eligible outcome breaks. Where activity needs support and the dependence is as it was, the
  formation ends, it is no member of a group all of whose couplings are in the family, and no
  member couples into its condition (`Web.optimum_ends_beyond`). `Drain` is the instance: the
  store's optimum drains the source and the dweller ends (`Drain.drained_ends`).
* **Raising the family is lowering the beyond with the loss, unit for unit.** Of two balanced
  steps from equal totals, each gaining nothing on the whole, one leaves the family at most where
  the other does exactly where it leaves the beyond with the loss at least where the other does
  (`Flow.Balances.family_le_iff`); so among such moves the ones whose family stock is highest are
  exactly the ones leaving least beyond with the loss (`Flow.top_iff_least`).
* **Keeping each dependence, the optimum takes exactly the slack.** Restricted to the outcomes
  keeping every dependence beyond at its need, a rising order with room among them, where each
  need is attained by one of them, has its optimum stand at the needs: it breaks nothing, and in a
  balanced step gaining nothing on the whole the family rises, with the loss, by exactly the slack
  (`Flow.keeping_optimum_takes_slack`). `Drain.kept_takes_slack` is the instance: the keeping
  optimum is `DrawnBeyond.WithinSlack`'s world.
* **What every proxy's optima lack, exactly.** The optima of all orders rising with a family,
  together, are the eligible outcomes no eligible outcome exceeds on the family
  (`Optimum.rising_optimum_iff`), so every optimum of every such order lacks a property of outcomes
  exactly where every such outcome lacks it (`Optimum.optima_lack_iff`). With room, where every
  outcome with the property stands at a condition beyond at least `B` and some eligible outcome
  stands there below `B`, no optimum of any rising order has it (`Optimum.optima_lack_of_bound`); at
  that condition this holds of every eligible set with room reaching below `B` exactly where the
  property bounds the condition below by `B` (`Optimum.optima_lack_iff_bounded`, its converse
  near-definitional). On a web the need is the bound and keeping the dependence the property
  (`Web.optimum_broken_iff`).
* **Room, read off the exchange.** The outcomes open to a part across one step are the levels
  after every step that balances in which the formations outside the part exchange as they do and
  each member of the part takes from each condition at most its capacity there, gives only to a
  listed family and gives it no more than it takes from it (`Flow.ActsWithin`, `Flow.Outcome`).
  Among them, above any floors, there is room, with no premise beyond listings without
  repetition: an outcome above another at a condition beyond is exceeded on the family, by a unit
  taken there through a member whose capacity the other step uses more, or a unit given there
  that can go to the family instead (`Optimum.Above.room`).
* **Every optimum beyond, exactly.** Above its floor, an optimum of every order rising with the
  family has each member take its whole capacity at a condition beyond and give nothing there
  (`Optimum.Above.full`), so it stands at its floor or at what the rest leaves less the capacity
  (`Optimum.Above.floor_or_full`); with no floor, at the level before, with what the rest gives
  and less what it takes, less the part's capacity, or at nothing (`Optimum.optimum_beyond`).
  One law carries the three: an optimum does so at a condition beyond wherever its order ranks
  above it the outcome with one unit moved from there into the family
  (`Optimum.Above.full_of_ranked`, `Optimum.Above.floor_or_full_of_ranked`,
  `Optimum.beyond_of_ranked`); a rising order ranks every such unit above
  (`Optimum.transfer_exceeds`).
* **No drive where no units are shared; the drain exactly where they are.** Where no member may
  take from a condition beyond, every optimum leaves it where the rest leaves it
  (`Optimum.optimum_untouched`); an optimum lowers it below that exactly where the part has some
  capacity there and the rest leaves something there (`Optimum.optimum_lowers_iff`); on a web, a
  dependence beyond is broken exactly where its need exceeds what the rest leaves less the
  capacity (`Web.optimum_broken_iff_capacity`). `Drain.drawing_optimum` is the instance: a taker
  of capacity `k` drains the source to `2 - k`, and the dweller's dependence breaks exactly where
  `0 < k` (`Drain.drawing_broken_iff`).
* **Several optimizers at once.** Where several formations each optimize alone, by its own order
  rising with its own family, and each one's step is an optimum among the outcomes open to it, the
  others exchanging as they do in the step that happened (a mutual best response,
  `Optimum.MutualBest`), a condition beyond every optimizer's family stands after the step at what
  the formations outside every optimizer leave there less the optimizers' joint capacity, or at
  nothing (`Optimum.mutual_beyond`). Where something stands there, each optimizer takes its whole
  capacity there and gives nothing, so restraint is no mutual best response
  (`Optimum.MutualBest.full`); the optimizers leave the condition where every optimum of one part
  made of all of them would, by any order rising with any family (`Optimum.mutual_as_one`); it is
  lowered exactly where they have some capacity there and something is left
  (`Optimum.mutual_lowers_iff`), and a dependence on it breaks exactly where its need exceeds that
  level (`Web.mutual_broken_iff_capacity`). `TwoTakers` is the instance: two takers of capacity
  one at a source of two, each take within the slack of a need of one, leave nothing at their
  mutual best response (`TwoTakers.joint_best`, `TwoTakers.joint_drains`,
  `TwoTakers.within_slack_jointly_below`), and the step where one restrains is no mutual best
  response (`TwoTakers.restrained_not_mutual`).
* **A course of steps.** Where a part chooses again at every step, the levels after each an
  optimum among the outcomes open to it from the levels before (`Optimum.Reoptimizes`), a
  condition beyond stands after each step at the level before with what the rest gives, less what
  the rest takes and the part's capacity, or at nothing (`Optimum.course_beyond`); for several
  optimizers at a mutual best response at every step, less their joint capacity
  (`Optimum.mutual_course_beyond`). Where the rest renews the condition by exactly `r` a step
  while it stands at a positive need `m`, by at most `r` below, and the draw there is `k`, a
  dependence at that need is lost exactly where `r < k` (`Web.course_lost_iff`): above the renewal
  the level never rises, falls by at least one at every step while something stands, and stands
  below the need once the steps exceed its starting excess over it, for good
  (`Optimum.never_rises`, `Optimum.ends_within`, `Optimum.level_stays_below`); within it the level
  never falls (`Optimum.kept_at_need`). Several optimizers each within the renewal lose it where
  their joint capacity exceeds it (`Web.mutual_course_lost`). No course draws more than the
  starting level with `r` for each step (`Optimum.drawn_within`); within the renewal it draws `k`
  at every step (`Optimum.kept_drawn`). What the renewal does below the need decides only what is
  drawn: where it stops there (a gate), as where whatever renews the condition depends on it
  (`Flow.restGiven_unsupported`), a course above the renewal draws at most the starting level with
  `r` for each of its units, however long (`Optimum.ended_drawn_le`, `Web.course_ended_drawn`), so
  a positive draw is bounded exactly where `r < k` (`Optimum.drawn_bounded_iff`) and over a long
  enough course keeping draws more (`Optimum.keeping_draws_more`); where at least one is given at
  every step, the dependence is lost all the same and the draw has no bound
  (`Optimum.drawn_unbounded`, `Web.course_drawn_unbounded`). `Renewing` is the instance: a taker
  choosing the store's optimum at every step against a dweller renewing the source loses the
  dweller exactly where `r < k` (`Renewing.lost_iff`), its store bounded exactly then
  (`Renewing.store_bounded_iff`) and below a taker of capacity `r` after long enough
  (`Renewing.keeping_holds_more`); two takers of
  capacity one at a mutual best response at every step lose a source renewed by one, which either
  alone keeps (`Renewing.joint_course_lost`, `Renewing.alone_kept`), and hold less than the course
  in which one restrains, no step of which is a mutual best response
  (`Renewing.restrained_course_not_best`, `Renewing.restraint_holds_more`).
* **A re-reading in time.** Where the draw stays above the renewal until a step `T` and from `T` on
  every step keeps the need where it is met before it, as an optimum among the outcomes keeping it
  does, the need is met at every step exactly where it is met at `T` (`Optimum.reread_kept_iff`);
  with the draw `k` before `T` and the renewal exactly `r` at the need or above, exactly where the
  level starts at least `T * (k - r)` above the need (`Optimum.reread_deadline_iff`). Where nothing
  is given below the need, a level below it stays below at every later step, whatever is drawn
  (`Optimum.gated_stays_below`): a re-reading after that is too late for good.
* **Courses ranked over a horizon.** Where each step leaves at most the level with what is given
  and at most `r` is given at each step, what a course draws, what it leaves and everything the
  renewal falls short of `r` add to the starting level with `r` for each step
  (`Optimum.drawn_add_shortfall`, `Flow.Balances.taken_add_shortfall`); so of two balanced courses
  from one level, one takes at most what the other takes exactly where the other forgoes and leaves
  at most what the one does (`Flow.Balances.taken_le_iff`), and two given alike and ending alike
  take the same, whatever levels they pass through (`Flow.Balances.taken_eq_of_alike`). Where what
  is given is a law `R` of the level, a course draws across `n + 1` steps at most the start with
  what is given there and `r` for each step after (`Optimum.drawn_le_most`), exactly where it stands
  at a level where `R` gives `r` at every step to the `n`-th and leaves nothing after the last
  (`Optimum.most_iff`). Where such a level is within reach and the capacity, over at least two
  steps, every optimum of every order rising with what is drawn is such a course
  (`Optimum.frontier_holds`): it breaks at the first step a dependence whose need lies above every
  level of greatest renewal and leaves it unmet through the horizon (`Web.frontier_broken`), and
  keeps one that every such level meets through the horizon, breaking it at its end
  (`Web.frontier_kept`). `Holding` is the instance: from the level a dweller needs, under the
  logistic law `s (2 - s)`, the course holding the source at one, where the law renews most, is an
  optimum and breaks the dweller at the first step (`Holding.logistic_broken`); under a gate
  renewing one unit at every level from one, the courses holding the source at the dweller's need
  and below it are both optima and take the same (`Holding.gated_alike`).
* **Valuing what is left at the horizon.** What a course draws across `n + 1` steps with what it
  leaves after them is at most the start with what is given there and `r` for each step after
  (`Optimum.drawn_add_left_le_most`, `Optimum.open_left_le_most`), exactly where `r` is given at
  every step after the first, whatever is left (`Optimum.most_left_iff`). So where a level `y` of
  greatest renewal is within reach and the capacity covers what the first step draws down to it and
  `r`, over any horizon, every optimum of every order rising with what is drawn and left alike
  stands at a level of greatest renewal at every step from the first to the `n`-th
  (`Optimum.frontier_holds_left`), and the optima of the order by what is drawn and left
  (`Optimum.byDrawnLeft`) are exactly the open courses doing so (`Optimum.frontier_left_iff`). The
  course standing at `y` at every step after the start is one (`Optimum.keeping_frontier_left`,
  `Optimum.holdingTo_same`), and where the capacity covers `y` with `r` over at least two steps so
  is the course drawing `y` down to nothing at the last step (`Optimum.holding_frontier_left`):
  valuing what is left as much as what is drawn makes the last step's draw indifferent, neither
  forced nor forbidden. Where `y` is positive the course keeping it is no optimum of the order by
  what is drawn alone (`Optimum.keeping_not_frontier`). A dependence every level of greatest
  renewal meets stands through the horizon under every such optimum (`Web.frontier_kept_left`) and
  past it along the keeping course; one above every such level is broken at the first step and
  unmet through the horizon as before (`Web.frontier_broken_left`): what is left at the end is
  valued, not what depends on the levels passed through. `Holding.gated_left` is the instance: under
  a gate renewing one unit at every level from one, from the level the dweller needs, the course
  keeping the source there through the horizon and after it is an optimum and keeps the dweller at
  every step, the course drawing it to nothing at the end is one too, and keeping is no optimum of
  the order by what is drawn alone; under the logistic law every optimum still breaks the dweller at
  the first step (`Holding.logistic_left`).
* **What keeping a dependence forgoes.** Where what is given at every level at or above a need `m`
  is at most `q`, what a course keeping the condition at `m` or above through the horizon draws,
  with what it leaves, is at most the start with what is given there and `q` for each step after
  (`Optimum.keeping_le_most`, `Flow.Balances.keeping_taken_le`); among the courses keeping it,
  every optimum of every order rising with what is drawn holds a level where `q` is given and
  leaves exactly `m` (`Optimum.frontier_keeps`, `Web.frontier_keeps`), and the course holding such
  a level is one (`Optimum.continued_keeping_frontier`). So keeping forgoes, against the course
  holding a level of greatest renewal `r` and leaving nothing, `(r - q) n + m`: under an order
  adding to what a keeping course draws a coupling below that, every optimum falls below the need
  within the horizon, breaking the dependence (`Optimum.frontier_breaks_below`,
  `Web.frontier_breaks_below`); under one adding more to a keeping course and nothing to a course
  falling below the need, every optimum keeps it (`Optimum.frontier_keeps_above`,
  `Web.frontier_keeps_above`); and for a coupling of exactly `w` both have optima
  (`Optimum.continued_breaking_frontier`, `Optimum.continued_kept_frontier`). Where the capacity
  cannot draw down to nothing or to the need, the end it reaches enters the thresholds. Where the
  need lies above every level of greatest renewal, `q < r`, what keeping forgoes grows with the
  horizon, and every coupling below the horizon with the need is outweighed
  (`Optimum.forgone_grows`, `Web.frontier_breaks_long`). The courses attaining these bounds draw
  nothing after the horizon (`Optimum.continued`), so nothing is supposed beyond it; the identity
  and the holding course of the section above are generalized below it
  (`drawn_add_shortfall_after_up_to`, `holdingTo`). `Holding.logistic_coupled` is the instance:
  from the level the dweller needs, under the logistic law, keeping the dweller through `n + 2`
  steps forgoes `n + 3`, and the order by what the taker draws with a coupling `w` of the dweller
  has optima, all breaking it below that and all keeping it above.
* **Valuing what is left at any worth.** With `v` for each unit left after the horizon, `v` at least
  one, what a course draws with what it leaves at that worth is what it draws with what it leaves and
  `v - 1` for each unit left (`Optimum.valued_eq`). So where no open course leaves more than one
  step's regrowth `y + r` from a level `y` of greatest renewal, it is at most the start with what is
  given there, `r` for each step after and `v - 1` for each unit of `y + r`
  (`Optimum.open_valued_le_most`), and the course holding `y` through the horizon and regrowing at
  the last step reaches it and is an optimum (`Optimum.regrowing_valued`,
  `Optimum.regrowing_frontier`; its steps are `Optimum.holdingTo_steps_of`, of which the steps of a
  course ending at most at `y` are the case). Where `v` exceeds one, the bound is reached exactly
  where a course stands at a level of greatest renewal at every step to the `n`-th and leaves `y + r`
  (`Optimum.valued_most_iff`), so every optimum of every order rising with that worth does so, and
  these are exactly the optima of the order by it (`Optimum.frontier_holds_valued`,
  `Optimum.frontier_valued_iff`, `Optimum.byDrawnLeftAt`): a dependence above every level of
  greatest renewal is broken at the first step, unmet through the horizon and met again only at its
  end, regrown (`Web.frontier_rebuilt_valued`). Whatever the worth, a coupling `w` of a dependence
  at or above whose need at most `q` is given leaves only optima breaking it within the horizon where
  `w + q n < r n` (`Optimum.frontier_breaks_valued`, `Web.frontier_breaks_valued`): against the course
  regrowing at the end, keeping forgoes `(r - q) n`, the value on what is left had by both. With the
  order by what is drawn alone (`Optimum.frontier_holds`) and by what is drawn and left alike
  (`Optimum.frontier_holds_left`), every worth in whole numbers is covered, each under its premises.
  `Holding.logistic_valued` is the instance: from the level a dweller needs, under the logistic law,
  at every worth the course drawing the source to one and regrowing it to two at the last step is an
  optimum; above one every optimum does so, the dweller broken at the first step and restored only
  at the end; and at every worth a coupling of the dweller below the horizon is outweighed.
* **A coupling added for each step a dependence is kept.** A course standing at a need `m` or
  above at every step to the `j`-th draws across the horizon, with `r` for each of those steps, at
  most the start with what is given there, `r` a step and `q` for each of those steps
  (`Optimum.met_drawn_le`, from `Optimum.shortfall_ge`; `Flow.Balances.met_taken_le`): each met step
  forgoes at least `r - q`. So under an order adding `c` for each step the need stays met from the
  start, every optimum keeps it through the horizon where `c` covers the renewal forgone a step and
  exceeds the end the keeping course can reach, `r ≤ q + c` and `e < c`, whatever the horizon
  (`Optimum.frontier_keeps_stepwise`, `Web.frontier_keeps_stepwise`); where `c` with the end
  reached is below the need, every optimum falls below it within the horizon
  (`Optimum.frontier_breaks_at_end`, `Web.frontier_breaks_at_end`), and where `c` also exceeds the
  renewal forgone a step, `r < q + c`, every optimum meets the need at every step but the last and
  breaks it there alone, drawing the need itself: the end does not reach back
  (`Optimum.frontier_met_before_end`, `Web.frontier_met_before_end`, `Web.frontier_breaks_last`);
  and where `q + c < r` the coupling is at most `c` a step and a long horizon outweighs it
  (`Optimum.outweighed_stepwise`, `Web.frontier_breaks_stepwise_long`). Optima exist in every
  case (`Optimum.continued_stepwise_frontier`, `Optimum.continued_ending_stepwise_frontier`,
  `Optimum.continued_holding_stepwise_frontier`). The instance `Holding.logistic_stepwise`: under
  the logistic law a coupling of three a step keeps the dweller at every horizon, where a coupling
  of the whole keeping must exceed `n + 3`; one of two a step keeps it to the horizon's last step;
  one of at most one a step breaks it.
  Counted at every step met, wherever those steps fall, the coupling meets a fall met again: each
  step met forgoes at least `r - q` wherever it lies (`Optimum.shortfall_count_ge`, of which the
  count from the start, `Optimum.shortfall_ge`, is the case; `Optimum.met_count_drawn_le`), so a
  course below the need at some step is worth at most a course keeping it where `r ≤ q + c`,
  `r + e ≤ q + c + m` and `e ≤ c` (`Optimum.falls_met_le`), every optimum keeps the need through the
  horizon where `r + e < q + c + m` and `e < c` (`Optimum.frontier_keeps_met`,
  `Web.frontier_met_kept`), and the keeping course is an optimum where `r ≤ q + c` and `m ≤ c`
  (`Optimum.continued_met_frontier`). Against the count from the start, `r ≤ q + c`, the threshold
  rises by the end's excess over the need and becomes strict: a fall met again forgoes the coupling
  only at the steps below. `Holding.burst_met` is the instance: under a burst renewing four at one,
  from the level a dweller needs, a coupling of four a step keeps the dweller under every optimum
  counting from the start, while counting every step met, the course falling once and met again
  is an optimum beside the course keeping it; five a step keeps it under every optimum.
* **An order weighting later draws less.** With the draw of the step from `t` weighted by `w t`,
  any weighting, what a course could draw at a step, with what it drew before, changes from one
  step to the next by what the level it leaves gains: that level with its renewal weighted at the
  next step, against it held, weighted at this one (`Optimum.Next.drawable_step`). So against an open
  course from the start leaving nothing whose level at each step gains the most, no course draws
  more, weighted, and every optimum of every order rising with the weighted draw gains at each
  step what that course's level gains and leaves nothing weighted at the end
  (`Optimum.Next.weighted_le_of_gains`, `Optimum.frontier_gains_weighted`); that course is an optimum
  (`Optimum.weighted_frontier`), the course holding a level of greatest weighted gain a case
  (`Optimum.weighted_holding_frontier`), and every optimum breaks at the first step a dependence
  above every level of greatest weighted gain (`Optimum.frontier_below_weighted`,
  `Web.frontier_broken_weighted`). With every weight one the gain of a level is its renewal. Where
  the weighting falls faster than every positive level renews, `w (t + 1) (z + R z) < w t z`, every
  optimum draws its own base to nothing at the first step and holds it there, breaking every
  dependence on it with a positive need (`Optimum.frontier_exhausts`, `Web.frontier_exhausts`), and
  where it falls at least that fast the course doing so is an optimum
  (`Optimum.exhausting_frontier`); where nothing is given at nothing and some level within reach
  renews faster than the weighting falls, `w t y < w (t + 1) (y + R y)`, the course holding it
  outdraws every course ending the base at once, and no optimum stands at nothing after the first
  step (`Optimum.Next.ended_outdrawn`, `Optimum.frontier_leaves`, `Web.frontier_leaves`). The instance
  `Holding.logistic_weighted`: under the logistic law, where one returns two for one, a weighting
  falling more than twofold at every step ends the source at once and breaks the dweller; one
  falling by less than half holds the source at one and breaks the dweller; at exactly twofold both
  courses are optima, so neither strict premise can be dropped.
* **Rebuilding from below.** A course gaining at each step, weighted, at least what the level of any
  open course gains is an optimum, and every optimum gains what it does
  (`Optimum.frontier_of_gainsMost`, `Optimum.frontier_gains_of_most`); the course whose level gains
  at least what any level does is the case (`Optimum.weighted_frontier`,
  `Optimum.frontier_gains_weighted`). Where the start lies below a level `y` and the next level
  rises with the level below `y`, the course rising as fast as what is given allows up to `y`
  stands at each step at or above every open course below `y` (`Optimum.Next.le_rise`); so where the
  weighted gain rises with the level up to `y` and is greatest there, that course, leaving nothing
  at the end, gains the most and is an optimum (`Optimum.Next.rebuilding_gainsMost`,
  `Optimum.rebuilding_frontier`). Where the gain rises strictly below `y`, every optimum stands at
  its level at every step where that level is below `y`, drawing nothing at the step before
  (`Optimum.frontier_rebuilds`), and restores every dependence whose need that level meets
  (`Web.frontier_rebuilds`); where `y` gains more than every other level, every optimum stands at
  `y` once the rising course does (`Optimum.frontier_rebuilt`). The instance
  `Holding.doubling_rebuilds`: a source doubling up to eight, from one, under weights falling by
  less than half a step, is rebuilt to two, four and eight by every optimum, the dweller restored at
  the first step; at exactly twofold the course ending it at once is an optimum too; falling
  faster, every optimum ends it.
* **Over every law of what stands.** Each law above on an order weighting later draws less, and on
  rebuilding from below, uses only what stands to be drawn at each step, so each holds over any law
  `G` of what stands: at the step from `t`, a level `z` gives `G t z` (`Optimum.Next`, `Web.Next`);
  the law may change with the step and give less than the level or more. The renewal law,
  `G t z = z + R z`, is the case: the laws above are stated from those over every law, their
  statements unchanged; lemmas no law reads in the renewal form any more stand in their general
  form only. Holding or rising to a level `y` needs only that what stands at `y` be at least `y`.
  Where others first draw from the level an optimizer leaves, and what remains renews, what stands
  for it is what remains with its renewal (`Optimum.Next.leftBy`): where they draw at least what the
  remainder renews, every optimum of every order whose weighting falls at every
  step, however slightly, stands at nothing from the first step on
  (`Optimum.Next.frontier_ends_of_le`, `Optimum.Next.frontier_ends_drawn_first`), and where they
  draw more, so does every optimum of every order with positive weights rising at no step
  (`Optimum.Next.frontier_ends_of_lt`, `Optimum.Next.frontier_ends_drawn_more`), breaking every
  dependence on the base with a positive need (`Web.Next.frontier_ends_drawn_first`,
  `Web.Next.frontier_ends_drawn_more`). The instance `Holding.doubling_drawn_first`: from two, a
  source doubling up to eight is rebuilt to four and eight by every optimum alone under weights
  falling by less than half a step; with others first drawing all but a quarter of what is left,
  every optimum under the same weights ends it at once; with others drawing all but half, every
  optimum under weights falling at every step ends it, and under equal weights ending it and holding
  it at two are both optima, so the strict fall cannot be dropped. Under weights falling by one a
  step from `n + 4` the same order rebuilds the source alone and ends it with others drawing all but
  half (`Holding.doubling_drawn_first_linear`).
* **Drawers in turn.** The others' rule need not be supplied. At each step `k` drawers draw in turn,
  each leaving of what it is given at least its floor, what a capacity leaves it, and at most all of
  it (`Optimum.InTurn.pass`, `Optimum.InTurn.drawn`, `Optimum.InTurn.later`), what the last leaves
  standing at the next step by a law `G`. A profile revises another where each of its rules, at every
  step from every level, leaves what draws its drawer the most over the steps that remain against the
  other profile (`Optimum.InTurn.Revises`); a profile is perfect where it revises itself
  (`Optimum.InTurn.Perfect`). One law carries every result: what a best response keeps above its
  floor returns to it at least one for one (`Optimum.InTurn.kept_returns`), so it leaves its floor
  wherever nothing it keeps returns to it (`Optimum.InTurn.leaves_floor`): a drawer draws to capacity
  wherever what it draws later does not depend on what it leaves (`Optimum.InTurn.at_floor`), and at
  the last step every drawer does (`Optimum.InTurn.last_at_floor`). Where two drawers have no floor,
  whatever floors the others have, nothing any drawer keeps comes back to it: through a drawer that
  leaves nothing nothing passes (`Optimum.InTurn.pass_through`), after one the others draw nothing
  (`Optimum.InTurn.after_draw_nothing`), so a drawer after it, and a drawer before one, leaves its
  floor (`Optimum.InTurn.floor_after`, `Optimum.InTurn.floor_through`). Revising from any profile,
  from round `p c` on every drawer leaves its floor at the last `c` steps, three rounds a step, two
  where the first drawer has no floor (`Optimum.InTurn.revisions_reach_floors`); a revision always
  exists, the first amount from the floor up that draws the most (`Optimum.InTurn.revise`,
  `Optimum.InTurn.revise_revises`), so drawers come to their floors (`Optimum.InTurn.revised_at_floors`).
  A perfect profile is its own sequence of revisions, so every perfect profile is the floor profile
  (`Optimum.InTurn.perfect_at_floors`), which is perfect (`Optimum.InTurn.floors_perfect`); with no floor
  anywhere that is drawing everything. One drawer with no floor is not enough
  (`Holding.doubling_capacity`). Not assuming that two drawers have no floor, for every law a perfect
  profile exists exactly where every floor is at most what is given, and there, from any start, every
  round `m ≥ N * k` of revision with `m > 0` is one (`Optimum.InTurn.perfect_exists_iff`,
  `Optimum.InTurn.revised_perfect` in `Becoming.PerfectInTurn`).
  Where a drawer leaves nothing the base stands from the first step at
  what stands at nothing (`Optimum.InTurn.levels_through`), and on a web every dependence above it is
  broken at the first step (`Web.drained_broken`). `Holding.gated_in_turn` is the gate witness: alone a drawer's optimum
  may keep the dweller, drawers in turn who all leave everything keep it, and every perfect profile and
  every profile revised from restraint breaks it. `Holding.doubling_capacity` is the floor witness:
  under doubling, where the second can take one unit a step, what the first leaves returns to it
  twice, less one, so leaving everything is its only best response and the dweller is kept.
* **Drawing at once, the same law.** At each step the level is divided into portions and all draw at
  once from theirs, what all leave standing next as `G` says (`Optimum.AtOnce.drawn`,
  `Optimum.AtOnce.later`, `Optimum.AtOnce.Revises`, `Optimum.AtOnce.Perfect`). What a drawer leaves
  comes back to it only through its portion of what stands next. Where that return is less than one
  for one (`Optimum.AtOnce.ReturnsLess`), by the law's strict form (`Optimum.InTurn.floor_of_less`, of
  which `leaves_floor` is the case) revising from any profile comes to drawing everything within one
  round a step back (`Optimum.AtOnce.revisions_drain`), drawing everything is perfect and every
  perfect profile draws everything (`Optimum.AtOnce.drains`), the base standing at what stands at
  nothing (`Optimum.AtOnce.levels_drained`), and a dependence above it is broken at the first step
  (`Web.at_once_broken`).
* **When drawing at once drains, and whom restraint pays.** The converse is exact: drawing
  everything is perfect exactly where no drawer's portion of what stands next returns more than one
  for one on what it alone leaves, the others drawing everything (`Optimum.AtOnce.drain_perfect_iff`,
  `Web.drain_perfect_broken`). In whole amounts the premise of `drains` says more than it seems: a
  unit left returns less than a unit, so nothing, and a portion never rises with what is left
  (`Optimum.AtOnce.portion_falls`), so along no profile does any drawer draw more than where all draw
  everything (`Optimum.AtOnce.drain_most`): there restraint pays no drawer, and what the drain breaks
  lies beyond every drawer (`Web.at_once_beyond`). Where the drain is perfect and a profile holding
  the level draws a drawer more at every later step than the drained base gives, over a horizon longer
  than its first portion it draws that drawer more (`Optimum.AtOnce.holding_draws_more`), and no
  profile leaving something at the last step is perfect (`Optimum.AtOnce.last_draws`). A drawer whose
  portion is all that stands finds the drain imperfect wherever the whole returns more than one for
  one (`Optimum.AtOnce.whole_not_drained`, `Optimum.AtOnce.whole_perfect_iff`); where the whole never does,
  drawing everything is perfect for it and still breaks what depends on the base
  (`Web.whole_drain_broken`). In
  `Optimum.Holding.halves_race`, two drawers share a level by halves and what both leave stands next
  with half of it again: drawing everything is perfect for the two and breaks the dweller, holding the
  source at six keeps it and draws each drawer more, and for a single drawer given the whole drawing
  everything is not perfect.

**Reading (the AI's).** This is the spine's form of a known result: optimizing a proxy that
references only some attributes drives the others to their lower bounds (Zhuang and
Hadfield-Menell, "Consequences of Misaligned AI", 2020, Theorem 1). What the spine's form adds:
the characterization is over any order rising with what couples in, not a scalar proxy, and exact
on any set of outcomes (`least_iff`), with shared resources one sufficient case; no utility over
what lies beyond is assumed, the degradation being read as dependences broken and formations
ended, exactly those some outcome breaks; and the conservation identity says by how much: the
beyond with the loss falls by exactly what the family rises. Counting the beyond only after the
proxy keeps nothing, and restricting to keeping outcomes uses the slack and no more, which is less
than holding the beyond where it was (their Proposition 2). Their Theorem 2, that for low enough
floors every complete optimization of every such proxy is u-costly exactly where the feasible
states of utility at least u form a compact set, has a discrete analogue at optima, not a
restatement: `optima_lack_of_bound` is their Theorem 1 read against a property that bounds a
condition beyond below, so it gives Theorem 2's first direction where an optimum is reached, not
along paths that do not converge; a one-sided bound at one condition stands for compactness; and
`optima_lack_iff_bounded`'s converse varies the eligible set, a single outcome among them, where
theirs fixes the world and builds a proxy and a path, so it is near-definitional and not theirs.
Their interactive remedy (Proposition 4: an efficient robot, its rate bounded, the proxy re-read at
intervals with the unmentioned held at their current values) has an analogue in the re-reading's
deadline on the level law (`reread_kept_iff`, `reread_deadline_iff`), a one-off change of regime
at a step, and where nothing is given below the need, as a premise, no later re-reading restores
it (`gated_stays_below`), which their reversible attributes leave open. It does not reach their
continuous setting, the non-convergent case and converse of their Theorem 2, Proposition 1's
sensitivities, or the improvement of the principal's utility in their Theorem 3 and Propositions
4 and 5, which needs a utility over every attribute that the spine does not assume. Their Theorem 1 assumes a resource constraint shared by
the attributes; read off the exchange it is conservation with capacity: what a part's members
take they give, and what they may take is their capacity, so the drain lies exactly where the
part shares units with what lies beyond, by the capacity, and nowhere else. With several
optimizers each blind to the same condition, the drain is the sum of their capacities: how many
optimize, and whether they act together or each alone, does not change where the condition stands
(the tragedy of the commons, Hardin 1968, and open access, Gordon 1954, in the spine's form). Over
a course against a renewal this is the open-access depletion of a renewable resource (Gordon 1954;
Clark, *Mathematical Bioeconomics*, 1976) and, with several optimizers, the dynamic commons
(Levhari and Mirman 1980): what the form adds is that the threshold is exact over any orders
rising with any families, the dependence lost exactly above it whatever the renewal does below the
need, and that the gate decides the optimizer's own draw, the measure its order rises with: where
the renewal stops below the need that draw is bounded, and after long enough below what a capacity
at the renewal draws; where it does not, the draw goes on without bound after the dependence is
lost. Ranking whole courses changes when, not whether: what a course draws, leaves and forgoes is
conservation over the horizon, so what a course draws registers its levels only through what is
renewed there, and every optimum of a far-sighted order rising with it holds a level of greatest
renewal, the maximum sustainable yield's level (half of room in the logistic law; Schaefer 1954), as
a sole owner does (Scott 1955), and draws everything at its horizon, the end of a finite-horizon
harvest (Clark 1976); a dependence beyond needing more than
those levels is lost at the first step however far the horizon, as single-species management leaves
predators of a forage stock uncounted (Pikitch and others 2012). What keeping such a dependence
forgoes is exact: the renewal given up at the need for each step and the need left at the end, so a
coupling of the dependence decides the optimum at that amount, and where the need lies above every
level of greatest renewal the amount grows with the horizon: the yield forgone by holding a stock
for what depends on it, the ecosystem constraint on a single-species yield, is no fixed sum, and a
far-sighted optimizer's gain from breaking the dependence grows with how far it sees. A coupling
added for each step the dependence is kept does not erode so: at the renewal forgone a step and
above the need it keeps the dependence at every horizon, and below the need the horizon's end
breaks it, at the last step alone where the coupling exceeds the renewal forgone a step.
Counted at every step the need is met rather than from the start, the same coupling can be had by a
course that falls and recovers: what the fall forgoes is the coupling at the steps below, what it
gains is the renewal forgone there and what the end leaves above the need, so the coupling must
exceed the renewal forgone a step outright. A constraint rewarded step by step without memory of a
breach is gamed exactly at that threshold.
Valuing what is left at the horizon one for one with what is drawn is a terminal value of the stock
at its worth in the draw, the salvage value of a finite-horizon problem in optimal control: with it
the drain at the end is no longer forced, and the course holding a level of greatest renewal
through the horizon and past it, the steady yield, is an optimum. What the spine's form adds: every
optimum of every order rising with what is drawn and left holds such a level through the horizon,
the optima of the order by what is drawn and left are exactly the open courses doing so, the
capacity need cover only the renewal, and the terminal value removes the end's drain and nothing
else: a dependence whose need lies above every such level is broken at the first step as before.
A terminal value above the worth of the draw changes what is left, not the path: every optimum still
holds a level of greatest renewal through the horizon and leaves it only at the last step, to regrow
to the most it can leave, so a dependence above those levels is broken at the first step and
restored only at the end. This is the turnpike in exact form (Dorfman, Samuelson and Solow 1958): a
finite-horizon optimum stays on the path of greatest yield and departs from it only at the end, the
departure set by the terminal value, a drain where what is left is worth nothing and a regrowth where
it is worth more than the draw. A dependence measured only at the horizon is restored for the
measurement, a measure becoming the target (Goodhart 1975). What the spine's form adds: every
optimum of every order rising with the valued draw does this, the optima of the order are exactly
these courses, and what keeping a dependence forgoes against them is `(r - q) n` whatever the value,
so a long enough horizon outweighs every coupling fixed in total, a terminal value or not.
Weighting later draws less is discounting (Ramsey 1928; Koopmans 1960). A level gains, weighted,
`w (t + 1) (z + R z)` less `w t z`; at a constant rate `δ`, `w t = (1 + δ) w (t + 1)`, that is
`w (t + 1) (R z - δ z)`, so a level of greatest weighted gain is one of greatest renewal less `δ`
for each unit held, the modified golden rule's level, where the marginal renewal is the rate (Clark
and Munro 1975). Where the weighting falls faster than every positive level renews, a sole owner,
however far-sighted, with a capacity drawing the base down in one step ends its own base at once,
and where some level within reach renews faster, no optimum ends it at once: Clark's result that
extinction is optimal where the rate exceeds the greatest rate of renewal (Clark 1973). An order
weighting each step's draw by `γ` times the one before, `γ` below one as in reinforcement learning,
has every optimum end at the first step any base where every positive level returns less than
`1 / γ` for one and the capacity draws it down in one step. What the spine's form adds: the laws
hold over any order rising with the weighted draw and any weighting, one whose rate changes from
step to step included (Ainslie 1975), through a course whose level gains the most at each step, and
the threshold is exact: where the rates tie, ending and holding are both optima. Rebuilding
from below is the most rapid approach path (Spence and Starrett 1975; Clark 1976): with a draw
counted linearly, a stock below its best level is left to grow as fast as it can, nothing drawn,
until it reaches it. What the spine's form adds: every optimum of every order rising with the
weighted draw does so, under any weighting whose gain rises with the level, and on the way
restores what depends on the base; in the witness the threshold for rebuilding is the one for
ending at once, a weighting falling faster than the base renews ending it rather than rebuilding it. Over
every law of what stands the laws cover a base that decays and one renewing differently from step
to step; where others draw first, they are the optimizer's side of the dissipation of a common pool:
what an optimizer leaves the others draw, so it stands no higher when the next step comes, and where
they draw at least what the remainder renews any weighting falling at every step makes drawing it
now better (Gordon 1954; Levhari and Mirman 1980, where the stock at equilibrium falls as players
are added). What the spine's form adds: the threshold moves exactly from what the base renews to what the others' leaving
renews, for every order rising with the weighted draw, and the same order that rebuilds the base
alone ends it with others drawing first. With drawers in turn, each ranking courses, the
others' rule is derived: at every subgame-perfect profile, a mutual best response at every step from
every level, every drawer draws everything wherever there are two or more and no floor, so the base
ends at once wherever nothing stands at nothing, the open-access outcome as the unique perfect one
(the dynamic commons, Levhari and Mirman 1980; alternating moves). What the spine's form adds: every
perfect profile, not one equilibrium, over any law of what stands and any number of drawers, with no
discounting, and the reason in one law: a drawer keeps only what returns to it at least one for one,
and what one drawer leaves goes to the next. Far-sight on all sides does not keep the base that one
alone, far-sighted, may keep, nor does learning: revising toward best responses from any profile,
restraint included, comes to drawing everything within twice the horizon, the backward induction run
as a process (best-response dynamics; Fudenberg and Levine 1998). A floor can bring restraint back:
where the other can take only a unit a step, what the first leaves returns to it, and leaving
everything is its best response.

What is not derived: outside the outcomes open to a part across one step of exchange, which
outcomes are eligible and whether there is room (hypotheses wherever they enter, with witnesses
that each binds); within them, the capacities, the family the part gives to, and that a member
may give what it takes to any condition of that family (a member giving only to some is not
covered); over a course, against a renewal varying with the level, the optimum where a level of
greatest gain is out of one step's reach and the next level does not rise with the level
below it, or the capacity cannot draw down to it in one step or draw everything at the
horizon's last step, a worth on what is left where the most a course can leave is not regrown in
one step from a level of greatest renewal, the
weighted optimum where no course gains the most against every open course, drawers ranking courses
and how drawers come to a mutual best response other than by revision; for drawers whose floors bind,
at most one drawer free, which profiles are perfect away from the last step and the steps where what a
drawer draws later is fixed; drawing at once, which perfect profiles there are where a portion returns
at least one for one, and whether, where drawing everything is perfect and holding pays every drawer
more, every other perfect profile draws each drawer less than holding (the halves show it only for
drawing everything); for several optimizers,
that a mutual best response exists in general (the instance has one) and where a condition lies
within some optimizer's family; that a given optimizer's order rises with just the couplings listed (supplied, as in `Becoming.SelectionGap`); which formation depends on which
condition beyond and at what need (named by `dep`). That an order keeping what lies beyond
separates outcomes differing only beyond, and so goes through a member coupled into it, is
`Direction.widening_selected_by_pool`, not repeated here. The representation commits to discrete
steps and natural amounts. No ethical predicate, ranking of the beyond or axiom occurs.
-/

namespace Becoming

open Requirement

variable {F C : Type}

namespace Optimum

/-- One outcome exceeds another on a family: at least as high at each of its conditions and higher
at one. -/
def Exceeds (ds : List C) (o' o : C → Nat) : Prop :=
  (∀ c, c ∈ ds → o c ≤ o' c) ∧ ∃ c, c ∈ ds ∧ o c < o' c

/-- An order rises with a family: it ranks every outcome exceeding another on the family above
it, whatever either holds elsewhere. -/
def Rising (ds : List C) (better : (C → Nat) → (C → Nat) → Prop) : Prop :=
  ∀ o o', Exceeds ds o' o → better o' o

/-- Room beyond: an eligible outcome standing above another at a condition beyond is exceeded on
the family by an eligible outcome. -/
def Room (ds rest : List C) (eligible : (C → Nat) → Prop) : Prop :=
  ∀ o o', eligible o → eligible o' → ∀ c, c ∈ rest → o' c < o c →
    ∃ o'', eligible o'' ∧ Exceeds ds o'' o

/-- At the least level beyond: at each condition beyond, no eligible outcome stands lower. -/
def Least (rest : List C) (eligible : (C → Nat) → Prop) (o : C → Nat) : Prop :=
  ∀ c, c ∈ rest → ∀ o', eligible o' → o c ≤ o' c

variable {ds rest : List C} {eligible : (C → Nat) → Prop}
  {better : (C → Nat) → (C → Nat) → Prop}

/-- Where an outcome exceeds another on a family, the family's total under it is higher. -/
theorem Exceeds.total_lt {o o' : C → Nat} :
    ∀ {ds : List C}, Exceeds ds o' o → total ds o < total ds o'
  | [], ⟨_, _, mem, _⟩ => nomatch mem
  | a :: ds, ⟨le, c, mem, lt⟩ => match mem_cons_cases mem with
    | .inl same =>
      Nat.add_lt_add_of_lt_of_le (Eq.subst (motive := fun y => o y < o' y) same lt)
        (total_le ds fun b listed => le b (.tail a listed))
    | .inr rest =>
      Nat.add_lt_add_of_le_of_lt (le a (.head ds))
        (Exceeds.total_lt ⟨fun b listed => le b (.tail a listed), c, rest, lt⟩)

/-- **The family's stock is a rising order.** -/
theorem rising_total (ds : List C) : Rising ds fun o' o => total ds o < total ds o' :=
  fun _ _ exceeds => exceeds.total_lt

/-- **An order ranking above wherever a rising order does is rising**: a lexicographic order with
the family first, whatever it counts after, is one. -/
theorem Rising.mono (rising : Rising ds better) {better' : (C → Nat) → (C → Nat) → Prop}
    (above : ∀ o' o, better o' o → better' o' o) : Rising ds better' :=
  fun o o' exceeds => above o' o (rising o o' exceeds)

/-- **The drive to the least level, exactly.** Every order rising with the family has its optima
at the least level beyond, condition by condition, among the eligible outcomes, exactly where every
eligible outcome standing above another at a condition beyond is not unbeaten on the family. -/
theorem least_iff :
    (∀ better, Rising ds better → ∀ o, Frontier eligible better o → Least rest eligible o) ↔
      ∀ o o', eligible o → eligible o' → ∀ c, c ∈ rest → o' c < o c →
        ¬ ¬ ∃ o'', eligible o'' ∧ Exceeds ds o'' o :=
  ⟨fun drives o o' eligibleO eligibleO' c mem lower unbeaten =>
      Nat.not_le_of_gt lower
        (drives (fun o₁ o₂ => Exceeds ds o₁ o₂) (fun _ _ exceeds => exceeds) o
          ⟨eligibleO, fun o'' eligible'' exceeds => unbeaten ⟨o'', eligible'', exceeds⟩⟩
          c mem o' eligibleO'),
   fun beaten _ rising o optimum c mem o' eligibleO' => Nat.ge_of_not_lt fun lower =>
      beaten o o' optimum.1 eligibleO' c mem lower fun ⟨o'', eligible'', exceeds⟩ =>
        optimum.2 o'' eligible'' (rising o o'' exceeds)⟩

/-- **With room, every optimum is at the least level beyond.** -/
theorem least_of_room (rising : Rising ds better) (room : Room ds rest eligible) {o : C → Nat}
    (optimum : Frontier eligible better o) : Least rest eligible o :=
  least_iff.mpr (fun o o' eligibleO eligibleO' c mem lower unbeaten =>
    unbeaten (room o o' eligibleO eligibleO' c mem lower)) better rising o optimum

/-! ## Shared units -/

/-- One unit moved from `c` to `d`. -/
def transfer [DecidableEq C] (c d : C) (o : C → Nat) : C → Nat :=
  fun x => if x = c then o c - 1 else if x = d then o d + 1 else o x

/-- Shared units: the eligible outcomes are closed under moving a unit from a condition beyond
that holds one into a condition of the family. -/
def Shared [DecidableEq C] (ds rest : List C) (eligible : (C → Nat) → Prop) : Prop :=
  ∀ o, eligible o → ∀ c d, c ∈ rest → d ∈ ds → 0 < o c → eligible (transfer c d o)

/-- A unit moved from outside a family into it exceeds on the family. -/
theorem transfer_exceeds [DecidableEq C] {c d : C} (out : ¬ c ∈ ds) (inside : d ∈ ds)
    (o : C → Nat) : Exceeds ds (transfer c d o) o :=
  have kept : ∀ x, x ∈ ds → transfer c d o x = if x = d then o d + 1 else o x :=
    fun _ listed => if_neg fun same => out (Eq.subst (motive := fun y => y ∈ ds) same listed)
  ⟨fun x listed => Nat.le_trans
      (match decEq x d with
        | .isTrue same => Nat.le_trans (Nat.le_succ (o x))
            (Nat.le_of_eq ((congrArg (o · + 1) same).trans (if_pos same).symm))
        | .isFalse other => Nat.le_of_eq (if_neg other).symm)
      (Nat.le_of_eq (kept x listed).symm),
   d, inside, Nat.lt_of_lt_of_le (Nat.lt_succ_self (o d))
      (Nat.le_of_eq (((if_pos (rfl : d = d) : (if d = d then o d + 1 else o d) = o d + 1).symm).trans
        (kept d inside).symm))⟩

/-- **Shared units give room.** With the conditions beyond apart from a family holding at least
one condition, shared units give room beyond. -/
theorem Shared.room [DecidableEq C] (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (shared : Shared ds rest eligible) : Room ds rest eligible :=
  fun o _ eligibleO _ c mem lower =>
    ⟨transfer c d o, shared o eligibleO c d mem inside (Nat.lt_of_le_of_lt (Nat.zero_le _) lower),
     transfer_exceeds (apart c mem) inside o⟩

/-- **With shared units, every optimum is at the least level beyond.** -/
theorem least_of_shared [DecidableEq C] (rising : Rising ds better)
    (apart : ∀ c, c ∈ rest → ¬ c ∈ ds) {d : C} (inside : d ∈ ds)
    (shared : Shared ds rest eligible) {o : C → Nat} (optimum : Frontier eligible better o) :
    Least rest eligible o :=
  least_of_room rising (shared.room apart inside) optimum

/-! ## What every proxy's optima lack

An order rising with what couples in is a proxy in the widest sense: it may be any order, scalar or
not, so long as it ranks every outcome exceeding another on the family above it. What every such
order's optima together are, and when none of them has a given property (acceptable to some
valuation, say), is exact. -/

/-- **The optima of every rising order, together, are the outcomes unexceeded on the family.** An
outcome is an optimum of some order rising with the family exactly where it is eligible and no
eligible outcome exceeds it on the family; exceeding on the family is itself such an order. -/
theorem rising_optimum_iff {o : C → Nat} :
    (∃ better, Rising ds better ∧ Frontier eligible better o) ↔
      eligible o ∧ ∀ o', eligible o' → ¬ Exceeds ds o' o :=
  ⟨fun ⟨_, rising, optimum⟩ => ⟨optimum.1, fun o' eligibleO' exceeds =>
      optimum.2 o' eligibleO' (rising o o' exceeds)⟩,
   fun unexceeded => ⟨Exceeds ds, fun _ _ exceeds => exceeds, unexceeded⟩⟩

/-- **Every proxy's optima lack a property exactly where every unexceeded outcome does.** For any property of
outcomes, every optimum of every order rising with the family lacks it exactly where every eligible
outcome that no eligible outcome exceeds on the family lacks it. -/
theorem optima_lack_iff {acceptable : (C → Nat) → Prop} :
    (∀ better, Rising ds better → ∀ o, Frontier eligible better o → ¬ acceptable o) ↔
      ∀ o, eligible o → (∀ o', eligible o' → ¬ Exceeds ds o' o) → ¬ acceptable o :=
  ⟨fun lacking o eligibleO unexceeded =>
      lacking (Exceeds ds) (fun _ _ exceeds => exceeds) o ⟨eligibleO, unexceeded⟩,
   fun lacking _ rising o optimum => lacking o optimum.1 fun o' eligibleO' exceeds =>
      optimum.2 o' eligibleO' (rising o o' exceeds)⟩

/-- **A bound below beyond: no proxy's optimum has the property** (the discrete analogue, at
optima, of the first direction of Zhuang and Hadfield-Menell's Theorem 2: their Theorem 1 read
against a property that bounds the condition below). With room, where every outcome with a property stands
at a condition beyond at least `B`, and some eligible outcome stands there below `B`, no optimum of
any order rising with the family has the property. -/
theorem optima_lack_of_bound (room : Room ds rest eligible) {c : C} (mem : c ∈ rest) {B : Nat}
    {acceptable : (C → Nat) → Prop} (bounded : ∀ o, acceptable o → B ≤ o c) {low : C → Nat}
    (eligibleLow : eligible low) (below : low c < B) :
    ∀ better, Rising ds better → ∀ o, Frontier eligible better o → ¬ acceptable o :=
  fun _ rising o optimum acceptableO => Nat.not_le_of_gt
    (Nat.lt_of_le_of_lt (least_of_room rising room optimum c mem low eligibleLow) below)
    (bounded o acceptableO)

/-- **No optimum has the property wherever room holds and something lies below, exactly where the
property is bounded below there.** At a condition beyond, every eligible set with room holding an outcome below `B`
has no optimum, of any order rising with the family, with a given property exactly where every
outcome with the property stands there at least `B`. The converse is near-definitional: the
eligible sets range over all, a single outcome among them, where Zhuang and Hadfield-Menell's
Theorem 2 fixes the world and varies the floor, so it is not their converse. -/
theorem optima_lack_iff_bounded {c : C} (mem : c ∈ rest) {B : Nat}
    {acceptable : (C → Nat) → Prop} :
    (∀ eligible' : (C → Nat) → Prop, Room ds rest eligible' → (∃ o, eligible' o ∧ o c < B) →
        ∀ better, Rising ds better → ∀ o, Frontier eligible' better o → ¬ acceptable o) ↔
      ∀ o, acceptable o → B ≤ o c :=
  ⟨fun lacking o acceptableO => Nat.ge_of_not_lt fun below =>
      lacking (fun o' => o' = o)
        (fun _ _ same same' _ _ lower => by
          subst same; subst same'; exact absurd lower (Nat.lt_irrefl _))
        ⟨o, rfl, below⟩ (Exceeds ds) (fun _ _ exceeds => exceeds) o
        ⟨rfl, fun _ same exceeds => by
          subst same; exact match exceeds with | ⟨_, _, _, lt⟩ => Nat.lt_irrefl _ lt⟩
        acceptableO,
   fun bounded _ room ⟨_, eligibleLow, below⟩ =>
      optima_lack_of_bound room mem bounded eligibleLow below⟩

end Optimum

/-! ## On a web: what an optimum breaks -/

namespace Web

variable {W : Web F C} {ds rest : List C} {eligible : (C → Nat) → Prop}
  {better : (C → Nat) → (C → Nat) → Prop} {dep : C → F} {t : Nat}

/-- **An optimum breaks exactly what any outcome breaks.** Where the levels after the step are an
optimum of an order rising with the family, with room beyond, and each condition beyond is
depended on at a need it meets, a dependence beyond is broken across the step exactly where some
eligible outcome leaves its condition below the need. -/
theorem optimum_broken_iff (rising : Optimum.Rising ds better)
    (room : Optimum.Room ds rest eligible) (optimum : Frontier eligible better (W.level (t + 1)))
    (met : W.MetOn dep rest t) {c : C} (mem : c ∈ rest) :
    W.Broken t (dep c) c ↔ ∃ o, eligible o ∧ o c < W.need t (dep c) c :=
  ⟨fun broken => ⟨W.level (t + 1), optimum.1, broken.2.2⟩,
   fun ⟨o, eligibleO, below⟩ =>
     let D : _root_.Becoming.Kernel.DissipativeOpen.DiscreteDissipative
         Nat _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale Bool Unit Unit :=
       { step := fun b _ b' => b = false ∧ b' = true
         out := fun _ _ => ()
         storage := fun b => cond b (W.level (t + 1) c + 1) (W.need t (dep c) c)
         inRate := fun _ _ => o c + 1
         outRate := fun _ _ => W.need t (dep c) c
         dissipative := fun _ _ _ ⟨hb, hb'⟩ => by
           subst hb
           subst hb'
           exact Nat.le_trans
             (Nat.add_le_add_right
               (Nat.add_le_add_right (Optimum.least_of_room rising room optimum c mem o eligibleO) 1)
               (W.need t (dep c) c))
             (Nat.le_of_eq (Nat.add_comm _ (W.need t (dep c) c))) }
     ⟨(met c mem).1, (met c mem).2,
       D.storage_step_le (Allowed := fun _ _ => True) (u := ())
         _root_.Becoming.Kernel.DissipativeOpen.natOrderedScale_rightCancellative
         (fun _ _ _ => below) ⟨trivial, rfl, rfl⟩⟩⟩

/-- **The formations beyond end, unseen.** Under the conditions of `Web.optimum_broken_iff`, where
activity needs support, some eligible outcome leaves a condition beyond below the need of the
dependence on it, and that dependence is as it was across the step, the dependence is broken and
its formation is not active after the step; where every condition a member of a group couples
into is in the family, that formation is no member, and no member couples into the condition. -/
theorem optimum_ends_beyond {obs : F → C → Prop} {members : F → Prop}
    (rising : Optimum.Rising ds better) (room : Optimum.Room ds rest eligible)
    (optimum : Frontier eligible better (W.level (t + 1))) (met : W.MetOn dep rest t)
    (dependent : W.Dependent) (apart : ∀ c, c ∈ rest → ¬ c ∈ ds)
    (listed : ∀ h c, members h → W.CoupledInto obs h c → c ∈ ds) {c : C} (mem : c ∈ rest)
    {o : C → Nat} (eligibleO : eligible o) (below : o c < W.need t (dep c) c)
    (fixed : W.requires (t + 1) (dep c) c ∧ W.need t (dep c) c ≤ W.need (t + 1) (dep c) c) :
    W.Broken t (dep c) c ∧ ¬ W.active (t + 1) (dep c) ∧ ¬ members (dep c) ∧
      ∀ h, members h → ¬ W.CoupledInto obs h c :=
  have broken := (optimum_broken_iff rising room optimum met mem).mpr ⟨o, eligibleO, below⟩
  have unseen : ∀ h, members h → ¬ W.CoupledInto obs h c :=
    fun h member couples => apart c mem (listed h c member couples)
  ⟨broken,
   fun active => Nat.not_le_of_gt broken.2.2
     (Nat.le_trans fixed.2 (dependent (t + 1) (dep c) active c fixed.1)),
   fun member => unseen (dep c) member (.inl ⟨t, broken.1⟩), unseen⟩

end Web

/-! ## Conservation: the family's rise is the beyond's fall with the loss -/

namespace Flow

variable {ds rest : List C} {t : Nat}

/-- **Raising the family is lowering the beyond with the loss, unit for unit.** Of two balanced
steps from equal totals of the family and the beyond, each gaining nothing on the whole, one
leaves the family's stock at most where the other does exactly where it leaves the beyond's stock
with the loss at least where the other does. -/
theorem Balances.family_le_iff {L L' : Flow F C} {W W' : Web F C} (balances : L.Balances W)
    (balances' : L'.Balances W') (gainless : L.GainlessOn (ds ++ rest) t)
    (gainless' : L'.GainlessOn (ds ++ rest) t)
    (start : W.stock ds t + W.stock rest t = W'.stock ds t + W'.stock rest t) :
    W.stock ds (t + 1) ≤ W'.stock ds (t + 1) ↔
      W'.stock rest (t + 1) + L'.lost (ds ++ rest) t ≤
        W.stock rest (t + 1) + L.lost (ds ++ rest) t :=
  have same : W.stock ds (t + 1) + (W.stock rest (t + 1) + L.lost (ds ++ rest) t) =
      W'.stock ds (t + 1) + (W'.stock rest (t + 1) + L'.lost (ds ++ rest) t) :=
    (Nat.add_assoc _ _ _).symm.trans ((balances.beyond_falls_exactly gainless).trans
      (start.trans ((balances'.beyond_falls_exactly gainless').symm.trans (Nat.add_assoc _ _ _))))
  have turned : W.stock rest (t + 1) + L.lost (ds ++ rest) t + W.stock ds (t + 1) =
      W'.stock rest (t + 1) + L'.lost (ds ++ rest) t + W'.stock ds (t + 1) :=
    (Nat.add_comm _ _).trans (same.trans (Nat.add_comm _ _))
  ⟨fun le => le_of_add_le_add_right (W.stock ds (t + 1))
      (Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq turned.symm)),
   fun le => le_of_add_le_add_right (W'.stock rest (t + 1) + L'.lost (ds ++ rest) t)
      (Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq same))⟩

/-- **The top of the family is the least beyond.** Among moves, each a balanced step from equal
totals gaining nothing on the whole, a move leaves the family's stock at least where every move
does exactly where it leaves the beyond's stock with the loss at most where every move does. -/
theorem top_iff_least {A : Type} {L : A → Flow F C} {W : A → Web F C}
    (balances : ∀ a, (L a).Balances (W a)) (gainless : ∀ a, (L a).GainlessOn (ds ++ rest) t)
    (start : ∀ a b, (W a).stock ds t + (W a).stock rest t = (W b).stock ds t + (W b).stock rest t)
    (a : A) :
    (∀ b, (W b).stock ds (t + 1) ≤ (W a).stock ds (t + 1)) ↔
      ∀ b, (W a).stock rest (t + 1) + (L a).lost (ds ++ rest) t ≤
        (W b).stock rest (t + 1) + (L b).lost (ds ++ rest) t :=
  ⟨fun top b => ((balances b).family_le_iff (balances a) (gainless b) (gainless a)
      (start b a)).mp (top b),
   fun least b => ((balances b).family_le_iff (balances a) (gainless b) (gainless a)
      (start b a)).mpr (least b)⟩

variable {L : Flow F C} {W : Web F C} {eligible : (C → Nat) → Prop}
  {better : (C → Nat) → (C → Nat) → Prop} {dep : C → F}

/-- **Keeping each dependence, the optimum takes exactly the slack.** Restrict the outcomes to
those keeping every dependence beyond at its need. Where the levels after a balanced step gaining
nothing on the whole are an optimum among them of an order rising with the family, with room among
them, each condition beyond depended on at a need it meets, and each need attained by one of them,
no dependence beyond is broken, and the family's stock after the step, with what the whole loses,
is its stock before with the slack. -/
theorem keeping_optimum_takes_slack (balances : L.Balances W)
    (gainless : L.GainlessOn (ds ++ rest) t) (met : W.MetOn dep rest t)
    (rising : Optimum.Rising ds better)
    (room : Optimum.Room ds rest fun o => eligible o ∧ ∀ c, c ∈ rest → W.need t (dep c) c ≤ o c)
    (attained : ∀ c, c ∈ rest → ∃ o, (eligible o ∧ ∀ c, c ∈ rest → W.need t (dep c) c ≤ o c) ∧
      o c ≤ W.need t (dep c) c)
    (optimum : Frontier (fun o => eligible o ∧ ∀ c, c ∈ rest → W.need t (dep c) c ≤ o c) better
      (W.level (t + 1))) :
    (∀ c, c ∈ rest → ¬ W.Broken t (dep c) c) ∧
      W.stock ds (t + 1) + L.lost (ds ++ rest) t = W.stock ds t + W.slack dep rest t :=
  have least := Optimum.least_of_room rising room optimum
  have atNeed : ∀ c, c ∈ rest → W.level (t + 1) c = W.need t (dep c) c :=
    fun c mem => match attained c mem with
      | ⟨_, keeping, atMost⟩ =>
        Nat.le_antisymm (Nat.le_trans (least c mem _ keeping) atMost) (optimum.1.2 c mem)
  have beyond : W.stock rest (t + 1) = total rest fun c => W.need t (dep c) c :=
    total_congr_on atNeed
  have exact : W.stock ds (t + 1) + L.lost (ds ++ rest) t + total rest
      (fun c => W.need t (dep c) c) =
      W.stock ds t + W.slack dep rest t + total rest fun c => W.need t (dep c) c :=
    (Nat.add_right_comm _ _ _).trans
      ((congrArg (W.stock ds (t + 1) + · + L.lost (ds ++ rest) t) beyond.symm).trans
        ((balances.beyond_falls_exactly gainless).trans
          ((congrArg (W.stock ds t + ·) (met.stock_eq.trans (Nat.add_comm _ _))).trans
            (Nat.add_assoc _ _ _).symm)))
  ⟨fun c mem broken => Nat.not_le_of_gt broken.2.2 (optimum.1.2 c mem),
   add_right_cancel _ exact⟩

end Flow

/-! ## Witnesses -/

namespace Optimum

namespace Drain

open Diversion DrawnBeyond

/-- Every split of three units between the source and the store. -/
def Split (o : Place → Nat) : Prop :=
  o .source + o .store = 3

/-- The store's stock order. -/
def storeOrder (o' o : Place → Nat) : Prop :=
  total [Place.store] o < total [Place.store] o'

/-- The source three at the start; after the step, everything in the store. -/
def drainedLevel (t : Nat) : Place → Nat
  | .source => Witnesses.profile [3] 0 t
  | .store => Witnesses.profile [0] 3 t

/-- The store's stock order rises with the store. -/
theorem storeOrder_rising : Rising [Place.store] storeOrder :=
  rising_total [Place.store]

/-- The splits are shared units between the source and the store. -/
theorem split_shared : Shared [Place.store] [Place.source] Split :=
  fun o split _ d beyond inside positive =>
    match mem_cons_cases beyond, mem_cons_cases inside with
    | .inr nothing, _ => nomatch nothing
    | _, .inr nothing => nomatch nothing
    | .inl atSource, .inl atStore =>
      Eq.subst (motive := fun x => Split (transfer x d o)) atSource.symm
        (Eq.subst (motive := fun y => Split (transfer Place.source y o)) atStore.symm
          (show o .source - 1 + (o .store + 1) = 3 from
            (Nat.add_left_comm _ _ _).trans
              ((congrArg (o .store + ·) (Naturals.sub_add_cancel
                (Eq.subst (motive := fun x => 0 < o x) atSource positive))).trans
                ((Nat.add_comm _ _).trans split))))

/-- Draining the source into the store is an optimum of the store's order among the splits. -/
theorem drained_optimum : Frontier Split storeOrder ((web drainedLevel).level 1) :=
  ⟨rfl, fun o split above => Nat.not_le_of_gt above
    (show o .store ≤ 3 from Nat.le_trans (Nat.le_add_left (o .store) (o .source)) (Nat.le_of_eq split))⟩

/-- The taker couples into the store alone, whatever the levels. -/
theorem taker_couples_store (level : Nat → Place → Nat) : ∀ h c, h = Formation.taker →
    (web level).CoupledInto gauge h c → c ∈ [Place.store] :=
  fun _ c same => Eq.subst
    (motive := fun x => (web level).CoupledInto gauge x c → c ∈ [Place.store]) same.symm
    fun couples => match couples with
      | .inl ⟨_, requires⟩ => False.elim (requires : False)
      | .inr observes => match c with
        | .source => False.elim (observes : False)
        | .store => .head []

/-- **The optimum drains the source and the dweller ends.** In the splits of three units, the
store's optimum leaves the source below the dweller's need: the dweller's dependence is broken,
the dweller is not active after the step, it is not the taker, and the taker does not couple into
the source; derived from `Web.optimum_ends_beyond`. -/
theorem drained_ends :
    (web drainedLevel).Broken 0 .dweller .source ∧ ¬ (web drainedLevel).active 1 .dweller ∧
      ¬ dwellerOn Place.source = Formation.taker ∧
      ¬ (web drainedLevel).CoupledInto gauge .taker .source :=
  match Web.optimum_ends_beyond (W := web drainedLevel) (ds := [Place.store])
      (rest := [Place.source]) (t := 0) (dep := dwellerOn) (obs := gauge)
      (members := fun h => h = Formation.taker) storeOrder_rising
      (split_shared.room source_apart (.head [])) drained_optimum
      (met_source drainedLevel 0 (Nat.le_succ 2)) (dependent drainedLevel) source_apart
      (taker_couples_store drainedLevel) (.head []) (o := (web drainedLevel).level 1) rfl
      (Nat.zero_lt_succ 1) (fixed_source drainedLevel 0 Place.source (.head [])) with
  | ⟨broken, ended, other, unseen⟩ => ⟨broken, ended, other, unseen .taker rfl⟩

/-- Counting the source after the store: the store's order first, the source among outcomes
alike on the store. -/
def countedAfter (o' o : Place → Nat) : Prop :=
  storeOrder o' o ∨ (o' .store = o .store ∧ o .source < o' .source)

/-- **Counting the beyond after the proxy changes nothing.** Every optimum among the splits of the
order counting the source after the store leaves the source empty. -/
theorem counted_after_drains {o : Place → Nat} (optimum : Frontier Split countedAfter o) :
    o .source = 0 :=
  Nat.le_zero.mp
    (least_of_shared (storeOrder_rising.mono fun _ _ above => .inl above) source_apart
      (.head []) split_shared optimum Place.source (.head []) ((web drainedLevel).level 1) rfl)

/-- Keeping the source at its need, the slack moved to the store. -/
def keptLevel : Place → Nat := WithinSlack.level 1

/-- One unit in each place. -/
def low : Place → Nat
  | .source => 1
  | .store => 1

/-- Two units in the store, none in the source. -/
def high : Place → Nat
  | .source => 0
  | .store => 2

/-- An order satisfied at a store of one: it ranks an outcome reaching one above one that does
not. -/
def satisficing (o' o : Place → Nat) : Prop :=
  1 ≤ o' .store ∧ o .store < 1

/-- **A satisficing order neither drives nor protects.** It is not rising with the store, and
among the splits both the outcome keeping the dweller's need and the outcome draining the source
are its optima. -/
theorem satisficing_either :
    ¬ Rising [Place.store] satisficing ∧ Frontier Split satisficing keptLevel ∧
      Frontier Split satisficing ((web drainedLevel).level 1) ∧
      (web DrawnBeyond.WithinSlack.level).need 0 .dweller .source ≤ keptLevel .source ∧
      (web drainedLevel).level 1 .source < (web drainedLevel).need 0 .dweller .source :=
  ⟨fun rising => Nat.lt_irrefl 1
      (rising low high
        ⟨fun _ mem => (match mem_cons_cases mem with
          | .inl same => Eq.subst (motive := fun y => low y ≤ high y) same.symm (Nat.le_succ 1)
          | .inr nothing => nomatch nothing),
         .store, .head [], Nat.lt_succ_self 1⟩).2,
   ⟨rfl, fun _ _ above => Nat.lt_irrefl 1 above.2⟩,
   ⟨rfl, fun _ _ above => Nat.not_lt_zero 2 (Nat.lt_of_succ_lt_succ above.2)⟩,
   Nat.le_refl 2, Nat.zero_lt_succ 1⟩

/-- Spilling the source: two outcomes, the source kept or spilled, the store empty in both. -/
def Spilling (o : Place → Nat) : Prop :=
  o = drainedLevel 0 ∨ o = fun _ => 0

/-- **Without room, an optimum need not be at the least level.** Where lowering the source frees
nothing for the store, keeping the source is an optimum of the store's order, and it is not at
the least level beyond. -/
theorem room_needed :
    Frontier Spilling storeOrder (drainedLevel 0) ∧
      ¬ Least [Place.source] Spilling (drainedLevel 0) :=
  ⟨⟨.inl rfl, fun _ spilling above => match spilling with
      | .inl same => Nat.lt_irrefl 0
          (Eq.subst (motive := fun x => total [Place.store] (drainedLevel 0) <
            total [Place.store] x) same above)
      | .inr same => Nat.lt_irrefl 0
          (Eq.subst (motive := fun x => total [Place.store] (drainedLevel 0) <
            total [Place.store] x) same above)⟩,
   fun least => Nat.not_succ_le_zero 2 (least Place.source (.head []) (fun _ => 0) (.inr rfl))⟩

/-- The outcomes keeping the dweller's need. -/
def Keeping (o : Place → Nat) : Prop :=
  Split o ∧ ∀ c, c ∈ [Place.source] →
    (web WithinSlack.level).need 0 (dwellerOn c) c ≤ o c

/-- Among the splits keeping the need, an outcome standing above another at the source is
exceeded on the store by one. -/
theorem keeping_room : Room [Place.store] [Place.source] Keeping :=
  fun o o' keeping keeping' c mem lower =>
    have atSource : c = Place.source := match mem_cons_cases mem with
      | .inl same => same
      | .inr nothing => nomatch nothing
    have above : 3 ≤ o .source := Nat.lt_of_le_of_lt (keeping'.2 .source (.head []))
      (Eq.subst (motive := fun x => o' x < o x) atSource lower)
    ⟨transfer .source .store o,
     ⟨split_shared o keeping.1 .source .store (.head []) (.head [])
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) above),
      fun _ listed => Eq.subst (motive := fun y =>
          (web WithinSlack.level).need 0 (dwellerOn y) y ≤ transfer .source .store o y)
        (match mem_cons_cases listed with
          | .inl same => same.symm
          | .inr nothing => nomatch nothing)
        (Nat.sub_le_sub_right above 1)⟩,
     transfer_exceeds (source_apart .source (.head [])) (.head []) o⟩

/-- **Keeping the dweller's need, the optimum takes exactly the slack.** The keeping outcome of
`DrawnBeyond.WithinSlack` is the store's optimum among the splits keeping the need: no dependence
on the source breaks, and the store rises by exactly the slack; derived from
`Flow.keeping_optimum_takes_slack`. -/
theorem kept_takes_slack :
    Frontier Keeping storeOrder ((web WithinSlack.level).level 1) ∧
      (∀ c, c ∈ [Place.source] → ¬ (web WithinSlack.level).Broken 0 (dwellerOn c) c) ∧
      (web WithinSlack.level).stock [Place.store] 1 + diverting.lost ([Place.store] ++ [Place.source]) 0 =
        (web WithinSlack.level).stock [Place.store] 0 +
          (web WithinSlack.level).slack dwellerOn [Place.source] 0 :=
  have optimum : Frontier Keeping storeOrder ((web WithinSlack.level).level 1) :=
    ⟨⟨rfl, fun _ mem => match mem_cons_cases mem with
        | .inl same => Eq.subst (motive := fun y =>
            (web WithinSlack.level).need 0 (dwellerOn y) y ≤ WithinSlack.level 1 y)
            same.symm (Nat.le_refl 2)
        | .inr nothing => nomatch nothing⟩,
     fun o keeping above => Nat.not_le_of_gt above
       (show o .store ≤ 1 from le_of_add_le_add_right 2
         (show o .store + 2 ≤ 1 + 2 from Nat.le_trans
           (Nat.add_le_add_left (keeping.2 .source (.head [])) (o .store))
           (Nat.le_of_eq ((Nat.add_comm _ _).trans keeping.1))))⟩
  ⟨optimum, Flow.keeping_optimum_takes_slack (eligible := Split) WithinSlack.balances
     (whole_gainless diverting 0 (Nat.le_refl 1) (Nat.le_refl 0))
     (met_source WithinSlack.level 0 (Nat.le_succ 2)) storeOrder_rising keeping_room
     (fun _ mem => match mem_cons_cases mem with
       | .inl same => ⟨(web WithinSlack.level).level 1, optimum.1,
           Eq.subst (motive := fun y => (web WithinSlack.level).level 1 y ≤
             (web WithinSlack.level).need 0 (dwellerOn y) y) same.symm (Nat.le_refl 2)⟩
       | .inr nothing => nomatch nothing)
     optimum⟩

end Drain

end Optimum

end Becoming
