# Amounts as a grain: a World of things under a World of numbers (draft, withdrawn)

**Withdrawn on 30 November 2026 after one independent read, before any build. It is kept as written so the next attempt can see what was proposed; its errors are listed in [NOTE.md](NOTE.md). Do not build from this page.**

Design, 30 November 2026, on main at `13e2be0333`. No Lean in the package, none built for this design, and no board claim: every stage below that builds Lean is claimed first. Drafted at [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-30-is-there-something-more-whole.md) ("Yes, draft it", section "Amount").

**The question.** Ren doubts the sentence "amounts are the root's second sort, represented and not derived". To him an amount is a recognition that things exist, a count of them in a model, and a signal a system makes to adjust; physics may have other amounts; there should be one way of seeing them.

**The proposal in four sentences.** A thing is a relatum whose level is nothing or one: it stands or it does not. An amount is the stock of a family of things, so a World of numbers is a World of things read at a coarser grain. Nothing new is added to the World model: the proposal is one relation between two Worlds, and the laws that relation carries. It does not derive balance; it moves the premise down a grain, where it says that a thing's standing changes only by its being given or taken.

**What it advances** (rule 6): a join in the map, between the World's amounts and the root's grains ([01 §6](../../../../../../theories/becoming/chapters/01-ROOT.md#renewal-and-grains): "at a coarser grain a pattern continues while its parts begin and end"); and a claim put to tests that could fail (§4).

## 1. What is already there

Read on 30 November before drafting; each line names where.

| Piece | Where | How far seen |
|---|---|---|
| Every relatum of a World has a level and an activity (`WebAt`: `level`, `active`) | `Becoming/World.lean` | read |
| A family's stock is the total of its members' levels; a balanced flow balances over every family (`stock`, `Flow.Balances.over`) | `Arising.lean`, `Flow.lean` | statements read |
| What stands is counted by a census, with the laws of counting what is active (`World.standing_counting_under`) | 01 §9.5; `Standing.lean` | the home's words; module head read |
| A listing's counts are exactly the tallies; a tally is the balance with no more ceasing than was listed (`tally_iff_counted`, `tally_iff`) | record `whole-law-of-counting` | statements read |
| The World's relations agree at a finer unit, and no reading of them gives the count (`World.atFinerUnit_agree`, `World.standing_not_read`) | 01 §8.6 | the home's words |
| Balance by selected unit matchings at each frame; lines are not World data | [U1's design](../u1-balance-under-units/DESIGN.md) | read in full |
| A flow's three sequences at a condition admit a listing exactly where it balances with the bound; at half steps, giving first, always | scratch `UnitsCensus.lean` of 30 November | compiled; one independent read |

The home lists as not shown "a root in which unit occurrences and their residence are fixed by relations independent of the counts" ([01 §8.6](../../../../../../theories/becoming/chapters/01-ROOT.md#r-standings-not-read-off-the-occurrence-model)). U1 went from numbers toward units and stopped at a limited interface. This design goes the other way: it starts from a World of things and asks what its coarse reading is.

## 2. How it differs from what was tried

- **From U1.** U1 added matchings to a World of numbers as extra data. Here the fine World is an ordinary World (same structures, same premises), and the units are its relata. Nothing is attached to frames.
- **From today's scratch check.** That check supplied a listing beside a flow. Here the listing is a World, so its units can be given, taken, required and active like any relatum.
- **What stays the same, said beforehand.** Balance is still a premise, now of the fine World. Which fine World lies under a coarse one is not fixed (§4, test 5). No proof of a central theorem is expected to get shorter (U1's round-trip test).

## 3. Definitions proposed (not built)

Names are placeholders for the review.

- **A World of things.** A web and flow over formations `F` and conditions `U` with `∀ t u, level t u ≤ 1` and `∀ t f u, take t f u ≤ 1 ∧ give t f u ≤ 1`. Every number in it is nothing or one, so it is three relations: `u` stands at `t`; `f` takes `u` at `t`; `f` gives `u` at `t`.
- **Read at a coarser grain.** Given a listing `members : Nat → C → List U` (each member once; members of different conditions apart; at each step holding every unit of the condition that stands at it or at the next step), the coarse web and flow over `F` and `C` have `level t c` the stock of `members t c`, and `take t f c`, `give t f c` the totals over `members t c`. The listing is indexed by the step because a level may grow without bound and a fixed finite family cannot hold it.

## 4. The tests, stated before any build

| # | Statement | Expected | What would count against |
|---|---|---|---|
| 1 | If the fine World balances, its coarse reading balances. | Pass, as a call of `Flow.Balances.over` and a swap of two totals. | It needs an argument of its own, or the step-indexed listing breaks the call. |
| 2 | In a World of things, across a step: the count standing after, with those ceasing to stand, is the count before with those coming to stand (the tally); and what is given with those ceasing is what is taken with those coming. Coarse balance is the two added. | Pass. The first is the stock's census; the second sums three cases of a thing's balance (comes, ceases, neither). | The second equation fails, or needs more than each thing's balance. |
| 3 | Every World whose flow balances is the coarse reading of some World of things that balances. | Pass, by positions filled from below, giving first and taking from the top, each formation's part by running totals over `present`. The largest piece: perhaps 250 to 400 lines with no automation. | No construction keeps each formation's totals with multiplicity in `present`; or it needs decided equality the World does not have. Then the result is stated for one formation present, and the wall is written down. |
| 4 | Replacing each thing by `k` things gives the coarse reading at a unit `k` times finer (`World.atFinerUnit`). | Pass. | The stock's finer-unit world is not such a reading. |
| 5 | Two Worlds of things with the same coarse reading need not be alike: at level one with one given and one taken, in one the thing that stood goes on standing and another passes through, in the other it ceases and another comes to stand. The numbers ceasing differ (0 and 1). | Pass, as two small witnesses. It is U1's "lines are not World data", stated between Worlds. | None expected; if the two are related by a renaming of units, the claim is wrong and is withdrawn. |
| 6 | Over a stretch, the sum of a condition's levels is the sum over its things of the steps each stands (total residence). | Pass, as a swap of two totals. Total residence is then fixed by the numbers, while each thing's residence is not (test 5's witnesses). | The listing indexed by the step makes the sum over things ill-formed without a list of every thing in the stretch. |
| 7 | Does any central theorem that takes balance get a proof through things and not through numbers? | No. | A yes would be the first consumer rerouted, and would change this design's weight. Not built unless tests 1 to 3 pass. |

Tests 1, 2, 5 and 6 are small. Test 3 is the one that could fail and the one the rest lean on: without it a World of things is one more model beside the World.

## 5. What it would and would not change

- **Would not:** the sentence "balance is represented, not derived". At the fine grain balance is still supposed. The 32 rows with balance in their statements keep their place.
- **Would, if tests 1 to 3 pass:** the home could say what the second sort is. A World's numbers are stocks of families in a World that is relations only, the choice of that World being free (test 5). The "not shown" quoted in §1 would be met in that sense: in a World of things the count is read off the relation "stands", because the unit is a relatum.
- **A reading, not a test:** that this is what Ren means by recognition (a thing is what is listed as one), by a model's quantity (the stock), and by a signal (a level a formation's response rises with, [01 §8.5](../../../../../../theories/becoming/chapters/01-ROOT.md#one-relation-or-two)). Test 4 is its formal part: the World's relations cannot tell which things were taken as one.

## 6. Not covered

- **A thing that moves.** Here a unit belongs to one condition. A thing taken from one condition and given to another as the same thing needs identity across conditions, which is U1's exchange attachment and its residual-against-faithful finding. Left out on purpose.
- **Amounts that are not whole numbers in one unit.** The ledger's `Amounts` measures by copies of a least loss; nothing here extends to it.
- **Readings that disturb.** In the operational kernel an amount is the outcome of a measurement, and two need not have a joint table. Whether a World level is such a reading was not looked for.
- **Conservation from symmetry.** Row SY's ground.

## 7. Stages, with stops

1. **This design and one independent read.** Done when the reader's findings are taken.
2. **Tests 1, 2, 5, 6 in scratch**, after a board claim. One overlay, one module, compile only. Stop if test 1 or 2 fails; write down why.
3. **Test 3 in scratch.** A cap is told before it starts. If the general construction does not close within the cap, state the one-formation case and the wall.
4. **Test 4**, then a second independent read of the whole.
5. **Placement, only if 1 to 3 pass:** a leaf above `Becoming.Flow`, `Becoming.Population` and `Becoming.Standing`, its place decided with the integrator; one record; a paragraph in 01 §8.6 that points here. Nothing in `Flow` or `World` is edited.

## 8. One choice for Ren

Whether to go past stage 1. The design can stand as a reviewed page with its tests unrun, as U1's did.
