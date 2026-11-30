# Row UX: draft sentences for the home

*AI-written draft, 30 November 2026, for the batch to install with the record (the chapter text is the record's reviewed source, so the two move together). Nothing here is applied on the branch. Each "old" is the text on main at the branch's merge base; each "new" stays within what is proved.*

## `theories/becoming/chapters/01-ROOT.md`, the theorem at `#r-standings-not-read-off-the-occurrence-model`

**1. The bullet "More than the unit is free", its last sentence.**

Old: "So no reading keeping agreement has, for every world, positive whole factors `p` and `q`, chosen world by world, with `q` times every standing equal to `p` times what it reads (`World.standing_not_read_up_to_unit`); this covers a reading in a finer unit and one in a coarser unit."

New: "So no reading keeping agreement has, for every world, positive whole factors `p` and `q`, chosen world by world, with `q` times every standing equal to `p` times what it reads (`World.standing_not_read_up_to_unit`); this covers a reading in a finer unit and one in a coarser unit. It is a case of one law: two worlds that agree on every such relation and stand at 1 and 2, and at 1 and 4, at the same two occurrences refute such a reading on any class of worlds holding both (`World.not_read_up_to_unit_of_pair`)."

**2. A new bullet after it.**

"- **With exchange too.** Two worlds on two relata, a condition and a formation that takes from it and gives nothing, each meet all eight premises ([§8.2](#world-premises)) and have something taken: standings 2, 1, 0 with takes 1, 1, and 4, 1, 0 with takes 3, 1 (`World.UnderExchange.linear_premised`, `World.UnderExchange.squared_premised`). They agree on every such relation, and their standings have no common factor (`World.UnderExchange.squared_agree`, `World.UnderExchange.not_scaled`). So by the same law no reading keeping agreement gives the standings up to a unit on any class of worlds holding both (`World.UnderExchange.standing_not_read_up_to_unit_under_exchange`): not on the worlds meeting every premise, nor on those of them in which something is taken (`World.UnderExchange.not_read_on_premised_worlds`, `World.UnderExchange.not_read_on_premised_worlds_with_taking`). In one of the two worlds the takes are equal and in the other they are not (`World.UnderExchange.linear_equal_takes`, `World.UnderExchange.squared_unequal_takes`); by the definition of `World.modelRelations`, the selection reads a take by its sign, and otherwise only in conservation's equation, which reads what is taken from one relatum across one step against standings and what is given, and does not compare two takes. A pair like the still pair (standings 1, 2 and 1, 4 at every step, nothing taken or given), but with each relatum active exactly while it stands, would also meet every premise (argued from the eight definitions, not built), so the first result need not rest on exchange."

**3. The modelling paragraph.**

Old: "for the relabelling, still worlds only."

New: "for the relabelling, still worlds, and with exchange one pair of worlds, the squares."

and after the link to `Becoming.UnreadStandings` add "; [`Becoming.UnreadUnderExchange`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnreadUnderExchange.lean)".

**4. "What is not shown", the first bullet.**

Old: "- what conservation's equation fixes of the standings in worlds with exchange: the worlds that refute a reading up to a unit are still worlds on two relata, and a reading up to a unit on worlds with exchange, or on any class without those two worlds, is not ruled out;"

New: "- what conservation's equation does fix of the standings in worlds with exchange, beyond not fixing them up to a unit on a class holding the premised pair: the worlds shown to refute a reading up to a unit are the two still worlds and two premised worlds with taking and no giving, needs or requirements, and a reading up to a unit on a class holding neither pair is not ruled out here; with exchange one relabelling, squaring, is shown, not a family;"

## The same section, row AM's reading "An amount as a count in a unit" (at its owner's word, row AM being closed)

Old: "The World's selected relations say the same at every finer unit, and in still worlds keep no more than the sign and the order of the standings ([above](#r-standings-not-read-off-the-occurrence-model)); a relation that reads a value, such as "standing is `n`", is not among them."

New: "The World's selected relations say the same at every finer unit; in still worlds they keep no more than the sign and the order of the standings, and two worlds meeting every premise, with something taken, agree on all of them with no common factor ([above](#r-standings-not-read-off-the-occurrence-model)); a relation that reads a value, such as "standing is `n`", is not among them, nor one that compares two takes (conservation's equation reads what is taken from one relatum against standings and what is given)."

Row AM's owner also asked that UX's reader pass over two things of AM's that had no second read. The reader's word:

- **The sentence at the end of "How the grammar's counting and the World's amounts meet"** ("Which statements about whole-number scores keep their truth under a change of unit, of zero or of order is the theorem [below](#r-meaningful-statements-by-scale-type).") **is overstated.** Ordinal moves keep order, so "a change … of order" says the opposite of what they do; the theorem says which statements keep their truth only at the ordinal rung, on a listed carrier, for statements that do not tell pointwise-equal scores apart; at the interval rung it gives a sufficient condition and shows it is not necessary; at the ratio rung only separating examples. Row AM's owner has taken these words and leaves the edit to row UX's batch, so that the sentence is changed once: "When a statement about whole-number scores on a listed carrier, one that does not tell pointwise-equal scores apart, keeps its truth under every change of values keeping their order, and how that differs from changes of unit and of unit and zero, is the theorem [below](#r-meaningful-statements-by-scale-type)." (A fourth read added the carrier; row AM's owner then opened `ScaleTypes.meaningful_iff_order_closed` and added its second premise, `Extensional T`, in its docstring's words. Both premises are checked against the theorem's binders, `all : ∀ a, a ∈ l` and `ext : Extensional T`; the reverse direction needs neither.)
- **The atlas reading** in `theories/becoming/results/atlas/entries/correspondences.json`, entry `cx-jianwen-quantity-is-relation` ("So a form of the claim holds for equal counts, and stops at amounts until the counts are fixed by relations independent of them.") **is fine**: it matches 08 §9 and the last "What is not shown" bullet of 01 §8.6, and row UX's result does not make it stale.

## `theories/becoming/chapters/08-METHOD.md`, the table "What a response takes in", last row

Old: "what stands (the amounts) is not read off WorldRepresentation's selected relations, at a unit other than 1 nor up to a unit across still worlds, worlds with exchange open (`World.standing_not_read`, `World.standing_not_read_up_to_unit`"

New: "what stands (the amounts) is not read off WorldRepresentation's selected relations, at a unit other than 1, nor up to a unit on any class holding the still pair or the two premised worlds with taking (`World.standing_not_read`, `World.standing_not_read_up_to_unit`, `World.UnderExchange.standing_not_read_up_to_unit_under_exchange`"

## Already on the branch (Lean comments and package lists, no record cites them by reviewed text)

- `Becoming/UnreadStandings.lean`: the module head and the docstring of `standing_not_read_up_to_unit` no longer say a reading up to a unit on worlds with exchange "is not ruled out"; they name the pair law and `Becoming.UnreadUnderExchange`.
- `Becoming.lean`: the index entry of `UnreadStandings` (its sentence "nor what conservation fixes in worlds with exchange. A leaf importing …", which was stale twice over) and a new entry for `UnreadUnderExchange`.
- `becoming/README.md`: the `UnreadStandings` row's "worlds with exchange open" and a new row.
