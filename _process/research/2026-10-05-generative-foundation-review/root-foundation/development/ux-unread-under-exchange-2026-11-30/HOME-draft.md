# Row UX: draft sentences for the home

*AI-written draft, 30 November 2026, for the batch to install with the record (the chapter text is the record's reviewed source, so the two move together). Nothing here is applied on the branch. Each "old" is the text on main at the branch's merge base; each "new" stays within what is proved.*

## `theories/becoming/chapters/01-ROOT.md`, the theorem at `#r-standings-not-read-off-the-occurrence-model`

**1. The bullet "More than the unit is free", its last sentence.**

Old: "So no reading keeping agreement has, for every world, positive whole factors `p` and `q`, chosen world by world, with `q` times every standing equal to `p` times what it reads (`World.standing_not_read_up_to_unit`); this covers a reading in a finer unit and one in a coarser unit."

New: "So no reading keeping agreement has, for every world, positive whole factors `p` and `q`, chosen world by world, with `q` times every standing equal to `p` times what it reads (`World.standing_not_read_up_to_unit`); this covers a reading in a finer unit and one in a coarser unit. It is a case of one law: two worlds that agree on every such relation and stand at 1 and 2, and at 1 and 4, at the same two occurrences refute such a reading on any class of worlds holding both (`World.not_read_up_to_unit_of_pair`)."

**2. A new bullet after it.**

"- **With exchange too.** Two worlds on two relata, a condition and a formation that takes from it and gives nothing, each meet all eight premises ([§8.2](#world-premises)) and have something taken: standings 2, 1, 0 with takes 1, 1, and 4, 1, 0 with takes 3, 1 (`World.UnderExchange.linear_premised`, `World.UnderExchange.squared_premised`). They agree on every such relation, and their standings have no common factor (`World.UnderExchange.squared_agree`, `World.UnderExchange.not_scaled`). So by the same law no reading keeping agreement gives the standings up to a unit on any class of worlds holding both (`World.UnderExchange.standing_not_read_up_to_unit_under_exchange`): not on the worlds meeting every premise, nor on those of them in which something is taken (`World.UnderExchange.not_read_on_premised_worlds`, `World.UnderExchange.not_read_on_premised_worlds_with_taking`). The first of these does not need exchange, since a still pair active exactly while it stands would meet every premise; the second does. In one of the two worlds the takes are equal and in the other they are not, and no selected relation compares two takes."

**3. The modelling paragraph.**

Old: "for the relabelling, still worlds only."

New: "for the relabelling, still worlds, and with exchange one pair of worlds, the squares."

and after the link to `Becoming.UnreadStandings` add "; [`Becoming.UnreadUnderExchange`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnreadUnderExchange.lean)".

**4. "What is not shown", the first bullet.**

Old: "- what conservation's equation fixes of the standings in worlds with exchange: the worlds that refute a reading up to a unit are still worlds on two relata, and a reading up to a unit on worlds with exchange, or on any class without those two worlds, is not ruled out;"

New: "- what conservation's equation does fix of the standings in worlds with exchange, beyond not fixing them up to a unit: the worlds that refute a reading up to a unit are the two still worlds and two premised worlds with taking and no giving, needs or requirements, and a reading up to a unit on a class holding neither pair is not ruled out; with exchange one relabelling, squaring, is shown, not a family;"

## The same section, row AM's reading "An amount as a count in a unit" (at its owner's word, row AM being closed)

Old: "The World's selected relations say the same at every finer unit, and in still worlds keep no more than the sign and the order of the standings ([above](#r-standings-not-read-off-the-occurrence-model)); a relation that reads a value, such as "standing is `n`", is not among them."

New: "The World's selected relations say the same at every finer unit; in still worlds they keep no more than the sign and the order of the standings, and two worlds meeting every premise, with something taken, agree on all of them with no common factor ([above](#r-standings-not-read-off-the-occurrence-model)); a relation that reads a value, such as "standing is `n`", is not among them, nor is one that compares two takes."

Row AM's owner also asked that UX's reader pass over two things of AM's that had no second read: the sentence at the end of "How the grammar's counting and the World's amounts meet" pointing to the scale-type theorem, and the atlas reading in `theories/becoming/results/atlas/entries/correspondences.json` containing "stops at amounts until the counts are fixed by relations independent of them". The reader's word on both is in `INSTALL.md`.

## `theories/becoming/chapters/08-METHOD.md`, the table "What a response takes in", last row

Old: "what stands (the amounts) is not read off WorldRepresentation's selected relations, at a unit other than 1 nor up to a unit across still worlds, worlds with exchange open (`World.standing_not_read`, `World.standing_not_read_up_to_unit`"

New: "what stands (the amounts) is not read off WorldRepresentation's selected relations, at a unit other than 1, nor up to a unit across still worlds or across two premised worlds with taking (`World.standing_not_read`, `World.standing_not_read_up_to_unit`, `World.UnderExchange.standing_not_read_up_to_unit_under_exchange`"

## Already on the branch (Lean comments and package lists, no record cites them by reviewed text)

- `Becoming/UnreadStandings.lean`: the module head and the docstring of `standing_not_read_up_to_unit` no longer say a reading up to a unit on worlds with exchange "is not ruled out"; they name the pair law and `Becoming.UnreadUnderExchange`.
- `Becoming.lean`: the index entry of `UnreadStandings` (its sentence "nor what conservation fixes in worlds with exchange. A leaf importing …", which was stale twice over) and a new entry for `UnreadUnderExchange`.
- `becoming/README.md`: the `UnreadStandings` row's "worlds with exchange open" and a new row.
