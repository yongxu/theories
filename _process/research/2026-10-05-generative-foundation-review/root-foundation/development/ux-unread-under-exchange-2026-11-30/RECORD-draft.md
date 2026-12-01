# Row UX: draft amendment to the record `standings-not-read-off-the-occurrence-model`

*AI-written draft, 30 November 2026, for the batch to install after its core run (a `recorded-checked` record binds a receipt). English only: the Chinese fields are owed to whoever installs it. Nothing here is applied on the branch. Every sentence stays within what `Becoming.UnreadStandings` and `Becoming.UnreadUnderExchange` prove.*

The result joins this record and does not get one of its own: it is a second case of the law the record's last theorem now calls, in the same module family, and a separate record would repeat the statement (rule 4).

**`statement`:** unchanged.

**`laws`, item 4, replace** (the pair law is now what proves it):

> In a still world every relabelling of the standings keeping sign and order keeps every such relation, squaring among them. Two worlds that agree on every such relation and stand at 1 and 2, and at 1 and 4, at the same two occurrences refute a reading up to a unit on any class of worlds holding both; the still worlds with those standings are such a pair, so no reading keeping agreement gives every world's standings up to a unit.

declarations: keep the item's present list and add `Becoming.World.not_read_up_to_unit_of_pair`.

**`laws`, a new item 5:**

> Two worlds on two relata, a condition and a formation that takes from it and gives nothing, each meet all eight premises and have something taken: standings 2, 1, 0 with takes 1, 1, and 4, 1, 0 with takes 3, 1. They agree on every such relation and have no common factor. So no reading of those relations keeping agreement gives the standings up to a unit on any class of worlds holding both, the premised worlds among them.

declarations: `Becoming.World.UnderExchange.linear_premised`, `Becoming.World.UnderExchange.squared_premised`, `Becoming.World.UnderExchange.linear_takes`, `Becoming.World.UnderExchange.squared_takes`, `Becoming.World.UnderExchange.squared_agree`, `Becoming.World.UnderExchange.not_scaled`, `Becoming.World.UnderExchange.standing_not_read_up_to_unit_under_exchange`, `Becoming.World.UnderExchange.not_read_on_premised_worlds`, `Becoming.World.UnderExchange.not_read_on_premised_worlds_with_taking`.

**`does_not_show`, item 1, replace** (kind `scope`):

> What conservation's equation fixes of standings in worlds with exchange, beyond not fixing them up to a unit on a class holding the premised pair; on a class holding neither it nor the still pair, no reading up to a unit is ruled out.

**`does_not_show`, a new item** (kind `scope`):

> With exchange one relabelling is shown, squaring, with takes chosen so that conservation agrees: no family of relabellings, and no pair among worlds with giving, needs or requirements.

**`next_delta`, replace:**

> What conservation's equation does fix of the standings in worlds with exchange; whether a relation comparing two takes, added to the selection, gives a reading up to a unit; review by a person.

**`validation_scope`:** "UnreadStandings imports WorldRepresentation, a leaf nothing imports" is already false (`ScaleTypes` imports it) and becomes: "UnreadStandings imports WorldRepresentation; UnreadUnderExchange, a leaf, imports UnreadStandings and Premises." The declaration and theorem counts are the batch's, from its core run. Add: "The leaf had two independent AI reads, the pair law, its registration and these sentences a third, and the edits after it a fourth; the findings taken are listed in the study."

**`references`:** add `Becoming.World.not_read_up_to_unit_of_pair` to the declarations of the `Becoming/UnreadStandings.lean` reference (every law's declaration is named in a reference). Add a reference for `Becoming/UnreadUnderExchange.lean`, hashed at the landed bytes, with the nine declarations of law 5 and the two the chapter's new bullet also names (`Becoming.World.UnderExchange.linear_equal_takes`, `Becoming.World.UnderExchange.squared_unequal_takes`), and a `proof_bindings` entry for it (`/source_sha256/Becoming.UnreadUnderExchange`). `Becoming/Premises.lean` needs no reference of its own: the dependency below carries it. Add this study's `INSTALL.md` as the review reference; the four reads' findings are at its end. Re-hash `Becoming/UnreadStandings.lean` and `chapters/01-ROOT.md` after reading their diffs (the record's reviewed text in 01 §8.6 changes, see `HOME-draft.txt`). Twelve records bind `chapters/01-ROOT.md` at a hash the file had already left before this branch; that drift is not this row's, and only this record is re-hashed here, so eleven stay stale after it.

**`dependencies`:** add `map-of-premises`, relation `formal-reuse`, detail: "The eight premises and `World.Premised.of`, which the two worlds with taking are shown to meet." (Check that `map-of-premises` is the record that holds `World.Premised`; it is the one of five naming it that reads as its home.)

**`history`, one note:**

> 30 November 2026, board item UX: the last law is proved through a pair law stated once (`World.not_read_up_to_unit_of_pair`), and a second pair is added, two worlds meeting every premise with something taken, so a reading up to a unit is ruled out on any class holding them; the open sentence on worlds with exchange is narrowed to what conservation does fix. No earlier theorem's statement changed; the fourth law's sentence is restated through the pair law.

**`regions.json`,** the record's note: append "; with exchange too, on any class holding two premised worlds with taking".
