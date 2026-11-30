# Row UX: what the batch does with this payload

*AI-written, 30 November 2026. Payload branch `claude/ux-unread-under-exchange-20261130`, one commit above main `c24eecc624db`. Claimed on main at `61133ab270` at Ren's word ("Yes, build it"), before any build.*

## What is on the branch

- One new core leaf, `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnreadUnderExchange.lean` (338 lines, sha256 `983c8455c4d5ecc423368e85ec7267f0614c9d8bb53e5afa8656c13b2c836ccc`). It imports `Becoming.UnreadStandings` and `Becoming.Premises` and edits no existing module.
- This folder: this page and the scratch-build receipt [`ux-build.json`](ux-build.json).

**Not on the branch: the registration.** No root import, no `CORE` name, no row in `becoming/README.md`, no `regions.json` entry, no count, no record, no home sentence. They are listed under "Owed" with their words.

## What it proves

The module's head says it in full. In short: two worlds on two relata, each meeting all eight premises (`linear_premised`, `squared_premised`, by `Premised.of`) and each with something taken (standings 2, 1, 0 with takes 1, 1; standings 4, 1, 0 with takes 3, 1), agree on every relation of `World.ModelRelations` (`squared_agree`) and have no common factor (`not_scaled`). So no reading keeping agreement gives the standings up to a unit on any class of worlds holding both (`standing_not_read_up_to_unit_under_exchange`), in particular not on the premised worlds (`not_read_on_premised_worlds`) nor on those of them in which something is taken (`not_read_on_premised_worlds_with_taking`). The proof is the home's own, through `World.ratio_apart`.

What it does not show is in the head's last list. Two points for whoever tells it: the premised-class result does not need exchange (a still pair active exactly while it stands would do), so the content that needs exchange is the class with taking; and there is one pair, the squares, not a family of relabellings.

## Checked

- **Scratch build** of the one module against main, `BECOMING_JOBS=1 python3 -B scratch_build.py <overlay> Becoming.UnreadUnderExchange`: 53-module closure, 52 reused, `unclean: []`, `with_axioms: {}`, 30 theorems, 38 declarations ([receipt](ux-build.json)). No core run, gate or full suite was run; they are the batch's.
- **Two independent reads** (Opus, read-only, no build). The first read an earlier version: it worked the twelve conservation cases and the eleven relations by hand, found the main claim established, found the head's count of premises wrong (seven met, not four) and one corollary redundant, and proposed the change that meets embodiment. The module was rebuilt to meet all eight premises. The second read the rebuilt module: every count and number in the head checked (eight premises, twelve cases, levels, takes, the occurrences used, the still pair failing only embodiment); it asked for three wordings and two caveats, all taken. Neither read the final head after those last edits, which changed comments only.
- **The claimed test** ("it fails if the two do not agree on some selected relation") passed: `squared_agree` is proved.

## Owed, for the batch or for this row before a train

**Registration** (one leaf): a root import and index entry in `Becoming.lean`; the name in `check_becoming.py`'s `CORE`; a row in `becoming/README.md`; a core module entry in `theories/becoming/results/data/regions.json`; the closure and core counts, which are the batch's.

**The record.** The result belongs to `standings-not-read-off-the-occurrence-model` (edit its JSON, then render; never the generated page), or to a record of its own that depends on it. That record's "Evidence" phrase "a leaf nothing imports" is already stale: `LevelComparability` and `ScaleTypes` import `UnreadStandings`.

**Sentences that go stale on landing**, with words proposed by the second reader, each within what is proved:

1. `theories/becoming/chapters/01-ROOT.md`, the theorem at `#r-standings-not-read-off-the-occurrence-model`, a new bullet in its list:
   > **With exchange too.** Two worlds on two relata meet all eight premises, and in each a formation takes from a condition: standings 2, 1, 0 with takes 1, 1, and 4, 1, 0 with takes 3, 1. They agree on every such relation, and their standings have no common factor (`World.UnderExchange.squared_agree`, `World.UnderExchange.not_scaled`). So no reading keeping agreement gives the standings up to a unit on any class of worlds holding both (`World.UnderExchange.standing_not_read_up_to_unit_under_exchange`): not on the worlds meeting every premise, nor on those of them in which something is taken (`World.UnderExchange.not_read_on_premised_worlds`, `World.UnderExchange.not_read_on_premised_worlds_with_taking`).
2. The same result's "What is not shown", the first bullet:
   > what conservation's equation fixes of the standings in worlds with exchange, beyond not fixing them up to a unit: the worlds that refute a reading up to a unit are the two still worlds and two premised worlds with taking but no giving, needs or requirements. A reading up to a unit on a class holding neither pair is not ruled out. With exchange, one relabelling, squaring, is shown, not a family;

   and its modelling line "for the relabelling, still worlds only" becomes "for the relabelling, still worlds, and with exchange one pair".
3. The record's "Does not show" line and its "Next" line, to the same effect.
4. `theories/becoming/chapters/08-METHOD.md`, the last row of the table "What a response takes in": "nor up to a unit across still worlds, worlds with exchange open" becomes "nor up to a unit across still worlds or across two premised worlds with taking", with the new theorem named.
5. `Becoming/UnreadStandings.lean`: the module head and the docstring of `standing_not_read_up_to_unit` say a reading up to a unit on worlds with exchange, or on a class without the two still worlds, "is not ruled out". That becomes false for classes holding the two new worlds. Docstrings only; no statement changes.
6. `Becoming.lean`'s index sentence on `UnreadStandings` ("nor what conservation fixes in worlds with exchange").

**A better seat, for the landing to decide (rule 4).** The main proof repeats the body of `World.standing_not_read_up_to_unit`. One theorem in `UnreadStandings`, over a class `K` and any two agreeing worlds whose standings at two occurrences are 1, 2 against 1, 4, would have the still pair and this pair as two calls. The row promised to edit no existing module, so that fold is not made here.

## Also owed in 01 §8.6, at the word of row AM's owner (30 November, after AM landed and closed)

Row AM's two paragraphs at the end of 01 §8.6 have no open owner. When UX edits that section:

1. **The reading "An amount as a count in a unit", its second sentence, is UX's to bring up to the theorem,** so the section says one thing. It reads: "The World's selected relations say the same at every finer unit, and in still worlds keep no more than the sign and the order of the standings ([above]…); a relation that reads a value, such as "standing is `n`", is not among them." After UX it can say more than "in still worlds": that two worlds meeting every premise, with something taken, agree on every selected relation and have no common factor, with the declaration named. The wording goes through a reader.
2. **Two things of row AM's that have had no second read,** for UX's reader to pass over: the sentence pointing from "How the grammar's counting and the World's amounts meet" to the scale-type theorem, and one atlas reading in `theories/becoming/results/atlas/entries/correspondences.json` ("stops at amounts until the counts are fixed by relations independent of them").
