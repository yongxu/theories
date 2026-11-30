# Row UR2: bring fourteen maps of situations to version 7

*1 December 2026. AI-written. For one writer.*

## What we are doing

Read the section "What we are doing", rules 1 and 2, and the two firewalls of `AGENTS.md` at the root of this worktree first. The project maps 道理 / wisdom as laws proved in Lean 4, and its wisdom store links sayings of the world's traditions to those laws. Ren asked on 1 December 2026 that a saying true in some situations and not in all have its situations mapped ("否极泰来 could be true in some situations, but the situationality need to be mapped - not a thing that applies to all"), and that written wisdom not be followed where it is wider than what it can do or names a wrong condition. Version 7 of the store's definitions, landed an hour ago, makes that exact: a link's `situations` is now a map with stated extents and bases, the relation is read off the map, there is a sixth relation `situational`, and a link whose map has a boundary says what the saying itself credits.

Fourteen links of the pass `r-ur-unlinked-sayings-2026-11-30` carry maps written to version 6's shape. They were read three times and their Chinese and English were second-read against the Lean; their content is sound, their shape is not version 7's. You bring them to version 7. This is a conversion with judgement, not a re-reading from nothing: keep each map's substance, and change a relation only where version 7's rule for reading it off the map requires.

## Read first, in full

- `theories/becoming/results/wisdom/registry.json`: `relation_definitions` (version 7), `relation_meanings` (all six, `situational` above all) and `relation_tests`, in English.
- `theories/becoming/results/wisdom/PROCESS.md`: the section "The relations", through "`situations`", "The laws' maps, and a saying placed on one" and "What the saying credits".
- `tools/research/wisdom.py`, the function `check_situations` and whatever it calls: the check is the arbiter of shape.
- Any pass in `theories/becoming/results/wisdom/passes/` whose links already carry version-7 maps (row WD's, landed by row WS), as models: read a few of their `situations` and `credits`.

## The work

The draft is `v7/draft/links.jsonl` under this study folder (a copy of the pass; 342 lines; the fourteen are the lines that have `situations`). Edit only those fourteen lines, in that file, and only these fields: `situations` (each entry's `extent` and `basis` for holds and fails; `separates` and `form` for decides; `outside` for a situation the saying's own conditions exclude; `part` with its `clause` where the laws prove only part of what the saying claims), `credits` ({en, zh}) where version 7 requires it, `relation` where the map now gives another, and `note` (append one sentence beginning "Version 7 (row UR2, 1 December 2026): " saying what changed in the relation or the map and why; where the relation changes, add an entry to the `revised` list in the shape of its earlier entries, with `"under": "version 7"`).

For each of the fourteen:
1. Read the link whole (part, note with its three readings, law, situations) and the record of each `law` its entries name (`theories/becoming/results/records/<id>.json`), opening the Lean declarations where an extent turns on a quantifier (every course; every course that carries weight; a share tending to one; a positive share; some).
2. Give each holds and fails entry its true `extent` and `basis` (`class` with its premise witness, or `example`), never wider than the declarations prove. An argued witness stays argued and says so.
3. Decide `outside` honestly: a situation the saying's own conditions exclude is `outside`, never a fails. In particular line 128 (同則不繼, Guoyu): its note records that the row's session read the lossless pair of one kind (each restoring all it takes) as excluded by the saying's own gloss 盡乃棄矣; under version 7 that entry is an `outside` placement unless you find the registry's own rule says otherwise, and then say exactly which sentence of version 7 decides it.
4. Read the relation off the map as version 7 says (a holds side and a fails side give `situational`; a fails side and no holds side give contrary-reading; a scope or agreement link carries holds entries, and decides entries for a can-claim, never fails). Where the present relation is divergence because readings are open, keep divergence only if version 7 still gives it; if version 7 has no place for a map on such a link, say so and move the map's content into the note, leaving `situations` out.
5. Give `credits` where required: what the saying itself says brings its outcome, in English and plain vernacular Chinese, beside which the page sets what the laws show decides.
6. Run `python3 -B tools/research/wisdom.py check <the v7/draft folder>` from the worktree root after each few links, and finish only when it reports no error for the draft (warnings that other passes also carry are not yours).

Chinese in the plain vernacular and terms of the records' own Chinese fields (汲取, 给予, 律, 恰当 for "exactly where"). Where you are not confident of a Chinese sentence, list it in your final reply.

Write also `v7/changes.jsonl`: one line per link, `{"line", "saying", "wisdom", "old_relation", "new_relation", "what": "…", "why": "…", "sure": true|false}`.

Edit nothing else. No git writes, no builds, no tests other than the store's check named above, no other agents. Save nothing from the web to disk.

## Final reply

The fourteen links, one line each: relation before and after, the map's sides, and what it credits; the links whose relation changed and the sentence of version 7 that decided each; line 128 in full (its entries and its relation, and your reason); anything in version 7 that did not decide a case, quoting its wording; the Chinese you are unsure of; and the last line of the store's check on the draft.
