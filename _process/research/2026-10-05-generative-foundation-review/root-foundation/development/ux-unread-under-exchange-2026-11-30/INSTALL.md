# Row UX: what the batch does with this payload

*AI-written, 30 November 2026. Payload branch `claude/ux-unread-under-exchange-20261130`, with main merged in at `14305681b51b`. Claimed on main at `61133ab270` at Ren's word ("Yes, build it"); registered at his word ("Yes, register it").*

## What the row proves

Two worlds on two relata, a condition and a formation that takes from it and gives nothing, each meet all eight premises of the World and have something taken: standings 2, 1, 0 with takes 1, 1, and 4, 1, 0 with takes 3, 1. They agree on every relation of `World.ModelRelations` and have no common factor. So no reading of the selected relations that keeps agreement gives the standings up to a unit on any class of worlds holding both: not on the worlds meeting every premise, nor on those of them in which something is taken. This answers, in the negative and for such classes, the sentence the record of `World.standing_not_read_up_to_unit` left open on worlds with exchange.

Limits to keep with it: the result on the premised class does not need exchange (a still pair active exactly while it stands would meet every premise); there is one pair, the squares, not a family of relabellings; three of the eight premises hold only because nothing is required or given; what conservation's equation does fix is not shown, nor any class on which a reading exists.

## On the branch

- **One new core leaf,** `Becoming/UnreadUnderExchange.lean` (sha256 `a160877ccee28a325a108235b81de946f69edce177ff6bdc0c12b39915668451`), `Init` only, importing `Becoming.UnreadStandings` and `Becoming.Premises`.
- **One fold into a stock module (rule 4, board rule 9).** `Becoming/UnreadStandings.lean` (sha256 `71d7b94a28f6e30561dd48119b07b5dfcc4d7d723d728f9bc81a633cb5b9d9d3`) gains `World.not_read_up_to_unit_of_pair`: two worlds `World.of R L W` that agree on every model relation and stand at 1 and 2, and at 1 and 4, at the same two occurrences refute a reading up to a unit on any class of worlds holding both. `World.standing_not_read_up_to_unit` keeps its statement and is now a call of it at the class of all worlds and the still pair; the leaf's `standing_not_read_up_to_unit_under_exchange` is a call of it at the new pair. No stock statement changed. The module head and that theorem's docstring no longer say a reading on worlds with exchange "is not ruled out".
- **The registration of the leaf:** the root import and an index entry in `Becoming.lean` (with the `UnreadStandings` entry's stale sentences corrected), the name in `check_becoming.py`'s `CORE` and one sentence in its description, a row in `becoming/README.md` (and the `UnreadStandings` row's "worlds with exchange open" corrected), and a core module entry in `theories/becoming/results/data/regions.json`.
- **This folder:** this page; [`RECORD-draft.md`](RECORD-draft.md), the amendment to the record `standings-not-read-off-the-occurrence-model`; [`HOME-draft.md`](HOME-draft.md), the sentences for 01 §8.6 and 08 §7 with old and new text; and the payload's build receipt [`payload-scratch-build.json`](payload-scratch-build.json).

**Not on the branch:** no count (closure, core, theorems, declarations), no receipt, no record edit, no chapter edit, no render.

## Checked

- **The payload build,** from the worktree with an empty overlay: `Becoming.UnreadStandings`, `Becoming.UnreadUnderExchange` and `Becoming.ScaleTypes` (the one stock importer of `UnreadStandings`), a 60-module closure, `unclean: []`, every axiom report empty; 30 theorems and 38 declarations in each of the first two, 63 and 89 in the third ([receipt](payload-scratch-build.json)).
- **A core check, run by mistake.** The session called `check_becoming.py --help`, which has no options and ran the whole check in the worktree: `status: passed`, 553 closure modules, no authored axiom, 13 Lean steps run and 2,199 reused, 9.6 seconds. The receipt it wrote was discarded (`git checkout`), since the core run of record is the batch's. It is evidence that the registered tree compiles and audits, not a receipt.
- **Focused tests,** each alone, after the registration: `test_front_consistency` (4), `test_lean_catalogue_links` (2), `test_architecture` (16), all pass. No gate, no full suite, no render.
- **Independent reads** (Opus, read-only). Two before the registration, on the leaf: the first worked the twelve conservation cases and the eleven relations by hand and found the main claim established; the second read the rebuilt leaf and found its head says what is proved. A third read the fold, the registration text and the two drafts; its findings and what was taken are at the end of this page.

## What the batch does

1. **The core run** with the leaf and the fold.
2. **The counts** the core run gives (closure, core, theorems, declarations), wherever the fronts and `lean-architecture.json` state them.
3. **The record:** apply [`RECORD-draft.md`](RECORD-draft.md) to `theories/becoming/results/records/standings-not-read-off-the-occurrence-model.json`, write its Chinese fields, bind the receipt, re-hash the sources after reading their diffs.
4. **The home:** apply [`HOME-draft.md`](HOME-draft.md) to 01 §8.6 and 08 §7.
5. **Render, then the gate.**
