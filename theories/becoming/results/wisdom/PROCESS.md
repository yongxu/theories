# Mapping a paradigm onto the map: the process

Ren, 30 November 2026, 03:09 WIB ([his words](../../../../sources/15-codex-theory-conversations/2026-11-30-a-process-to-map-any-paradigm.md)): "to map them all out is a big task that i am not planning to focus on, i may pick a few paradigms, but even not mapping all, we should still have the infrastructure, the work for us to map any paradigms, it is a process we need to develop".

So this page is the process, not the map. A paradigm here is any system of thought: a tradition, a school, a science or a framing, as `chinese/daoist/zhuangzi`, `greek/stoic`, `science/ecology/resilience` or `economics/institutional`. One run turns one paradigm into one or more reading passes in this store. It should reach the bar of the first passes (rows WT and DT, 29–30 November) without re-inventing their method or repeating their mistakes. Any session or agent lane can run it. Ren's part is his decisions, and his reading.

**The first run: the pre-Qin writings.** Ren chose them at 03:14 WIB ([his words](../../../../sources/15-codex-theory-conversations/2026-11-30-the-pre-qin-writings-first.md): "我大概会选择先秦的文，嗯，但是其他的选择也可以"). It is one pass per school, since 先秦 holds many systems in one language. It begins with 墨子 (`chinese/mohist`), the major school least present on the map: one crosswalk entry, four mentions in the chapters, and no stored text yet. Its run tests every step, including the download of a public-domain text (step 3) and a system of argument and naming in the Canon (墨經). After it, in the order his two messages of 03:14 and 03:15 WIB give:
- Mahayana Buddhism, across Sanskrit, Chinese and Tibetan, which tests translation lineages as independent lines, and is the account's strongest contrary reading (相续不可得);
- cybernetics and systems thinking (Wiener, Ashby, Beer, von Foerster, Meadows, Holling), which tests the withheld path, most of its texts being in copyright;
- later, philosophy of science, then Stoicism.

A run is done by a session fresh to this night, after the tools are built, since that is the acceptance test.

## The steps

| # | Step | What it produces | Tool | Gate |
|---|---|---|---|---|
| 1 | **Choose and claim** | a row on the board; a pass id `r-<row>-<slug>`; a draft folder with a `read.json` skeleton dated from the clock | `wisdom.py new <system> --row <ID>` *(to build)* | rule 6: claimed before reading |
| 2 | **Survey the sources** | `sources.jsonl`: each core text's edition, URL, size from its headers, and licence tier: A (public domain or open), B (non-commercial), C (in copyright, unclear, or access refused) | `wisdom.py sources survey <draft>` *(to build, from row WT's `map_b1.py` and `build_manifest.py`)* | nothing is downloaded yet |
| 3 | **Store what may be stored** | the tier-A texts under `sources/<collection>/` with `PROVENANCE.json` (SHA-256, URL, time); tier C kept as sayings with `withheld: "copyright"`, edition and locator | `wisdom.py sources fetch <draft> --tier A` *(to build, from `fetch_tier_a.py`)* | **Ren's word** before each download batch, giving files, sources and sizes; copyright is skipped for now (his word of 01:08 WIB) |
| 4 | **Read by meaning, recognition first** | for each core teaching: the saying verbatim, from the stored edition where there is one, with its language, script and system; the law it bears on, found in the stock by meaning before anything is called absent; the relation, part and note; terms by headword; the `absent` list | `wisdom.py find "<the teaching in plain words>"` over the records' statements and laws in the map's index *(to build)*; the reading brief | no placeholder stands as a reading (row DT's lesson); "no counterpart" only after the search |
| 5 | **Check** | a clean draft | `wisdom.py check <draft>` *(built)* | ids unique across the store; links resolve; stored text verbatim by its named decoder; languages and scripts in ISO 639-3 and ISO 15924; stored sources tracked in git |
| 6 | **Second reader** | verdicts in `checks/`, under a rule frozen with its hash before reading: sample size, seed, thresholds; the reader blind to the links' relations | `wisdom.py second-read sample \| blind \| verdicts <pass>` *(to build, from `second_reader_sample.py`)*; each case record carried whole by `wisdom.packet_record` *(built)*, its correspondence left out; the second reader's brief | the pass's sample passes, or its owner revises |
| 7 | **Revise** | each disputed link kept, changed or argued, with its reason, in the owner's own commit; then the pages written again | `stores.py commit` *(built)*; `wisdom.py pages` *(built)* | nothing is deleted; both readings stay visible; the `wisdom` check fails while pages lag the store |
| 8 | **Land** | the folder moved whole into `passes/<read-id>/`, on a payload branch; with no `.lean` in it, its owner lands it in a queue gap ([how](../../../../_process/RESULT-WORKFLOW.md)) | `wisdom.py land <draft> <read-id>` *(to build)*; `wisdom.py pages`, then `research.py render --indexes` | the light `wisdom` gate check, run after the pages are written: whoever changes a link or a pass writes the pages before the gate, never the gate's runner after it |
| 9 | **Read one page** | Ren, or a reader he names, reads one wisdom's page from the new pass | `wisdom.py pages` *(built)* | he can see how the languages and systems map onto it |

What a run feeds, beyond its pages: the index lists teachings with no counterpart, and wisdoms that have sayings but no law. Those lists are the queue for new Lean. Each is claimed on its own (rules 1 and 2). Recognising a law in a passage is a reading; proving a new one is a different piece of work.

## The standard: when a pass qualifies (合格)

A pass qualifies as a textual mapping of 道理 when each of these holds. They follow the authority order of the orthogonal plane (AGENTS.md):
- **Tier 1:** a law is a result record and its checked Lean declarations, never restated here;
- **Tier 2:** a link, and a wisdom's name and statement, are controlled readings in English and Chinese, labelled as readings;
- **Tier 3:** a crest is coined, and never a saying.

The sayings themselves are the sources, quoted as written. Honesty is the floor and not the aim: a page leads with the law and the sayings, with the readings and their checks beside them.

| # | The pass qualifies when | Checked by | Now |
|---|---|---|---|
| 1 | every saying's text is as its edition has it (canonical equivalents alike, compatibility ideographs kept), found in its stored file by a named decoder, or else cited with edition and locator, or withheld with the reason | `wisdom.py check` | enforced |
| 2 | every language and script is a standard code (ISO 639-3, ISO 15924), and every saying names its system of thought apart from its language | `wisdom.py check` | enforced |
| 3 | a saying held elsewhere is cited, not copied; a term is keyed by its headword, with surface forms kept | `wisdom.py check` | enforced |
| 4 | a stored source is tracked in git, and nothing restricted by copyright or by its community is published | `wisdom.py check` | enforced |
| 5 | every link is a reading: it names its reader, its relation from the closed list, the part of the saying and what in the law it meets; no placeholder stands as a relation | `wisdom.py check` for the fields; the second reader for the reading | relation enforced and [defined](#the-relations); reader, part and note **next round** (row DT's placeholders passed the check and were caught only by the second reader) |
| 6 | "no counterpart" is said only after the stock was searched by meaning, in the map's own words as well as the saying's, and the `absent` list says what was searched, in which words | the second reader; `wisdom.py find` | reader-checked; `find` **next round** |
| 7 | a link says how a saying bears on a law, and never that the law decides the saying's value claim, or the reverse (Firewall 2) | the second reader | reader-checked |
| 8 | where one saying comes from another, `derives_from` says so, so that independent lines are counted honestly | `wisdom.py check` for the kinds; the second reader for what is missing | partly enforced |
| 9 | a second reader who wrote none of the links samples the pass under a rule frozen before reading, blind to its relations, and the sample passes (agree or near at least 85% of judged, agree at least 60%, cannot judge at most 20%) | the frozen rule; `wisdom.py second-read` | procedure; command and landing gate **next round** |
| 10 | Ren, or a reader he names, reads one wisdom's page from the pass and can see how the languages and systems map onto it | Ren | per run |

Where the first passes stand:
- **Row WT** qualifies on 1–4 and 9 (88.6%, an upper bound, since its relations were visible to the reader), and on 10 through the page Ren read.
- **Row DT's pass as drawn** did not qualify on 9.
- **Row WD's pass** qualifies on 1–4, and not on 9: agree or near 42.3% of judged, agree 30.8%, cannot judge 3.7% (27 links, read blind).
- **Rows DT and WD re-read their passes under the definitions below**, and readers new to each round read them blind, each round under a rule frozen before reading (row WS's PLAN.md):
  - round 2, under version 1 of the definitions: row DT agree or near 54.5% of judged, agree 50.0%; row WD 53.6%, 46.4%;
  - round 3, under version 2, only links no reader had judged against their present law: **row DT qualifies on 9**, with all 5 of its unread links agreed (the whole unread population, fewer than 25). Every other link carries a second reader's relation but one: Mencius 4A17, kept as divergence against round 2's scope. When round 2's reader checked version 2, it read that link as divergence too, though that check is not a recorded verdict; row WD does not yet, at agree or near 75.9% of judged, agree 69.0% (29 links), with 3 of its 7 disagreements naming the wrong law.
  - round 4, under version 3 of the definitions, links whose present relation no reader had given against their present law: **row WAY's THEWAY.md pass qualifies on 9** (agree or near 85.7%, agree 85.7%, all 21 links), and so does **row WD's pass of contrary sayings** (92.9%, 64.3%, all 14 links); row WD's main pass does not yet (83.3%, 80.0%, 30 links, up from 42.3%, 53.6% and 75.9%); row DT's 10 newly unread links, its three new laws, its theme links now naming records and Mencius 4A17, reach 80.0%.
  - round 5, a fresh sample of row WD's main pass after it took round 4's verdicts: agree or near 67.9%, agree 64.3% (28 links). Eight of its nine disagreements sit on the line between `scope` and `divergence`, in both directions. Under version 3, two independent readers still divide on that line for about a third of this pass's links, so round 4's 83.3% was in part its draw. The line wants a clearer test before another round; whether a saying asks for more than the law carries is where the readers part.
  - round 6, under version 4 (the entailment test): row WD's main pass, re-read whole, 75.9% (29 links), every disagreement its divergence against the reader's scope, most on the line between restating a premise and stating its close consequence; row DT's two links agree, one of them not read blind, since the rule's own text named its relation.
  - round 7, under version 5: **row WD's main pass qualifies on 9** (agree or near 89.3%, agree 89.3%, 28 links), and its contrary sayings again (100%, 64.3%, all 14); row DT's Mādhava link, read blind at last, is near (the writer's contrary-reading against the reader's divergence).

**Version 5 (after round 6).** Row WD's four points, written by row WS from two checks by readers who wrote neither: entailment is what the law proves, never what it assumes; the saying is the smallest part of its sentence that says something; a recognition is set aside, and only that; a demanded outcome is asserted, told from a must-claim by what a failing case would show. It moves verdicts on the line between scope and divergence, so it is a new version, and no verdict given under version 4 changes. Before any pass is read under it, a reader who wrote none of it checks its wording.

**Version 4 (row WD's proposal after round 5, written into the registry by row WS, its wording settled after a check by a reader who wrote neither and had seen no verdicts: the vacuous entailment of a restated premise closed, a quantifier rule for a plain general claim, a deletion test between naming and asserting, one judgement against a link's cases taken together, and agreement as mutual entailment only).** Step 2 is one question of entailment. Restrict the saying to the law's premises, then ask what the law's statement entails of that restricted claim:
- agreement, where each entails the other;
- scope, where the statement entails the saying and not conversely;
- contrary-reading, where the statement entails its negation, which for an always-, never- or must-claim means a case against it;
- divergence, where neither holds: the saying speaks to the law's matter and asserts what the statement neither entails nor denies.

A value, duty, ground, demanded practice or name of praise or blame is never entailed by a statement of the dynamics (`not_entails`), so a saying asserting one is divergence, or contrary-reading where the statement entails the negation of its claim about the dynamics. Readers may still differ in how they restrict a saying, but they answer a yes or a no. From the next round, each verdict line also names the law it judged (`cases`).

Round 2 moved the failure. 15 of its 23 disagreements fall at the first step: the link names a law whose statement does not speak to the saying, mostly where a saying was linked by a theme's or wisdom's name to that theme's law. For several, the reader names the law that does speak to the saying. 恕, for example, goes to `what-the-step-across-standpoints-reaches`. Where it found none, as for just weight (Qur'an 55:9), renunciation, and reverence as the beginning of knowledge, the saying may be a wisdom the laws do not yet reach. But the search used the saying's words. Searching in the map's own words, row DT found a law for three of its four, and row WD for ten of its fourteen. The reader of row WAY's pass found laws near harmony and plurality, gathered twelve under one node, and withdrew it: an independent check, clause by clause against the records, found every clause dropped a premise of its law. Two of THEWAY.md's lines stay without a counterpart. So a find of no law enters the queue for new Lean only after a sweep in the map's own words. A law found by that sweep counts only under its own premises, as step 1 now asks. Version 2 of the definitions answers the five places where round 2's reader was unsure. No pass has yet been read under version 2.

The two blind reads failed on one line. Of the links their writers marked `scope`, the second reader read 10 of row DT's 19 and 13 of row WD's 19 as `divergence`: a saying that meets part of the law and asks for more (a duty, a practice, a ground) than the law carries. A second line split as often without failing anyone, since the rule counts it as near. Of the links their writers marked `contrary-reading`, the reader read 31 as `divergence`: 27 of row WT's (22 of them on the page Ren read), 3 of row DT's and 1 of row WD's. Each is a saying that adds a command or a god to the matter without denying the law. The registry named the relations and defined none, so each reader drew both lines for itself.

## The relations

Each relation is defined once, in English and Chinese, in [`registry.json`](registry.json) (`relation_meanings`; `relation_definitions` gives the version). Four numbered steps decide between six relations (`relation_tests`), in version 7:
1. does the saying speak to what the law's statement is about, read at the statement's own generality? If not, find the law whose statement does. Only if none does, after a search in the map's own words as well as the saying's, is it no-counterpart;
2. prepare the saying: for each law, restrict it to the situations its own conditions describe that meet that law's premises, and no further, and judge it against that law; read it in its sentence for its meaning, as the smallest part that says something; read a connective by its sense (a ground, cause or consequence asserts both sides and the join; a condition or purpose does not; a join of neither kind asserts each side); give a reported claim's content to its holders and its stance to the reporter; class its words (a word only names the case when deleting it leaves the claim unchanged); set aside a recognition that a bearer meets the premises; read an evaluative word as a comparison only in an aim, measure or quantity the sentence, its source or the word gives (a beneficiary alone is none, and one a reader would supply is not given), and otherwise as a value; a word in two senses asserts both, and a word the source defines by a state (明) is judged as that state; read its quantifier, and tell a demanded outcome from a must-claim; where the sentence and source leave readings open and the readings give different relations, take the relation they share (scope where each gives scope, agreement or situational and one gives scope or agreement; contrary-reading where each gives contrary-reading or situational and one gives contrary-reading; divergence otherwise), and give each reading in the note;
3. judged against the whole record (statement, hypotheses, laws with their declarations, does_not_show, counterexamples; never its correspondence), does the law prove the restricted saying (proved by the law, not assumed by it: a premise is what the record gives as a hypothesis, a condition or a definition, and the Lean declaration decides where the words do not; a premise stated with a consequence is set aside unless it is itself a value; the condition of an exactly-where law is no premise, the law proving the equivalence), prove it in some situations its own conditions describe and its negation in others (situational, read off its map), prove its negation and it nowhere within its own conditions (contrary-reading), or neither (divergence)? A case against a claim, and a can-claim, need a case witness that meets the premises and is one the saying speaks of; an entry that fails a premise of the law, a wall, is never one.
4. if it proves the saying and no law of the case records proves a case against it within its own conditions: does the saying state everything the statement asserts, over its whole range (agreement), or only some of it (scope)?

A can-claim is never situational: proved with a witness, it is scope or agreement, and a part of its reach where a law proves it cannot happen goes in its map as what decides; only a can-claim said of every case of a kind (every wound can heal) is an always-claim that can be situational. For a second reader's score, situational against contrary-reading and situational against scope are near; situational against agreement, divergence or no-counterpart is a disagreement. Each round's frozen rule gives its whole table of near pairs, and no link read under an earlier version is scored against situational.

The definitions take the blind readers' side on both lines: `divergence` adds what the law does not carry, and `contrary-reading` denies what it states. Each version was checked before anyone read under it: versions 1 to 3 by the reader whose verdicts they answer, and versions 4 to 7 by readers who wrote none of them and had seen no verdict:
- **version 1** (`2fabada68`) by round 1's reader: a case can carry a law's whole point; a divergence need only speak to the law's matter; a first step is needed;
- **version 2** by round 2's reader. A law's matter is its statement, not a wisdom's name. A word that only names the case or the bearer (君子, the Great Way) is no remainder, while a value or agent the saying asserts is one. A saying is read in its sentence, and only a gloss that asserts nothing there is a term. A link to the wrong law is re-made to the right one.
- **version 3** by round 3's reader, from its points and those of the reader of row WAY's THEWAY.md pass:
  - a saying may bear on several laws, each its own link, and a link is re-made only when its law does not speak to it;
  - a practice the saying describes is a case, while one it demands, or justifies by a principle or a purpose, is a remainder;
  - a notion no law defines (harmony, trust) is a remainder, and a saying wholly about one speaks to no law;
  - a can-claim denies a law only where the law shows it cannot, and an always-, never- or must-claim only where the law proves a case against it within its premises.
- **version 4**, row WD's entailment test after round 5: step 3 asks what the statement entails, never vacuously, and the quantifier rule reads a plain general claim as an always-claim.
- **version 5**, after round 6, settled after three checks: a law counts only for what it proves, never for what it assumes; a saying is the smallest part of its sentence that says something; only a recognition that a bearer meets the premises is set aside; a demanded outcome is told from a must-claim by what a failing case would show. Under it row WD's main pass qualified (round 7).
- **version 6**, after round 7, from row WD's points on the six places round 7's reader was unsure, revised after a check by a reader who wrote neither and had seen no verdict, with that check's two further points: connectives, a premise stated with a consequence, reported claims, evaluative words, witnesses, the whole record, restriction as far as the saying's own conditions reach, and two readings left open. Its written text (bdee7e2b13) was then checked by a further blind reader, against eleven test sayings as well as sentence by sentence and in Chinese; every change it listed was taken (e8908b512d). A last blind reader of the changed sentences, against the same sayings, required sixteen more changes, all taken in its wording, with the cheap ones it left to follow: among them, a witness the record does not state is built by the reader where the law's premises fix one, and checked by a second reader.
- **version 7** (its written text then checked blind against the eight sayings, its nine required changes taken as row WD decided them: the holds side, extent, can-claims said of every case, open readings read off a map, walls that are a record's own laws, sufficient conditions, `credits`, and a proved part never a holds side), after Ren's word of 1 December on 否极泰来 ("could be true in some situations, but the situationality need to be mapped"): a sixth relation, `situational`, for a saying that laws of its case records prove in some situations its own conditions describe and refute in others, each side with its law and witness; the relation is read off the link's map. Contrary-reading is kept for a saying the laws prove nowhere within its own conditions. Row WD's points S1 to S10, revised after a check by a reader who wrote neither and had seen no verdict (every change taken); its written text is checked blind against the eight test sayings before any link is read under it.

**`part` and `note`, by relation.** `part` names the part of the saying the link reads and what in the law it meets, with no label before it. For a `contrary-reading`, that part is the claim the law reads against, together with the premises under which it does, so where the saying fails is said there. Its `note` says where no law of the case records refutes it, which is not where it holds: where a law proves it there, the link is situational. For the other relations, `note` says what the source and the account each add. Nothing in a scope or divergence link is worded as a failure, since neither relation says the saying fails; a can-claim's region where a law proves it cannot happen is given in its map as what decides.

**`situations`: where a saying holds and where it fails.** Ren, 1 December 2026, on 否极泰来 ([his words](../../../../sources/15-codex-theory-conversations/2026-12-01-map-where-a-saying-holds.md)): "could be true in some situations, but the situationality need to be mapped - not a thing that applies to all". A saying the laws prove in some situations and refute in others is `situational` (version 7), and its map is the substance of the link: the pages show it before the relation. Its `situations` is a list, each entry:
- `holds`: `holds`, `fails` or `decides`, where `decides` is what tells the two apart, where a law states it (a necessary condition, or an exactly-where);
- `where`: the situation, in English and Chinese (`{"en": …, "zh": …}`);
- `law`: the result record whose law proves it there, and `declarations`: the Lean declarations that do;
- for `holds` and `fails`: `extent`, how widely it holds or fails there (`every` course; `every-weighted`, every course that carries weight, in a law that weighs its courses; a `share-to-one`; a `positive-share`; `some`); `basis`, a `class` (every situation meeting the law's premises, with its premise witness) or an `example` the record states; and `witness`, `{"kind": "lean", "name": …}` or `{"kind": "argued", "detail": …}` giving the situation and why each premise is met, which a second reader checks (step 3), with an optional `existence` saying how a case of a constructed situation is known to exist;
- for `decides`: `separates`, the numbers of the holds entry and the fails entry it tells apart (required in a situational map), and `form` where given (`exactly-where`, `necessary`, `sufficient`);
- `outside`: a situation the saying's own conditions exclude (an inflow that keeps up with every request, for infinite growth on a finite planet), never counted as holds;
- `part`: where the laws prove only part of what the saying claims, with a `clause` naming the part proved and the remainder no law proves.

The relation is read off the map. A holds side is a holds placement of extent `every`, or `every-weighted` in a law that weighs its courses (for an always-, never- or must-claim); a weaker holding is placed as holds with its true extent and is no holds side; a `part`, where the laws prove only part of what the saying claims, names in its clause the part proved and the remainder, and is never a holds side. A holds side and a fails side give situational, with a decides entry wherever a law of the case records states a condition necessary or sufficient for one side, or an exactly-where. A fails side and no holds side give contrary-reading: its map may carry weaker holdings, parts, decides entries and `outside` placements for situations its own conditions exclude, the truthful map of a saying that holds on most courses and is guaranteed on none. A scope or agreement link's carry holds entries where given, and, for a can-claim, may carry decides entries; never fails. The `wisdom` check fails a link whose relation and entries disagree, errs on a law that is not a live record, and warns on a declaration not found in that law's Lean files. A situational or contrary-reading link without a map is listed as owed: the queue Ren's word opens.

**The laws' maps, and a saying placed on one.** Ren, 1 December 2026 ([his words](../../../../sources/15-codex-theory-conversations/2026-12-01-not-all-written-wisdom-is-real-wisdom.md)): "not all 'human wisdom written' are 'real wisdom' or 'situational wisdom' that becomes wider than what it actually can do, or wrong conditions, we should not just follow them, but be wise - first of all, for what we have formalized, they can be the wisdom that guide us to map more out". So the map is written from the law's side, once, and second-read once against the Lean, as `maps/<record-id>.json`. Its fields are `record`, `owner` (the row that writes it), `written_by` and `checked_by`, and `entries`. An entry is one of two kinds:
- a `region`, with `id`; `where` (en, zh); `proves`, what the laws prove happens there in their own quantifier; `extent` and `basis`; `declarations`; and `witness`. A region is neutral: whether a saying holds there depends on the saying.
- a `decides` boundary, with `id`, `where`, `form` (`exactly-where`, `necessary` or `sufficient`), `separates` (two regions, by local id or `<record>#<id>`, so a boundary can join two records) and `declarations`.

A map that covers only part of its record says so in `partial` {en, zh}: the law page shows it, and the frontier page lists the maps not yet whole. Conventions settled in the first maps (row WD, 1 December):
- `extent` counts courses within a region's situations, and `basis` says whether the region is a class or an example. An example that is one determined run has extent `every`, since its claim holds on its only course. `some` is one course among several within a situation.
- A region whose `proves` bounds a share of the weight is `every` (every situation). A placement is judged against `proves`, not against the label.
- A region where a saying holds on some runs and not on others (a reversing step that rests or has period two) is placed as `holds` with extent `some`, its clause saying on which runs. `part` is kept for a claim only partly proved.
- A vacuous region is left unplaced. `outside` is only for a region the saying's own conditions exclude.
- On a fails placement, `extent` says how widely the saying fails there. In a weighted law, `positive-share` is a positive share of the weight.
- A boundary with one side outside the saying's conditions may be placed as `decides` in a situational link as well as in a contrary-reading.
- Where a region both proves only part of a claim and holds on some runs, `part` wins.
- A link whose saying is about one actual bearer (the cosmos, one dynasty, one person) says `"bearer": "one"`. Then only class laws decide, as version 7 says: a holds or fails placement counts as a side only where its region's basis is a class, never a recorded example. Which side the bearer is on is a recognition.
- `credits` for a reported noun phrase that names no cause ("infinite growth on a finite planet") says it credits nothing beyond the thing itself.

A link places its saying on maps: each entry of its `situations` may be `{"at": "<record>#<id>", "holds": "holds" | "fails" | "decides" | "outside", "extent": …, "clause": {en, zh}}`. The clause is what is specific to the saying. The placement's extent may not exceed what the region proves, and `outside` marks a region the saying's own conditions exclude. Entries written inline stay valid. The relation is read off the link's holds and fails, cited or inline.

**What the saying credits.** A saying can fall short in three ways: not real (proved nowhere within what it says), wider than it can do (it holds in some situations and claims all), or a wrong condition (what it says brings its outcome is not what the laws show decides). The third is made visible: a situational or contrary-reading link whose map has a boundary gives `credits` {en, zh}, what the saying itself says brings its outcome, and the page sets it beside what the laws show decides.

The law's page leads with its map, the sayings placed in each region, and the regions no saying is placed on. The [frontier page](pages/frontier.md) lists those regions, as places to look in the traditions. It also lists what sayings credit, under "credited, not yet judged": a credited condition may be a law to prove, a value, a recognition, or simply wrong, and the laws, not the saying, are the judge.

Every reader and second reader reads the definitions before any link. A new version changes no verdict already given, since each frozen rule names the version it was read under.

Worked cases, each one where the link's writer and the blind reader gave the same relation:
- **agreement:** Plato's honours for whoever best predicts the shadows, against `selection-through-couplings`, a case that carries the law's whole point;
- **scope:** Epictetus on what is up to us, against `one-move-covering`, in the narrower range of one agent's choices;
- **divergence:** Luke's neighbour, "go and do likewise", against `evaluative-independence-universal`, which adds a command and does not deny the law;
- **contrary-reading:** the *Lüshi chunqiu*'s omens, which read a course of rule off natural signs, against the same law;
- **no-counterpart:** Qur'an 112, after a search that finds no law about a unique, unbegotten God.

A page will show each pass's standing against this table, rather than one "checked" for all (**next round**).

## Who does what

- **Ren:** picks the paradigms, approves each download batch, decides on copyright and community-restricted material, and reads one page per run.
- **The reader** (a session or an agent lane, one per pass of about a tradition's size): steps 1–5 and 7, under the reading brief.
- **The second reader** (an agent that wrote none of the links): step 6, under its brief and the frozen rule.
- **The integrator:** step 8's queue: the owner lands a payload with no `.lean` in a gap; a payload with Lean rides a train.

## The night's lessons, where each run meets them

- Text as the source has it (`canon`; compatibility ideographs kept): step 5.
- Cite, don't copy; one id in two passes is an error: step 5.
- A stored file read through a named decoder: steps 3 and 5.
- A private, git-ignored file is never a stored source: step 5.
- Recognition by meaning before calling anything absent: step 4.
- No placeholder relation: steps 4 and 6.
- The reader blind, the rule frozen first: step 6.
- One-command pathspec commits, and owners named in subjects: steps 7 and 8.
- Pages written by whoever changes a link, before the gate (row NW's landing, 30 November): steps 7 and 8.
- Times from the clock and the transcript, never typed: steps 1 and 6.

The full table is in row WS's [PLAN.md](../../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/PLAN.md).

## What would count against the process

**The acceptance test.** A fresh session, given only this page, the two briefs and the tools, maps one paradigm Ren picks, end to end. That means sources surveyed, sayings verbatim, recognition first, the second reader passed, the pass landed, and one page read by Ren. It must ask him nothing but his decisions: which paradigm, which downloads, what to do about copyright.

The process fails at the step where that session needs this night's context, or repeats one of the night's mistakes, and is fixed there.

*AI-written, 30 November 2026, row WS. Steps marked "to build" wait for row WS's next round, after its payload lands.*
