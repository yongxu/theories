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
| 6 | **Second reader** | verdicts in `checks/`, under a rule frozen with its hash before reading: sample size, seed, thresholds; the reader blind to the links' relations | `wisdom.py second-read sample \| blind \| verdicts <pass>` *(to build, from `second_reader_sample.py`)*; the second reader's brief | the pass's sample passes, or its owner revises |
| 7 | **Revise** | each disputed link kept, changed or argued, with its reason, in the owner's own commit | `stores.py commit` *(built)* | nothing is deleted; both readings stay visible |
| 8 | **Land** | the folder moved whole into `passes/<read-id>/`, on a payload branch for the integrator's train | `wisdom.py land <draft> <read-id>` *(to build)* | the light `wisdom` gate check; pages and indexes written by the train |
| 9 | **Read one page** | Ren, or a reader he names, reads one wisdom's page from the new pass | `wisdom.py pages` *(built)* | he can see how the languages and systems map onto it |

What a run feeds, beyond its pages: the index lists teachings with no counterpart, and wisdoms that have sayings but no law. Those lists are the queue for new Lean. Each is claimed on its own (rules 1 and 2). Recognising a law in a passage is a reading; proving a new one is a different piece of work.

## Who does what

- **Ren:** picks the paradigms, approves each download batch, decides on copyright and community-restricted material, and reads one page per run.
- **The reader** (a session or an agent lane, one per pass of about a tradition's size): steps 1–5 and 7, under the reading brief.
- **The second reader** (an agent that wrote none of the links): step 6, under its brief and the frozen rule.
- **The integrator:** step 8's train.

## The night's lessons, where each run meets them

- Text as the source has it (`canon`; compatibility ideographs kept): step 5.
- Cite, don't copy; one id in two passes is an error: step 5.
- A stored file read through a named decoder: steps 3 and 5.
- A private, git-ignored file is never a stored source: step 5.
- Recognition by meaning before calling anything absent: step 4.
- No placeholder relation: steps 4 and 6.
- The reader blind, the rule frozen first: step 6.
- One-command pathspec commits, and owners named in subjects: steps 7 and 8.
- Times from the clock and the transcript, never typed: steps 1 and 6.

The full table is in row WS's [PLAN.md](../../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/PLAN.md).

## What would count against the process

**The acceptance test.** A fresh session, given only this page, the two briefs and the tools, maps one paradigm Ren picks, end to end. That means sources surveyed, sayings verbatim, recognition first, the second reader passed, the pass landed, and one page read by Ren. It must ask him nothing but his decisions: which paradigm, which downloads, what to do about copyright.

The process fails at the step where that session needs this night's context, or repeats one of the night's mistakes, and is fixed there.

*AI-written, 30 November 2026, row WS. Steps marked "to build" wait for row WS's next round, after its payload lands.*
