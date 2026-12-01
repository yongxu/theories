# The board as record stores: one design with the database, then "just keep going"

29 and 30 November 2026, Claude chat in the theories project: the session that designs how sessions claim, file Ren's words and land small changes without all writing the same files. It was started from the session that wrote board rule 10. Ren's messages are verbatim; the session's replies are summarized and labelled AI-written. It follows [wait only on what you use](2026-11-29-wait-only-on-what-you-use.md).

The session had written a design note (AI-written summary). The shared writes are the board and the generated indexes over `sources/` and the studies. Their cause is many writers on one file, not where the file lives, so one more branch would not help. The note proposed three things:
- the board as one file per row and per queue clause, the table a view;
- the indexes written only by the train, with a 3-second scoped render;
- the queue's hold narrowed to commits that do not commute.

At 23:54 WIB on 29 November Ren wrote:

> Well, I'm asking another session to design a database. I think maybe that approach can help. Maybe you can ask it to give you some context after it figured out and give it context so it can also consider your needs during its design.

The session sent its needs to that session, row WS's design fork (AI-written summary):
- writes that commute;
- text in git as the truth, with any database derived from it;
- views never committed by a writer;
- record-only commits that reach no heavy check.

Row WS's design v2 came back with the same rule, and named the shared shape a record store. The board's rows and queue became two stores in its library. Row WS took three corrections into v2:
- `strict` keeps reading result records;
- verbatim text is never normalized;
- the queue's head stays a record.

It also took an owner check that would have flagged the three sweeps of 29 November.

At 00:13 WIB on 30 November, in row WS's session, Ren answered "Yes, agree" to the principle that covers both designs. Row WS files that exchange.

At 00:14 WIB he wrote here:

> Well, I think I already answered to the other session. Do you have further questions? Or you can just keep going.

Reading (AI-written): his answer in row WS's session settles the shared principle for both designs. The one question left open here was whether the board's table is committed at all. The session takes it as its own choice under "keep going": not committed, generated on this Mac, read-only, at the board's path. Its fallback, a copy committed by the batch, stays open to him. The session claims row NS before any build. The building waits on row WS's stage 1 and the coordinator's order. The direction page is unchanged.

At 01:54 WIB on 30 November, after a restart, the session asked (AI-written summary): stage 1, the board's rows and queue as record stores, still waits on row WS's store library. Stage 2 needs nothing from it. Under stage 2, filings and claims stop rendering, and the train re-renders the six index pages in seconds after its last merge. It would be built on a feature branch with its own worktree and go to the coordinator's batch. Should it be built now, or wait for the coordinator? The two reply buttons were labelled by the session. At 01:56 WIB Ren chose:

> Yes, build stage 2

Reading (AI-written): his yes is to build stage 2 on a feature branch for the batch. The landing order stays the integrator's. The session built it on `claude/ns-stage2-indexes-20261130` (`4f64177b3`). After train TR-30N it merged main into the branch for the next train.
