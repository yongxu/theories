# Wait only on what you use: one branch's hold need not stop the others

29 November 2026, Claude chat in the theories project. Ren's messages are verbatim; the session's replies are summarized and labelled AI-written.

At 22:53 WIB Ren pasted a passage from the row EV17 session's report (AI-written):

> "I compiled the shared definitions first: clean, with an empty axiom report. I've also read how landings are done now. The joint KJ/RA batch isn't on main yet, so "fully done" here means a clean, committed payload branch for the integrator's train: module, registration, record, chapter 4's home sections, all checked. No push. The landing itself goes through the integrator's train once that batch is on main. I'll join the lanes, have each read by a different model, and carry it through as their results come in."

and asked:

> why these two are not on main yet? find answer for me

The session answered (AI-written summary). Rows KJ and RA are on one branch, `claude/joint-kj-ra-20261129`. RA's session had closed and handed its remaining work to KJ's session. The joined branch was ready for the coordinator's batch at about 20:00. Then KJ's second round ("fix the rest too") was put on the same branch, so that one more core run would cover both, which held both rows back. By 22:31 the second round's Lean, its core run of 483 modules and RA's two record edges were committed. The refresh of all 26 package receipts against that run had been going for about 38 minutes. After it, KJ's session still had to commit the receipts, re-point the records, render, update its row and merge main before the coordinator's train. Rows AU, EV17 and NP had each said they would build or land only after that batch was on main.

At 23:00 WIB Ren wrote:

> can we be smarter - i think some of these failures should not block other sessions from advancing. do you see what i mean?

The session answered (AI-written summary). It read him as saying that a branch should wait on another only where it uses what that branch makes, not until the other is on main, and noted that nothing on the joint branch had failed: it was slow. It found the rules already allow this: feature sessions hand the coordinator a committed SHA and keep going ([RESULT-WORKFLOW](../../_process/RESULT-WORKFLOW.md#integration-and-concurrent-sessions)), and a train drops only the landings a failing check reaches (the board's rule 5). It compared, row by row, what each waiting row needs from the joint branch: AU nothing (none of its files is on the branch, only the module count); EV17 one leaf (`RuleCapture.turn_locked_above` and `LockedReserve` exist only there); NP a real overlap (package receipts and checkers it renames); PL nothing. It named four causes of the line: a ready branch received a new round; a feature session was doing the batch's work (all package receipts, render, re-pointing), which the branch that lands second redoes; counted figures pinned by hand (453 on main, 461 and 462 on the joint branch, 463 in AU's plan), so any two branches adding a module collide; and two package checkers and `FOUNDATION-FREEZE-v1.json` pin the whole core receipt, so any core change stales them. It proposed telling AU and EV17 to build on main and NP on the joint branch's tip, all riding one train, and four rule changes for the coordinator: a ready branch is frozen and a new round starts on a branch above it; feature branches stop at their own Lean, records and module receipts, and the batch does package receipts, render and counts once; counts are computed, not pinned; the whole-core pins become dependency hashes. It asked whether to message the three sessions and put the rules on the board. At 23:06 WIB Ren replied:

> Yes, do both

Reading (AI-written): the rule is the board's rule 10, "Wait only on what you use"; the tooling for computed counts and dependency-hash pins is written there as owed and unclaimed. "Failures" is read as the holds: no check on the joint branch was red. After the messages, EV17 found that none of its Lean calls the joint branch and builds wholly on main, and AU handed the coordinator a payload branch on main the same evening. The direction page is unchanged.
