# Faster merges: the relevant tests, in parallel, and a complete test at the end

Ren's message is verbatim; the session's reading is labelled AI-written. Earlier on testing batches: [Ren's follow-up of 29 November](2026-11-29-english-coordinator-six-reviews.md#rens-follow-up-on-testing-batches).

At about 04:00 WIB on 30 November 2026, while train TR-30N was in its third hour, Ren wrote to a Claude session:

> Can we speed up the merge? Right now it's quite slow. Uh, we don't have to build the whole thing every time. We only need to test the relevant ones, and also it can go in parallel. After merge, we could let other sessions to continue, and at the end we do a more complete test. Just be smart and wise about this, because right now I feel like things are going slow because of it. Please take a look.

Reading (AI-written). Three things are asked of a landing: it runs the checks its change reaches and not the whole set; what is independent runs at the same time; main moves once those pass, so other sessions continue from it, and the complete run comes once, at the end of a phase. What the session measured on TR-30N, and what it changed, is on row QL of [the board](../../_process/BECOMING-WORKBOARD.md) and in [the gate's design](../../_process/research/2026-10-05-repository-reconciliation/architecture/gt/GATE.md). The direction page is unchanged.

The session reported what it had measured and built (AI-written summary): the gate's checks several at a time, on a branch; the package receipts and the four tamper suites, the largest part of a Lean train, left as they were; and it asked whether to go on to them. At about 04:22 WIB Ren replied:

> Yes, build it

The session built the package checkers side by side and kept each tamper suite in the same pass, and reported that it had not moved the suites to the phase's end, since fifteen records name a tamper suite beside the receipt they are bound to. It asked whether to land the work itself once train TR-30N was on main, ahead of the next train. At about 04:32 WIB Ren replied:

> Yes, land it first

Reading (AI-written). The second word is leave to land row QL at the head of the queue after TR-30N, by this session; it is no word on any other row's order.

After the restart that followed the machine's stop at 05:44 WIB, the session reported how the landed tools had done on train TR-30B, said that its gate at four checks at once had been one of the heavy runs going before the stop, and that the gate looks at neither memory nor free disk before a heavy run. It asked whether to add that look. At about 14:35 WIB Ren replied:

> Yes, add it

Reading (AI-written). Leave to build the look and land it; the limits it uses (free disk, swap in use, how long a run waits) are the session's first settings, not his.
