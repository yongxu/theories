# Trace what takes the disk, and prune the cache

Ren's messages are verbatim; what they answer and the readings are labelled AI-written. Earlier that day in the same session: [the merge's speed](2026-11-30-faster-merges-relevant-tests-full-at-the-end.md), whose last part is the gate's look at free disk and swap.

What he was answering (AI-written summary). The Claude session of the merge's speed had landed the gate's headroom check and reported its first readings: free disk had fallen from 93 GiB at 13:54 WIB to 58 GiB at 16:12, and it had not traced what was taking it.

At about 17:38 WIB on 30 November 2026 Ren wrote:

> trace what's eating the disk, keep pushing the frontier

The session measured it (AI-written summary): thirty linked worktrees at 98 GiB, each a full checkout of 3.7 GiB, eight of them made that afternoon; and the Lean step cache at 118 GiB, never pruned, of which 41 GiB were scratch builds' folders and 40 GiB step entries no run had read for three days. It wrote a tool whose dry run named 69 GiB that a run can make again, removed nothing, and asked whether to prune. At about 17:52 WIB Ren replied:

> Yes, prune it

Reading (AI-written). The first sentence asks for the cause and leaves the session to go on with what follows from it; the second is leave for that one prune of the cache, as the dry run named it, and for nothing else to be removed. What was removed and what was built is in [the gate's design, §3.11](../../_process/research/2026-10-05-repository-reconciliation/architecture/gt/GATE.md). No worktree was removed: those are their owners'. The direction page is unchanged.
