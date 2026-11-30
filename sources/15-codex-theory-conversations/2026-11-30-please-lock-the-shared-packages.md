# "please": the shared packages read-only, and the standing worktrees

Ren's message is verbatim; what it answers and the reading are labelled AI-written. Earlier that day in the same session: [the merge's speed](2026-11-30-faster-merges-relevant-tests-full-at-the-end.md) and [the disk](2026-11-30-trace-the-disk-and-prune-the-cache.md).

What he was answering (AI-written summary). The Claude session of the merge's speed had reported that its change was on main: the worktree tool clones the Lean packages and never links them, after the shared Mathlib was lost through such a link at 18:40 WIB and repaired by row NW's session. It named two decisions as open, for him or the integrator: to make the shared packages read-only, so that anything trying to delete or rebuild them fails at once; and, for the thirty standing worktrees (98 GiB), either to ask their owners to remove the landed ones or to convert them to clones in place.

At about 20:55 WIB on 30 November 2026 Ren replied:

> please

Reading (AI-written). A go on both. The session made the shared packages read-only, after trying it on its own clone first and settling the seven hash files Lake would otherwise have rewritten ([gate page, §3.13](../../_process/research/2026-10-05-repository-reconciliation/architecture/gt/GATE.md)). For the worktrees it took the first of the two ways it had offered, the one that changes nothing under a working session: each owner is asked to remove its own landed worktrees. Converting them in place would rewrite files under live sessions and was not done. The word does not choose between the two, so that choice is the session's and Ren can turn it. The direction page is unchanged.
