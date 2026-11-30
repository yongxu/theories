# "please": the shared packages read-only, and the standing worktrees

Ren's message is verbatim; what it answers and the reading are labelled AI-written. Earlier that day in the same session: [the merge's speed](2026-11-30-faster-merges-relevant-tests-full-at-the-end.md) and [the disk](2026-11-30-trace-the-disk-and-prune-the-cache.md).

What he was answering (AI-written summary). The Claude session of the merge's speed had reported that its change was on main: the worktree tool clones the Lean packages and never links them, after the shared Mathlib was lost through such a link at 18:40 WIB and repaired by row NW's session. It named two decisions as open, for him or the integrator: to make the shared packages read-only, so that anything trying to delete or rebuild them fails at once; and, for the thirty standing worktrees (98 GiB), either to ask their owners to remove the landed ones or to convert them to clones in place.

At about 20:54 WIB on 30 November 2026 Ren replied:

> please

Reading (AI-written). A go on both. The session made the shared packages read-only, after trying it on its own clone first and settling the seven hash files Lake would otherwise have rewritten ([gate page, §3.13](../../_process/research/2026-10-05-repository-reconciliation/architecture/gt/GATE.md)). For the worktrees it took the first of the two ways it had offered, the one that changes nothing under a working session: each owner is asked to remove its own landed worktrees. Converting them in place would rewrite files under live sessions and was not done. The word does not choose between the two, so that choice is the session's and Ren can turn it. The direction page is unchanged.

What followed (AI-written summary). The session locked the packages and asked every live session to remove its own finished worktrees. Its note said that git refuses to remove a worktree holding anything not saved elsewhere. That was wrong for files git ignores, such as a worktree's own `tmp/`: row DT's session found it, saved its receipts and reported it, and the session sent a correction two minutes after its note (21:11 and 21:13 WIB); eleven worktrees had been removed before the correction arrived. It reported the mistake to Ren and asked whether to add the warning to the disk tool and the gate page. At about 21:55 WIB Ren replied:

> Yes, add it

Reading (AI-written). The disk tool's report now names, for each worktree, the ignored paths a run does not make again, and the tool's text and the gate page (§3.11) say to copy out what exists only there before a worktree is removed.

At about 22:12 WIB Ren wrote:

> check whether the eleven removed worktrees lost anything

What the session found (AI-written summary). No sign that any did. Three of the eleven had been listed by their owners seconds before removal and held only files a run makes again. For the other eight it scanned the session transcripts since noon of 29 November and found no write under an ignored path of any of them; none had been removed with `--force` and every commit is on main. The machine keeps no snapshot or backup, so the finding is read from what sessions did, not from the folders. It asked whether to put the result into the gate page and this filing, which still said the outcome was unknown. At about 22:25 WIB Ren replied:

> Yes, update them

Reading (AI-written). The gate page (§3.11) now gives the result with what it rests on and what it cannot rule out.
