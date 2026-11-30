#!/usr/bin/env python3
"""Write row UR's landing texts in its worktree: the landed clause (in the queue file it took the head with),
the closed row, and the November archive's section. Usage: ur_land_texts.py <worktree> <queue file name> <gate words>"""
import datetime
import os
import subprocess
import sys

wt, qname, gate = sys.argv[1], sys.argv[2], sys.argv[3]
now = datetime.datetime.now().strftime('%H:%M')
SRC = '../sources/15-codex-theory-conversations/2026-11-30-read-the-unlinked-sayings-and-opus-teams.md'

clause = f"""---
item: UR
state: landed
---
Row UR landed (1 December 2026, {now} WIB, in a gap; no `.lean`; an owner's landing by row UR's session; `claude/ur-unlinked-sayings-20261130`, with main merged in), at Ren's word "read the 363 unread sayings against the laws, then keep going, finish elegantly" ([his words]({SRC})). One new pass of the wisdom store, `r-ur-unlinked-sayings-2026-11-30`: the sayings of rows WT's and DT's passes that no link named, each read against the laws under version 5 of the relation definitions by eleven Opus readers in lanes, and cited where their passes hold them. Of 363 sayings, 332 are read (342 links against 113 laws: 218 divergence, 83 with no counterpart, 32 scope, 9 contrary readings, no agreement), 27 passages could not be reached and have no link (most of them works in copyright behind a refused request), and 4 are terms and not sayings. A second read of 43 links by two readers who wrote none, blind and under a rule frozen before any link was written (the row's `PLAN.md`), qualifies the pass: of 41 judged, 36 agree or near (87.8%) and 35 agree (85.4%). Scope was its weakest relation (two of six agreed), so the row's session reviewed every scope link and revised nine links, each carrying the relation it had and why; two disputed links are kept with reasons. Two flaws of the row's own kit are recorded with the read: the blind packets did not carry passages the first readers had found in stored editions (twelve entries were first answered partly from memory, then re-read in the stored text, no relation changing and one becoming cannot-judge), and a packet does not show which clause of a saying a link reads. The store's pages are regenerated (sayings now reach 212 of 714 laws, 42 of them for the first time). Checks: wisdom check errors 0; {gate}. Not run: the full gate (the phase's end). Owed, each named to its owner: every scope and contrary link re-read under version 6; the two readers' seven points where version 5 did not decide a case, to row WS; 136 passages found verbatim in stored editions, to row WT for its owed texts; the 27 unreached passages. AI-written; not pushed.
"""
open(os.path.join(wt, '_process/board/queue', qname), 'w', encoding='utf-8').write(clause)

row_path = os.path.join(wt, '_process/board/rows/UR.md')
closed_path = os.path.join(wt, '_process/board/closed/UR.md')
head = open(row_path, encoding='utf-8').read().split('| **UR:')[0]
cells = ("| **UR: the sayings no link reads, each read against the laws** | Claude session (\"Map progress report\"), 30 Nov to 1 Dec; "
         "Fable decides and reads the result, Opus readers in lanes and as second readers (AI-written) | "
         f"**Landed** in a gap (1 December 2026; its landed clause is in the queue). Claimed 30 Nov at [Ren's word of 30 Nov]({SRC}) "
         "(\"read the 363 unread sayings against the laws, then keep going, finish elegantly\"), before any link was written. What it advances: a join in the map, "
         "and a claim put to a test that could fail. The pass `r-ur-unlinked-sayings-2026-11-30` reads 332 of the 363 sayings no link named (342 links, "
         "113 laws; 27 passages unreached, 4 terms) and cites them where rows WT's and DT's passes hold them. The test it could have failed, a blind second read "
         "of 43 links under a rule frozen before any link was written, it passed (agree or near 87.8% of judged, agree 85.4%), with scope its weakest relation; "
         "nine links were revised after it and every scope link reviewed. Owed after landing: scope and contrary links re-read under version 6; the readers' "
         "seven definition points to row WS; 136 found passages to row WT; the 27 unreached passages. "
         "| `claude/ur-unlinked-sayings-20261130`; study `development/ur-unlinked-sayings-2026-11-30/` | rows WT, DT (their sayings, cited) → the wisdom store's pages; texts found → row WT |\n")
subprocess.run(['git', '-C', wt, 'mv', '_process/board/rows/UR.md', '_process/board/closed/UR.md'], check=True)
open(closed_path, 'w', encoding='utf-8').write(head + cells)

hist = os.path.join(wt, '_process/history/workboard/2026-11.md')
t = open(hist, encoding='utf-8').read()
section = ('\n<a id="landed-1-december-2026-row-ur"></a>\n## Landed 1 December 2026 (row UR)\n\n'
           "*The row closed by UR's landing in a gap, moved from the open-claims table with its state brought to the landing; its landed clause is on the Queue line.*\n\n"
           '| Item | Owner | State | Workspace | Needs → feeds |\n|---|---|---|---|---|\n' + cells)
open(hist, 'w', encoding='utf-8').write(t.rstrip('\n') + '\n' + section)
print('clause, closed row and archive section written at', now)
